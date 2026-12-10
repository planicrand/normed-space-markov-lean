import FHKL
import Mathlib.LinearAlgebra.Lagrange

/-! The upper bound for pointwise sensitivity of homogeneous Walsh polynomials. -/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace FHKL

section Walsh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Evaluation of a real multilinear polynomial with Walsh coefficient array a. -/
def walshEval (a : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ s : Finset ι, a s * ∏ i ∈ s, x i

/-- Homogeneous of degree d, with the zero polynomial allowed. -/
def walshHomogeneous (d : ℕ) (a : Finset ι → ℝ) : Prop :=
  ∀ s, s.card ≠ d → a s = 0

/-- Supremum norm at most one on the full real cube. -/
def walshBounded (a : Finset ι → ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, |x i| ≤ 1) → |walshEval a x| ≤ 1

/-- A point of the Boolean cube, represented using real signs. -/
def walshVertex (x : ι → ℝ) : Prop := ∀ i, |x i| = 1

/-- The usual multilinear partial; on vertices it is the cube discrete derivative. -/
def walshPartial (a : Finset ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ s : Finset ι, if i ∈ s then a s * ∏ j ∈ s.erase i, x j else 0

/-- Restriction to the real affine line t ↦ x + t v. -/
def walshRayPoly (a : Finset ι → ℝ) (x v : ι → ℝ) : Polynomial ℝ :=
  ∑ s : Finset ι, C (a s) * ∏ i ∈ s, (C (x i) + X * C (v i))

omit [DecidableEq ι] in
theorem walshRayPoly_eval (a : Finset ι → ℝ) (x v : ι → ℝ) (t : ℝ) :
    (walshRayPoly a x v).eval t = walshEval a (fun i => x i + t * v i) := by
  simp only [walshRayPoly, walshEval, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]

private theorem walshRayFactor_degree (y w : ℝ) :
    (C y + X * C w).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact Polynomial.natDegree_mul_le.trans (by simp)

omit [DecidableEq ι] in
theorem walshRayPoly_degree {d : ℕ} {a : Finset ι → ℝ} (hh : walshHomogeneous d a)
    (x v : ι → ℝ) : (walshRayPoly a x v).natDegree ≤ d := by
  unfold walshRayPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s _
  by_cases hs : s.card = d
  · refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le s _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℕ) :=
        Finset.sum_le_sum (fun i _ => walshRayFactor_degree (x i) (v i))
      _ = d := by simp [hs]
  · simp [hh s hs]

/-- Differentiating the ray at zero gives the signed sum of the multilinear partials. -/
theorem walshRayPoly_derivative (a : Finset ι → ℝ) (x v : ι → ℝ) :
    (walshRayPoly a x v).derivative.eval 0 = ∑ i : ι, v i * walshPartial a x i := by
  let f (s : Finset ι) (t : ℝ) := a s * ∏ i ∈ s, (x i + t * v i)
  let f' (s : Finset ι) := a s * ∑ i ∈ s, (∏ j ∈ s.erase i, x j) * v i
  have hf (s : Finset ι) : HasDerivAt (f s) (f' s) 0 := by
    have hl (i : ι) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i))
    have hp := HasDerivAt.fun_finset_prod (u := s) (fun i _ => hl i)
    simpa [f, f', smul_eq_mul] using hp.const_mul (a s)
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset ι)))
    (fun s _ => hf s)
  have hp := (walshRayPoly a x v).hasDerivAt 0
  have he : (fun t : ℝ => (walshRayPoly a x v).eval t) = fun t => ∑ s, f s t :=
    funext (fun t => walshRayPoly_eval a x v t)
  rw [he] at hp
  rw [hp.unique hsum]
  calc
    _ = ∑ s : Finset ι, ∑ i : ι,
        if i ∈ s then v i * (a s * ∏ j ∈ s.erase i, x j) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      unfold f'
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hsf : Finset.univ.filter (fun i => i ∈ s) = s := by
        ext i
        simp
      rw [hsf]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = ∑ i : ι, ∑ s : Finset ι,
        if i ∈ s then v i * (a s * ∏ j ∈ s.erase i, x j) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [walshPartial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp_all

omit [DecidableEq ι] in
theorem walshEval_scale {d : ℕ} {a : Finset ι → ℝ} (hh : walshHomogeneous d a)
    (t : ℝ) (x : ι → ℝ) :
    walshEval a (fun i => t * x i) = t^d * walshEval a x := by
  simp only [walshEval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.card = d
  · rw [Finset.prod_mul_distrib, Finset.prod_const, hs]
    ring
  · simp [hh s hs]

omit [DecidableEq ι] in
/-- Every cube ray with unit coordinate speeds gives a Harris-admissible polynomial. -/
theorem walshRayPoly_harris {d : ℕ} {a : Finset ι → ℝ} (hh : walshHomogeneous d a)
    (hb : walshBounded a) {x v : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    HarrisAdmissible d (walshRayPoly a x v) := by
  refine ⟨walshRayPoly_degree hh x v, ?_⟩
  intro t
  let L : ℝ := 1 + |t|
  have hL : 0 < L := by dsimp [L]; positivity
  let y (i : ι) := (x i + t * v i) / L
  have hy (i : ι) : |y i| ≤ 1 := by
    dsimp only [y]
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, one_mul]
    calc
      _ ≤ |x i| + |t * v i| := abs_add_le _ _
      _ = |x i| + |t| * |v i| := by rw [abs_mul]
      _ ≤ 1 + |t| := by
        have hmul := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg t)
        linarith [hx i]
  have hxy : (fun i : ι => x i + t * v i) = fun i => L * y i := by
    funext i
    dsimp [y]
    field_simp [hL.ne']
  rw [walshRayPoly_eval, hxy, walshEval_scale hh, abs_mul, abs_of_nonneg (pow_nonneg hL.le _)]
  exact mul_le_of_le_one_right (pow_nonneg hL.le _) (hb _ hy)

/-- Upper bound: the total absolute sensitivity is realized as a Harris slope. -/
theorem walshUpper {d : ℕ} {a : Finset ι → ℝ} (hh : walshHomogeneous d a)
    (hb : walshBounded a) {x : ι → ℝ} (hx : ∀ i, |x i| ≤ 1) :
    ∃ h : Polynomial ℝ, HarrisAdmissible d h ∧
      h.derivative.eval 0 = ∑ i : ι, |walshPartial a x i| := by
  let v (i : ι) : ℝ := if 0 ≤ walshPartial a x i then 1 else -1
  have hv (i : ι) : |v i| ≤ 1 := by
    unfold v
    split <;> norm_num
  refine ⟨walshRayPoly a x v, walshRayPoly_harris hh hb hx hv, ?_⟩
  rw [walshRayPoly_derivative]
  apply Finset.sum_congr rfl
  intro i _
  unfold v
  split
  · rw [one_mul, abs_of_nonneg (by assumption)]
  · rw [neg_one_mul, abs_of_nonpos (le_of_not_ge (by assumption))]

end Walsh

/-- The finite-degree Harris supremum is bounded, by exact Lagrange interpolation. -/
theorem HValues_bdd_direct (d : ℕ) : BddAbove (HValues d) := by
  let s := Finset.range (d+1)
  let v : ℕ → ℝ := fun i => (i : ℝ)
  let b : ℕ → ℝ[X] := fun i => Lagrange.basis s v i
  refine ⟨∑ i ∈ s, (1 + |v i|)^d * |(b i).derivative.eval 0|, ?_⟩
  rintro z ⟨P, hP, rfl⟩
  have hv : Set.InjOn v s := (show Function.Injective v from by
    intro i j h
    change (i : ℝ) = (j : ℝ) at h
    exact_mod_cast h).injOn
  have hd : P.degree < (s.card : WithBot ℕ) := by
    have hdegree := P.degree_le_natDegree
    simp only [s, Finset.card_range]
    exact hdegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le hP.1))
  have heq : P = ∑ i ∈ s, Polynomial.C (P.eval (v i)) * b i :=
    Lagrange.eq_interpolate hv hd
  have hder : P.derivative.eval 0 =
      ∑ i ∈ s, P.eval (v i) * (b i).derivative.eval 0 := by
    conv_lhs => rw [heq]
    simp [Polynomial.derivative_mul, Polynomial.eval_finset_sum]
  rw [hder]
  calc
    _ ≤ ∑ i ∈ s, |P.eval (v i) * (b i).derivative.eval 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hP.2 _) (abs_nonneg _)

end FHKL

