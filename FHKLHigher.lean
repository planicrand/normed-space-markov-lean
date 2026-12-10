import FHKLWalshSensitivity

/-! Paper v0.4: higher ordinary derivatives and finite-degree bounds.
New source draft; not independently elaborated in the delivery environment. -/
open Polynomial Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace FHKL

/-- Ordinary derivative, not the Taylor coefficient divided by k!. -/
def polyDeriv (k : ℕ) (p : ℝ[X]) : ℝ[X] :=
  match k with
  | 0 => p
  | k+1 => (polyDeriv k p).derivative

@[simp] theorem polyDeriv_zero (p : ℝ[X]) : polyDeriv 0 p = p := rfl
@[simp] theorem polyDeriv_succ (k : ℕ) (p : ℝ[X]) :
    polyDeriv (k+1) p = (polyDeriv k p).derivative := rfl

theorem polyDeriv_add (k : ℕ) (p q : ℝ[X]) :
    polyDeriv k (p+q) = polyDeriv k p + polyDeriv k q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyDeriv_succ, ih, Polynomial.derivative_add]

theorem polyDeriv_C_mul (k : ℕ) (a : ℝ) (p : ℝ[X]) :
    polyDeriv k (C a * p) = C a * polyDeriv k p := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyDeriv_succ, ih, Polynomial.derivative_mul]

theorem polyDeriv_sum {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (k : ℕ) :
    polyDeriv k (∑ i ∈ s, p i) = ∑ i ∈ s, polyDeriv k (p i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyDeriv_succ, ih]

@[simp] theorem polyDeriv_zero_poly (k : ℕ) : polyDeriv k (0 : ℝ[X]) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [polyDeriv_succ, ih]

def derivativeValues (A : ℕ → ℝ[X] → Prop) (x : ℝ) (d k : ℕ) : Set ℝ :=
  {z | ∃ p : ℝ[X], A d p ∧ z = |(polyDeriv k p).eval x|}

def KOrder (d k : ℕ) : ℝ := sSup (derivativeValues FHKLAdmissible 1 d k)
def MOrder (d k : ℕ) : ℝ := sSup (derivativeValues HarrisAdmissible 0 d k)

@[simp] theorem KOrder_one (d : ℕ) : KOrder d 1 = K d := rfl
@[simp] theorem MOrder_one (d : ℕ) : MOrder d 1 = M d := rfl

theorem derivativeValues_nonempty (A : ℕ → ℝ[X] → Prop) (x : ℝ) (d k : ℕ)
    (hz : A d 0) : (derivativeValues A x d k).Nonempty := by
  exact ⟨0, 0, hz, by simp⟩

theorem zero_fhkl (d : ℕ) : FHKLAdmissible d 0 := by
  refine ⟨by simp, ?_⟩
  intro x
  simp only [Polynomial.eval_zero, abs_zero]
  positivity

theorem zero_harris (d : ℕ) : HarrisAdmissible d 0 := by
  refine ⟨by simp, ?_⟩
  intro x
  simp only [Polynomial.eval_zero, abs_zero]
  positivity

/-- Lagrange interpolation works for every derivative order, not just order one. -/
theorem derivativeValues_bdd (A : ℕ → ℝ[X] → Prop) (x : ℝ) (d k : ℕ)
    (w : ℝ → ℝ) (hA : ∀ p, A d p → p.natDegree ≤ d ∧ ∀ t, |p.eval t| ≤ w t) :
    BddAbove (derivativeValues A x d k) := by
  let s := Finset.range (d+1)
  let v : ℕ → ℝ := fun i => (i : ℝ)
  let b : ℕ → ℝ[X] := fun i => Lagrange.basis s v i
  refine ⟨∑ i ∈ s, w (v i) * |(polyDeriv k (b i)).eval x|, ?_⟩
  rintro z ⟨p, hp, rfl⟩
  have hv : Set.InjOn v s := (show Function.Injective v from by
    intro i j h
    change (i : ℝ) = (j : ℝ) at h
    exact_mod_cast h).injOn
  have hd : p.degree < (s.card : WithBot ℕ) := by
    have hdegree := p.degree_le_natDegree
    simp only [s, Finset.card_range]
    exact hdegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le (hA p hp).1))
  have heq : p = ∑ i ∈ s, C (p.eval (v i)) * b i := Lagrange.eq_interpolate hv hd
  have he : (polyDeriv k p).eval x = ∑ i ∈ s, p.eval (v i) * (polyDeriv k (b i)).eval x := by
    conv_lhs => rw [heq]
    simp only [polyDeriv_sum, polyDeriv_C_mul, Polynomial.eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, |p.eval (v i) * (polyDeriv k (b i)).eval x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hA p hp).2 _) (abs_nonneg _)

theorem KOrder_bdd (d k : ℕ) : BddAbove (derivativeValues FHKLAdmissible 1 d k) :=
  derivativeValues_bdd _ _ _ _ (fun t => (max 1 |t|)^d) (fun _ h => h)

theorem MOrder_bdd (d k : ℕ) : BddAbove (derivativeValues HarrisAdmissible 0 d k) :=
  derivativeValues_bdd _ _ _ _ (fun t => (1+|t|)^d) (fun _ h => h)

/-- Upgrade the v0.1 comparison: no RSUpper parameter, every d including zero. -/
theorem compare_constants_direct (d : ℕ) : M d / 2 ≤ K d ∧ K d ≤ (M d + (d:ℝ))/2 := by
  constructor
  · have h : M d ≤ 2*K d := by
      apply csSup_le (derivativeValues_nonempty HarrisAdmissible 0 d 1 (zero_harris d))
      rintro z ⟨p, hp, rfl⟩
      obtain ⟨P, hP, heq⟩ := lower_transfer d p hp
      have hk : |P.derivative.eval 1| ≤ K d :=
        le_csSup (KValues_bdd_direct d) ⟨P, hP, rfl⟩
      change |p.derivative.eval 0| ≤ _
      linarith
    linarith
  · apply csSup_le (derivativeValues_nonempty FHKLAdmissible 1 d 1 (zero_fhkl d))
    rintro z ⟨P, hP, rfl⟩
    obtain ⟨h, hh, hle⟩ := upper_transfer d P hP
    have hm : |h.derivative.eval 0| ≤ M d :=
      le_csSup (HValues_bdd_direct d) ⟨h, hh, rfl⟩
    change |P.derivative.eval 1| ≤ _
    linarith

end FHKL
end
