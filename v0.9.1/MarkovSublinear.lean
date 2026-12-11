import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

open scoped BigOperators Nat
open Polynomial

noncomputable section

namespace FHKL.MarkovV09

/-- The real axis as a set of complex numbers. Root sets exclude the zero polynomial. -/
def HasRealRoots (p : Polynomial ℂ) : Prop :=
  ∀ z ∈ p.rootSet ℂ, z.im = 0

private theorem real_axis_convex : Convex ℝ {z : ℂ | z.im = 0} := by
  intro x hx y hy a b _ _ _
  change x.im = 0 at hx
  change y.im = 0 at hy
  change (a • x + b • y).im = 0
  simp [Complex.add_im, hx, hy]

theorem hasRealRoots_derivative {p : Polynomial ℂ} (h : HasRealRoots p) :
    HasRealRoots p.derivative := by
  intro z hz
  by_cases hdeg : p.natDegree = 0
  · simp [Polynomial.derivative_of_natDegree_zero hdeg] at hz
  have hp : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  have hsub : p.rootSet ℂ ⊆ {z : ℂ | z.im = 0} := h
  exact (convexHull_min hsub real_axis_convex)
    (Polynomial.rootSet_derivative_subset_convexHull_rootSet hp hz)

theorem hasRealRoots_iterate_derivative {p : Polynomial ℂ} (h : HasRealRoots p) (m : ℕ) :
    HasRealRoots (Polynomial.derivative^[m] p) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact hasRealRoots_derivative ih

private theorem norm_multiset_prod_map (s : Multiset ℂ) (f : ℂ → ℂ) :
    ‖(s.map f).prod‖ = (s.map fun z => ‖f z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

/-- For a polynomial with only real roots, moving from 0 along the imaginary axis
cannot decrease the modulus. -/
theorem norm_eval_zero_le_norm_eval_imaginary {p : Polynomial ℂ} (h : HasRealRoots p) (c : ℝ) :
    ‖p.eval 0‖ ≤ ‖p.eval ((c : ℂ) * Complex.I)‖ := by
  classical
  simp only [Polynomial.eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits p),
    norm_mul, norm_multiset_prod_map]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · intro a ha
    exact norm_nonneg _
  · intro a ha
    have haz : a ∈ p.rootSet ℂ := by
      rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval]
      exact Polynomial.mem_roots'.mp ha
    have hai : a.im = 0 := h a haz
    have hreal : a = (a.re : ℂ) := by
      apply Complex.ext <;> simp [hai]
    calc
      ‖(0 : ℂ) - a‖ = |a.re| := by
        rw [zero_sub, norm_neg]
        calc
          ‖a‖ = ‖(a.re : ℂ)‖ := congrArg norm hreal
          _ = |a.re| := by simp [Real.norm_eq_abs]
      _ = |(((c : ℂ) * Complex.I) - a).re| := by simp [Complex.sub_re, Complex.mul_re]
      _ ≤ ‖((c : ℂ) * Complex.I) - a‖ := Complex.abs_re_le_norm _

theorem hasRealRoots_prod_X_add_C {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    HasRealRoots (∏ i ∈ s, (X + C (u i : ℂ))) := by
  classical
  intro z hz
  rw [Polynomial.mem_rootSet, Polynomial.coe_aeval_eq_eval] at hz
  obtain ⟨i, hi, he⟩ := Finset.prod_eq_zero_iff.mp (by simpa [Polynomial.eval_prod] using hz.2)
  have him := congrArg Complex.im he
  simpa using him

private theorem derivative_eval_eq_factorial_mul_taylor_coeff
    {R : Type*} [CommSemiring R] (p : Polynomial R) (m : ℕ) (z : R) :
    (Polynomial.derivative^[m] p).eval z =
      (m.factorial : R) * (Polynomial.taylor z p).coeff m := by
  rw [Polynomial.taylor_coeff]
  have hp := congrFun (Polynomial.factorial_smul_hasseDeriv (R := R) m) p
  rw [← hp]
  simp [nsmul_eq_mul]

private theorem taylor_prod_X_add_C {ι : Type*} (s : Finset ι) (v : ι → ℂ) (z : ℂ) :
    Polynomial.taylor z (∏ i ∈ s, (X + C (v i))) =
      ∏ i ∈ s, (X + C (v i + z)) := by
  classical
  rw [Polynomial.taylor_apply]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp, Polynomial.C_comp, ih, Polynomial.C_add]
    ring

/-- The real-rooted shift inequality used in the lower bound for sublinear derivative orders.
The elementary symmetric function is written as a sum over subsets. -/
theorem elementarySymmetric_imaginary_shift {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (k : ℕ) (c : ℝ) (hk : k ≤ s.card) :
    ‖∑ t ∈ s.powersetCard k, ∏ i ∈ t, (u i : ℂ)‖ ≤
      ‖∑ t ∈ s.powersetCard k, ∏ i ∈ t, ((u i : ℂ) + (c : ℂ) * Complex.I)‖ := by
  let p : Polynomial ℂ := ∏ i ∈ s, (X + C (u i : ℂ))
  let m := s.card - k
  have hm : m ≤ s.card := Nat.sub_le _ _
  have hm' : s.card - m = k := Nat.sub_sub_self hk
  have hh := norm_eval_zero_le_norm_eval_imaginary
    (hasRealRoots_iterate_derivative (hasRealRoots_prod_X_add_C s u) m) c
  simp only [derivative_eval_eq_factorial_mul_taylor_coeff, norm_mul] at hh
  have hfactor : 0 < ‖(m.factorial : ℂ)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hcoeff := (mul_le_mul_iff_right₀ hfactor).mp hh
  change ‖(Polynomial.taylor 0 p).coeff m‖ ≤
    ‖(Polynomial.taylor ((c : ℂ) * Complex.I) p).coeff m‖ at hcoeff
  simpa only [p, taylor_prod_X_add_C, add_zero, Finset.prod_X_add_C_coeff _ _ hm, hm'] using hcoeff

/-- Coefficient extraction for a product of affine factors. -/
theorem coeff_prod_one_add_C_mul_X {ι R : Type*} [CommSemiring R] (s : Finset ι) (v : ι → R)
    (k : ℕ) :
    (∏ i ∈ s, (1 + C (v i) * X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, v i := by
  classical
  have hterms (t : Finset ι) :
      (∏ i ∈ t, C (v i) * X) = C (∏ i ∈ t, v i) * X ^ t.card := by
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
  simp_rw [add_comm (1 : Polynomial R) _, Finset.prod_add, Finset.prod_const_one,
    mul_one, hterms, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.powersetCard_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : k = t.card
  · simp [h]
  · simp [h, Ne.symm h]

/-- The coefficient of the lower-bound lift with a real slope (c) cannot have
smaller modulus than the corresponding coefficient with purely imaginary slopes. -/
theorem norm_coeff_affine_product_ge {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (k : ℕ) (c : ℝ) (hk : k ≤ s.card) :
    ‖(∏ i ∈ s, (1 + C (Complex.I * (u i : ℂ)) * X)).coeff k‖ ≤
      ‖(∏ i ∈ s, (1 + C ((c : ℂ) + Complex.I * (u i : ℂ)) * X)).coeff k‖ := by
  classical
  have hrot (v : ι → ℂ) :
      (∑ t ∈ s.powersetCard k, ∏ i ∈ t, Complex.I * v i) =
        Complex.I ^ k * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, v i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
  have hpoint (i : ι) :
      (c : ℂ) + Complex.I * (u i : ℂ) =
        Complex.I * ((u i : ℂ) + ((-c : ℝ) : ℂ) * Complex.I) := by
    simp only [Complex.ofReal_neg, mul_add]
    rw [show Complex.I * (-(c : ℂ) * Complex.I) =
      -(c : ℂ) * (Complex.I * Complex.I) by ring, Complex.I_mul_I]
    ring
  simp_rw [coeff_prod_one_add_C_mul_X, hpoint]
  rw [hrot, hrot]
  simpa using elementarySymmetric_imaginary_shift s u k (-c) hk

/-- Weight of ordered lists of length (k) drawn without replacement from (s). -/
def orderedMass {ι : Type*} [DecidableEq ι] (w : ι → ℝ) :
    ℕ → Finset ι → ℝ
  | 0, _ => 1
  | k + 1, s => ∑ a ∈ s, w a * orderedMass w k (s.erase a)

private theorem derivative_prod_affine {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) :
    Polynomial.derivative (∏ i ∈ s, (1 + C (w i) * X)) =
      ∑ i ∈ s, C (w i) * ∏ a ∈ s.erase i, (1 + C (w a) * X) := by
  simp only [Finset.prod, Finset.sum, Finset.erase_val, Polynomial.derivative_prod,
    Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  congr 1
  apply Multiset.map_congr rfl
  intro i hi
  exact mul_comm _ _

theorem orderedMass_eq_derivative_eval {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) (k : ℕ) (s : Finset ι) :
    orderedMass w k s =
      (Polynomial.derivative^[k] (∏ i ∈ s, (1 + C (w i) * X))).eval 0 := by
  induction k generalizing s with
  | zero => simp [orderedMass, Polynomial.eval_prod]
  | succ k ih =>
    rw [orderedMass, Function.iterate_succ_apply, derivative_prod_affine,
      Polynomial.iterate_derivative_sum, Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, ← ih]

theorem orderedMass_eq_factorial_mul_elemSymm {ι : Type*} [DecidableEq ι]
    (w : ι → ℝ) (k : ℕ) (s : Finset ι) :
    orderedMass w k s =
      (k.factorial : ℝ) * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i := by
  rw [orderedMass_eq_derivative_eval, derivative_eval_eq_factorial_mul_taylor_coeff,
    Polynomial.taylor_zero, coeff_prod_one_add_C_mul_X]

/-- Every step has at least (A) total weight available under the stated budget. -/
theorem pow_le_orderedMass {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℕ)
    (s : Finset ι) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ B)
    (hs : A + ((k - 1 : ℕ) : ℝ) * B ≤ ∑ i ∈ s, w i) :
    A ^ k ≤ orderedMass w k s := by
  induction k generalizing s with
  | zero => simp [orderedMass]
  | succ k ih =>
    have hsum : A ≤ ∑ i ∈ s, w i := by
      have hnn : 0 ≤ ((k : ℕ) : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
      simpa using (le_trans (le_add_of_nonneg_right hnn) hs)
    cases k with
    | zero => simpa [orderedMass] using hsum
    | succ k =>
      rw [orderedMass, pow_succ']
      apply le_trans (mul_le_mul_of_nonneg_right hsum (pow_nonneg hA _))
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (hw a ha).1
      apply ih (s.erase a) (fun i hi => hw i (Finset.mem_of_mem_erase hi))
      have hsplit := Finset.sum_erase_add s w ha
      have hia : w a ≤ B := (hw a ha).2
      have hs' : A + (((k + 1 : ℕ) : ℝ)) * B ≤ ∑ i ∈ s, w i := by simpa using hs
      have hpred : (k + 1 - 1 : ℕ) = k := by omega
      rw [hpred]
      push_cast at hs' ⊢
      nlinarith

/-- Exact finite tail bound for the elementary symmetric function. In a tail with
total weight (T) and maximum weight at most (B), at most ((k-1)B) is lost
before any of the (k) ordered distinct choices. -/
theorem factorial_mul_elemSymm_ge_tail_mass {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ B)
    (hA : 0 ≤ (∑ i ∈ s, w i) - ((k - 1 : ℕ) : ℝ) * B) :
    ((∑ i ∈ s, w i) - ((k - 1 : ℕ) : ℝ) * B) ^ k ≤
      (k.factorial : ℝ) * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i := by
  rw [← orderedMass_eq_factorial_mul_elemSymm]
  apply pow_le_orderedMass w k s _ B hA hB hw
  rw [sub_add_cancel]

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.hasRealRoots_iterate_derivative
#print axioms FHKL.MarkovV09.norm_eval_zero_le_norm_eval_imaginary
#print axioms FHKL.MarkovV09.elementarySymmetric_imaginary_shift

#print axioms FHKL.MarkovV09.norm_coeff_affine_product_ge

#print axioms FHKL.MarkovV09.factorial_mul_elemSymm_ge_tail_mass

