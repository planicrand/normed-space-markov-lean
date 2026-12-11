import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# A root-of-unity witness for the FHKL conjecture
This module contains the polynomial construction, norm certificate, and exact derivative.
-/

open Polynomial Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace FHKL.RootWitness

def zeta (d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((2 * d + 1 : ℕ) : ℂ))

theorem zeta_primitive (d : ℕ) : IsPrimitiveRoot (zeta d) (2 * d + 1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

def angle (d k : ℕ) : ℝ := Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1)

private theorem zeta_pow_trig (d k : ℕ) :
    zeta d ^ k = Complex.exp ((((2 * angle d k : ℝ)) : ℂ) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  unfold angle
  push_cast
  ring

private theorem zeta_pow_normSq (d k : ℕ) : Complex.normSq (zeta d ^ k) = 1 := by
  rw [Complex.normSq_eq_norm_sq, zeta_pow_trig, Complex.norm_exp_ofReal_mul_I, one_pow]

private theorem zeta_pow_ne_one (d k : ℕ) (hk : 0 < k) (hkd : k ≤ d) :
    zeta d ^ k ≠ 1 :=
  (zeta_primitive d).pow_ne_one_of_pos_of_lt (by omega) (by omega)

private theorem conjugate_zeta_pow (d j : ℕ) (hj : j < d) :
    conj (zeta d ^ (j + 1)) = zeta d ^ (2 * d - j) := by
  apply mul_left_cancel₀ (pow_ne_zero (j+1) ((zeta_primitive d).ne_zero (by omega)))
  rw [Complex.mul_conj, zeta_pow_normSq, Complex.ofReal_one, ← pow_add,
    show j + 1 + (2 * d - j) = 2 * d + 1 by omega, (zeta_primitive d).pow_eq_one]

def halfProd (d : ℕ) (x : ℂ) : ℂ := ∏ j ∈ Finset.range d, (x - zeta d ^ (j + 1))

/-- All the nontrivial roots give the geometric-sum polynomial, also at 1. -/
theorem fullProd_eq_geom (d : ℕ) (x : ℂ) :
    (∏ j ∈ Finset.range (2*d), (x - zeta d ^ (j+1))) =
      ∑ j ∈ Finset.range (2*d+1), x ^ j := by
  have h := X_pow_sub_C_eq_prod (zeta_primitive d) (by omega) (one_pow (2*d+1) : (1 : ℂ) ^ (2*d+1) = 1)
  simp only [mul_one, C_1] at h
  rw [Finset.prod_range_succ', pow_zero, C_1, ← mul_geom_sum] at h
  have hn : (X - 1 : ℂ[X]) ≠ 0 := by
    simpa only [C_1] using Polynomial.X_sub_C_ne_zero (1 : ℂ)
  have hp := mul_left_cancel₀ hn (h.trans (mul_comm _ _))
  have he := congrArg (Polynomial.eval x) hp.symm
  simpa only [Polynomial.eval_finset_sum, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] using he

private theorem conjugate_halfProd (d : ℕ) (x : ℝ) :
    conj (halfProd d (x : ℂ)) = ∏ j ∈ Finset.range d, ((x : ℂ) - zeta d ^ (d+j+1)) := by
  unfold halfProd
  rw [map_prod]
  simp only [map_sub, Complex.conj_ofReal]
  rw [← Finset.prod_range_reflect (fun j : ℕ => (x : ℂ) - zeta d ^ (d+j+1)) d]
  apply Finset.prod_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [conjugate_zeta_pow d j hj', show d + (d - 1 - j) + 1 = 2*d-j by omega]

theorem halfProd_normSq (d : ℕ) (x : ℝ) :
    Complex.normSq (halfProd d (x : ℂ)) = ∑ j ∈ Finset.range (2*d+1), x ^ j := by
  apply Complex.ofReal_injective
  push_cast
  rw [← Complex.mul_conj, conjugate_halfProd, ← fullProd_eq_geom,
    show 2*d = d+d by omega, Finset.prod_range_add]
  rfl

def factor (d k : ℕ) : ℂ[X] := C ((1 - zeta d ^ k)⁻¹) * (X - C (zeta d ^ k))

/-- The normalized product over the upper semicircle's d roots. -/
def Q (d : ℕ) : ℂ[X] := ∏ j ∈ Finset.range d, factor d (j+1)

theorem Q_eval (d : ℕ) (x : ℂ) : (Q d).eval x = halfProd d x / halfProd d 1 := by
  simp only [Q, Polynomial.eval_prod, halfProd, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [factor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    div_eq_mul_inv]
  exact mul_comm _ _

theorem Q_degree (d : ℕ) : (Q d).natDegree ≤ d := by
  unfold Q
  refine (Polynomial.natDegree_prod_le (Finset.range d) (fun j => factor d (j+1))).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range d, (1 : ℕ) := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold factor
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_sub_C, zero_add]
    _ = d := by simp

/-- Squared norm of the normalized product is the average of powers 0 to 2d. -/
theorem Q_normSq (d : ℕ) (x : ℝ) :
    Complex.normSq ((Q d).eval (x : ℂ)) =
      (∑ j ∈ Finset.range (2*d+1), x ^ j) / ((2*d+1 : ℕ) : ℝ) := by
  rw [Q_eval, Complex.normSq_div, halfProd_normSq]
  simpa using congrArg
    (fun t : ℝ => (∑ j ∈ Finset.range (2*d+1), x^j) / t) (halfProd_normSq d 1)

def imPoly (q : ℂ[X]) : ℝ[X] :=
  Polynomial.ofFinsupp (q.toFinsupp.mapRange Complex.im Complex.zero_im)

@[simp] theorem imPoly_coeff (q : ℂ[X]) (k : ℕ) :
    (imPoly q).coeff k = (q.coeff k).im := by
  rfl

theorem imPoly_degree (q : ℂ[X]) : (imPoly q).natDegree ≤ q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]

theorem imPoly_eval (q : ℂ[X]) (x : ℝ) :
    (imPoly q).eval x = (q.eval (x : ℂ)).im := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (imPoly_degree q) (Nat.lt_succ_self _)),
    Polynomial.eval_eq_sum_range, Complex.im_sum]
  simp only [imPoly_coeff, ← Complex.ofReal_pow, Complex.im_mul_ofReal]

theorem imPoly_derivative (q : ℂ[X]) : (imPoly q).derivative = imPoly q.derivative := by
  ext k
  simp [Polynomial.coeff_derivative, ← Complex.ofReal_natCast]

def P (d : ℕ) : ℝ[X] := imPoly (Q d)

theorem P_degree (d : ℕ) : (P d).natDegree ≤ d := (imPoly_degree _).trans (Q_degree d)

theorem P_eval_bound (d : ℕ) (x : ℝ) : |(P d).eval x| ≤ (max 1 |x|)^d := by
  have h : ‖(Q d).eval (x : ℂ)‖ ^ 2 ≤ ((max 1 |x|)^d)^2 := by
    rw [← Complex.normSq_eq_norm_sq, Q_normSq, ← pow_mul, mul_comm d 2]
    refine (div_le_iff₀ (by positivity)).2 ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (2*d+1), (max 1 |x|)^(2*d) := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          x^j ≤ |x^j| := le_abs_self _
          _ = |x|^j := abs_pow _ _
          _ ≤ (max 1 |x|)^j := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
          _ ≤ (max 1 |x|)^(2*d) :=
            pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      _ = _ := by simp [mul_comm]
  rw [P, imPoly_eval]
  exact (Complex.abs_im_le_norm _).trans (le_of_sq_le_sq h (by positivity))

private theorem factor_eval_one (d j : ℕ) (hj : j < d) : (factor d (j+1)).eval 1 = 1 := by
  simp only [factor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm (zeta_pow_ne_one d (j+1) (by omega) (by omega))))

private theorem deriv_prod_at_one (s : Finset ℕ) (f : ℕ → ℂ[X])
    (hf : ∀ j ∈ s, (f j).eval 1 = 1) :
    (∏ j ∈ s, f j).derivative.eval 1 = ∑ j ∈ s, (f j).derivative.eval 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ j ∈ s, (f j).eval 1 = 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hp : (∏ j ∈ s, f j).eval 1 = 1 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_one hs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.derivative_mul,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hp, ih hs,
      hf _ (Finset.mem_insert_self _ _), one_mul, mul_one]

theorem Q_derivative (d : ℕ) : (Q d).derivative.eval 1 =
    ∑ j ∈ Finset.range d, (1 - zeta d ^ (j+1))⁻¹ := by
  rw [Q, deriv_prod_at_one _ _ (fun j hj => factor_eval_one d j (Finset.mem_range.mp hj))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [factor, Polynomial.derivative_mul, Polynomial.derivative_C,
    Polynomial.derivative_sub, Polynomial.derivative_X, sub_zero, zero_mul,
    zero_add, mul_one, Polynomial.eval_C]

private theorem inverse_gap_im (d k : ℕ) (hk : 0 < k) (hkd : k ≤ d) :
    ((1 - zeta d ^ k)⁻¹).im = (Real.cos (angle d k) / Real.sin (angle d k)) / 2 := by
  have hθ : 0 < angle d k := by unfold angle; positivity
  have hθ' : angle d k < Real.pi := by
    unfold angle
    have hkD : (k : ℝ) ≤ d := by exact_mod_cast hkd
    have hD : (0 : ℝ) ≤ d := by positivity
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hD, mul_le_mul_of_nonneg_left hkD Real.pi_pos.le]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  have hRe : (zeta d ^ k).re = Real.cos (2 * angle d k) := by
    rw [zeta_pow_trig, Complex.exp_ofReal_mul_I_re]
  have hIm : (zeta d ^ k).im = Real.sin (2 * angle d k) := by
    rw [zeta_pow_trig, Complex.exp_ofReal_mul_I_im]
  have hnorm : Complex.normSq (1 - zeta d ^ k) = 4 * (Real.sin (angle d k))^2 := by
    have hsq := zeta_pow_normSq d k
    rw [Complex.normSq_apply] at hsq ⊢
    rw [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hRe, hIm] at ⊢
    rw [hRe, hIm] at hsq
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (angle d k), Real.cos_two_mul (angle d k)]
  rw [Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg, hIm,
    Real.sin_two_mul, hnorm]
  field_simp [hs.ne']
  ring

/-- The exact slope of the explicit real witness. -/
theorem P_derivative (d : ℕ) : (P d).derivative.eval 1 =
    ∑ k ∈ Finset.Icc 1 d,
      (Real.cos (Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1)) /
        Real.sin (Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1))) / 2 := by
  rw [P, imPoly_derivative, imPoly_eval, Complex.ofReal_one, Q_derivative]
  rw [Complex.im_sum]
  have hs : Finset.Icc 1 d = Finset.Ico 1 (d+1) := by
    ext j
    simp [Nat.lt_succ_iff]
  rw [hs, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simpa [angle, Nat.add_comm 1 j] using
    inverse_gap_im d (j+1) (by omega) (by omega)

end FHKL.RootWitness

