import MarkovNormSublinearLower
import FHKLWeightedTransfer
import Mathlib.Algebra.Ring.GeomSum

open Polynomial Finset
open scoped Nat

noncomputable section
namespace FHKL.MarkovV091.Proportional

open FHKL.MarkovV09 FHKL.NormMarkov FHKL.MarkovV091.Weighted

private theorem cot_nonneg {d j : ℕ} (hj : j < d) : 0 ≤ cotWeight d j :=
  (cotWeight_bounds hj).1

private theorem max_abs_pair (t : ℝ) : max |1-t| |1+t| = 1+|t| := by
  by_cases h : 0 ≤ t
  · rw [abs_of_nonneg h, abs_of_nonneg (by positivity : 0 ≤ 1+t)]
    exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
  · have h₀ : t ≤ 0 := le_of_not_ge h
    rw [abs_of_nonpos h₀, abs_of_nonneg (by linarith : 0 ≤ 1-t)]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem harrisSpectralFactor_real_bound (d : ℕ) (t : ℝ) :
    ‖(harrisSpectralFactor d).eval (t:ℂ)‖ ≤ (1+|t|)^d := by
  rw [harrisSpectralFactor_eval_root]
  simpa only [max_abs_pair] using homogeneousRoot_bound d (1-t) (1+t)

/-- The factor is zero-free throughout the closed upper half-plane. -/
theorem harrisSpectralFactor_no_upper_root (d : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    (harrisSpectralFactor d).eval z ≠ 0 := by
  rw [harrisSpectralFactor_eq_prod, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have hh := congrArg Complex.re he
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.zero_re,
    Complex.ofReal_re, Complex.ofReal_im] at hh
  have hp : 0 ≤ cotWeight d j * z.im := mul_nonneg (cot_nonneg (Finset.mem_range.mp hj)) hz
  nlinarith only [hh,hp]

theorem harrisSpectralFactor_degree (d : ℕ) :
    (harrisSpectralFactor d).natDegree ≤ d := by
  rw [harrisSpectralFactor_eq_prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range d, 1 := by
      apply Finset.sum_le_sum
      intro j _
      exact (Polynomial.natDegree_add_le _ _).trans (by
        simpa using (Polynomial.natDegree_C_mul_le ((-Complex.I) * (cotWeight d j : ℂ)) X))
    _ = _ := by simp

theorem harrisSpectralFactor_coeff_norm (d k : ℕ) :
    ‖(harrisSpectralFactor d).coeff k‖ =
      ∑ t ∈ (Finset.range d).powersetCard k, ∏ j ∈ t, cotWeight d j := by
  rw [harrisSpectralFactor_eq_prod, coeff_prod_one_add_C_mul_X]
  have he : (∑ t ∈ (Finset.range d).powersetCard k,
      ∏ j ∈ t, -Complex.I * (cotWeight d j : ℂ)) =
      (-Complex.I)^k * ((∑ t ∈ (Finset.range d).powersetCard k, ∏ j ∈ t, cotWeight d j : ℝ):ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
  rw [he, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_nonneg
  apply Finset.sum_nonneg
  intro t ht
  apply Finset.prod_nonneg
  intro i hi
  exact cot_nonneg (Finset.mem_range.mp ((Finset.mem_powersetCard.mp ht).1 hi))

/-- Exact lower half of the finite two-sided bound in Theorem 9's
proportional Harris–Markov limit. -/
theorem factorial_elementary_cot_le_MOrder (d k : ℕ) :
    (k.factorial : ℝ) * (∑ t ∈ (Finset.range d).powersetCard k, ∏ j ∈ t, cotWeight d j)
      ≤ FHKL.MOrder d k := by
  have hbound (t : ℝ) : ‖(harrisSpectralFactor d).eval (t:ℂ)‖ ≤
      Real.exp ((d:ℝ) * Real.log (1+|t|)) := by
    simpa [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 1+|t|)] using
      harrisSpectralFactor_real_bound d t
  have h := complex_ordinary_jet_le_real_weighted_jet
    (fun t => Real.log (1+|t|)) 0 d k (harrisSpectralFactor d)
    (harrisSpectralFactor_degree d) hbound
  rw [jet_log_one_add] at h
  rw [← harrisSpectralFactor_coeff_norm]
  have hj : ‖((derivative^[k]) (harrisSpectralFactor d)).eval (0:ℂ)‖ =
      (k.factorial:ℝ) * ‖(harrisSpectralFactor d).coeff k‖ := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  simpa only [Complex.ofReal_zero, hj] using h

/-- An odd-length geometric sum for a real ratio of modulus at most one
is at least one half, even when the ratio is negative. -/
theorem half_le_odd_geomSum (d : ℕ) {x : ℝ} (hx : -1 ≤ x) :
    (1/2 : ℝ) ≤ ∑ j ∈ Finset.range (2*d+1), x^j := by
  by_cases h : 0 ≤ x
  · have hb : (1:ℝ) ≤ ∑ j ∈ Finset.range (2*d+1), x^j := by
      simpa using Finset.single_le_sum (f := fun j : ℕ => x^j)
        (fun j _ => pow_nonneg h j) (Finset.mem_range.mpr (by omega : 0 < 2*d+1))
    linarith
  · have hn : x ≤ 0 := le_of_not_ge h
    apply (mul_le_mul_iff_right₀ (show 0 < 1-x by linarith)).mp
    rw [mul_comm (1-x) (∑ j ∈ range (2*d+1), x^j), geom_sum_mul_neg]
    have hp : x^(2*d+1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    linarith

theorem max_pow_half_le_odd_geomSum (d : ℕ) (x : ℝ) :
    (max 1 |x|)^(2*d)/2 ≤ ∑ j ∈ Finset.range (2*d+1), x^j := by
  by_cases h : |x| ≤ 1
  · rw [max_eq_left h, one_pow]
    exact half_le_odd_geomSum d (abs_le.mp h).1
  · have h₁ : 1 < |x| := lt_of_not_ge h
    have hx : x ≠ 0 := by intro e; norm_num [e] at h₁
    have hn : -1 ≤ x⁻¹ := by
      have ht : |x⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h₁.le
      exact (abs_le.mp ht).1
    have he : (∑ j ∈ Finset.range (2*d+1), x^j) =
        x^(2*d) * ∑ j ∈ Finset.range (2*d+1), (x⁻¹)^j := by
      conv_lhs => rw [← Finset.sum_range_reflect (fun j : ℕ => x^j) (2*d+1)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hb : j ≤ 2*d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [show 2*d+1-1-j = 2*d-j by omega, pow_sub₀ x hx hb, inv_pow]
    have hp : 0 ≤ x^(2*d) := by rw [pow_mul]; positivity
    rw [max_eq_right h₁.le, he, ← abs_pow, abs_of_nonneg hp, div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left (half_le_odd_geomSum d hn) hp

theorem root_factor_sq_lower (d : ℕ) (x : ℝ) :
    (max 1 |x|)^(2*d) / (4*(d:ℝ)+2) ≤ ‖(FHKL.RootWitness.Q d).eval (x:ℂ)‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, FHKL.RootWitness.Q_normSq]
  have h := max_pow_half_le_odd_geomSum d x
  have h' := div_le_div_of_nonneg_right h (by positivity : 0 ≤ ((2*d+1:ℕ):ℝ))
  convert h' using 1
  push_cast
  rw [div_div]
  ring_nf

theorem homogeneous_root_factor_sq_lower (d : ℕ) (u v : ℝ) :
    (max |u| |v|)^(2*d) / (4*(d:ℝ)+2) ≤ ‖homogeneousRoot d (u:ℂ) (v:ℂ)‖^2 := by
  have hV (b : ℝ) (hb : b ≠ 0) :
      (max |u| |b|)^(2*d) / (4*(d:ℝ)+2) ≤ ‖homogeneousRoot d (u:ℂ) (b:ℂ)‖^2 := by
    have h := mul_le_mul_of_nonneg_left (root_factor_sq_lower d (u/b))
      (by positivity : 0 ≤ |b|^(2*d))
    rw [homogeneousRoot_projective d _ _ (Complex.ofReal_ne_zero.mpr hb),
      ← Complex.ofReal_div, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      ← pow_mul, mul_comm d 2]
    rw [← mul_div_assoc, ← mul_pow] at h
    rwa [mul_max_of_nonneg _ _ (abs_nonneg _), mul_one, abs_div,
      mul_div_cancel₀ _ (abs_ne_zero.mpr hb), max_comm] at h
  have hclosed : IsClosed {b : ℝ |
      (max |u| |b|)^(2*d) / (4*(d:ℝ)+2) ≤ ‖homogeneousRoot d (u:ℂ) (b:ℂ)‖^2} := by
    apply isClosed_le
    · fun_prop
    · unfold homogeneousRoot
      fun_prop
  have hsubset : ({0}ᶜ : Set ℝ) ⊆ {b : ℝ |
      (max |u| |b|)^(2*d) / (4*(d:ℝ)+2) ≤ ‖homogeneousRoot d (u:ℂ) (b:ℂ)‖^2} :=
    fun b hb => hV b (by simpa using hb)
  have hdense : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton _
  exact (closure_minimal hsubset hclosed) (by rw [hdense.closure_eq]; trivial)

theorem harrisSpectralFactor_real_sq_lower (d : ℕ) (t : ℝ) :
    (1+|t|)^(2*d) / (4*(d:ℝ)+2) ≤ ‖(harrisSpectralFactor d).eval (t:ℂ)‖^2 := by
  rw [harrisSpectralFactor_eval_root]
  simpa only [max_abs_pair] using homogeneous_root_factor_sq_lower d (1-t) (1+t)

theorem cotWeight_pos {d j : ℕ} (hj : j < d) : 0 < cotWeight d j := by
  let a := Real.pi * ((j : ℝ) + 1) / (2 * (d : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hap : a < Real.pi / 2 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hh : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj
    have hi := mul_le_mul_of_nonneg_left hh Real.pi_pos.le
    linarith [Real.pi_pos]
  change 0 < Real.cot a
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hap⟩)
    (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos]))

theorem harrisSpectralFactor_degree_eq (d : ℕ) :
    (harrisSpectralFactor d).natDegree = d := by
  rw [harrisSpectralFactor_eq_prod]
  have hfac (j : ℕ) (hj : j ∈ range d) :
      (1 + C (-Complex.I * (cotWeight d j : ℂ)) * X).natDegree = 1 := by
    have hc : -Complex.I * (cotWeight d j : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (cotWeight_pos (mem_range.mp hj)).ne')
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul_X _ hc]
    rw [natDegree_C_mul_X _ hc, natDegree_one]
    norm_num
  rw [Polynomial.natDegree_prod]
  · simpa using Finset.sum_congr rfl hfac
  · intro j hj h
    have ht := hfac j hj
    rw [h, natDegree_zero] at ht
    omega

theorem harrisSpectralFactor_eval_ir (d : ℕ) (r : ℝ) :
    (harrisSpectralFactor d).eval (Complex.I * (r:ℂ)) =
      ((∏ j ∈ Finset.range d, (1+r*cotWeight d j) : ℝ) : ℂ) := by
  rw [harrisSpectralFactor_eq_prod, Polynomial.eval_prod]
  push_cast
  apply Finset.prod_congr rfl
  intro j _
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  congr 1
  calc
    _ = -(Complex.I * Complex.I) * ((r:ℂ) * (cotWeight d j:ℂ)) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

end FHKL.MarkovV091.Proportional

#print axioms FHKL.MarkovV091.Proportional.harrisSpectralFactor_no_upper_root
#print axioms FHKL.MarkovV091.Proportional.factorial_elementary_cot_le_MOrder

#print axioms FHKL.MarkovV091.Proportional.half_le_odd_geomSum

#print axioms FHKL.MarkovV091.Proportional.root_factor_sq_lower

#print axioms FHKL.MarkovV091.Proportional.harrisSpectralFactor_real_sq_lower

#print axioms FHKL.MarkovV091.Proportional.harrisSpectralFactor_degree_eq
#print axioms FHKL.MarkovV091.Proportional.harrisSpectralFactor_eval_ir
