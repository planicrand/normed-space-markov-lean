import FHKLAnalytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic

open Polynomial Set MeasureTheory Filter Real Complex
open scoped BigOperators Topology ComplexConjugate
noncomputable section
namespace FHKL.Completion

private def diskPoly (d : ℕ) (p : ℂ[X]) (z : ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) *
    (C z - C (conj z) * X)^k * (1 - X)^(d-k)

private lemma diskPoly_eval (d : ℕ) (p : ℂ[X]) (z w : ℂ) (hd : p.natDegree ≤ d)
    (hw : w ≠ 1) :
    (diskPoly d p z).eval w = (1-w)^d * p.eval ((z-conj z*w)/(1-w)) := by
  unfold diskPoly
  rw [Polynomial.eval_finset_sum, Polynomial.eval_eq_sum_range' (p := p)
    (Nat.lt_succ_of_le hd) ((z-conj z*w)/(1-w)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
  have hpow : (1-w)^d = (1-w)^k * (1-w)^(d-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, div_pow]
  rw [hpow]
  field_simp [sub_ne_zero.mpr (Ne.symm hw)]

private lemma diskPoly_eval_one (d : ℕ) (p : ℂ[X]) (z : ℂ) :
    (diskPoly d p z).eval 1 = p.coeff d * (z - conj z)^d := by
  classical
  unfold diskPoly
  rw [Polynomial.eval_finset_sum, Finset.sum_eq_single d]
  · simp
  · intro k hk hkd
    have hkd' : k < d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkd
    simp [zero_pow (Nat.sub_ne_zero_of_lt hkd')]
  · simp

private lemma cayley_im (z w : ℂ) (hw : w ≠ 1) :
    ((z - conj z*w)/(1-w)).im =
      z.im * (1 - ‖w‖^2) / Complex.normSq (1-w) := by
  have hn : Complex.normSq (1-w) ≠ 0 :=
    (Complex.normSq_pos.mpr (sub_ne_zero.mpr hw.symm)).ne'
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply w]
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  field_simp [hn]
  ring

/-- Upper half-plane maximum estimate for a quotient of polynomials. The degree cap and
nonzero coefficient of the denominator ensure regularity at the point at infinity. -/
theorem polynomial_quotient_upper_half_plane {d : ℕ} {p q : ℂ[X]} {C : ℝ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) (hqd : q.coeff d ≠ 0)
    (hqz : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hreal : ∀ t : ℝ, ‖p.eval (t:ℂ) / q.eval (t:ℂ)‖ ≤ C)
    {z : ℂ} (hz : 0 ≤ z.im) :
    ‖p.eval z / q.eval z‖ ≤ C := by
  rcases eq_or_lt_of_le hz with hi | hi
  · have he : (z.re : ℂ) = z := Complex.ext (by simp) (by simpa using hi)
    simpa only [he] using hreal z.re
  let P := diskPoly d p z
  let Q := diskPoly d q z
  let F := fun w : ℂ => P.eval w / Q.eval w
  have hQ : ∀ w ∈ Metric.closedBall (0:ℂ) 1, Q.eval w ≠ 0 := by
    intro w hw
    by_cases h : w = 1
    · subst w
      rw [show Q.eval 1 = _ from diskPoly_eval_one d q z]
      apply mul_ne_zero hqd (pow_ne_zero _ _)
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
      linarith
    · have hn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      dsimp [Q]
      rw [diskPoly_eval d q z w hq h]
      apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)))
      apply hqz
      rw [cayley_im z w h]
      exact div_nonneg (mul_nonneg hi.le (sub_nonneg.mpr (by nlinarith [norm_nonneg w]))) (Complex.normSq_nonneg _)
  have hreg : DifferentiableOn ℂ F (Metric.closedBall (0:ℂ) 1) := by
    exact P.differentiable.differentiableOn.div Q.differentiable.differentiableOn hQ
  have hboundary : ∀ w ∈ Metric.sphere (0:ℂ) 1, w ≠ 1 → ‖F w‖ ≤ C := by
    intro w hw hw'
    have hn : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
    let t := (z-conj z*w)/(1-w)
    have ht : t.im = 0 := by dsimp [t]; simp [cayley_im z w hw', hn]
    have he : (t.re : ℂ) = t := Complex.ext (by simp) (by simpa using ht.symm)
    dsimp [F, P, Q]
    rw [diskPoly_eval d p z w hp hw', diskPoly_eval d q z w hq hw',
      mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hw'.symm))]
    simpa only [he] using hreal t.re
  have hc1 : ‖F 1‖ ≤ C := by
    let c := circleMap (0:ℂ) 1
    have hc0 : c 0 = 1 := by simp [c, circleMap]
    have hclosed : IsClosed {t : ℝ | ‖F (c t)‖ ≤ C} := by
      apply isClosed_le _ continuous_const
      have hFc : Continuous (F ∘ c) := by
        apply hreg.continuousOn.comp_continuous (continuous_circleMap 0 1)
        intro t
        exact Metric.sphere_subset_closedBall (by exact circleMap_mem_sphere (0:ℂ) (by norm_num : (0:ℝ) ≤ 1) t)
      exact hFc.norm
    have hs : Ioo (0:ℝ) Real.pi ⊆ {t : ℝ | ‖F (c t)‖ ≤ C} := by
      intro t ht
      apply hboundary (c t)
      · exact circleMap_mem_sphere (0:ℂ) (by norm_num : (0:ℝ) ≤ 1) t
      · intro he
        have him := congrArg Complex.im he
        simp [c, circleMap, Complex.exp_im] at him
        exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' him
    have hzero : (0:ℝ) ∈ closure (Ioo (0:ℝ) Real.pi) := by
      rw [closure_Ioo Real.pi_pos.ne]
      exact ⟨le_rfl, Real.pi_pos.le⟩
    have hout := hclosed.closure_subset_iff.mpr hs hzero
    simpa only [Set.mem_setOf_eq, hc0] using hout
  have hbound : ∀ w ∈ frontier (Metric.ball (0:ℂ) 1), ‖F w‖ ≤ C := by
    rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
    intro w hw
    by_cases he : w = 1
    · simpa [he] using hc1
    · exact hboundary w hw he
  have hcl : closure (Metric.ball (0:ℂ) 1) = Metric.closedBall (0:ℂ) 1 :=
    closure_ball _ (by norm_num)
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0:ℂ) 1)
    Metric.isBounded_ball (DifferentiableOn.diffContOnCl (by rw [hcl]; exact hreg))
    hbound (z := 0) (by rw [hcl]; simp)
  have h0 (a : ℂ[X]) (ha : a.natDegree ≤ d) : (diskPoly d a z).eval 0 = a.eval z := by
    rw [diskPoly_eval d a z 0 ha zero_ne_one]; simp
  simpa only [F, P, Q, h0 p hp, h0 q hq] using hh

private lemma log_eval_zero_le_circleAverage (q : ℂ[X]) (hq : q.eval 0 ≠ 0) :
    Real.log ‖q.eval 0‖ ≤ circleAverage (fun w => Real.log ‖q.eval w‖) 0 1 := by
  classical
  have han : AnalyticOnNhd ℂ (fun w => q.eval w) (Metric.closedBall 0 |(1:ℝ)|) :=
    (AnalyticOnNhd.eval_polynomial q).mono (subset_univ _)
  have hz : (0:ℂ) ∈ Metric.closedBall 0 |(1:ℝ)| := by simp
  rw [han.meromorphicOn.circleAverage_log_norm (by norm_num),
    (han 0 hz).meromorphicTrailingCoeffAt_of_ne_zero hq, Real.log_one, mul_zero, add_zero]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro w
  by_cases hw : w ∈ Metric.closedBall (0:ℂ) |(1:ℝ)|
  · apply mul_nonneg (by exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg han w)
    by_cases h0 : w = 0
    · simp [h0]
    · have hb : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      have hp : 0 < ‖w‖ := norm_pos_iff.mpr h0
      have hi : 1 ≤ ‖w‖⁻¹ := by
        rw [← one_div, le_div_iff₀ hp]
        simpa using hb
      exact Real.log_nonneg (by simpa using hi)
  · have hw' : ¬ ‖w‖ ≤ 1 := by simpa using hw
    simp [hw']

private def angle (x y t : ℝ) : ℝ := Real.pi + 2 * Real.arctan ((t-x)/y)

private lemma angle_injective (x y : ℝ) (hy : 0 < y) : Function.Injective (angle x y) := by
  intro u v huv
  unfold angle at huv
  have h : Real.arctan ((u-x)/y) = Real.arctan ((v-x)/y) := by linarith
  have h' := Real.arctan_injective h
  exact (sub_left_inj.mp ((div_left_inj' hy.ne').mp h'))

private lemma angle_image (x y : ℝ) (hy : 0 < y) :
    angle x y '' (Set.univ : Set ℝ) = Set.Ioo 0 (2*Real.pi) := by
  ext θ
  constructor
  · rintro ⟨t, -, rfl⟩
    have hu := Real.arctan_lt_pi_div_two ((t-x)/y)
    have hl := Real.neg_pi_div_two_lt_arctan ((t-x)/y)
    exact ⟨by unfold angle; linarith, by unfold angle; linarith⟩
  · intro hθ
    refine ⟨x + y * Real.tan ((θ-Real.pi)/2), Set.mem_univ _, ?_⟩
    have hh : (x + y * Real.tan ((θ - Real.pi) / 2) - x) / y =
        Real.tan ((θ - Real.pi) / 2) := by field_simp [hy.ne']; ring
    have hθ₀ := hθ.1
    have hθ₁ := hθ.2
    unfold angle
    rw [hh, Real.arctan_tan (by linarith) (by linarith)]
    ring

private lemma angle_deriv (x y t : ℝ) (hy : 0 < y) :
    HasDerivAt (angle x y) (2*y/((t-x)^2+y^2)) t := by
  have h := (((hasDerivAt_id t).sub_const x).div_const y).arctan.const_mul 2
  convert h.const_add Real.pi using 1
  simp only [id_eq]
  field_simp [hy.ne']
  ring

private lemma angle_substitution (x y : ℝ) (hy : 0 < y) (f : ℝ → ℝ) :
    (∫ θ in Set.Ioo 0 (2*Real.pi), f θ) =
      ∫ t : ℝ, (2*y/((t-x)^2+y^2)) * f (angle x y t) := by
  rw [← angle_image x y hy]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := fun t => 2*y/((t-x)^2+y^2))
    MeasurableSet.univ (fun t _ => (angle_deriv x y t hy).hasDerivWithinAt)
    (angle_injective x y hy).injOn]
  simp only [Measure.restrict_univ, smul_eq_mul]
  congr 1
  funext t
  rw [abs_of_nonneg (by positivity)]

private lemma angle_integrable_iff (x y : ℝ) (hy : 0 < y) (f : ℝ → ℝ) :
    IntegrableOn f (Set.Ioo 0 (2*Real.pi)) ↔
      Integrable (fun t : ℝ => (2*y/((t-x)^2+y^2)) * f (angle x y t)) := by
  rw [← angle_image x y hy]
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f' := fun t => 2*y/((t-x)^2+y^2)) MeasurableSet.univ
    (fun t _ => (angle_deriv x y t hy).hasDerivWithinAt)
    (angle_injective x y hy).injOn]
  have ha (t : ℝ) : |2*y/((t-x)^2+y^2)| = 2*y/((t-x)^2+y^2) :=
    abs_of_nonneg (by positivity)
  simp only [integrableOn_univ, ha, smul_eq_mul]

private lemma poisson_real_axis (d : ℕ) (p : ℝ[X]) (hp : FHKLAdmissible d p)
    (z : ℂ) (hz : z.im = 0) :
    ‖(complexify p).eval z‖ ≤ Real.exp ((d:ℝ) * poisson z) := by
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  have hw : 0 < max 1 |z.re| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [poisson, if_pos hz, weightLog, Real.exp_nat_mul, Real.exp_log hw, he]
  change ‖(p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) z.re)‖ ≤ _
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  change ‖(↑(p.eval z.re):ℂ)‖ ≤ (max 1 |z.re|)^d
  simpa using hp.2 z.re

private lemma complexify_eval_real (p : ℝ[X]) (t : ℝ) :
    (complexify p).eval (t:ℂ) = (↑(p.eval t) : ℂ) := by
  change (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) t) = (algebraMap ℝ ℂ) (p.eval t)
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]


def upperPoint (x y : ℝ) : ℂ := (x:ℂ)+(y:ℂ)*Complex.I

private lemma circle_angle_formula (x y t : ℝ) (hy : 0 < y) :
    circleMap 0 1 (angle x y t) =
      ((t:ℂ) - upperPoint x y) / ((t:ℂ) - conj (upperPoint x y)) := by
  let u := (t-x)/y
  have hyc : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hden : (t:ℂ) - conj (upperPoint x y) ≠ 0 := by
    intro h
    have hc := congrArg Complex.im h
    simp [upperPoint] at hc
    exact hy.ne' hc
  apply (eq_div_iff hden).2
  have hu : u*y=t-x := div_mul_cancel₀ _ hy.ne'
  have hcos : Real.cos (angle x y t) = (u^2-1)/(1+u^2) := by
    change Real.cos (Real.pi + 2*Real.arctan u) = _
    rw [add_comm, Real.cos_add_pi, Real.cos_two_mul, Real.cos_arctan]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + u^2)]
    field_simp
    ring
  have hsin : Real.sin (angle x y t) = -2*u/(1+u^2) := by
    change Real.sin (Real.pi + 2*Real.arctan u) = _
    rw [add_comm, Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hs : 0 < √(1+u^2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hs.ne']
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1+u^2)]
  simp only [circleMap_zero, Complex.ofReal_one, one_mul, upperPoint,
    map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hcos, hsin]
    field_simp
    nlinarith [congrArg (fun v : ℝ => u^2*v) hu, congrArg (fun v : ℝ => u*v) hu]
  · simp [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, hcos, hsin]
    field_simp
    nlinarith [congrArg (fun v : ℝ => u*v) hu]

private lemma circle_angle_ne_one (x y t : ℝ) (hy : 0 < y) :
    circleMap 0 1 (angle x y t) ≠ 1 := by
  rw [circle_angle_formula x y t hy]
  have hden : (t:ℂ) - conj (upperPoint x y) ≠ 0 := by
    intro h
    have hc := congrArg Complex.im h
    simp [upperPoint] at hc
    exact hy.ne' hc
  intro h
  have hh := (div_eq_iff hden).mp h
  have hi := congrArg Complex.im hh
  simp [upperPoint] at hi
  linarith

private lemma circle_angle_cross (x y t : ℝ) (hy : 0 < y) :
    upperPoint x y - conj (upperPoint x y) * circleMap 0 1 (angle x y t) =
      (t:ℂ) * (1-circleMap 0 1 (angle x y t)) := by
  rw [circle_angle_formula x y t hy]
  have hden : (t:ℂ) - conj (upperPoint x y) ≠ 0 := by
    intro h
    have hc := congrArg Complex.im h
    simp [upperPoint] at hc
    exact hy.ne' hc
  field_simp [hden]
  ring


def kernel (x y t : ℝ) : ℝ := y/((t-x)^2+y^2)

private lemma circleAvg_kernel (x y : ℝ) (hy : 0 < y) (f : ℂ → ℝ) :
    circleAverage f 0 1 =
      (1/Real.pi) * ∫ t : ℝ, kernel x y t * f (circleMap 0 1 (angle x y t)) := by
  rw [circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le (le_of_lt Real.two_pi_pos),
    integral_Ioc_eq_integral_Ioo, angle_substitution x y hy]
  have he : (fun t : ℝ => 2*y/((t-x)^2+y^2) * f (circleMap 0 1 (angle x y t))) =
      (fun t => 2 * (kernel x y t * f (circleMap 0 1 (angle x y t)))) := by
    funext t; dsimp [kernel]; ring
  rw [he, integral_const_mul]
  field_simp [Real.pi_ne_zero]

private lemma integrable_circle_kernel (x y : ℝ) (hy : 0 < y) (f : ℂ → ℝ)
    (hf : CircleIntegrable f 0 1) :
    Integrable (fun t : ℝ => kernel x y t * f (circleMap 0 1 (angle x y t))) := by
  have hf' : IntegrableOn (fun θ => f (circleMap 0 1 θ)) (Set.Ioo 0 (2 * Real.pi)) :=
    hf.1.mono_set Set.Ioo_subset_Ioc_self
  have hi := (angle_integrable_iff x y hy (fun θ => f (circleMap 0 1 θ))).mp hf'
  convert hi.const_mul (1/2 : ℝ) using 1
  funext t
  unfold kernel
  ring

private def circleWeight (z w : ℂ) : ℝ :=
  Real.log (max ‖1-w‖ ‖z - conj z*w‖)

private lemma circleWeight_continuous (x y : ℝ) (hy : 0 < y) :
    Continuous (circleWeight (upperPoint x y)) := by
  apply Continuous.log (by fun_prop)
  intro w
  by_cases h : w = 1
  · subst w
    have hz : upperPoint x y - conj (upperPoint x y) ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      simp [upperPoint] at hh
      linarith
    exact ne_of_gt ((norm_pos_iff.mpr hz).trans_le (by simpa only [mul_one] using
      (le_max_right ‖(1:ℂ)-1‖ ‖upperPoint x y - conj (upperPoint x y)*1‖)))
  · exact ne_of_gt ((norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h))).trans_le
      (le_max_left _ _))

private lemma circleWeight_angle (x y t : ℝ) (hy : 0 < y) :
    circleWeight (upperPoint x y) (circleMap 0 1 (angle x y t)) =
      Real.log ‖circleMap 0 1 (angle x y t) - 1‖ + weightLog t := by
  rw [circleWeight, circle_angle_cross x y t hy, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  let w := circleMap 0 1 (angle x y t)
  have hw : ‖1-w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
    (Ne.symm (circle_angle_ne_one x y t hy)))
  have he : max ‖1-w‖ (|t| * ‖1-w‖) = ‖1-w‖ * max 1 |t| := by
    rw [mul_max_of_nonneg _ _ (norm_nonneg _), mul_one, mul_comm ‖1-w‖ |t|]
  have hn : ‖1-w‖ = ‖w-1‖ := norm_sub_rev _ _
  change Real.log (max ‖1-w‖ (|t| * ‖1-w‖)) = Real.log ‖w-1‖ + weightLog t
  rw [he, Real.log_mul hw (by positivity), hn, weightLog]

private lemma integrable_kernel_log_sub (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t : ℝ => kernel x y t *
      Real.log ‖circleMap 0 1 (angle x y t)-1‖) :=
  integrable_circle_kernel x y hy (fun w => Real.log ‖w-1‖)
    (circleIntegrable_log_norm_sub_const 1)

private lemma integral_kernel_log_sub (x y : ℝ) (hy : 0 < y) :
    (∫ t : ℝ, kernel x y t * Real.log ‖circleMap 0 1 (angle x y t)-1‖) = 0 := by
  have he := circleAvg_kernel x y hy (fun w => Real.log ‖w-1‖)
  rw [circleAverage_log_norm_sub_const₁ (by norm_num : ‖(1:ℂ)‖ = 1)] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)

/-- For a polynomial with no zeros on the closed upper half-plane, its
logarithmic modulus is the Poisson integral of its real-axis values.
The Cayley polynomial has no zeros on the disk, including its point at infinity. -/
theorem polynomial_log_eq_poisson_of_upperHalfPlane_zeroFree
    (q : ℂ[X]) (x y : ℝ) (hy : 0 < y)
    (hq : ∀ w : ℂ, 0 ≤ w.im → q.eval w ≠ 0) :
    Integrable (fun t : ℝ => kernel x y t * Real.log ‖q.eval (t : ℂ)‖) ∧
    Real.log ‖q.eval (upperPoint x y)‖ =
      (1 / Real.pi) * ∫ t : ℝ, kernel x y t * Real.log ‖q.eval (t : ℂ)‖ := by
  classical
  let d := q.natDegree
  let z := upperPoint x y
  let Q := diskPoly d q z
  have hz : z.im = y := by simp [z, upperPoint]
  have hq0 : q ≠ 0 := by
    intro he
    simpa [he] using hq 0 (by simp)
  have hQ : ∀ w ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|, Q.eval w ≠ 0 := by
    intro w hw
    by_cases h : w = 1
    · subst w
      rw [show Q.eval 1 = _ from diskPoly_eval_one d q z]
      apply mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq0) (pow_ne_zero _ _)
      intro he
      have him := congrArg Complex.im he
      simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im, hz] at him
      linarith
    · have hn : ‖w‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      rw [show Q.eval w = _ from diskPoly_eval d q z w le_rfl h]
      apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm h)))
      apply hq
      rw [cayley_im z w h, hz]
      exact div_nonneg (mul_nonneg hy.le (sub_nonneg.mpr (by nlinarith [norm_nonneg w])))
        (Complex.normSq_nonneg _)
  have hQ0 : Q.eval 0 = q.eval z := by
    dsimp only [Q]
    rw [diskPoly_eval d q z 0 le_rfl zero_ne_one]
    simp
  let A := fun w : ℂ => Real.log ‖Q.eval w‖
  let C := fun t : ℝ => circleMap 0 1 (angle x y t)
  have han : AnalyticOnNhd ℂ (fun w => Q.eval w) (Metric.closedBall 0 |(1 : ℝ)|) :=
    (AnalyticOnNhd.eval_polynomial Q).mono (subset_univ _)
  have hzero : (0 : ℂ) ∈ Metric.closedBall 0 |(1 : ℝ)| := by simp
  have hj : circleAverage A 0 1 = A 0 := by
    dsimp only [A]
    rw [han.meromorphicOn.circleAverage_log_norm (by norm_num),
      (han 0 hzero).meromorphicTrailingCoeffAt_of_ne_zero (hQ 0 hzero),
      Real.log_one, mul_zero, add_zero, add_eq_right]
    apply finsum_eq_zero_of_forall_eq_zero
    intro w
    have hv : MeromorphicOn.divisor (fun w => Q.eval w) (Metric.closedBall 0 |(1 : ℝ)|) w = 0 := by
      by_cases hw : w ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|
      · rw [MeromorphicOn.divisor_apply han.meromorphicOn hw, (han w hw).meromorphicOrderAt_eq,
          (han w hw).analyticOrderAt_eq_zero.mpr (hQ w hw)]
        rfl
      · rw [MeromorphicOn.divisor_def, if_neg (fun h => hw h.2)]
    simp [hv]
  have hA : CircleIntegrable A 0 1 :=
    circleIntegrable_log_norm_meromorphicOn
      ((AnalyticOnNhd.eval_polynomial Q).meromorphicOn.mono_set (subset_univ _))
  have hAi := integrable_circle_kernel x y hy A hA
  have hBi := integrable_kernel_log_sub x y hy
  have hboundary (t : ℝ) :
      A (C t) = Real.log ‖q.eval (t : ℂ)‖ + (d : ℝ) * Real.log ‖C t - 1‖ := by
    have hct : C t ≠ 1 := circle_angle_ne_one x y t hy
    have hct' : 1 - C t ≠ 0 := sub_ne_zero.mpr hct.symm
    have he : (z - conj z * C t) / (1 - C t) = (t : ℂ) :=
      (div_eq_iff hct').mpr (circle_angle_cross x y t hy)
    dsimp only [A, Q]
    rw [diskPoly_eval d q z (C t) le_rfl hct, he, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hct'))
        (norm_ne_zero_iff.mpr (hq (t : ℂ) (by simp))), Real.log_pow,
      norm_sub_rev 1 (C t), add_comm]
  have hsplit :
      (fun t : ℝ => kernel x y t * A (C t)) =
        fun t : ℝ => kernel x y t * Real.log ‖q.eval (t : ℂ)‖ +
          (d : ℝ) * (kernel x y t * Real.log ‖C t - 1‖) := by
    funext t
    rw [hboundary]
    ring
  have hInt : Integrable (fun t : ℝ => kernel x y t * Real.log ‖q.eval (t : ℂ)‖) := by
    convert hAi.sub (hBi.const_mul (d : ℝ)) using 1
    funext t
    change _ = kernel x y t * A (C t) - (d : ℝ) * (kernel x y t * Real.log ‖C t - 1‖)
    rw [congrFun hsplit t]
    ring
  refine ⟨hInt, ?_⟩
  have he := circleAvg_kernel x y hy A
  change circleAverage A 0 1 = (1 / Real.pi) * ∫ t : ℝ, kernel x y t * A (C t) at he
  rw [hj, hsplit, integral_add hInt (hBi.const_mul (d : ℝ)), integral_const_mul,
    integral_kernel_log_sub x y hy, mul_zero, add_zero] at he
  simpa only [A, hQ0, z] using he

/-- The Poisson kernel has total mass `π` in this unnormalized convention. -/
theorem integrable_kernel_and_mass (x y : ℝ) (hy : 0 < y) :
    Integrable (kernel x y) ∧ (∫ t : ℝ, kernel x y t) = Real.pi := by
  constructor
  · simpa using integrable_circle_kernel x y hy (fun _ => (1 : ℝ))
      continuous_const.continuousOn.circleIntegrable'
  · have hh := circleAvg_kernel x y hy (fun _ => (1 : ℝ))
    simp only [circleAverage_const, mul_one] at hh
    rw [one_div, inv_mul_eq_div, eq_comm, div_eq_iff Real.pi_ne_zero, one_mul] at hh
    exact hh

/-- A multiplicative real-boundary spectral factor estimate gives the corresponding
uniform logarithmic Poisson pressure estimate. The weighted integral's
integrability is derived rather than assumed. -/
theorem spectral_factor_poisson_pressure {q : ℂ[X]} {W : ℝ → ℝ}
    {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 1 ≤ B)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hW : Continuous W) (hWpos : ∀ t, 0 < W t)
    (hb : ∀ t : ℝ, B⁻¹ * W t ^ n ≤ ‖q.eval (t : ℂ)‖ ∧
      ‖q.eval (t : ℂ)‖ ≤ W t ^ n)
    (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t : ℝ => kernel x y t * Real.log (W t)) ∧
    0 ≤ (1 / Real.pi) * (∫ t : ℝ, kernel x y t * Real.log (W t)) -
      Real.log ‖q.eval (upperPoint x y)‖ / (n : ℝ) ∧
    (1 / Real.pi) * (∫ t : ℝ, kernel x y t * Real.log (W t)) -
      Real.log ‖q.eval (upperPoint x y)‖ / (n : ℝ) ≤ Real.log B / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hBp : 0 < B := zero_lt_one.trans_le hB
  obtain ⟨hK, hmass⟩ := integrable_kernel_and_mass x y hy
  obtain ⟨hA, hP⟩ := polynomial_log_eq_poisson_of_upperHalfPlane_zeroFree q x y hy hq
  let K := kernel x y
  let A := fun t : ℝ => K t * Real.log ‖q.eval (t : ℂ)‖
  let L := fun t : ℝ => K t * Real.log (W t)
  let D := fun t : ℝ => (n : ℝ) * L t - A t
  have hK0 (t : ℝ) : 0 ≤ K t := by dsimp [K, kernel]; positivity
  have hd (t : ℝ) : 0 ≤ D t ∧ D t ≤ Real.log B * K t := by
    have hlo := Real.log_le_log (mul_pos (inv_pos.mpr hBp) (pow_pos (hWpos t) _)) (hb t).1
    have hhi := Real.log_le_log (norm_pos_iff.mpr (hq (t : ℂ) (by simp))) (hb t).2
    rw [Real.log_mul (inv_ne_zero hBp.ne') (pow_ne_zero _ (hWpos t).ne'),
      Real.log_inv, Real.log_pow] at hlo
    rw [Real.log_pow] at hhi
    have h₁ := mul_le_mul_of_nonneg_right hlo (hK0 t)
    have h₂ := mul_le_mul_of_nonneg_right hhi (hK0 t)
    constructor <;> dsimp only [D, A, L] <;> linarith
  have hD : Integrable D := by
    apply (hK.const_mul (Real.log B)).mono'
    · have hWlog : Continuous (fun t => Real.log (W t)) :=
        hW.log (fun t => (hWpos t).ne')
      have hQlog : Continuous (fun t : ℝ => Real.log ‖q.eval (t : ℂ)‖) := by
        apply Continuous.log (by fun_prop)
        exact fun t => norm_ne_zero_iff.mpr (hq (t : ℂ) (by simp))
      have hKc : Continuous K := by
        apply Continuous.div (by fun_prop) (by fun_prop)
        intro t
        exact (show 0 < (t-x)^2+y^2 by positivity).ne'
      exact (Continuous.sub (continuous_const.mul (hKc.mul hWlog))
        (hKc.mul hQlog)).aestronglyMeasurable
    · exact Eventually.of_forall (fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hd t).1]; exact (hd t).2)
  have hL : Integrable L := by
    have h := (hD.add hA).const_mul (n : ℝ)⁻¹
    convert h using 1
    funext t
    change L t = (n : ℝ)⁻¹ * (D t + A t)
    rw [show D t + A t = (n : ℝ) * L t from sub_add_cancel _ _, inv_mul_cancel_left₀ hnR.ne']
  have h0 : 0 ≤ ∫ t : ℝ, D t := integral_nonneg (fun t => (hd t).1)
  have h1 := integral_mono hD (hK.const_mul (Real.log B)) (fun t => (hd t).2)
  change (∫ t : ℝ, D t) ≤ ∫ t : ℝ, Real.log B * K t at h1
  rw [integral_const_mul, hmass] at h1
  have he : (∫ t : ℝ, D t) = (n : ℝ) * (∫ t : ℝ, L t) - ∫ t : ℝ, A t := by
    exact (integral_sub (hL.const_mul (n : ℝ)) hA).trans (by rw [integral_const_mul])
  have hP' : Real.log ‖q.eval (upperPoint x y)‖ = (1/Real.pi) * ∫ t : ℝ, A t := hP
  have hden : 0 < Real.pi * (n : ℝ) := mul_pos Real.pi_pos hnR
  refine ⟨hL, ?_⟩
  change 0 ≤ (1/Real.pi) * (∫ t : ℝ, L t) - Real.log ‖q.eval (upperPoint x y)‖ / (n : ℝ) ∧ _
  rw [hP']
  have hscale : (1/Real.pi) * (∫ t : ℝ, L t) - (1/Real.pi) * (∫ t : ℝ, A t) / (n : ℝ) =
      (∫ t : ℝ, D t) / (Real.pi * (n : ℝ)) := by
    rw [he]
    field_simp
  change _ ∧ ((1/Real.pi) * (∫ t : ℝ, L t) -
    (1/Real.pi) * (∫ t : ℝ, A t) / (n : ℝ) ≤ _)
  rw [hscale]
  refine ⟨div_nonneg h0 hden.le, ?_⟩
  rw [div_le_iff₀ hden]
  calc
    _ ≤ Real.log B * Real.pi := h1
    _ = _ := by field_simp

lemma integrable_kernel_weightLog (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t : ℝ => kernel x y t * weightLog t) := by
  have h := integrable_circle_kernel x y hy (circleWeight (upperPoint x y))
    (circleWeight_continuous x y hy).continuousOn.circleIntegrable'
  convert h.sub (integrable_kernel_log_sub x y hy) using 1
  funext t
  simp only [Pi.sub_apply, circleWeight_angle x y t hy]
  ring


/-- Jensen's inequality on the half-plane with an arbitrary integrable
logarithmic majorant. No regularity of the boundary function is assumed. -/
theorem poisson_upper_majorant_of_weight (d : ℕ) (p : ℝ[X]) (hdp : p.natDegree ≤ d)
    (W : ℝ → ℝ) (hW : ∀ t, p.eval t ≠ 0 → Real.log |p.eval t| ≤ (d:ℝ) * W t)
    (x y : ℝ) (hy : 0 < y)
    (hInt : Integrable (fun t : ℝ => kernel x y t * W t)) :
    ‖(complexify p).eval (upperPoint x y)‖ ≤
      Real.exp ((d:ℝ)/Real.pi * ∫ t : ℝ, kernel x y t * W t) := by
  let z := upperPoint x y
  have hzi : z.im = y := by simp [z, upperPoint]
  have hzr : z.re = x := by simp [z, upperPoint]
  let q := diskPoly d (complexify p) z
  have hd : (complexify p).natDegree ≤ d :=
    (Polynomial.natDegree_map_le).trans hdp
  have hq : q.eval 0 = (complexify p).eval z := by
    dsimp only [q]
    rw [diskPoly_eval d (complexify p) z 0 hd zero_ne_one]
    simp
  change ‖(complexify p).eval z‖ ≤ _
  by_cases hzero : (complexify p).eval z = 0
  · rw [hzero, norm_zero]
    positivity
  have hq0 : q.eval 0 ≠ 0 := hq ▸ hzero
  have hp0 : p ≠ 0 := by
    intro he; exact hzero (by simp [he, complexify])
  have hpos : 0 < ‖(complexify p).eval z‖ := norm_pos_iff.mpr hzero
  rw [← Real.log_le_iff_le_exp hpos, ← hq]
  let A := fun w : ℂ => Real.log ‖q.eval w‖
  let C := fun t : ℝ => circleMap 0 1 (angle x y t)
  have hA : CircleIntegrable A 0 1 :=
    circleIntegrable_log_norm_meromorphicOn
      ((AnalyticOnNhd.eval_polynomial q).meromorphicOn.mono_set (subset_univ _))
  have hAi := integrable_circle_kernel x y hy A hA
  have hWi := hInt
  have hBi := integrable_kernel_log_sub x y hy
  have hle : ∀ᵐ t : ℝ, kernel x y t * A (C t) ≤
      (d:ℝ) * (kernel x y t * W t) +
      (d:ℝ) * (kernel x y t * Real.log ‖C t - 1‖) := by
    filter_upwards [(Polynomial.finite_setOf_isRoot hp0).countable.ae_notMem volume] with t ht
    have hpt : p.eval t ≠ 0 := ht
    have hct : C t ≠ 1 := circle_angle_ne_one x y t hy
    have hct' : 1-C t ≠ 0 := sub_ne_zero.mpr (Ne.symm hct)
    have he : (z - conj z * C t)/(1-C t) = (t:ℂ) :=
      (div_eq_iff hct').mpr (circle_angle_cross x y t hy)
    have hnum : 0 ≤ kernel x y t := by unfold kernel; positivity
    have hbound : A (C t) ≤ (d:ℝ) * (W t + Real.log ‖C t-1‖) := by
      unfold A q
      rw [diskPoly_eval d (complexify p) z (C t) hd hct, he, complexify_eval_real, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hct'))
          (abs_ne_zero.mpr hpt), Real.log_pow, norm_sub_rev 1 (C t), mul_add]
      have hb := hW t hpt
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hbound hnum
    linarith only [hscaled, show kernel x y t * ((d:ℝ) *
        (W t + Real.log ‖C t-1‖)) =
      (d:ℝ) * (kernel x y t * W t) +
        (d:ℝ) * (kernel x y t * Real.log ‖C t-1‖) by ring]
  have hI := integral_mono_ae hAi ((hWi.const_mul (d:ℝ)).add (hBi.const_mul (d:ℝ))) hle
  change (∫ t : ℝ, kernel x y t * A (C t)) ≤
    ∫ t : ℝ, (d:ℝ) * (kernel x y t * W t) +
      (d:ℝ) * (kernel x y t * Real.log ‖C t-1‖) at hI
  rw [integral_add (hWi.const_mul (d:ℝ)) (hBi.const_mul (d:ℝ)),
    integral_const_mul, integral_const_mul, integral_kernel_log_sub x y hy, mul_zero, add_zero] at hI
  calc
    Real.log ‖q.eval 0‖ ≤ circleAverage A 0 1 := log_eval_zero_le_circleAverage q hq0
    _ = (1/Real.pi) * ∫ t : ℝ, kernel x y t * A (C t) :=
      circleAvg_kernel x y hy A
    _ ≤ (1/Real.pi) * ((d:ℝ) * ∫ t : ℝ, kernel x y t * W t) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

/-- The same Cayley-Jensen majorization for genuinely complex coefficients. -/
theorem poisson_upper_majorant_complex_of_weight (d : ℕ) (p : ℂ[X]) (hdp : p.natDegree ≤ d)
    (W : ℝ → ℝ) (hW : ∀ t : ℝ, p.eval (t:ℂ) ≠ 0 → Real.log ‖p.eval (t:ℂ)‖ ≤ (d:ℝ) * W t)
    (x y : ℝ) (hy : 0 < y)
    (hInt : Integrable (fun t : ℝ => kernel x y t * W t)) :
    ‖p.eval (upperPoint x y)‖ ≤
      Real.exp ((d:ℝ)/Real.pi * ∫ t : ℝ, kernel x y t * W t) := by
  let z := upperPoint x y
  have hzi : z.im = y := by simp [z, upperPoint]
  have hzr : z.re = x := by simp [z, upperPoint]
  let q := diskPoly d p z
  have hd : p.natDegree ≤ d := hdp
  have hq : q.eval 0 = p.eval z := by
    dsimp only [q]
    rw [diskPoly_eval d p z 0 hd zero_ne_one]
    simp
  change ‖p.eval z‖ ≤ _
  by_cases hzero : p.eval z = 0
  · rw [hzero, norm_zero]
    positivity
  have hq0 : q.eval 0 ≠ 0 := hq ▸ hzero
  have hp0 : p ≠ 0 := by
    intro he; exact hzero (by simp [he])
  have hfin : Set.Finite {t : ℝ | p.IsRoot (t : ℂ)} :=
    (Polynomial.finite_setOf_isRoot hp0).preimage Complex.ofReal_injective.injOn
  have hpos : 0 < ‖p.eval z‖ := norm_pos_iff.mpr hzero
  rw [← Real.log_le_iff_le_exp hpos, ← hq]
  let A := fun w : ℂ => Real.log ‖q.eval w‖
  let C := fun t : ℝ => circleMap 0 1 (angle x y t)
  have hA : CircleIntegrable A 0 1 :=
    circleIntegrable_log_norm_meromorphicOn
      ((AnalyticOnNhd.eval_polynomial q).meromorphicOn.mono_set (subset_univ _))
  have hAi := integrable_circle_kernel x y hy A hA
  have hWi := hInt
  have hBi := integrable_kernel_log_sub x y hy
  have hle : ∀ᵐ t : ℝ, kernel x y t * A (C t) ≤
      (d:ℝ) * (kernel x y t * W t) +
      (d:ℝ) * (kernel x y t * Real.log ‖C t - 1‖) := by
    filter_upwards [hfin.countable.ae_notMem volume] with t ht
    have hpt : p.eval (t:ℂ) ≠ 0 := ht
    have hct : C t ≠ 1 := circle_angle_ne_one x y t hy
    have hct' : 1-C t ≠ 0 := sub_ne_zero.mpr (Ne.symm hct)
    have he : (z - conj z * C t)/(1-C t) = (t:ℂ) :=
      (div_eq_iff hct').mpr (circle_angle_cross x y t hy)
    have hnum : 0 ≤ kernel x y t := by unfold kernel; positivity
    have hbound : A (C t) ≤ (d:ℝ) * (W t + Real.log ‖C t-1‖) := by
      unfold A q
      rw [diskPoly_eval d p z (C t) hd hct, he, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hct'))
          (norm_ne_zero_iff.mpr hpt), Real.log_pow, norm_sub_rev 1 (C t), mul_add]
      have hb := hW t hpt
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hbound hnum
    linarith only [hscaled, show kernel x y t * ((d:ℝ) *
        (W t + Real.log ‖C t-1‖)) =
      (d:ℝ) * (kernel x y t * W t) +
        (d:ℝ) * (kernel x y t * Real.log ‖C t-1‖) by ring]
  have hI := integral_mono_ae hAi ((hWi.const_mul (d:ℝ)).add (hBi.const_mul (d:ℝ))) hle
  change (∫ t : ℝ, kernel x y t * A (C t)) ≤
    ∫ t : ℝ, (d:ℝ) * (kernel x y t * W t) +
      (d:ℝ) * (kernel x y t * Real.log ‖C t-1‖) at hI
  rw [integral_add (hWi.const_mul (d:ℝ)) (hBi.const_mul (d:ℝ)),
    integral_const_mul, integral_const_mul, integral_kernel_log_sub x y hy, mul_zero, add_zero] at hI
  calc
    Real.log ‖q.eval 0‖ ≤ circleAverage A 0 1 := log_eval_zero_le_circleAverage q hq0
    _ = (1/Real.pi) * ∫ t : ℝ, kernel x y t * A (C t) :=
      circleAvg_kernel x y hy A
    _ ≤ (1/Real.pi) * ((d:ℝ) * ∫ t : ℝ, kernel x y t * W t) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

private lemma poisson_upper_majorant (d : ℕ) (p : ℝ[X]) (hp : FHKLAdmissible d p)
    (x y : ℝ) (hy : 0 < y) :
    ‖(complexify p).eval (upperPoint x y)‖ ≤
      Real.exp ((d:ℝ) * poisson (upperPoint x y)) := by
  have h := poisson_upper_majorant_of_weight d p hp.1 weightLog (fun t ht => by
    have he := Real.log_le_log (abs_pos.mpr ht) (hp.2 t)
    rwa [Real.log_pow] at he) x y hy (integrable_kernel_weightLog x y hy)
  refine h.trans_eq (congrArg Real.exp ?_)
  calc
    _ = (1/Real.pi) * ((d:ℝ) * ∫ t : ℝ, kernel x y t * weightLog t) := by ring
    _ = (d:ℝ) * poisson (upperPoint x y) := by
      have hzi : (upperPoint x y).im = y := by simp [upperPoint]
      have hzr : (upperPoint x y).re = x := by simp [upperPoint]
      rw [poisson, if_neg (by simpa [hzi] using hy.ne'), hzr, hzi, abs_of_pos hy, mul_left_comm]
      congr 2
      apply integral_congr_ae
      exact Eventually.of_forall (fun t => by unfold kernel; ring)

lemma complexify_eval_conj (p : ℝ[X]) (z : ℂ) :
    (complexify p).eval (conj z) = conj ((complexify p).eval z) := by
  have he : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext t
    exact Complex.conj_ofReal t
  simp only [complexify, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂, he]

/-- Poisson majorization, by Jensen on a polynomial Cayley transform, then
the exact one-dimensional Jacobian formula for the angular coordinate. -/
theorem poisson_majorant_proved : PoissonMajorant := by
  intro d p hp z
  obtain h | h | h := lt_trichotomy z.im 0
  · have hi : 0 < -(z.im) := neg_pos.mpr h
    have hz : conj z = upperPoint z.re (-z.im) := by
      apply Complex.ext <;> simp [upperPoint]
    have h' := poisson_upper_majorant d p hp z.re (-z.im) hi
    rw [← hz, complexify_eval_conj, Complex.norm_conj] at h'
    have he : poisson (conj z) = poisson z := by
      unfold poisson
      simp [Complex.conj_im, Complex.conj_re, neg_eq_zero, abs_neg]
    rwa [he] at h'
  · exact poisson_real_axis d p hp z h
  · have hz : z = upperPoint z.re z.im := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    conv_rhs => arg 1; arg 2; arg 1; rw [hz]
    exact poisson_upper_majorant d p hp z.re z.im h

end FHKL.Completion
