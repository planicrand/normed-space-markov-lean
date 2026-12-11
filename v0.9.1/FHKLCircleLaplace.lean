import FHKLCircleGaussian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Stirling

open Filter Set MeasureTheory Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000
namespace FHKL.MarkovV091

def normalizedCosineIntegral (s : ℝ) : ℝ :=
  s * ∫ t in -(π/2)..π/2, exp (s^2*(cos t-1))

private def scaledCosineIntegrand (s t : ℝ) : ℝ :=
  (Icc (-(π/2)*s) ((π/2)*s)).indicator (fun u => exp (s^2*(cos (u/s)-1))) t

private theorem scaledCosineIntegrand_tendsto (t : ℝ) :
    Tendsto (fun s => scaledCosineIntegrand s t) atTop (𝓝 (exp (-(1/2)*t^2))) := by
  have hmem : ∀ᶠ s : ℝ in atTop, t ∈ Icc (-(π/2)*s) ((π/2)*s) := by
    filter_upwards [eventually_ge_atTop (|t|/(π/2))] with s hs
    have hh := (div_le_iff₀ (by positivity : 0 < π/2)).mp hs
    exact ⟨by linarith only [hh,neg_le_abs t],by linarith only [hh,le_abs_self t]⟩
  apply Tendsto.congr' (hmem.mono (fun s hs =>
    (indicator_of_mem hs _).symm))
  apply continuous_exp.continuousAt.tendsto.comp
  by_cases h0 : t=0
  · simp [h0]
  · let v (s : ℝ) := t/(2*s)
    have hz : Tendsto v atTop (𝓝 0) := by
      have hh := (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
      simpa only [mul_zero,zero_mul,v,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using
        (tendsto_const_nhds (x:=t/2)).mul hh
    have hv : Tendsto v atTop (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hz,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      exact div_ne_zero h0 (by positivity)
    have hsine : Tendsto (fun z : ℝ => sin z / z) (𝓝[≠] 0) (𝓝 1) := by
      have h := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
      rw [Real.cos_zero] at h
      convert h using 1
      funext z
      simp [slope_def_field]
    have hh : Tendsto (fun s => -(1/2)*t^2*(sin (v s)/(v s))^2) atTop
        (𝓝 (-(1/2)*t^2)) := by
      simpa only [one_pow,mul_one] using
        (tendsto_const_nhds (x:=(-(1/2:ℝ)*t^2))).mul ((hsine.comp hv).pow 2)
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    have he : cos (t/s) - 1 = -2*(sin (v s))^2 := by
      rw [show t/s = 2*v s by dsimp [v]; ring, Real.cos_two_mul']
      nlinarith only [sin_sq_add_cos_sq (v s)]
    rw [he]
    unfold v
    field_simp [h0,hs.ne']

theorem normalizedCosineIntegral_tendsto :
    Tendsto normalizedCosineIntegral atTop (𝓝 (sqrt (2*π))) := by
  let D (t : ℝ) := exp (-(4/π^2)*t^2)
  have hD : Integrable D := by
    unfold D
    exact integrable_exp_neg_mul_sq (by positivity)
  have hmeas : ∀ᶠ s : ℝ in atTop, AEStronglyMeasurable (scaledCosineIntegrand s) := by
    apply Eventually.of_forall
    intro s
    apply AEStronglyMeasurable.indicator _ measurableSet_Icc
    exact (by fun_prop : Continuous (fun u : ℝ => exp (s^2*(cos (u/s)-1)))).aestronglyMeasurable
  have hbound : ∀ᶠ s : ℝ in atTop, ∀ᵐ t : ℝ, ‖scaledCosineIntegrand s t‖ ≤ D t := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ Icc (-(π/2)*s) ((π/2)*s)
    · rw [scaledCosineIntegrand,indicator_of_mem ht,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      have he : |t/s| ≤ π/2 := by
        apply abs_le.mpr
        exact ⟨(le_div_iff₀ hs).mpr ht.1,(div_le_iff₀ hs).mpr ht.2⟩
      apply exp_le_exp.mpr
      calc
        _ ≤ s^2*((1-4*(t/s)^2/π^2)-1) := mul_le_mul_of_nonneg_left
          (sub_le_sub_right (cosine_quadratic_upper he) 1) (sq_nonneg s)
        _ = _ := by
          field_simp [hs.ne',pi_ne_zero]
          ring
    · rw [scaledCosineIntegrand,indicator_of_notMem ht,norm_zero]
      exact exp_nonneg _
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=volume)
    D hmeas hbound hD (Eventually.of_forall scaledCosineIntegrand_tendsto)
  have hJ : ∀ᶠ s : ℝ in atTop,
      (∫ t : ℝ, scaledCosineIntegrand s t) = normalizedCosineIntegral s := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
    simp only [scaledCosineIntegrand]
    rw [integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by nlinarith only [pi_pos,hs] :
        -(π/2)*s ≤ (π/2)*s)]
    let f (t : ℝ) := exp (s^2*(cos (t/s)-1))
    have hj := intervalIntegral.integral_comp_mul_right (a:= -(π/2)) (b:=π/2) f hs.ne'
    simp only [smul_eq_mul] at hj
    have hJ' : (∫ t in -(π/2)*s..(π/2)*s, f t) =
        s*(∫ t in -(π/2)..π/2, f (t*s)) := by
      rw [hj, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [hJ']
    unfold normalizedCosineIntegral f
    simp only [mul_div_cancel_right₀ _ hs.ne']
  have hL : (∫ t : ℝ, exp (-(1/2)*t^2)) = sqrt (2*π) := by
    rw [integral_gaussian]
    congr 1
    ring
  rw [hL] at h
  exact h.congr' hJ


theorem sqrt_tendsto_atTop_real : Tendsto sqrt atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (b^2)] with x hx
  have h := sqrt_le_sqrt hx
  exact (le_abs_self b).trans (by simpa only [sqrt_sq_eq_abs] using h)

theorem normalized_cosine_prefactor_tendsto (k : ℕ → ℕ) (p : ℕ → ℝ)
    (hk : Tendsto k atTop atTop)
    (hp : Tendsto (fun n => p n/(k n:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => ((k n).factorial:ℝ)*exp (k n:ℝ)/(k n:ℝ)^(k n) *
      (exp (-p n)/π)*(∫ t in -(π/2)..π/2, exp (p n*cos t)))
      atTop (𝓝 2) := by
  have hkn : Tendsto (fun n => (k n:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp hk
  have hkp := hk.eventually (eventually_gt_atTop (0:ℕ))
  have hp2 : ∀ᶠ n in atTop, 1/2 < p n/(k n:ℝ) :=
    (tendsto_order.mp hp).1 _ (by norm_num)
  have hpinf : Tendsto p atTop atTop := by
    refine tendsto_atTop.mpr fun c => ?_
    filter_upwards [hp2,hkp,hkn.eventually (eventually_ge_atTop (2*c))] with n h npos hkn'
    have hn : 0 < (k n:ℝ) := by exact_mod_cast npos
    have hp' := (lt_div_iff₀ hn).mp h
    linarith only [hp',hkn']
  have hpp := hpinf.eventually (eventually_gt_atTop (0:ℝ))
  have hcos := normalizedCosineIntegral_tendsto.comp (sqrt_tendsto_atTop_real.comp hpinf)
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk
  have hratio : Tendsto (fun n => sqrt ((2*(k n:ℝ))/p n)) atTop (𝓝 (sqrt 2)) := by
    have hh := continuous_sqrt.continuousAt.tendsto.comp ((hp.inv₀ one_ne_zero).const_mul 2)
    simp only [inv_one,mul_one] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n => by
      change sqrt (2 * (p n / (k n:ℝ))⁻¹) = _
      rw [inv_div,← mul_div_assoc]
  have hlim := ((hs.mul hcos).mul hratio).div_const π
  have hconst : (sqrt π*sqrt (2*π)*sqrt 2)/π = 2 := by
    rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have hpi := sq_sqrt pi_pos.le
    have ht := sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    apply (div_eq_iff pi_ne_zero).2
    calc
      _ = (sqrt π)^2*(sqrt 2)^2 := by ring
      _ = _ := by rw [hpi,ht,mul_comm]
  rw [hconst] at hlim
  apply hlim.congr'
  filter_upwards [hkp,hpp] with n hkn' hpn
  let m := k n
  have hm : 0 < (m:ℝ) := by exact_mod_cast hkn'
  have hpn' : 0 < sqrt (p n) := sqrt_pos.mpr hpn
  have hI :
      (∫ t in -(π/2)..π/2, exp (p n*(cos t-1))) =
        exp (-p n)*(∫ t in -(π/2)..π/2, exp (p n*cos t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    change exp (p n*(cos t-1)) = exp (-p n)*exp (p n*cos t)
    rw [← exp_add]
    congr 1
    ring
  change Stirling.stirlingSeq m*normalizedCosineIntegral (sqrt (p n))*
    sqrt (2*(m:ℝ)/p n)/π = _
  unfold Stirling.stirlingSeq normalizedCosineIntegral
  rw [sq_sqrt hpn.le,hI,sqrt_div (by positivity),div_pow,← exp_nat_mul]
  simp only [mul_one]
  field_simp [hm.ne',hpn'.ne',pi_ne_zero, (sqrt_pos.mpr (show 0 < 2*(m:ℝ) by positivity)).ne',
    (exp_pos (m:ℝ)).ne']
  ring

end FHKL.MarkovV091
