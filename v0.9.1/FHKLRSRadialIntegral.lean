import FHKLRSHarrisPoisson
import FHKLRSRationalKernel

open Filter Set MeasureTheory FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 2100000
namespace FHKL.MarkovV091

def rsRadialIntegrand (a s : ℝ) : ℝ := (1+s^2)⁻¹*Real.log (1+a*s)
def rsRadialPotential (a : ℝ) : ℝ := (2/Real.pi)*(∫ s in Ioi (0:ℝ), rsRadialIntegrand a s)

private theorem rsBase_integrable : IntegrableOn (fun s : ℝ => rsRadialIntegrand 1 s) (Ioi 0) := by
  apply harrisLog_poissonH1.2.integrableOn.congr_fun
  · intro s hs
    have hs₀ : 0 < s := hs
    change |Real.log (1+|s|)|/(1+s^2) = (1+s^2)⁻¹*Real.log (1+1*s)
    rw [one_mul,abs_of_pos hs₀,abs_of_nonneg (Real.log_nonneg (by linarith only [hs₀])),div_eq_mul_inv,mul_comm]
  · exact measurableSet_Ioi

private theorem rsRadial_integrable {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (rsRadialIntegrand a) (Ioi 0) := by
  have hi := ((integrable_inv_one_add_sq.integrableOn (s:=Ioi 0)).const_mul (Real.log (1+a))).add rsBase_integrable
  have hm : Measurable (rsRadialIntegrand a) := by
    unfold rsRadialIntegrand
    exact (measurable_const.add (measurable_id.pow_const 2)).inv.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
  have hs₀ : 0 < s := hs
  have hlog : 0 ≤ Real.log (1+a*s) := Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg ha hs₀.le))
  have h := Real.log_le_log (show 0 < 1+a*s by positivity)
    (show 1+a*s ≤ (1+a)*(1+s) by nlinarith only [ha,hs₀])
  rw [Real.log_mul (by positivity) (by positivity)] at h
  have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (by positivity : (0:ℝ) ≤ 1+s^2))
  change ‖(1+s^2)⁻¹*Real.log (1+a*s)‖ ≤ (Real.log (1+a))*(1+s^2)⁻¹ + (1+s^2)⁻¹*Real.log (1+1*s)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hlog),one_mul]
  simpa only [mul_add,mul_comm (Real.log (1+a))] using hh

private theorem rsRadial_tendsto_zero : Tendsto rsRadialPotential (𝓝[≥] 0) (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => ∫ s in Ioi (0:ℝ), rsRadialIntegrand a s) (𝓝[≥] 0)
      (𝓝 (∫ s in Ioi (0:ℝ), (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=rsRadialIntegrand 1)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact (rsRadial_integrable ha).aestronglyMeasurable
    · have h₁ : ∀ᶠ a : ℝ in 𝓝[≥] 0, a < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin,h₁] with a ha ha'
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
      have ha₀ : 0 ≤ a := ha
      have hs₀ : 0 < s := hs
      have hlog : 0 ≤ Real.log (1+a*s) := Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg ha₀ hs₀.le))
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ rsRadialIntegrand a s by
        unfold rsRadialIntegrand; exact mul_nonneg (by positivity) hlog)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (show 0 < 1+a*s by positivity)
      exact add_le_add_left (mul_le_mul_of_nonneg_right ha'.le hs₀.le) _
    · exact rsBase_integrable
    · apply Eventually.of_forall
      intro s
      have hc : ContinuousAt (fun a : ℝ => rsRadialIntegrand a s) 0 := by
        unfold rsRadialIntegrand
        apply continuousAt_const.mul
        have h : ContinuousAt (fun a : ℝ => 1+a*s) 0 := by fun_prop
        exact ContinuousAt.comp (f:=fun a : ℝ => 1+a*s)
          (Real.continuousAt_log (show (1+(0:ℝ)*s) ≠ 0 by norm_num)) h
      simpa only [rsRadialIntegrand,zero_mul,add_zero,Real.log_one,mul_zero] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≥] (0:ℝ) ≤ 𝓝 0)
  simpa only [rsRadialPotential,integral_zero,mul_zero] using h.const_mul (2/Real.pi)

private theorem radial_derivative_inner {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0:ℝ), (1+s^2)⁻¹*(s/(1+a*s))) = ((Real.pi/2)*a-Real.log a)/(1+a^2) := by
  let S := Ioi (0:ℝ)
  have hi := (rs_rational_kernel_integral (inv_pos.mpr ha)).1
  have hJ := (rs_rational_kernel_integral (inv_pos.mpr ha)).2
  have hF : ∀ᵐ s ∂volume.restrict S, (1+s^2)⁻¹*(s/(1+a*s)) =
      a⁻¹*((1+s^2)⁻¹-a⁻¹*(1/((s+a⁻¹)*(1+s^2)))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hs
    field_simp [ha.ne', show (1+s^2:ℝ) ≠ 0 by positivity,
      show (1+a*s:ℝ) ≠ 0 by positivity,show (s+a⁻¹:ℝ) ≠ 0 by positivity]
    ring
  change (∫ s in S, (1+s^2)⁻¹*(s/(1+a*s))) = _
  rw [integral_congr_ae hF,integral_const_mul,integral_sub (integrable_inv_one_add_sq.integrableOn)
    (hi.const_mul a⁻¹),integral_const_mul,integral_Ioi_inv_one_add_sq,hJ,Real.arctan_zero,
    sub_zero,Real.log_inv]
  field_simp [ha.ne',show (1+(a⁻¹)^2:ℝ) ≠ 0 by positivity,
    show (1+a^2:ℝ) ≠ 0 by positivity]
  ring

theorem rsRadial_hasDerivAt {a : ℝ} (ha : 0 < a) :
    HasDerivAt rsRadialPotential ((2/Real.pi)*(((Real.pi/2)*a-Real.log a)/(1+a^2))) a := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F' (v s : ℝ) := (1+s^2)⁻¹*(s/(1+v*s))
  have hM (v : ℝ) : AEStronglyMeasurable (rsRadialIntegrand v) μ := by
    unfold rsRadialIntegrand
    exact ((measurable_const.add (measurable_id.pow_const 2)).inv.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable
  have hM' : AEStronglyMeasurable (F' a) μ := by
    unfold F'
    exact ((measurable_const.add (measurable_id.pow_const 2)).inv.mul
      (measurable_id.div (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable
  have hB : Integrable (fun s : ℝ => (2/a)*(1+s^2)⁻¹) μ :=
    (integrable_inv_one_add_sq.integrableOn (s:=Ioi 0)).const_mul _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := rsRadialIntegrand) (F' := F') (bound := fun s : ℝ => (2/a)*(1+s^2)⁻¹)
    (show 0 < a/2 by positivity) (Eventually.of_forall hM) (rsRadial_integrable ha.le) hM' ?_ hB ?_).2
  · have hd' := hd.const_mul (2/Real.pi)
    change HasDerivAt rsRadialPotential ((2/Real.pi)*(∫ s in Ioi (0:ℝ), (1+s^2)⁻¹*(s/(1+a*s)))) a at hd'
    rwa [radial_derivative_inner ha] at hd'
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro v hv
    have hs₀ : 0 < s := hs
    have hv' : a/2 < v := by
      rw [Metric.mem_ball,Real.dist_eq] at hv
      linarith only [(abs_lt.mp hv).1]
    have hv₀ : 0 < v := (show 0 < a/2 by positivity).trans hv'
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F' v s by unfold F'; positivity),mul_comm (2/a)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (div_le_div_iff₀ (show 0 < 1+v*s by positivity) ha).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hv'.le hs₀.le]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with s hs
    intro v hv
    have hs₀ : 0 < s := hs
    have hv' : a/2 < v := by
      rw [Metric.mem_ball,Real.dist_eq] at hv
      linarith only [(abs_lt.mp hv).1]
    have hv₀ : 0 < v := (by positivity : 0 < a/2).trans hv'
    have h := ((((hasDerivAt_id v).mul_const s).const_add 1).log
      (show (1+v*s:ℝ) ≠ 0 by positivity)).const_mul (1+s^2)⁻¹
    simpa only [rsRadialIntegrand,F',id_eq,one_mul] using h

theorem rsRadial_le {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    rsRadialPotential a ≤ (2/Real.pi)*a*(1-Real.log a)+a^2/2 := by
  let U (a : ℝ) := (2/Real.pi)*a*(1-Real.log a)+a^2/2
  have hDU (t : ℝ) (ht : 0 < t) :
      HasDerivAt U (-(2/Real.pi)*Real.log t+t) t := by
    have h := ((((hasDerivAt_id t).const_mul (2/Real.pi)).mul
      ((Real.hasDerivAt_log ht.ne').const_sub 1))).add
      (((hasDerivAt_id t).pow 2).div_const 2)
    convert h using 1
    simp only [id_eq]
    field_simp [ht.ne',Real.pi_ne_zero]
    ring
  have hUT : Tendsto U (𝓝[≥] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun t : ℝ => t*Real.log t) (𝓝[≥] 0) (𝓝 0) :=
      by simpa only [zero_mul] using
        (Real.continuous_mul_log.continuousAt (x:=(0:ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[≥] (0:ℝ) ≤ 𝓝 0)
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[≥] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ((h₀.sub h₁).const_mul (2/Real.pi)).add ((h₀.pow 2).div_const 2)
    simp only [sub_self,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_div,zero_add] at h
    apply h.congr
    intro t
    unfold U
    ring
  have hR₀ : rsRadialPotential 0 = 0 := by simp [rsRadialPotential,rsRadialIntegrand]
  have hU₀ : U 0 = 0 := by simp [U]
  have h₀ : ContinuousWithinAt rsRadialPotential (Ici 0) 0 := by show Tendsto _ _ (𝓝 _); rw [hR₀]; exact rsRadial_tendsto_zero
  have hU : ContinuousWithinAt U (Ici 0) 0 := by show Tendsto _ _ (𝓝 _); rw [hU₀]; exact hUT
  have hm : MonotoneOn (U-rsRadialPotential) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro t ht
      by_cases ht₀ : t=0
      · subst t
        exact (hU.sub h₀).mono Icc_subset_Ici_self
      · exact ((hDU t (lt_of_le_of_ne ht.1 (Ne.symm ht₀))).continuousAt.sub
          (rsRadial_hasDerivAt (lt_of_le_of_ne ht.1 (Ne.symm ht₀))).continuousAt).continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      exact ((hDU t ht.1).sub (rsRadial_hasDerivAt ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [((hDU t ht.1).sub (rsRadial_hasDerivAt ht.1)).deriv]
      have h := (rs_rational_kernel_le ht.1 ht.2.le)
      rw [(rs_rational_kernel_integral ht.1).2] at h
      have hh := mul_le_mul_of_nonneg_left h (div_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le)
      have hc : (2/Real.pi)*(Real.pi/2*t) = t := by field_simp [Real.pi_ne_zero]
      rw [mul_add,mul_neg,hc] at hh
      exact sub_nonneg.mpr (by simpa only [neg_mul] using hh)
  have h := hm (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩) ⟨ha,ha₁⟩ ha
  change U 0-rsRadialPotential 0 ≤ U a-rsRadialPotential a at h
  rwa [hU₀,hR₀,sub_self,sub_nonneg] at h


theorem rsRadial_integrable_abs {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun s : ℝ => (1+s^2)⁻¹*Real.log (1+a*|s|)) := by
  have hi : Integrable (fun s : ℝ => (1+s^2)⁻¹*Real.log (1+|s|)) := by
    apply harrisLog_poissonH1.2.congr
    apply Eventually.of_forall
    intro s
    change |Real.log (1+|s|)|/(1+s^2) = (1+s^2)⁻¹*Real.log (1+|s|)
    rw [abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg s))),
      div_eq_mul_inv,mul_comm]
  have hm : Measurable (fun s : ℝ => (1+s^2)⁻¹*Real.log (1+a*|s|)) :=
    (measurable_const.add (measurable_id.pow_const 2)).inv.mul
      (Real.measurable_log.comp (measurable_const.add (measurable_const.mul continuous_abs.measurable)))
  apply ((integrable_inv_one_add_sq.const_mul (Real.log (1+a))).add hi).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro s
  change ‖(1+s^2)⁻¹*Real.log (1+a*|s|)‖ ≤ _ + _
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (1+s^2)⁻¹*Real.log (1+a*|s|) from
    mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg ha (abs_nonneg s)))))]
  have hh := Real.log_le_log (show 0 < 1+a*|s| by positivity)
    (show 1+a*|s| ≤ (1+a)*(1+|s|) by nlinarith only [ha,abs_nonneg s])
  rw [Real.log_mul (by positivity) (by positivity)] at hh
  have H := mul_le_mul_of_nonneg_left hh (show 0 ≤ (1+s^2)⁻¹ by positivity)
  simpa only [mul_add,mul_comm (Real.log (1+a))] using H

end FHKL.MarkovV091
