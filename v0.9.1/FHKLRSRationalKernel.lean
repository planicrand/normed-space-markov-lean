import FHKLSechDistribution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
namespace FHKL.MarkovV091

private def rsPrimitive (a s : ℝ) : ℝ :=
    (Real.log (s+a)-(1/2:ℝ)*Real.log (1+s^2)+a*Real.arctan s)/(1+a^2)

private theorem rsPrimitive_hasDerivAt {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (rsPrimitive a) (1/((s+a)*(1+s^2))) s := by
  have hsa : 0 < s+a := by linarith only [ha,hs]
  have hp : 0 < 1+s^2 := by positivity
  have h₁ := ((hasDerivAt_id s).add_const a).log hsa.ne'
  have h₂ := ((((hasDerivAt_id s).pow 2).const_add 1).log hp.ne').const_mul (1/2:ℝ)
  have h₃ := (Real.hasDerivAt_arctan s).const_mul a
  convert ((h₁.sub h₂).add h₃).div_const (1+a^2) using 1
  simp only [Pi.pow_apply,id_eq]
  field_simp [hsa.ne',hp.ne',show (1+a^2:ℝ) ≠ 0 by positivity]
  ring

private theorem rsLogDifference_tendsto (a : ℝ) :
    Tendsto (fun s : ℝ => Real.log (s+a)-(1/2:ℝ)*Real.log (1+s^2)) atTop (𝓝 0) := by
  have ht : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hnum : Tendsto (fun s : ℝ => (1+a*s⁻¹)^2) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero,one_pow] using ((ht.const_mul a).const_add 1).pow 2
  have hden : Tendsto (fun s : ℝ => 1+(s⁻¹)^2) atTop (𝓝 1) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using (ht.pow 2).const_add 1
  have hq := hnum.div hden one_ne_zero
  rw [div_one] at hq
  have hout := (Real.continuousAt_log one_ne_zero).tendsto.comp hq
  have hT := hout.const_mul (1/2:ℝ)
  simp only [Real.log_one,mul_zero] at hT
  apply hT.congr'
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with s hs
  have hs0 : 0 < s := (le_max_left 0 (-a)).trans_lt hs
  have hsA : 0 < s+a := by linarith only [(le_max_right 0 (-a)).trans_lt hs]
  have he : (1+a*s⁻¹)^2/(1+(s⁻¹)^2) = (s+a)^2/(1+s^2) := by
    field_simp [hs0.ne',show (1+(s⁻¹)^2:ℝ) ≠ 0 by positivity]
    ring
  change (1/2:ℝ)*Real.log ((1+a*s⁻¹)^2/(1+(s⁻¹)^2)) =
    Real.log (s+a)-(1/2:ℝ)*Real.log (1+s^2)
  rw [he,Real.log_div (pow_ne_zero _ hsA.ne') (by positivity),Real.log_pow]
  ring

theorem rs_rational_kernel_integral {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => 1/((s+a)*(1+s^2))) (Ioi 0) ∧
    (∫ s in Ioi (0:ℝ), 1/((s+a)*(1+s^2))) =
      ((Real.pi/2)*a-Real.log a)/(1+a^2) := by
  have hT : Tendsto (rsPrimitive a) atTop (𝓝 ((Real.pi/2)*a/(1+a^2))) := by
    have ht := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have h := ((rsLogDifference_tendsto a).add (ht.const_mul a)).div_const (1+a^2)
    rw [zero_add,mul_comm a] at h
    apply h.congr
    intro s
    unfold rsPrimitive
    ring
  have hD (s : ℝ) (hs : s ∈ Ici (0:ℝ)) := rsPrimitive_hasDerivAt ha hs
  have hI := integrableOn_Ioi_deriv_of_nonneg' hD (fun s hs => by
    have hs' : 0 ≤ s := hs.le
    positivity) hT
  refine ⟨hI,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hD hI hT]
  unfold rsPrimitive
  simp only [zero_add,zero_pow (by decide : (2:ℕ)≠0),add_zero,Real.log_one,Real.arctan_zero,mul_zero,sub_zero]
  ring

theorem rs_rational_kernel_le {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (∫ s in Ioi (0:ℝ), 1/((s+a)*(1+s^2))) ≤ -Real.log a+(Real.pi/2)*a := by
  rw [(rs_rational_kernel_integral ha).2]
  rw [add_comm (-Real.log a),← sub_eq_add_neg]
  exact div_le_self (sub_nonneg.mpr (le_trans (Real.log_nonpos ha.le ha₁) (by positivity)))
    (by nlinarith only [sq_nonneg a])

end FHKL.MarkovV091
