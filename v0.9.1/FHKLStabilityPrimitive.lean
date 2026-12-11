import FHKLStabilityCompensation
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1900000
namespace FHKL.MarkovV091.Spectral

def leftMass (Q : ℝ → ℝ) (u : ℝ) := ∫ t in Iic u, Q t
def hingedPrimitive (Q : ℝ → ℝ) (u : ℝ) := ∫ t, max (u-t) 0*Q t

theorem leftMass_hasDerivAt {Q : ℝ → ℝ} (hQ : Continuous Q) (hI : Integrable Q) (u : ℝ) :
    HasDerivAt (leftMass Q) (Q u) u := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (a:=0) (b:=u) (hQ.intervalIntegrable 0 u) hQ.stronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt
  have hh := h.const_add (leftMass Q 0)
  convert hh using 1
  funext v
  change leftMass Q v = leftMass Q 0 + ∫ t in 0..v, Q t
  rw [← intervalIntegral.integral_Iic_sub_Iic hI.integrableOn hI.integrableOn]
  unfold leftMass
  ring

private theorem hinge_integrable {Q : ℝ → ℝ} (hQ : Continuous Q) (hI : Integrable Q)
    (hM : Integrable (fun t => t*Q t)) (u : ℝ) :
    Integrable (fun t => max (u-t) 0*Q t) := by
  have hC : Continuous (fun t => max (u-t) 0*Q t) :=
    ((continuous_const.sub continuous_id).max continuous_const).mul hQ
  apply ((hI.abs.const_mul |u|).add hM.abs).mono' hC.aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_max_right _ _)]
  change max (u-t) 0*|Q t| ≤ _ + |t*Q t|
  rw [abs_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact max_le ((le_abs_self (u-t)).trans (abs_sub _ _)) (add_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem hinged_eq_mass_moment {Q : ℝ → ℝ} (hI : Integrable Q) (hM : Integrable (fun t => t*Q t))
    (u : ℝ) : hingedPrimitive Q u = u*leftMass Q u - leftMass (fun t => t*Q t) u := by
  have he (t : ℝ) : max (u-t) 0*Q t = (Iic u).indicator (fun t => (u-t)*Q t) t := by
    by_cases ht : t ∈ Iic u
    · rw [indicator_of_mem ht,max_eq_left (sub_nonneg.mpr ht)]
    · rw [indicator_of_notMem ht,max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),zero_mul]
  unfold hingedPrimitive leftMass
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic]
  simp_rw [sub_mul]
  rw [integral_sub (hI.const_mul u).integrableOn hM.integrableOn,integral_const_mul]

theorem hinged_hasDerivAt {Q : ℝ → ℝ} (hQ : Continuous Q) (hI : Integrable Q)
    (hM : Integrable (fun t => t*Q t)) (u : ℝ) :
    HasDerivAt (hingedPrimitive Q) (leftMass Q u) u := by
  have h := ((hasDerivAt_id u).mul (leftMass_hasDerivAt hQ hI u)).sub
    (leftMass_hasDerivAt (continuous_id.mul hQ) hM u)
  convert h using 1
  · funext t
    exact hinged_eq_mass_moment hI hM t
  · simp only [id_eq,one_mul]
    ring

theorem hinged_atBot {Q : ℝ → ℝ} (hQ : Continuous Q) (hM : Integrable (fun t => t*Q t)) :
    Tendsto (hingedPrimitive Q) atBot (𝓝 0) := by
  have h : Tendsto (hingedPrimitive Q) atBot (𝓝 (∫ t : ℝ, (0:ℝ))) := by
    unfold hingedPrimitive
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t => |t*Q t|)
    · apply Eventually.of_forall
      intro u
      exact (((continuous_const.sub continuous_id).max continuous_const).mul hQ).aestronglyMeasurable
    · filter_upwards [eventually_le_atBot (0:ℝ)] with u hu
      apply Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul_of_nonneg_right
        (max_le (by linarith only [hu,neg_le_abs t]) (abs_nonneg _)) (abs_nonneg _)
    · exact hM.abs
    · apply Eventually.of_forall
      intro t
      exact tendsto_const_nhds.congr' (((eventually_le_atBot t)).mono fun u hu => by
        change 0 = max (u-t) 0*Q t
        rw [max_eq_right (sub_nonpos.mpr hu),zero_mul])
  simpa using h

private theorem hinged_symmetry {Q : ℝ → ℝ} (hQ : Continuous Q) (hI : Integrable Q)
    (hM : Integrable (fun t => t*Q t)) (he : ∀ t, Q (-t)=Q t) (u : ℝ) :
    hingedPrimitive Q u - (∫ t, Q t)*u = hingedPrimitive Q (-u) := by
  have h0 : (∫ t, t*Q t) = 0 := by
    have hneg := integral_neg_eq_self (f:=fun t : ℝ => t*Q t) (μ:=volume)
    simp_rw [he,neg_mul,integral_neg] at hneg
    linarith only [hneg]
  have hA : hingedPrimitive Q u - hingedPrimitive Q (-u) =
      (∫ t, Q t)*u := by
    have hneg : hingedPrimitive Q (-u) = ∫ t, max (t-u) 0*Q t := by
      unfold hingedPrimitive
      rw [← integral_neg_eq_self (μ:=volume) (f:=fun t : ℝ => max (-u-t) 0*Q t)]
      simp_rw [he,show ∀ t : ℝ, -u- -t=t-u by intro t; ring]
    have hi := hinge_integrable hQ hI hM (-u)
    have hi' : Integrable (fun t => max (t-u) 0*Q t) := by
      have h' := hi.comp_neg
      simpa only [he,show ∀ t : ℝ, -u- -t=t-u by intro t; ring] using h'
    unfold hingedPrimitive at *
    rw [hneg,← integral_sub (hinge_integrable hQ hI hM u) hi']
    have hE (t : ℝ) : max (u-t) 0*Q t-max (t-u) 0*Q t = u*Q t-t*Q t := by
      rcases le_total u t with h|h
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]; ring
    simp_rw [hE,integral_sub (hI.const_mul u) hM,integral_const_mul,h0,sub_zero]
    ring
  linarith only [hA]

theorem hinged_atTop {Q : ℝ → ℝ} (hQ : Continuous Q) (hI : Integrable Q)
    (hM : Integrable (fun t => t*Q t)) (he : ∀ t, Q (-t)=Q t) :
    Tendsto (fun u => hingedPrimitive Q u-(∫ t, Q t)*u) atTop (𝓝 0) := by
  simp_rw [hinged_symmetry hQ hI hM he]
  exact (hinged_atBot hQ hM).comp tendsto_neg_atTop_atBot

theorem leftMass_bounds_signed_primitive {d Q : ℝ → ℝ} (hQ : Integrable Q)
    (hD : ∀ t, HasDerivAt d (Q t) t)
    (h₀ : Tendsto d atBot (𝓝 0)) (hInf : Tendsto d atTop (𝓝 0)) (u : ℝ) :
    |d u| ≤ leftMass (fun t => |Q t|) u ∧ |d u| ≤
      (∫ t, |Q t|)-leftMass (fun t => |Q t|) u := by
  have hl := integral_Iic_of_hasDerivAt_of_tendsto' (a:=u) (fun t _ => hD t) hQ.integrableOn h₀
  have hr := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=u) (fun t _ => hD t) hQ.integrableOn hInf
  rw [sub_zero] at hl
  rw [zero_sub] at hr
  have hmr := integral_add_compl (μ:=volume) (s:=Iic u) measurableSet_Iic hQ.abs
  rw [compl_Iic] at hmr
  constructor
  · unfold leftMass
    rw [← hl,← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
  · unfold leftMass
    have he : (∫ t, |Q t|) - (∫ t in Iic u, |Q t|) = ∫ t in Ioi u, |Q t| := by linarith only [hmr]
    rw [he,← abs_neg (d u),← hr,← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm _
end FHKL.MarkovV091.Spectral
