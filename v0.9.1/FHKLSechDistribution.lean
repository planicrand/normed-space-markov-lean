import FHKLProfileStieltjes
import FHKLPlanarCoercive
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Distribution function of the normalized hyperbolic secant kernel. -/
def sechCDF (u : ℝ) : ℝ := (2/Real.pi) * Real.arctan (Real.exp u)

theorem sechCDF_hasDerivAt (u : ℝ) : HasDerivAt sechCDF (sechKernel u) u := by
  have h := (((Real.hasDerivAt_exp u).arctan).const_mul (2/Real.pi))
  convert h using 1
  unfold sechKernel
  rw [Real.cosh_eq,Real.exp_neg]
  have hne : 1 + Real.exp u ^ 2 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero,Real.exp_ne_zero, hne]
  ring

theorem sechCDF_mem_Ioo (u : ℝ) : sechCDF u ∈ Ioo 0 1 := by
  have hp : 0 < Real.arctan (Real.exp u) := Real.arctan_pos.mpr (Real.exp_pos _)
  have hq := Real.arctan_lt_pi_div_two (Real.exp u)
  constructor
  · exact mul_pos (div_pos (by norm_num) Real.pi_pos) hp
  · unfold sechCDF
    rw [div_mul_eq_mul_div, div_lt_one Real.pi_pos]
    linarith

theorem sechCDF_strictMono : StrictMono sechCDF := by
  intro a b hab
  exact mul_lt_mul_of_pos_left (Real.arctan_strictMono (Real.exp_lt_exp.mpr hab))
    (div_pos (by norm_num) Real.pi_pos)

theorem sechCDF_symm (u : ℝ) : sechCDF (-u) = 1-sechCDF u := by
  unfold sechCDF
  rw [Real.exp_neg, Real.arctan_inv_of_pos (Real.exp_pos _)]
  field_simp [Real.pi_ne_zero]

theorem sechCDF_tendsto_one : Tendsto sechCDF atTop (𝓝 1) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
  have h' := h.const_mul (2/Real.pi)
  have he : (2/Real.pi)*(Real.pi/2) = 1 := by field_simp [Real.pi_ne_zero]
  rwa [he] at h'

theorem integral_sechKernel_Ici (x : ℝ) :
    (∫ t in Ici x, sechKernel t) = 1-sechCDF x := by
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => sechCDF_hasDerivAt t)
    sechKernel_integrable_mass.1.integrableOn sechCDF_tendsto_one

theorem sechKernel_eq_sin_CDF (u : ℝ) :
    sechKernel u = Real.sin (Real.pi * sechCDF u)/Real.pi := by
  have harg : Real.pi * sechCDF u = 2 * Real.arctan (Real.exp u) := by
    unfold sechCDF
    field_simp [Real.pi_ne_zero]
  rw [harg,Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  unfold sechKernel
  rw [Real.cosh_eq,Real.exp_neg]
  have hp : (0:ℝ) < 1 + Real.exp u ^ 2 := by positivity
  have hh : Real.sqrt (1 + Real.exp u ^ 2)^2 = 1 + Real.exp u ^ 2 := Real.sq_sqrt hp.le
  have hne : Real.sqrt (1 + Real.exp u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [Real.pi_ne_zero,Real.exp_ne_zero,hne]
  linarith only [hh]

theorem sechKernel_continuous : Continuous sechKernel :=
  continuous_const.div (continuous_const.mul Real.continuous_cosh)
    (fun v => (mul_pos Real.pi_pos (Real.cosh_pos v)).ne')

theorem sechKernel_positive (u : ℝ) : 0 < sechKernel u :=
  one_div_pos.mpr (mul_pos Real.pi_pos (Real.cosh_pos _))

theorem sechKernel_le_inv_pi (u : ℝ) : sechKernel u ≤ Real.pi⁻¹ := by
  unfold sechKernel
  rw [one_div]
  exact (inv_le_inv₀ (mul_pos Real.pi_pos (Real.cosh_pos u)) Real.pi_pos).mpr
    (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_cosh u) Real.pi_pos.le)

/-- CDF substitution for the first pressure derivative. This is an exact
Fubini identity for the Stieltjes probability law, not a regularity assumption. -/
theorem sech_slope_eq_integral_CDF (p : StieltjesFunction)
    (hb : Tendsto p atBot (𝓝 0)) (ht : Tendsto p atTop (𝓝 1)) (u : ℝ) :
    (∫ v : ℝ, sechKernel v * p (u+v)) = ∫ a : ℝ, sechCDF (u-a) ∂p.measure := by
  letI : IsProbabilityMeasure p.measure := p.isProbabilityMeasure hb ht
  let G (v a : ℝ) := (Iic (u+v)).indicator (fun _ => sechKernel v) a
  have he : Function.uncurry G =
      {z : ℝ × ℝ | z.2 ≤ u+z.1}.indicator (fun z => sechKernel z.1) := by
    funext z
    simp [G,indicator_apply,Function.uncurry]
  have hI : Integrable (Function.uncurry G) (volume.prod p.measure) := by
    rw [he]
    apply Integrable.indicator
    · simpa only [mul_one] using
        sechKernel_integrable_mass.1.mul_prod (integrable_const (1:ℝ) (μ := p.measure))
    · exact (isClosed_le continuous_snd (continuous_const.add continuous_fst)).measurableSet
  have heL (v : ℝ) : (∫ a : ℝ, G v a ∂p.measure) = sechKernel v * p (u+v) := by
    change (∫ a : ℝ, (Iic (u+v)).indicator (fun _ => sechKernel v) a ∂p.measure) = _
    rw [integral_indicator measurableSet_Iic, integral_const, measureReal_def, Measure.restrict_apply_univ,
      p.measure_Iic hb]
    have hp : 0 ≤ p (u+v) := Monotone.le_of_tendsto p.mono hb _
    rw [sub_zero, ENNReal.toReal_ofReal hp, smul_eq_mul,mul_comm]
  have heR (a : ℝ) : (∫ v : ℝ, G v a) = sechCDF (u-a) := by
    have heq : (fun v => G v a) = (Ici (a-u)).indicator sechKernel := by
      funext v
      have hiff : a ≤ u+v ↔ a-u ≤ v := by
        constructor <;> intro h <;> linarith
      simp only [G, indicator_apply,mem_Iic,mem_Ici,hiff]
    rw [heq,integral_indicator measurableSet_Ici,integral_sechKernel_Ici,
      show u-a = -(a-u) by ring,sechCDF_symm]
  have hh := integral_integral_swap hI
  simp only [heL,heR] at hh
  exact hh

theorem sechCDF_integrable_probability {ν : Measure ℝ} [IsProbabilityMeasure ν] (u : ℝ) :
    Integrable (fun a : ℝ => sechCDF (u-a)) ν := by
  have hc : Continuous sechCDF := continuous_iff_continuousAt.mpr fun t =>
    (sechCDF_hasDerivAt t).continuousAt
  apply (integrable_const (1:ℝ)).mono'
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun a => by
    simp only [Function.comp_apply,id_eq]
    rw [Real.norm_eq_abs,abs_of_pos (sechCDF_mem_Ioo _).1]
    exact (sechCDF_mem_Ioo _).2.le)

theorem sechKernel_integrable_probability {ν : Measure ℝ} [IsProbabilityMeasure ν] (u : ℝ) :
    Integrable (fun a : ℝ => sechKernel (u-a)) ν := by
  apply (integrable_const Real.pi⁻¹).mono'
    (sechKernel_continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact Eventually.of_forall (fun a => by
    simp only [Function.comp_apply,id_eq]
    rw [Real.norm_eq_abs,abs_of_pos (sechKernel_positive _)]
    exact sechKernel_le_inv_pi _)

theorem hasDerivAt_integral_CDF {ν : Measure ℝ} [IsProbabilityMeasure ν] (u : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ a : ℝ, sechCDF (u-a) ∂ν)
      (∫ a : ℝ, sechKernel (u-a) ∂ν) u := by
  have hc : Continuous sechCDF := continuous_iff_continuousAt.mpr fun t =>
    (sechCDF_hasDerivAt t).continuousAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u a : ℝ => sechCDF (u-a)) (F' := fun u a : ℝ => sechKernel (u-a))
    (bound := fun _ : ℝ => Real.pi⁻¹) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun v => (sechCDF_integrable_probability (ν := ν) v).aestronglyMeasurable)
    (sechCDF_integrable_probability u)
    (sechKernel_integrable_probability u).aestronglyMeasurable
    (Eventually.of_forall fun a v _ => by rw [Real.norm_eq_abs,abs_of_pos (sechKernel_positive _)]; exact sechKernel_le_inv_pi _)
    (integrable_const _) (Eventually.of_forall fun a v _ => by
      simpa using (sechCDF_hasDerivAt (v-a)).comp v ((hasDerivAt_id v).sub_const a))).2

end FHKL.MarkovV091.Spectral
