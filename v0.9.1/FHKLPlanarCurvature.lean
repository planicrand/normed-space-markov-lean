import FHKLSechDistribution
import FHKLLocalSpectrum
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Stieltjes law of the normalized plane's right logarithmic slope. -/
def planarSlopeCDF (e : Basis (Fin 2) ℝ E)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) : StieltjesFunction := by
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  exact profileStieltjes (logProfile_convex hp he) (logProfile_lipschitz hp he).continuous

omit [FiniteDimensional ℝ E] in
theorem planarSlopeCDF_endpoints (e : Basis (Fin 2) ℝ E)
    (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) :
    Tendsto (planarSlopeCDF e he) atBot (𝓝 0) ∧
    Tendsto (planarSlopeCDF e he) atTop (𝓝 1) := by
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hb := signInvariant_normalized_planar_bounds hx hy he
  obtain ⟨hl,hr⟩ := normalized_logProfile_asymptotes
    (fun t => (hb t).1) (fun t => (hb t).2)
  exact profileSlope_endpoints (logProfile_convex hp he) (logProfile_secant_bounds hp he) hl hr

omit [FiniteDimensional ℝ E] in
theorem planarSlopeCDF_probability (e : Basis (Fin 2) ℝ E)
    (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) :
    IsProbabilityMeasure (planarSlopeCDF e he).measure := by
  obtain ⟨hb,ht⟩ := planarSlopeCDF_endpoints e hx hy he
  exact (planarSlopeCDF e he).isProbabilityMeasure hb ht

theorem planar_first_deriv_CDF (e : Basis (Fin 2) ℝ E)
    (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) (u : ℝ) :
    deriv (sechPressure (planarWeight e)) u =
      ∫ a : ℝ, sechCDF (u-a) ∂(planarSlopeCDF e he).measure := by
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hb := planarSlopeCDF_endpoints e hx hy he
  have hm : Monotone (logProfile (e 0) (e 1)) := fun _ _ h =>
    sub_nonneg.mp (logProfile_secant_bounds hp he h).1
  have hD := (sechProfile_hasDerivAt (logProfile_convex hp he) (logProfile_lipschitz hp he)
    hm u (planar_sechWeight_integrable e he u)).2.deriv
  exact hD.trans (sech_slope_eq_integral_CDF (planarSlopeCDF e he) hb.1 hb.2 u)

/-- Second derivative of the actual pressure, and its positivity. -/
theorem planar_pressure_second_deriv (e : Basis (Fin 2) ℝ E)
    (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) (u : ℝ) :
    HasDerivAt (deriv (sechPressure (planarWeight e)))
      (∫ a : ℝ, sechKernel (u-a) ∂(planarSlopeCDF e he).measure) u ∧
    0 < ∫ a : ℝ, sechKernel (u-a) ∂(planarSlopeCDF e he).measure := by
  let ν := (planarSlopeCDF e he).measure
  letI : IsProbabilityMeasure ν := planarSlopeCDF_probability e hx hy he
  have heq : deriv (sechPressure (planarWeight e)) = fun v =>
      ∫ a : ℝ, sechCDF (v-a) ∂ν := funext (planar_first_deriv_CDF e hx hy he)
  rw [heq]
  refine ⟨hasDerivAt_integral_CDF u,?_⟩
  apply (integral_pos_iff_support_of_nonneg (fun a => (sechKernel_positive (u-a)).le)
    (sechKernel_integrable_probability u)).mpr
  have hs : Function.support (fun a : ℝ => sechKernel (u-a)) = univ := by
    ext a
    simp [Function.mem_support, (sechKernel_positive (u-a)).ne']
  simp [hs]

/-- Differentiate the saddle equation using strict monotonicity and the
local inverse theorem, without assuming differentiability of an optimizer. -/
theorem hasDerivAt_deriv_spectrum {P : ℝ → ℝ}
    (hd : Differentiable ℝ P) (hm : StrictMono (deriv P))
    (hex : ∀ a ∈ Ioo (0:ℝ) 1, ∃ u, deriv P u = a)
    {a u c : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hu : deriv P u = a)
    (hD : HasDerivAt (deriv P) c u) (hc : c ≠ 0) :
    HasDerivAt (deriv (Spectrum.spectrum P)) (-c⁻¹) a := by
  let g (v : ℝ) := -deriv (Spectrum.spectrum P) v
  have hga {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) {v : ℝ} (hv : deriv P v = b) :
      g b = v := by
    unfold g
    rw [(Spectrum.hasDerivAt_spectrum hd hm hex hb hv).deriv,neg_neg]
  have he := hga ha hu
  have hfg : ∀ᶠ v in 𝓝 a, deriv P (g v) = v := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    obtain ⟨v,hv⟩ := hex b hb
    rw [hga hb hv,hv]
  have hg : ContinuousAt g a := by
    rw [ContinuousAt,he]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hl : deriv P (u-ε) < a := (hm (show u-ε < u by linarith)).trans_eq hu
    have hr : a < deriv P (u+ε) := hu.symm.trans_lt (hm (show u < u+ε by linarith))
    filter_upwards [hfg, isOpen_Ioo.mem_nhds (show a ∈ Ioo _ _ from ⟨hl,hr⟩)]
      with b hb huv
    have h₁ : u-ε < g b := hm.lt_iff_lt.mp (huv.1.trans_eq hb.symm)
    have h₂ : g b < u+ε := hm.lt_iff_lt.mp (hb.trans_lt huv.2)
    rw [Real.dist_eq,abs_lt]
    exact ⟨by linarith,by linarith⟩
  have h := HasDerivAt.of_local_left_inverse hg (he.symm ▸ hD) hc hfg
  have heq : -g = deriv (Spectrum.spectrum P) := funext (fun v => by simp [g])
  rw [← heq]
  exact h.neg

theorem planar_spectrum_second_deriv (e : Basis (Fin 2) ℝ E)
    (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {a u : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hu : deriv (sechPressure (planarWeight e)) u = a) :
    HasDerivAt (deriv (Spectrum.spectrum (sechPressure (planarWeight e))))
      (-(∫ v : ℝ, sechKernel (u-v) ∂(planarSlopeCDF e he).measure)⁻¹) a := by
  obtain ⟨hd,hm⟩ := planar_sechPressure_derivative e hx hy he
  obtain ⟨hD,hc⟩ := planar_pressure_second_deriv e hx hy he u
  apply hasDerivAt_deriv_spectrum hd hm ?_ ha hu hD hc.ne'
  intro b hb
  obtain ⟨w,hw,_⟩ := (planar_sechPressure_unique_saddle e hx hy he hb.1 hb.2).1
  exact ⟨w,hw⟩

end FHKL.MarkovV091.Spectral
