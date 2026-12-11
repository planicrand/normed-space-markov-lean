import FHKLPlanarHomogeneous
import FHKLPlanarPressureSlope
import FHKLPlanarSaddle
import FHKLSpectralDuality

open Module Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev planarWeight (e : Basis (Fin 2) ℝ E) (t : ℝ) : ℝ := ‖e 0+t • e 1‖

theorem planar_sechWeight_integrable (e : Basis (Fin 2) ℝ E)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) (u : ℝ) :
    Integrable (fun v : ℝ => sechKernel v * logProfile (e 0) (e 1) (u+v)) := by
  have hd : finrank ℝ E = 2 := by simpa using Module.finrank_eq_card_basis e
  obtain ⟨q,B,_,hB,_,hq,hb,_,_⟩ := uniform_planar_spectral_factor hd (e 0) (e 1)
    (e.ne_zero 1) (planar_slice_ne_zero e) 2 (by norm_num)
  exact (spectral_factor_sech_pressure (by norm_num : 0 < (2:ℕ)) hB hq
    (show Continuous (planarWeight e) by fun_prop)
    (fun t => norm_pos_iff.mpr (planar_slice_ne_zero e t)) he hb u).1

/-- The actual pressure of any normalized sign-invariant plane has
a strictly increasing derivative, with no smoothness assumed for the norm. -/
theorem planar_sechPressure_derivative (e : Basis (Fin 2) ℝ E)
    (h₀ : ‖e 0‖ = 1) (h₁ : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) :
    Differentiable ℝ (sechPressure (planarWeight e)) ∧
      StrictMono (deriv (sechPressure (planarWeight e))) := by
  let f := logProfile (e 0) (e 1)
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hc : ConvexOn ℝ univ f := logProfile_convex hp he
  have hl : LipschitzWith 1 f := logProfile_lipschitz hp he
  have hm : Monotone f := fun _ _ huv => sub_nonneg.mp (logProfile_secant_bounds hp he huv).1
  have hD (u : ℝ) := sechProfile_hasDerivAt hc hl hm u (planar_sechWeight_integrable e he u)
  have hb := signInvariant_normalized_planar_bounds h₀ h₁ he
  have ⟨hb₀,hb₁⟩ := normalized_logProfile_asymptotes (fun t => (hb t).1) (fun t => (hb t).2)
  refine ⟨fun u => (hD u).2.differentiableAt, ?_⟩
  have hEq : deriv (sechPressure (planarWeight e)) =
      fun u : ℝ => ∫ v : ℝ, sechKernel v * profileSlope f (u+v) :=
    funext fun u => (hD u).2.deriv
  rw [hEq]
  exact sechProfileSlope_strictMono hc (fun u => (hD u).1)
    (profileSlope_nonconstant hc hb₀ hb₁)

theorem planar_sechPressure_unique_saddle (e : Basis (Fin 2) ℝ E)
    (h₀ : ‖e 0‖ = 1) (h₁ : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    (∃! u, deriv (sechPressure (planarWeight e)) u = α) ∧
      ∃ u, deriv (sechPressure (planarWeight e)) u = α ∧
        sInf (range (fun t => sechPressure (planarWeight e) t-α*t)) =
          sechPressure (planarWeight e) u-α*u := by
  let P := sechPressure (planarWeight e)
  let G (u : ℝ) := P u-α*u
  obtain ⟨hD,hMono⟩ := planar_sechPressure_derivative e h₀ h₁ he
  have hb := signInvariant_normalized_planar_bounds h₀ h₁ he
  have hP (u : ℝ) : max 0 u ≤ P u := max_zero_le_sechPressure
    (fun t => (le_max_left _ _).trans (hb t).1)
    (fun t => (le_max_right _ _).trans (hb t).1)
    u (planar_sechWeight_integrable e he u)
  let β := min α (1-α)
  have hβ : 0 < β := lt_min hα (by linarith)
  have hcoerc (u : ℝ) : β*|u| ≤ G u := by
    dsimp only [G]
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      have hs := mul_le_mul_of_nonneg_right (min_le_right α (1-α)) h
      linarith [(le_max_right 0 u).trans (hP u)]
    · rw [abs_of_nonpos h]
      have hs := mul_le_mul_of_nonneg_right (min_le_left α (1-α)) (neg_nonneg.mpr h)
      linarith [(le_max_left 0 u).trans (hP u)]
  let R := (P 0+1)/β
  have h0 : 0 ≤ P 0 := (le_max_left _ _).trans (hP 0)
  have hR : 0 < R := div_pos (by linarith) hβ
  have hG (u : ℝ) : HasDerivAt G (deriv P u-α) u := by
    simpa [G, P] using (hD u).hasDerivAt.sub ((hasDerivAt_id u).const_mul α)
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt
  have hzero : (0:ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,hzero⟩ hcont.continuousOn
  have hglob (v : ℝ) : G u ≤ G v := by
    by_cases hv : v ∈ Icc (-R) R
    · exact hmin hv
    · have hv' : R < |v| := by
        by_contra! hn
        exact hv (abs_le.mp hn)
      have hc := mul_lt_mul_of_pos_left hv' hβ
      have hR' : β*R = P 0+1 := by dsimp [R]; field_simp [hβ.ne']
      rw [hR'] at hc
      have hu0 : G u ≤ P 0 := by simpa [G] using hmin hzero
      linarith [hcoerc v]
  have hloc : IsLocalMin G u := Filter.Eventually.of_forall hglob
  have hz := hloc.deriv_eq_zero
  rw [(hG u).deriv, sub_eq_zero] at hz
  refine ⟨⟨u,hz,fun v hv => hMono.injective (hv.trans hz.symm)⟩, u,hz,?_⟩
  apply le_antisymm
  · exact csInf_le ⟨G u, fun a ⟨v,hv⟩ => hv ▸ hglob v⟩ ⟨u,rfl⟩
  · exact le_csInf (range_nonempty _) (fun a ⟨v,hv⟩ => hv ▸ hglob v)

/-- Theorem 12.2: proportional directional spectrum, at the actual homogeneous
Markov constant; includes the unique saddle and the normalized kth-root limit. -/
theorem paper_proportional_directional_spectrum (e : Basis (Fin 2) ℝ E)
    (h₀ : ‖e 0‖ = 1) (h₁ : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    (k : ℕ → ℕ) {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α)) :
    let P := sechPressure (planarWeight e)
    let S := sInf (range (fun u => P u-α*u))
    let D := homogeneousDirectional (e 0) (e 1)
    Tendsto (fun d => Real.log (D d (k d)/((k d).factorial:ℝ))/(d:ℝ)) atTop (𝓝 S) ∧
    (∃! u, deriv P u = α) ∧ (∃ u, deriv P u = α ∧ S = P u-α*u) ∧
    Tendsto (fun d => (D d (k d))^((k d:ℝ)⁻¹)/(d:ℝ)) atTop
      (𝓝 (α/Real.exp 1 * Real.exp (S/α))) := by
  have hd : finrank ℝ E = 2 := by simpa using Module.finrank_eq_card_basis e
  have hb := signInvariant_normalized_planar_bounds h₀ h₁ he
  have hx (t : ℝ) := planar_slice_ne_zero e t
  have hu (t : ℝ) := (le_max_left _ _).trans (hb t).1
  have hv (t : ℝ) := (le_max_right _ _).trans (hb t).1
  obtain ⟨hs₁,hs₂⟩ := planar_sechPressure_unique_saddle e h₀ h₁ he hα hα'
  dsimp only
  refine ⟨?_, hs₁, hs₂, ?_⟩
  · simpa only [homogeneousDirectional_eq_jet, directionalCoefficient, Function.comp_def] using
      planar_directional_log_tendsto hd (e 0) (e 1) (e.ne_zero 1) hx he hu hv k hα hα' hk
  · simpa only [homogeneousDirectional_eq_jet] using
      planar_directional_root_tendsto hd (e 0) (e 1) (e.ne_zero 1) hx he hu hv k hα hα' hk


/-- Exact inversion of the Legendre part of the planar reconstruction theorem,
now specialized to the verified directional spectrum. -/
theorem planar_pressureFrom_spectrum (e : Basis (Fin 2) ℝ E)
    (h₀ : ‖e 0‖ = 1) (h₁ : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) (u : ℝ) :
    Spectrum.pressureFrom (Spectrum.spectrum (sechPressure (planarWeight e))) u =
      sechPressure (planarWeight e) u := by
  let P := sechPressure (planarWeight e)
  let f := logProfile (e 0) (e 1)
  have hpos (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hf : ConvexOn ℝ univ f := logProfile_convex hpos he
  have hl : LipschitzWith 1 f := logProfile_lipschitz hpos he
  have hs := fun {v w} (hvw : v ≤ w) => logProfile_secant_bounds hpos he hvw
  have hm : Monotone f := fun _ _ hvw => sub_nonneg.mp (hs hvw).1
  obtain ⟨hD,hMono⟩ := planar_sechPressure_derivative e h₀ h₁ he
  have hC : ConvexOn ℝ univ P :=
    hMono.monotone.convexOn_univ_of_deriv hD
  have hb (v : ℝ) : deriv P v ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hInt,hDer⟩ := sechProfile_hasDerivAt hf hl hm v
      (planar_sechWeight_integrable e he v)
    have hEq : deriv P v = ∫ t : ℝ, sechKernel t * profileSlope f (v+t) := hDer.deriv
    rw [hEq]
    have hn (t : ℝ) : 0 ≤ sechKernel t := by
      unfold sechKernel
      positivity
    refine ⟨integral_nonneg (fun t => mul_nonneg (hn t) (profileSlope_bounds hf hs _).1), ?_⟩
    rw [← sechKernel_integrable_mass.2]
    exact integral_mono hInt sechKernel_integrable_mass.1 fun t => by
      have h := mul_le_mul_of_nonneg_left (profileSlope_bounds hf hs (v+t)).2 (hn t)
      simpa only [mul_one] using h
  have hi : deriv P u ∈ Ioo (0:ℝ) 1 :=
    ⟨(hb (u-1)).1.trans_lt (hMono (by linarith)), (hMono (by linarith)).trans_le (hb (u+1)).2⟩
  apply Spectrum.pressureFrom_spectrum P hC ?_ u hi (hD u).hasDerivAt
  intro a ha
  obtain ⟨v,hv,_⟩ := (planar_sechPressure_unique_saddle e h₀ h₁ he ha.1 ha.2).1
  exact ⟨v,hv ▸ (hD v).hasDerivAt⟩

end FHKL.MarkovV091.Spectral
