import FHKLCurvatureDiamondRigid

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

def spectralCurvature (P : ℝ → ℝ) (a : ℝ) : ℝ :=
  -deriv (deriv (Spectrum.spectrum P)) a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem planar_spectral_curvature_upper
    (e : Basis (Fin 2) ℝ E) (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    spectralCurvature (sechPressure (planarWeight e)) a ≤ spectralCurvature diamondPressure a ∧
    (spectralCurvature (sechPressure (planarWeight e)) a = spectralCurvature diamondPressure a →
      ∀ b c : ℝ, ‖b • e 0 + c • e 1‖ = |b|+|c|) := by
  obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle e hx hy he ha.1 ha.2).1
  obtain ⟨v,hv⟩ := diamond_sech_gradient_exists a ha
  have hv' : deriv (sechPressure (planarWeight diamondBasis)) v = a := hv
  have hd := planar_spectrum_second_deriv e hx hy he ha hu
  have hd' := planar_spectrum_second_deriv diamondBasis diamondBasis_norm_zero
    diamondBasis_norm_one diamondBasis_even ha hv'
  obtain ⟨hD,hp⟩ := planar_pressure_second_deriv e hx hy he u
  obtain ⟨hD',hp'⟩ := planar_pressure_second_deriv diamondBasis diamondBasis_norm_zero
    diamondBasis_norm_one diamondBasis_even v
  obtain ⟨hcmp,hrig⟩ := planar_pressure_curvature_lower_diamond e hx hy he (hu.trans hv.symm)
  unfold spectralCurvature diamondPressure at *
  rw [hD.deriv,hD'.deriv] at hcmp
  rw [hd.deriv,hd'.deriv,neg_neg,neg_neg]
  refine ⟨inv_anti₀ hp' hcmp,fun hEq => ?_⟩
  have hcurv := congrArg Inv.inv hEq
  simp only [inv_inv] at hcurv
  have hAE := hrig (hD'.deriv.trans (hcurv.symm.trans hD.deriv.symm))
  have hpos (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hb := signInvariant_normalized_planar_bounds hx hy he
  obtain ⟨hbot,htop⟩ := normalized_logProfile_asymptotes
    (fun t => (hb t).1) (fun t => (hb t).2)
  have hf := profile_eq_log_diamond_of_ae_slope (logProfile_convex hpos he)
    (logProfile_lipschitz hpos he).continuous hbot htop hAE
  have hW (t : ℝ) : planarWeight e t = 1+|t| := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hp' : 0 < -t := neg_pos.mpr ht
      have h := hf (Real.log (-t))
      change Real.log (planarWeight e (Real.exp (Real.log (-t)))) =
        Real.log (1+Real.exp (Real.log (-t))) at h
      rw [Real.exp_log hp',he] at h
      have hh := congrArg Real.exp h
      simpa only [Real.exp_log (hpos t), Real.exp_log (show 0 < 1+(-t) by positivity),
        abs_of_neg ht] using hh
    · simp [planarWeight,hx]
    · have h := hf (Real.log t)
      change Real.log (planarWeight e (Real.exp (Real.log t))) =
        Real.log (1+Real.exp (Real.log t)) at h
      rw [Real.exp_log ht] at h
      have hh := congrArg Real.exp h
      simpa only [Real.exp_log (hpos t),Real.exp_log (show 0 < 1+t by positivity),
        abs_of_pos ht] using hh
  intro b c
  by_cases h : b = 0
  · simp [h,norm_smul,hy]
  · have heq : b*(c/b) = c := by field_simp
    rw [← show b • (e 0+(c/b) • e 1) = b • e 0+c • e 1 by rw [smul_add,smul_smul,heq],
      norm_smul,Real.norm_eq_abs]
    change |b| * planarWeight e (c/b) = _
    rw [hW,mul_add,mul_one,abs_div,mul_div_cancel₀ _ (abs_ne_zero.mpr h)]

end FHKL.MarkovV091.Spectral
