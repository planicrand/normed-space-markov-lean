import FHKLPlanarCurvature

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Jensen comparison for the exact secant kernel, with an equality-case
certificate that the Stieltjes probability is concentrated at one point. -/
theorem sech_jensen {ν : Measure ℝ} [IsProbabilityMeasure ν] (u : ℝ) :
    let a := ∫ v : ℝ, sechCDF (u-v) ∂ν
    let c := ∫ v : ℝ, sechKernel (u-v) ∂ν
    c ≤ Real.sin (Real.pi*a)/Real.pi ∧
      (c = Real.sin (Real.pi*a)/Real.pi → ∃ v : ℝ, ∀ᵐ w ∂ν, w = v) := by
  let A := fun v : ℝ => Real.pi * sechCDF (u-v)
  have hA : Integrable A ν := (sechCDF_integrable_probability u).const_mul Real.pi
  have hsin (v : ℝ) : Real.sin (A v) = Real.pi * sechKernel (u-v) := by
    dsimp [A]
    rw [sechKernel_eq_sin_CDF, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hSin : Integrable (Real.sin ∘ A) ν := by
    have he : Real.sin ∘ A = fun v : ℝ => Real.pi * sechKernel (u-v) := funext hsin
    rw [he]
    exact (sechKernel_integrable_probability (ν := ν) u).const_mul Real.pi
  have hmem : ∀ᵐ v ∂ν, A v ∈ Icc 0 Real.pi := Eventually.of_forall (fun v =>
    ⟨mul_nonneg Real.pi_pos.le (sechCDF_mem_Ioo _).1.le,
      (mul_le_mul_of_nonneg_left (sechCDF_mem_Ioo _).2.le Real.pi_pos.le).trans_eq (mul_one _)⟩)
  have hJ := StrictConcaveOn.ae_eq_const_or_lt_map_average strictConcaveOn_sin_Icc
    Real.continuous_sin.continuousOn isClosed_Icc hmem hA hSin
  simp only [average_eq_integral,hsin,integral_const_mul] at hJ
  dsimp only
  have hmean : (∫ v : ℝ, A v ∂ν) = Real.pi * ∫ v : ℝ, sechCDF (u-v) ∂ν :=
    integral_const_mul _ _
  rw [hmean] at hJ
  rcases hJ with hEq | hLt
  · have hSinEq : (∫ v : ℝ, Real.sin (A v) ∂ν) =
        Real.sin (Real.pi * ∫ v : ℝ, sechCDF (u-v) ∂ν) := by
      calc
        _ = ∫ _ : ℝ, Real.sin (Real.pi * ∫ v : ℝ, sechCDF (u-v) ∂ν) ∂ν := by
          apply integral_congr_ae
          filter_upwards [hEq] with w hw
          exact congrArg Real.sin hw
        _ = _ := by simp
    simp only [hsin,integral_const_mul] at hSinEq
    refine ⟨(le_div_iff₀ Real.pi_pos).mpr (by linarith),fun _ => ?_⟩
    obtain ⟨v,hv⟩ := hEq.exists
    refine ⟨v,?_⟩
    filter_upwards [hEq] with w hw
    have hh : A w = A v := hw.trans hv.symm
    change Real.pi * sechCDF (u-w) = Real.pi * sechCDF (u-v) at hh
    have ht := sechCDF_strictMono.injective ((mul_right_inj' Real.pi_ne_zero).mp hh)
    linarith
  · have hl := (lt_div_iff₀ Real.pi_pos).mpr (by linarith only [hLt] :
      (∫ v : ℝ, sechKernel (u-v) ∂ν)*Real.pi <
        Real.sin (Real.pi*∫ v : ℝ, sechCDF (u-v) ∂ν))
    exact ⟨hl.le,fun h => (hl.ne h).elim⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The sharp left-hand numerical curvature inequality of the manuscript. -/
theorem planar_spectral_curvature_lower
    (e : Basis (Fin 2) ℝ E) (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    Real.pi / Real.sin (Real.pi*a) ≤
      -deriv (deriv (Spectrum.spectrum (sechPressure (planarWeight e)))) a := by
  obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle e hx hy he ha.1 ha.2).1
  let ν := (planarSlopeCDF e he).measure
  letI : IsProbabilityMeasure ν := planarSlopeCDF_probability e hx hy he
  have hda := planar_spectrum_second_deriv e hx hy he ha hu
  have hpos := (planar_pressure_second_deriv e hx hy he u).2
  have hmean := (planar_first_deriv_CDF e hx hy he u).symm.trans hu
  have hb := (sech_jensen (ν := ν) u).1
  rw [hmean] at hb
  rw [hda.deriv,neg_neg,← one_div, ← one_div_div]
  exact one_div_le_one_div_of_le hpos hb

end FHKL.MarkovV091.Spectral
