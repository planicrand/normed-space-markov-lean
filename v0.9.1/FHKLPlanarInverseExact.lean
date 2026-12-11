import FHKLLocalSpectrum
import FHKLEvenStieltjes

open Module Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def profileDifference (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F) (t : ℝ) : ℝ :=
  Real.log (planarWeight e t) - Real.log (planarWeight f t)

omit [FiniteDimensional ℝ E] in
theorem planar_logWeight_continuous (e : Basis (Fin 2) ℝ E) :
    Continuous (fun t : ℝ => Real.log (planarWeight e t)) :=
  (show Continuous (planarWeight e) by fun_prop).log
    (fun t => (norm_pos_iff.mpr (planar_slice_ne_zero e t)).ne')

private theorem normalized_logWeight_diff_bound {W V : ℝ → ℝ}
    (hl : ∀ t, max 1 |t| ≤ W t) (hu : ∀ t, W t ≤ 1+|t|)
    (hl' : ∀ t, max 1 |t| ≤ V t) (hu' : ∀ t, V t ≤ 1+|t|) (t : ℝ) :
    |Real.log (W t)-Real.log (V t)| ≤ Real.log 2 := by
  have hm : 0 < max 1 |t| := zero_lt_one.trans_le (le_max_left _ _)
  have hp := hm.trans_le (hl t)
  have hq := hm.trans_le (hl' t)
  have hb : 1+|t| ≤ 2*max 1 |t| := by
    linarith [le_max_left (1:ℝ) |t|, le_max_right (1:ℝ) |t|]
  have hw : W t ≤ 2*V t := (hu t).trans (hb.trans (by gcongr; exact hl' t))
  have hv : V t ≤ 2*W t := (hu' t).trans (hb.trans (by gcongr; exact hl t))
  have h₁ := Real.log_le_log hp hw
  have h₂ := Real.log_le_log hq hv
  rw [Real.log_mul (by norm_num) hq.ne'] at h₁
  rw [Real.log_mul (by norm_num) hp.ne'] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem profileDifference_tendsto
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    (he₀ : ‖e 0‖ = 1) (he₁ : ‖e 1‖ = 1)
    (hf₀ : ‖f 0‖ = 1) (hf₁ : ‖f 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    (hf : ∀ t : ℝ, planarWeight f (-t) = planarWeight f t) :
    Tendsto (profileDifference e f) atTop (𝓝 0) := by
  have hbe := signInvariant_normalized_planar_bounds he₀ he₁ he
  have hbf := signInvariant_normalized_planar_bounds hf₀ hf₁ hf
  have heT := (normalized_logProfile_asymptotes (fun t => (hbe t).1)
    (fun t => (hbe t).2)).2
  have hfT := (normalized_logProfile_asymptotes (fun t => (hbf t).1)
    (fun t => (hbf t).2)).2
  have h := (heT.comp Real.tendsto_log_atTop).sub (hfT.comp Real.tendsto_log_atTop)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  dsimp only [Function.comp_apply, profileDifference]
  rw [Real.exp_log ht]
  ring

theorem planar_poisson_eq_pressure
    (b : Basis (Fin 2) ℝ E) (hb : ∀ t : ℝ, planarWeight b (-t) = planarWeight b t)
    {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => FHKL.Completion.kernel 0 y t * Real.log (planarWeight b t)) ∧
    (1/Real.pi) * (∫ t : ℝ, FHKL.Completion.kernel 0 y t * Real.log (planarWeight b t)) =
      sechPressure (planarWeight b) (Real.log y) := by
  let u := Real.log y
  have hd : finrank ℝ E = 2 := by simpa using Module.finrank_eq_card_basis b
  obtain ⟨q,B,_,hB,_,hq,hb',_,_⟩ := uniform_planar_spectral_factor hd (b 0) (b 1)
    (b.ne_zero 1) (planar_slice_ne_zero b) 2 (by norm_num)
  obtain ⟨hI,_⟩ := FHKL.Completion.spectral_factor_poisson_pressure
    (by norm_num : 0 < (2:ℕ)) hB hq (show Continuous (planarWeight b) by fun_prop)
    (fun t => norm_pos_iff.mpr (planar_slice_ne_zero b t)) hb' 0 y hy
  have hE : Real.exp u = y := Real.exp_log hy
  obtain ⟨_,hX⟩ := even_poisson_eq_sech_integral (fun t => Real.log (planarWeight b t))
    (fun t => congrArg Real.log (hb t)) u (by simpa only [hE] using hI)
  exact ⟨hI, by simpa only [hE] using hX⟩

theorem planar_pressure_diff_eq_resolvent
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    (hf : ∀ t : ℝ, planarWeight f (-t) = planarWeight f t)
    (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    sechPressure (planarWeight e) (Real.log y) - sechPressure (planarWeight f) (Real.log y) =
      (y/Real.pi)* J (profileDifference e f) x₀ 0 (y^2) := by
  let u := Real.log y
  obtain ⟨hE,heq⟩ := planar_poisson_eq_pressure e he hy
  obtain ⟨hF,hfq⟩ := planar_poisson_eq_pressure f hf hy
  change sechPressure (planarWeight e) u - sechPressure (planarWeight f) u = _
  rw [← heq, ← hfq, ← mul_sub, ← integral_sub hE hF]
  have heq' : (fun t : ℝ => FHKL.Completion.kernel 0 y t * Real.log (planarWeight e t) -
        FHKL.Completion.kernel 0 y t * Real.log (planarWeight f t)) =
      fun t : ℝ => y * ((profileDifference e f t * resolvent x₀ t ^ 0) * resolvent (y^2) t) := by
    funext t
    simp only [FHKL.Completion.kernel, sub_zero, profileDifference, resolvent, pow_zero,
      mul_one, div_eq_mul_inv, add_comm (t^2)]
    ring
  rw [heq',integral_const_mul]
  unfold J
  ring

/-- The exact inverse result for the actual planar directional spectrum.
A nonempty interval of interior order ratios suffices; the conclusion
identifies the norm on every coordinate pair. -/
theorem paper_planar_spectral_determination
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    (he₀ : ‖e 0‖ = 1) (he₁ : ‖e 1‖ = 1)
    (hf₀ : ‖f 0‖ = 1) (hf₁ : ‖f 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    (hf : ∀ t : ℝ, planarWeight f (-t) = planarWeight f t)
    {l r : ℝ} (hl : 0 < l) (hr : r < 1) (hlr : l < r)
    (hS : EqOn (Spectrum.spectrum (sechPressure (planarWeight e)))
      (Spectrum.spectrum (sechPressure (planarWeight f))) (Ioo l r)) :
    ∀ a b : ℝ, ‖a • e 0 + b • e 1‖ = ‖a • f 0 + b • f 1‖ := by
  obtain ⟨hed,hem⟩ := planar_sechPressure_derivative e he₀ he₁ he
  obtain ⟨hfd,hfm⟩ := planar_sechPressure_derivative f hf₀ hf₁ hf
  have heE (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
      ∃ u, deriv (sechPressure (planarWeight e)) u = a := by
    obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle e he₀ he₁ he ha.1 ha.2).1
    exact ⟨u,hu⟩
  have hfE (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
      ∃ u, deriv (sechPressure (planarWeight f)) u = a := by
    obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle f hf₀ hf₁ hf ha.1 ha.2).1
    exact ⟨u,hu⟩
  obtain ⟨s,t,hst,hEq⟩ := Spectrum.pressure_eq_on_open_of_spectrum_eq
    hed hfd hem hfm heE hfE hl hr hlr hS
  let a := Real.exp s ^ 2
  let b := Real.exp t ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    exact pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hst) (Real.exp_pos _).le (by norm_num)
  obtain ⟨x₀,hxlo,hxhi⟩ := exists_between hab
  have hx₀ : x₀ ∈ Ioo a b := ⟨hxlo,hxhi⟩
  have hZ (x : ℝ) (hx : x ∈ Ioo a b) : J (profileDifference e f) x₀ 0 x = 0 := by
    let y := Real.sqrt x
    have hxpos := ha.trans hx.1
    have hy : 0 < y := Real.sqrt_pos.mpr hxpos
    have hys : y^2 = x := Real.sq_sqrt hxpos.le
    have hyI : Real.log y ∈ Ioo s t := by
      refine ⟨?_,?_⟩
      · rw [← Real.log_exp s]
        apply Real.log_lt_log (Real.exp_pos _)
        by_contra! hh
        have hsq := pow_le_pow_left₀ hy.le hh 2
        exact hx.1.not_ge (hys ▸ hsq)
      · rw [← Real.log_exp t]
        apply Real.log_lt_log hy
        by_contra! hh
        have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hh 2
        exact hx.2.not_ge (hys ▸ hsq)
    have h := planar_pressure_diff_eq_resolvent e f he hf x₀ hy
    rw [hEq hyI, sub_self, hys] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (div_ne_zero hy.ne' Real.pi_ne_zero)
  have hc : Continuous (profileDifference e f) :=
    (planar_logWeight_continuous e).sub (planar_logWeight_continuous f)
  have htend := profileDifference_tendsto e f he₀ he₁ hf₀ hf₁ he hf
  have hbe := signInvariant_normalized_planar_bounds he₀ he₁ he
  have hbf := signInvariant_normalized_planar_bounds hf₀ hf₁ hf
  have hB : ∀ t, |profileDifference e f t| ≤ Real.log 2 := normalized_logWeight_diff_bound
    (fun t => (hbe t).1) (fun t => (hbe t).2) (fun t => (hbf t).1) (fun t => (hbf t).2)
  have hh : ∀ t, profileDifference e f t = 0 :=
    even_stieltjes_profile_injective hc (fun t => by simp only [profileDifference,he,hf])
      htend hB ha hx₀ hZ
  have hW (t : ℝ) : planarWeight e t = planarWeight f t := by
    have hh' := congrArg Real.exp (sub_eq_zero.mp (hh t))
    rwa [Real.exp_log (norm_pos_iff.mpr (planar_slice_ne_zero e t)),
      Real.exp_log (norm_pos_iff.mpr (planar_slice_ne_zero f t))] at hh'
  intro c d
  by_cases h : c = 0
  · simp [h,norm_smul,he₁,hf₁]
  · have heq : c*(d/c) = d := by field_simp
    have he' : c • (e 0 + (d/c) • e 1) = c • e 0+d • e 1 := by rw [smul_add,smul_smul,heq]
    have hf' : c • (f 0 + (d/c) • f 1) = c • f 0+d • f 1 := by rw [smul_add,smul_smul,heq]
    rw [← he',← hf',norm_smul,norm_smul]
    exact congrArg (fun v : ℝ => ‖c‖*v) (hW (d/c))

end FHKL.MarkovV091.Spectral
