import FHKLCurvatureJensen

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- A single-atom right-slope law and the two affine asymptotes
force the actual profile to be the max-norm profile. -/
theorem profile_eq_max_zero_of_ae_atom {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hc : Continuous f)
    (hsec : ∀ {u v}, u ≤ v → 0 ≤ f v-f u ∧ f v-f u ≤ v-u)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto (fun u => f u-u) atTop (𝓝 0))
    {v : ℝ} (hν : ∀ᵐ w ∂(profileStieltjes hf hc).measure, w = v) :
    ∀ u, f u = max 0 u := by
  let p := profileStieltjes hf hc
  obtain ⟨hpb,hpt⟩ := profileSlope_endpoints hf hsec hbot htop
  have hpb' : Tendsto p atBot (𝓝 0) := hpb
  letI : IsProbabilityMeasure p.measure := p.isProbabilityMeasure hpb hpt
  have hp (u : ℝ) : profileSlope f u = if v ≤ u then 1 else 0 := by
    have hCn : 0 ≤ p u := Monotone.le_of_tendsto p.mono hpb' _
    have hP := p.measure_Iic hpb' u
    rw [sub_zero] at hP
    by_cases h : v ≤ u
    · have hM : p.measure (Iic u) = p.measure univ := by
        apply measure_congr
        filter_upwards [hν] with w hw
        rw [hw]
        change (v ≤ u) = True
        simp [h]
      rw [measure_univ,hP] at hM
      have ht := congrArg ENNReal.toReal hM
      simp [hCn] at ht
      simpa [h] using ht
    · have hM : p.measure (Iic u) = p.measure ∅ := by
        apply measure_congr
        filter_upwards [hν] with w hw
        rw [hw]
        change (v ≤ u) = False
        simp [h]
      rw [hP,measure_empty] at hM
      have ht := congrArg ENNReal.toReal hM
      simpa [h,hCn] using ht
  have hleft (u : ℝ) (hu : u < v) : f u = 0 := by
    have ht : Tendsto f atBot (𝓝 (f u)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot u] with x hx
      have h := profileSlope_secant hf hx
      rw [hp x,hp u,if_neg (hx.trans hu).not_ge,if_neg hu.not_ge,slope_def_field] at h
      have hZ := le_antisymm h.2 h.1
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hZ).resolve_right (sub_ne_zero.mpr hx.ne'))
    exact tendsto_nhds_unique ht hbot
  have hright (u : ℝ) (hu : v ≤ u) : f u-u = 0 := by
    have ht : Tendsto (fun t => f t-t) atTop (𝓝 (f u-u)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop u] with x hx
      have h := profileSlope_secant hf hx
      rw [hp u,hp x, if_pos hu, if_pos (hu.trans hx.le),slope_def_field] at h
      have hE := (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp (le_antisymm h.2 h.1)
      linarith
    exact tendsto_nhds_unique ht htop
  have hv : f v = 0 := by
    have h := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] v ≤ 𝓝 v)
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hleft x hx).symm
  have hv₀ : v = 0 := by linarith [hright v le_rfl]
  intro u
  by_cases hu : 0 ≤ u
  · rw [max_eq_right hu]
    linarith [hright u (by rwa [hv₀])]
  · rw [max_eq_left (le_of_not_ge hu)]
    exact hleft u (hv₀.symm ▸ lt_of_not_ge hu)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equality in the lower curvature comparison forces the max norm. -/
theorem planar_spectral_curvature_lower_rigid
    (e : Basis (Fin 2) ℝ E) (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hEq : Real.pi / Real.sin (Real.pi*a) =
      -deriv (deriv (Spectrum.spectrum (sechPressure (planarWeight e)))) a) :
    ∀ b c : ℝ, ‖b • e 0+c • e 1‖ = max |b| |c| := by
  obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle e hx hy he ha.1 ha.2).1
  let ν := (planarSlopeCDF e he).measure
  letI : IsProbabilityMeasure ν := planarSlopeCDF_probability e hx hy he
  let k := ∫ v : ℝ, sechKernel (u-v) ∂ν
  have hd := planar_spectrum_second_deriv e hx hy he ha hu
  have hpos : 0 < k := (planar_pressure_second_deriv e hx hy he u).2
  have hmean := (planar_first_deriv_CDF e hx hy he u).symm.trans hu
  have hsin : 0 < Real.sin (Real.pi*a) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos ha.1)
    ((mul_lt_mul_of_pos_left ha.2 Real.pi_pos).trans_eq (mul_one _))
  have hke : k = Real.sin (Real.pi*a)/Real.pi := by
    rw [hd.deriv,neg_neg] at hEq
    change Real.pi/Real.sin (Real.pi*a) = k⁻¹ at hEq
    have hh := congrArg Inv.inv hEq
    simpa only [inv_div,inv_inv] using hh.symm
  have hj := (sech_jensen (ν := ν) u).2
  rw [hmean] at hj
  obtain ⟨v,hv⟩ := hj hke
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hb := signInvariant_normalized_planar_bounds hx hy he
  obtain ⟨hbot,htop⟩ := normalized_logProfile_asymptotes
    (fun t => (hb t).1) (fun t => (hb t).2)
  have hlog := profile_eq_max_zero_of_ae_atom (logProfile_convex hp he)
    (logProfile_lipschitz hp he).continuous (logProfile_secant_bounds hp he) hbot htop hv
  have hW (t : ℝ) : planarWeight e t = max 1 |t| := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hs := hlog (Real.log (-t))
      have hne : 0 < -t := neg_pos.mpr ht
      change Real.log (planarWeight e (Real.exp (Real.log (-t)))) =
        max 0 (Real.log (-t)) at hs
      rw [Real.exp_log hne,he] at hs
      have hh := congrArg Real.exp hs
      simpa only [Real.exp_log (hp t), Monotone.map_max Real.exp_monotone,
        Real.exp_zero, Real.exp_log hne, abs_of_neg ht] using hh
    · simp [planarWeight,hx]
    · have hs := hlog (Real.log t)
      change Real.log (planarWeight e (Real.exp (Real.log t))) =
        max 0 (Real.log t) at hs
      rw [Real.exp_log ht] at hs
      have hh := congrArg Real.exp hs
      simpa only [Real.exp_log (hp t), Monotone.map_max Real.exp_monotone,
        Real.exp_zero, Real.exp_log ht, abs_of_pos ht] using hh
  intro b c
  by_cases h : b = 0
  · simp [h,norm_smul,hy]
  · have heq : b*(c/b) = c := by field_simp
    rw [← show b • (e 0+(c/b) • e 1) = b • e 0+c • e 1 by rw [smul_add,smul_smul,heq],
      norm_smul,Real.norm_eq_abs]
    change |b| * planarWeight e (c/b) = _
    rw [hW, mul_max_of_nonneg _ _ (abs_nonneg b),mul_one,abs_div,
      mul_div_cancel₀ _ (abs_ne_zero.mpr h)]

end FHKL.MarkovV091.Spectral
