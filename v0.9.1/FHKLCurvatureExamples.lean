import FHKLCurvatureComparison
import FHKLStieltjesMoments

open Module Set Filter MeasureTheory Complex Polynomial
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

def squareBasis : Basis (Fin 2) ℝ (ℝ × ℝ) := Basis.finTwoProd ℝ

theorem squareBasis_weight (t : ℝ) : planarWeight squareBasis t = max 1 |t| := by
  change ‖squareBasis 0+t • squareBasis 1‖ = _
  rw [show squareBasis 0 = (1,0) from Basis.finTwoProd_zero _,
    show squareBasis 1 = (0,1) from Basis.finTwoProd_one _]
  change max |1+t*0| |0+t*1| = _
  simp

def squarePressure : ℝ → ℝ := sechPressure (planarWeight squareBasis)

theorem square_profileSlope (u : ℝ) :
    profileSlope (logProfile (squareBasis 0) (squareBasis 1)) u =
      if 0 ≤ u then 1 else 0 := by
  have he : logProfile (squareBasis 0) (squareBasis 1) = fun u => max 0 u := by
    funext u
    change Real.log (planarWeight squareBasis (Real.exp u)) = _
    rw [squareBasis_weight,abs_of_pos (Real.exp_pos _)]
    rcases le_or_gt 0 u with h | h
    · rw [max_eq_right (Real.one_le_exp_iff.mpr h),Real.log_exp,max_eq_right h]
    · rw [max_eq_left (Real.exp_le_one_iff.mpr h.le),Real.log_one,max_eq_left h.le]
  rw [he,profileSlope]
  split_ifs with h
  · have hh := (hasDerivAt_id u).hasDerivWithinAt (s := Ioi u)
    have heq : (fun t : ℝ => max 0 t) =ᶠ[𝓝[Ioi u] u] id := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact max_eq_right (h.trans (show u < t from ht).le)
    have hD := hh.congr_of_eventuallyEq heq (max_eq_right h)
    exact hD.derivWithin (uniqueDiffWithinAt_Ioi _)
  · have heq : (fun t : ℝ => max 0 t) =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [eventually_lt_nhds (lt_of_not_ge h)] with t ht
      exact max_eq_left ht.le
    exact ((hasDerivAt_const u 0).congr_of_eventuallyEq heq).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ioi _)

theorem squarePressure_first_deriv : deriv squarePressure = sechCDF := by
  have he (t : ℝ) : planarWeight squareBasis (-t) = planarWeight squareBasis t := by
    rw [squareBasis_weight,squareBasis_weight,abs_neg]
  funext u
  unfold squarePressure
  rw [planar_deriv_eq_shifted_slope squareBasis he]
  have hg : (fun t : ℝ => sechKernel (u-t)*profileSlope (logProfile (squareBasis 0) (squareBasis 1)) t)
      = (Ici (0:ℝ)).indicator (fun t => sechKernel (u-t)) := by
    funext t
    rw [square_profileSlope]
    by_cases h : 0 ≤ t <;> simp [h]
  rw [hg,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  let F (t : ℝ) := -sechCDF (u-t)
  have hD (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivAt F (sechKernel (u-t)) t := by
    have h' := ((sechCDF_hasDerivAt (u-t)).comp t ((hasDerivAt_id t).const_sub u)).neg
    simpa only [F,mul_neg_one,neg_neg] using h'
  have hT : Tendsto F atTop (𝓝 0) := by
    have hq : Tendsto (fun t : ℝ => u-t) atTop atBot := by
      simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_left _ u tendsto_neg_atTop_atBot
    have h := (Real.continuous_arctan.continuousAt (x := (0:ℝ))).tendsto.comp
      (Real.tendsto_exp_atBot.comp hq)
    have h' := (h.const_mul (2/Real.pi)).neg
    simpa only [F,sechCDF,Function.comp_apply,Real.arctan_zero,mul_zero,neg_zero] using h'
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hD
    (sechKernel_shift_integrable u).integrableOn hT
  simpa [F] using h

theorem square_curvature (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    spectralCurvature squarePressure a = Real.pi / Real.sin (Real.pi*a) := by
  have hsq (t : ℝ) : planarWeight squareBasis (-t) = planarWeight squareBasis t := by
    rw [squareBasis_weight,squareBasis_weight,abs_neg]
  have h₀ : ‖squareBasis 0‖ = 1 := by simpa [planarWeight] using squareBasis_weight 0
  have h₁ : ‖squareBasis 1‖ = 1 := by simp [squareBasis,Prod.norm_def]
  obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle squareBasis h₀ h₁ hsq ha.1 ha.2).1
  have hu' : deriv squarePressure u = a := hu
  have hP : Differentiable ℝ squarePressure :=
    (planar_sechPressure_derivative squareBasis h₀ h₁ hsq).1
  have hex (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : ∃ u, deriv squarePressure u = a := by
    obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle squareBasis h₀ h₁ hsq ha.1 ha.2).1
    exact ⟨u,hu⟩
  have hd : HasDerivAt (deriv squarePressure) (sechKernel u) u := by
    rw [squarePressure_first_deriv]
    exact sechCDF_hasDerivAt _
  have hs := hasDerivAt_deriv_spectrum hP
    (show StrictMono (deriv squarePressure) by rw [squarePressure_first_deriv]; exact sechCDF_strictMono)
    hex ha hu' hd (sechKernel_positive _).ne'
  rw [squarePressure_first_deriv] at hu'
  rw [spectralCurvature,hs.deriv,neg_neg,sechKernel_eq_sin_CDF,hu',inv_div]

def euclideanPressure : ℝ → ℝ := sechPressure (fun t : ℝ => Real.sqrt (1+t^2))

theorem euclideanPressure_formula (u : ℝ) :
    euclideanPressure u = Real.log (1+Real.exp u) := by
  let q : ℂ[X] := X + C I
  let r := Real.exp u
  have hr : 0 < r := Real.exp_pos _
  have hq (z : ℂ) (hz : 0 ≤ z.im) : q.eval z ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp [q,Complex.add_im] at hh
    linarith
  obtain ⟨hI,h⟩ := FHKL.Completion.polynomial_log_eq_poisson_of_upperHalfPlane_zeroFree q 0 r hr hq
  have he (t : ℝ) : ‖q.eval (t:ℂ)‖ = Real.sqrt (1+t^2) := by
    rw [Complex.norm_def]
    congr 1
    simp [q,Complex.normSq_apply,Complex.add_re,Complex.add_im,pow_two,add_comm]
  simp only [he] at h hI
  have hs : ‖q.eval (FHKL.Completion.upperPoint 0 r)‖ = 1+r := by
    have hh : q.eval (FHKL.Completion.upperPoint 0 r) = (r+1:ℝ)*I := by
      simp only [FHKL.Completion.upperPoint, ofReal_zero,zero_add,q,eval_add,eval_X,eval_C,ofReal_add,ofReal_one]
      ring
    rw [hh,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity),add_comm]
  rw [hs] at h
  have hEven (t : ℝ) : Real.log (Real.sqrt (1+(-t)^2)) =
      Real.log (Real.sqrt (1+t^2)) := by rw [neg_sq]
  exact ((even_poisson_eq_sech_integral _ hEven u hI).2).symm.trans h.symm

theorem logistic_hasDerivAt (u : ℝ) :
    HasDerivAt logistic (Real.exp u/(1+Real.exp u)^2) u := by
  have hh := (Real.hasDerivAt_exp u).div ((Real.hasDerivAt_exp u).const_add 1)
    (show 1+Real.exp u ≠ 0 by positivity)
  convert hh using 1
  ring

theorem logistic_strictMono : StrictMono logistic := by
  intro u v huv
  unfold logistic
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [Real.exp_lt_exp.mpr huv]

theorem logistic_surj_Ioo (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) : ∃ u, logistic u = a := by
  refine ⟨Real.log (a/(1-a)),?_⟩
  have h : 0 < a/(1-a) := div_pos ha.1 (sub_pos.mpr ha.2)
  rw [logistic,Real.exp_log h]
  have hp : (1:ℝ) - a ≠ 0 := (sub_pos.mpr ha.2).ne'
  have hq : 1+a/(1-a) ≠ 0 := by positivity
  field_simp
  ring

theorem euclidean_curvature_half : spectralCurvature euclideanPressure (1/2) = 4 := by
  have hP : euclideanPressure = fun u => Real.log (1+Real.exp u) :=
    funext euclideanPressure_formula
  have hD (u : ℝ) : HasDerivAt euclideanPressure (logistic u) u := by
    simpa only [hP,sub_zero] using log_diamond_hasDerivAt 0 u
  have he : deriv euclideanPressure = logistic := funext (fun u => (hD u).deriv)
  have hex : ∀ a ∈ Ioo (0:ℝ) 1, ∃ u, deriv euclideanPressure u = a := by
    rw [he]
    exact logistic_surj_Ioo
  have hh : deriv euclideanPressure 0 = 1/2 := by rw [he,logistic,Real.exp_zero]; norm_num
  have h₄ : HasDerivAt (deriv euclideanPressure) (1/4) 0 := by
    rw [he]
    simpa only [Real.exp_zero, one_add_one_eq_two, show (2:ℝ)^2=4 by norm_num] using logistic_hasDerivAt 0
  have h := hasDerivAt_deriv_spectrum (fun u => (hD u).differentiableAt)
    (show StrictMono (deriv euclideanPressure) by rw [he]; exact logistic_strictMono)
    hex (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num) hh h₄ (by norm_num)
  rw [spectralCurvature,h.deriv,neg_neg]
  norm_num


theorem logistic_neg (u : ℝ) : logistic (-u) = 1-logistic u := by
  unfold logistic
  rw [Real.exp_neg]
  have ha : 1+Real.exp u ≠ 0 := by positivity
  have hb : 1+(Real.exp u)⁻¹ ≠ 0 := by positivity
  field_simp [Real.exp_ne_zero,ha,hb]
  ring

theorem diamondPressure_deriv_zero : deriv diamondPressure 0 = 1/2 := by
  rw [← sub_zero (0:ℝ), diamond_slope_shifted 0 0]
  simp only [sub_zero,zero_sub,sechKernel_even]
  have he := integral_neg_eq_self (fun a : ℝ => sechKernel a*logistic a) volume
  simp only [sechKernel_even,logistic_neg,mul_sub,mul_one] at he
  have hi : Integrable (fun a : ℝ => sechKernel a*logistic a) := by
    have h := shiftedKernel_mul_integrable logistic_continuous.measurable (M := 1)
      (fun t => by rw [abs_of_pos (logistic_mem_Ioo t).1]; exact (logistic_mem_Ioo t).2.le) 0
    simpa only [zero_sub,sechKernel_even] using h
  rw [integral_sub sechKernel_integrable_mass.1 hi,sechKernel_integrable_mass.2] at he
  linarith

theorem diamondPressure_second_deriv (u : ℝ) :
    HasDerivAt (deriv diamondPressure)
      (∫ a : ℝ, sechKernel a*(Real.exp (u+a)/(1+Real.exp (u+a))^2)) u := by
  have he : deriv diamondPressure = fun u =>
      ∫ a : ℝ, sechKernel a*logistic (u+a) := by
    funext u
    simpa only [sub_zero,shiftedKernel_eq_original] using diamond_slope_shifted 0 u
  rw [he]
  have hc : Continuous (fun t : ℝ => Real.exp t/(1+Real.exp t)^2) :=
    Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
      (fun _ => by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u a : ℝ => sechKernel a * logistic (u+a))
    (F' := fun u a : ℝ => sechKernel a*(Real.exp (u+a)/(1+Real.exp (u+a))^2))
    (bound := sechKernel) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun v => (sechKernel_continuous.mul
      (logistic_continuous.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    ?_ (sechKernel_continuous.mul (hc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    ?_ sechKernel_integrable_mass.1 ?_).2
  · apply sechKernel_integrable_mass.1.mono'
      (sechKernel_continuous.mul (logistic_continuous.comp
        (continuous_const.add continuous_id))).aestronglyMeasurable
    filter_upwards with t
    change ‖sechKernel t*logistic (u+t)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (sechKernel_positive _),abs_of_pos (logistic_mem_Ioo _).1]
    exact mul_le_of_le_one_right (sechKernel_positive _).le (logistic_mem_Ioo _).2.le
  · filter_upwards with t
    intro v hv
    have h : Real.exp (v+t)/(1+Real.exp (v+t))^2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.exp_pos (v+t)]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sechKernel_positive t).le
      (show 0 ≤ Real.exp (v+t)/(1+Real.exp (v+t))^2 by positivity))]
    exact mul_le_of_le_one_right (sechKernel_positive _).le h
  · filter_upwards with t
    intro v hv
    have hh := ((logistic_hasDerivAt (v+t)).comp v ((hasDerivAt_id v).add_const t)).const_mul (sechKernel t)
    simpa only [mul_one,Function.comp_apply,id_eq] using hh

private theorem inv_one_add_abs_sq_integral :
    Integrable (fun t : ℝ => (1+|t|) ^ (-2 : ℤ)) ∧
      (∫ t : ℝ, (1+|t|) ^ (-2 : ℤ)) = 2 := by
  let F (t : ℝ) := -(1+t)⁻¹
  have hD (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : HasDerivAt F ((1+t) ^ (-2 : ℤ)) t := by
    have hh : (1+t:ℝ) ≠ 0 := by have hh : 0 ≤ t := ht; positivity
    have h := (((hasDerivAt_id t).const_add 1).inv (by simpa [add_comm] using hh)).neg
    convert h using 1
    simp [add_comm,zpow_neg,zpow_ofNat]
    ring
  have hT : Tendsto F atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa only [F,neg_zero,Function.comp_apply] using (tendsto_inv_atTop_zero.comp hh).neg
  have hI := integrableOn_Ioi_deriv_of_nonneg' hD (fun t ht => by positivity) hT
  have hJ := integral_Ioi_of_hasDerivAt_of_tendsto' hD hI hT
  rw [show (0:ℝ)-F 0 = 1 by simp [F]] at hJ
  have hI' : Integrable (fun t : ℝ => (1+|t|) ^ (-2 : ℤ)) := by
    have hc : Continuous (fun t : ℝ => (1+|t|) ^ (-2 : ℤ)) := by
      simp only [zpow_neg,zpow_ofNat]
      exact ((continuous_const.add continuous_id.abs).pow 2).inv₀ (fun t => by positivity)
    apply (resolvent_integrable zero_lt_one).mono' hc.aestronglyMeasurable
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),zpow_neg,zpow_ofNat,resolvent]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_abs t, abs_nonneg t]
  exact ⟨hI',by simpa only [hJ,mul_one] using
    (integral_comp_abs (f := fun t : ℝ => (1+t) ^ (-2 : ℤ)))⟩

theorem diamond_curvature_integral :
    (∫ a : ℝ, sechKernel a*(Real.exp a/(1+Real.exp a)^2)) = 1/2-1/Real.pi := by
  let f (t : ℝ) := |t|/(1+|t|)^2
  have hC (t : ℝ) : FHKL.Completion.kernel 0 1 t * f t =
      (1/2:ℝ)*(resolvent 1 t-(1+|t|) ^ (-2 : ℤ)) := by
    unfold FHKL.Completion.kernel f resolvent
    rw [sub_zero,one_pow,zpow_neg,zpow_ofNat,← sq_abs t]
    have h1 : 1+|t| ≠ 0 := by positivity
    have h2 : 1+|t|^2 ≠ 0 := by positivity
    field_simp
    ring
  have hI : Integrable (fun t : ℝ => FHKL.Completion.kernel 0 1 t*f t) := by
    simpa only [hC] using ((resolvent_integrable zero_lt_one).sub inv_one_add_abs_sq_integral.1).const_mul (1/2:ℝ)
  have hEven (t : ℝ) : f (-t) = f t := by simp [f]
  have h' := (even_poisson_eq_sech_integral f hEven 0 (by simpa only [Real.exp_zero] using hI)).2
  simp only [Real.exp_zero] at h'
  have he (t : ℝ) : f (Real.exp t) = Real.exp t/(1+Real.exp t)^2 := by
    simp only [f,abs_of_pos (Real.exp_pos _)]
  simp only [he,zero_add] at h'
  rw [← h']
  simp only [hC,integral_const_mul,integral_sub (resolvent_integrable zero_lt_one) inv_one_add_abs_sq_integral.1,
    inv_one_add_abs_sq_integral.2]
  have hk : (∫ t : ℝ, resolvent 1 t) = Real.pi := by
    simpa only [FHKL.Completion.kernel,resolvent,sub_zero,one_pow,one_div,add_comm (1:ℝ)] using
      (FHKL.Completion.integrable_kernel_and_mass 0 1 zero_lt_one).2
  rw [hk]
  field_simp [Real.pi_ne_zero]

theorem diamond_curvature_half :
    spectralCurvature diamondPressure (1/2) = (1/2-1/Real.pi)⁻¹ := by
  have hD := diamondPressure_second_deriv 0
  simp only [zero_add,diamond_curvature_integral] at hD
  have hd : Differentiable ℝ diamondPressure :=
    (planar_sechPressure_derivative diamondBasis diamondBasis_norm_zero diamondBasis_norm_one diamondBasis_even).1
  have hm : StrictMono (deriv diamondPressure) :=
    (planar_sechPressure_derivative diamondBasis diamondBasis_norm_zero diamondBasis_norm_one diamondBasis_even).2
  have hp : (1/2-1/Real.pi:ℝ) ≠ 0 := by
    have hh := Real.pi_gt_three
    intro hz
    field_simp at hz
    linarith
  have h := hasDerivAt_deriv_spectrum hd hm diamond_sech_gradient_exists
    (show (1/2:ℝ) ∈ Ioo 0 1 by norm_num) diamondPressure_deriv_zero hD hp
  rw [spectralCurvature,h.deriv,neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sharp curvature comparison for the actual directional order spectrum:
both sharp inequalities, both equality cases, and all three half-order values. -/
theorem paper_spectral_curvature
    (e : Basis (Fin 2) ℝ E) (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    let K := spectralCurvature (sechPressure (planarWeight e)) a
    spectralCurvature squarePressure a = Real.pi / Real.sin (Real.pi*a) ∧
    spectralCurvature squarePressure a ≤ K ∧ K ≤ spectralCurvature diamondPressure a ∧
    (spectralCurvature squarePressure a = K → ∀ b c : ℝ, ‖b • e 0+c • e 1‖ = max |b| |c|) ∧
    (K = spectralCurvature diamondPressure a → ∀ b c : ℝ, ‖b • e 0+c • e 1‖ = |b|+|c|) ∧
    spectralCurvature squarePressure (1/2) = Real.pi ∧
    spectralCurvature euclideanPressure (1/2) = 4 ∧
    spectralCurvature diamondPressure (1/2) = (1/2-1/Real.pi)⁻¹ := by
  have hsq := square_curvature a ha
  obtain ⟨hu,hur⟩ := planar_spectral_curvature_upper e hx hy he ha
  refine ⟨hsq,?_ ,hu,?_,hur,?_,euclidean_curvature_half,diamond_curvature_half⟩
  · rw [hsq]
    exact planar_spectral_curvature_lower e hx hy he ha
  · rw [hsq]
    exact planar_spectral_curvature_lower_rigid e hx hy he ha
  · rw [square_curvature _ (by norm_num),show Real.pi * (1/2) = Real.pi/2 by ring,
      Real.sin_pi_div_two, div_one]

end FHKL.MarkovV091.Spectral
