import FHKLStabilityDeconvExact
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds

open Complex Set Filter MeasureTheory
noncomputable section
set_option maxHeartbeats 2300000
namespace FHKL.MarkovV091.Spectral

private def gaussRaw (v : ℝ) := Real.exp (-(1/4:ℝ)*v^2)
private def gaussMass : ℝ := ∫ v, gaussRaw v
private def gaussDensity (v : ℝ) := gaussMass⁻¹*gaussRaw v
private theorem gaussRaw_int : Integrable gaussRaw := integrable_exp_neg_mul_sq (by norm_num)
private theorem gaussMass_pos : 0 < gaussMass := by
  unfold gaussMass gaussRaw
  rw [integral_gaussian]
  positivity
private theorem gaussDensity_int : Integrable gaussDensity := gaussRaw_int.const_mul _
private theorem gaussDensity_mass : (∫ v, gaussDensity v) = 1 := by
  unfold gaussDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ gaussMass_pos.ne'

private theorem gaussian_frequency_mix (ω x : ℝ) :
    (∫ v, gaussDensity v * Real.cos ((ω+v)*x)) =
      Real.exp (-x^2)*Real.cos (ω*x) := by
  let φ (y v : ℝ) : ℂ := Complex.exp (I*(y:ℂ)*(v:ℂ))*
    Complex.exp (-(1/4:ℂ)*(v:ℂ)^2)
  have h₁ (u : ℝ) : (∫ v, φ u v) =
      ((Real.pi:ℂ)/(1/4))^(1/2:ℂ)*Complex.exp (-((u:ℝ):ℂ)^2) := by
    have h := fourierIntegral_gaussian (b:=(1/4:ℂ)) (by norm_num [div_re]) (u:ℂ)
    change (∫ v, φ u v) = _ at h
    rw [show (4:ℂ)*(1/4)=1 by norm_num,div_one] at h
    exact h
  have h₀ : ((Real.pi:ℂ)/(1/4))^(1/2:ℂ) = ((gaussMass:ℝ):ℂ) := by
    have h := h₁ 0
    have hh (v : ℝ) : φ 0 v = (gaussRaw v:ℂ) := by
      unfold φ gaussRaw
      rw [Complex.ofReal_exp]
      push_cast
      simp
    simp_rw [hh] at h
    have hcast : (∫ v, (gaussRaw v:ℂ)) = (gaussMass:ℂ) :=
      Complex.ofRealCLM.integral_comp_comm gaussRaw_int
    rw [hcast] at h
    simp only [gaussMass,Complex.ofReal_zero,zero_pow (by decide : (2:ℕ)≠0),neg_zero,
      Complex.exp_zero,mul_one] at h
    exact h.symm
  have hφ : (∫ v, φ x v) = (gaussMass:ℂ)*Real.exp (-x^2) := by
    rw [h₁,h₀,Complex.ofReal_exp]
    push_cast
    rfl
  let F (v : ℝ) := (gaussDensity v:ℂ)*Complex.exp ((((ω+v)*x:ℝ):ℂ)*I)
  have hF (v : ℝ) : F v =
      ((gaussMass⁻¹:ℝ):ℂ)*Complex.exp (((ω*x:ℝ):ℂ)*I)*φ x v := by
    unfold F gaussDensity gaussRaw φ
    rw [Complex.ofReal_mul,Complex.ofReal_exp]
    have hh : (((ω+v)*x:ℝ):ℂ)*I = ((ω*x:ℝ):ℂ)*I+I*(x:ℂ)*(v:ℂ) := by push_cast; ring
    rw [hh,Complex.exp_add]
    push_cast
    ring
  have hc : Continuous F := by unfold F gaussDensity gaussRaw; fun_prop
  have hi : Integrable F := by
    apply gaussDensity_int.mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    intro v
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ gaussDensity v from mul_nonneg (inv_nonneg.mpr gaussMass_pos.le) (Real.exp_nonneg _)),
      Complex.norm_exp]
    simp [Complex.mul_re]
  have hRe := Complex.reCLM.integral_comp_comm hi
  change (∫ v, (F v).re) = (∫ v, F v).re at hRe
  have hFRe (v : ℝ) : (F v).re = gaussDensity v*Real.cos ((ω+v)*x) := by
    unfold F
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]
  simp_rw [hFRe] at hRe
  rw [hRe]
  simp_rw [hF,integral_const_mul,hφ]
  have hM : ((gaussMass⁻¹:ℝ):ℂ)*Complex.exp (((ω*x:ℝ):ℂ)*I)*
      ((gaussMass:ℂ)*Real.exp (-x^2)) = (Real.exp (-x^2):ℂ)*Complex.exp (((ω*x:ℝ):ℂ)*I) := by
    rw [Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr gaussMass_pos.ne']
  rw [hM]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]

private theorem gauss_packet_smoothing (ω x : ℝ) :
    stabilityConv sechKernel (fun y => Real.exp (-y^2)*Real.cos (ω*y)) x =
      ∫ v, gaussDensity v*((Real.cosh (Real.pi*(ω+v)/2))⁻¹*Real.cos ((ω+v)*x)) := by
  let F (u v : ℝ) := (sechKernel u)*(gaussDensity v*Real.cos ((ω+v)*(x-u)))
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F gaussDensity gaussRaw
    exact (sechKernel_continuous.comp continuous_fst).mul (by fun_prop)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (sechKernel_integrable_mass.1.mul_prod gaussDensity_int).mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    rintro ⟨u,v⟩
    change ‖sechKernel u*(gaussDensity v*Real.cos ((ω+v)*(x-u)))‖ ≤ sechKernel u*gaussDensity v
    have hD : 0 ≤ gaussDensity v := mul_nonneg (inv_nonneg.mpr gaussMass_pos.le) (Real.exp_nonneg _)
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (sechKernel_positive u),abs_of_nonneg hD]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hD (Real.abs_cos_le_one _)) (sechKernel_positive u).le
  have hPre (u : ℝ) : sechKernel u * (Real.exp (-(x-u)^2)*Real.cos (ω*(x-u))) = ∫ v, F u v := by
    unfold F
    rw [integral_const_mul,gaussian_frequency_mix]
  have hPost (v : ℝ) : (∫ u, F u v) =
      gaussDensity v*((Real.cosh (Real.pi*(ω+v)/2))⁻¹*Real.cos ((ω+v)*x)) := by
    have hP (u : ℝ) : F u v = gaussDensity v*(sechKernel u*Real.cos ((ω+v)*(x-u))) := by unfold F; ring
    simp_rw [hP,integral_const_mul,cosine_sech_integral]
  unfold stabilityConv
  simp_rw [hPre,integral_integral_swap hi,hPost]

private theorem inv_cosh_le (v : ℝ) : (Real.cosh v)⁻¹ ≤ 2*Real.exp (-|v|) := by
  have h : (1/2:ℝ)*Real.exp |v| ≤ Real.cosh v := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 v with hv|hv
    · rw [abs_of_nonneg hv]; linarith only [Real.exp_pos (-v)]
    · rw [abs_of_neg hv]; linarith only [Real.exp_pos v]
  have h' := inv_anti₀ (mul_pos (by norm_num : (0:ℝ)<1/2) (Real.exp_pos _)) h
  rw [mul_inv_rev,← Real.exp_neg,show (1/2:ℝ)⁻¹=2 by norm_num,mul_comm] at h'
  exact h'

/-- A shifted Gaussian-modulated cosine is exponentially hidden by the sech
kernel, uniformly in the output coordinate and the sufficiently high carrier. -/
theorem gauss_packet_hidden :
    ∃ C : ℝ, 0 < C ∧ ∀ {l ω : ℝ}, 1 ≤ l → l ≤ |ω| → ∀ x : ℝ,
      |stabilityConv sechKernel (fun y => Real.exp (-y^2)*Real.cos (ω*y)) x| ≤
        C*Real.exp (-l/32) := by
  let Q (v : ℝ) := gaussMass⁻¹*Real.exp (-(1/8:ℝ)*v^2)
  have hQ : Integrable Q := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/8)).const_mul _
  have hQ₀ (v : ℝ) : 0 ≤ Q v := by unfold Q; exact mul_nonneg (inv_nonneg.mpr gaussMass_pos.le) (Real.exp_nonneg _)
  have hQi : 0 ≤ (∫ v : ℝ, Q v) := integral_nonneg hQ₀
  refine ⟨2+(∫ v, Q v),by linarith only [hQi],?_⟩
  intro l ω hl hω x
  rw [gauss_packet_smoothing,← Real.norm_eq_abs]
  let M (v : ℝ) := (2*Real.exp (-l/32))*gaussDensity v+Real.exp (-l/32)*Q v
  have hM : Integrable M := (gaussDensity_int.const_mul _).add (hQ.const_mul _)
  have hm := norm_integral_le_of_norm_le hM (f:=fun v => gaussDensity v*((Real.cosh (Real.pi*(ω+v)/2))⁻¹*
      Real.cos ((ω+v)*x))) ?_
  · refine hm.trans_eq ?_
    unfold M
    rw [integral_add (gaussDensity_int.const_mul _) (hQ.const_mul _),integral_const_mul,
      integral_const_mul,gaussDensity_mass, mul_one]
    ring
  · apply Eventually.of_forall
    intro v
    have hD : 0 ≤ gaussDensity v := mul_nonneg (inv_nonneg.mpr gaussMass_pos.le) (Real.exp_nonneg _)
    have hC : 0 < Real.cosh (Real.pi*(ω+v)/2) := Real.cosh_pos _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hD,abs_of_pos (inv_pos.mpr hC)]
    have hh := mul_le_of_le_one_right (inv_nonneg.mpr hC.le) (Real.abs_cos_le_one ((ω+v)*x))
    refine (mul_le_mul_of_nonneg_left hh hD).trans ?_
    by_cases hv : |v| ≤ l/2
    · have hωv : l/2 ≤ |ω+v| := by
        have htr := abs_add_le (ω+v) (-v)
        rw [add_neg_cancel_right,abs_neg] at htr
        linarith only [htr,hω,hv]
      have hc₁ : (Real.cosh (Real.pi*(ω+v)/2))⁻¹ ≤ 2*Real.exp (-l/32) := by
        refine (inv_cosh_le _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_pos Real.pi_pos]
        have hp := mul_le_mul_of_nonneg_left hωv Real.pi_pos.le
        nlinarith only [hp,Real.pi_gt_three,mul_nonneg (show 0 ≤ Real.pi-3 by linarith only [Real.pi_gt_three]) (show 0 ≤ l by linarith)]
      unfold M
      exact (mul_le_mul_of_nonneg_left hc₁ hD).trans
        (by rw [mul_comm (gaussDensity v)]; exact le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (hQ₀ v)))
    · have hc₁ : (Real.cosh (Real.pi*(ω+v)/2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
      refine (mul_le_of_le_one_right hD hc₁).trans ?_
      have hv₂ : l/32 ≤ v^2/8 := by
        have hv' : l/2 ≤ |v| := le_of_lt (lt_of_not_ge hv)
        have hs := pow_le_pow_left₀ (show 0 ≤ l/2 by positivity) hv' 2
        rw [sq_abs] at hs
        nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ l by linarith)]
      have hSmall : gaussDensity v ≤ Real.exp (-l/32)*Q v := by
        unfold gaussDensity Q gaussRaw
        rw [mul_left_comm,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr gaussMass_pos.le)
        linarith only [hv₂]
      exact hSmall.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) hD))

end FHKL.MarkovV091.Spectral
