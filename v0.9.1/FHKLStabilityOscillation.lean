import FHKLStabilityGaussianHide
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1650000
namespace FHKL.MarkovV091.Spectral

def stabilityOscillation (l u : ℝ) : ℝ :=
  l⁻¹*(sincWindow (l*u)*Real.cos (5*l*u))*Real.exp (-u^2)

theorem stabilityOscillation_zero {l : ℝ} :
    stabilityOscillation l 0 = l⁻¹ := by
  simp [stabilityOscillation,sincWindow]

private theorem boxFour_mass : boxFour.real univ = 16 := by
  have h := modulatedSincWindow_frequency 1 0
  simp only [mul_zero,Real.cos_zero,sincWindow,Real.sinc_zero,one_pow,one_mul,integral_const,smul_eq_mul,mul_one] at h
  linarith only [h]

theorem stabilityOscillation_hidden :
    ∃ C : ℝ, 0 < C ∧ ∀ l ≥ 1, ∀ x : ℝ,
        |stabilityConv sechKernel (stabilityOscillation l) x| ≤ C*l⁻¹*Real.exp (-l/32) := by
  obtain ⟨C,hC,hPacket⟩ := gauss_packet_hidden
  refine ⟨C,hC,?_⟩
  intro l hl x
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let F (u : ℝ) (p : BoxFour) :=
    sechKernel u*(Real.exp (-(x-u)^2)*Real.cos ((l*(5+freq₄ p))*(x-u)))
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    have hF : Continuous (fun p : ℝ×BoxFour => l*(5+freq₄ p.2)) :=
      continuous_const.mul (continuous_const.add (freq₄_cont.comp continuous_snd))
    exact (sechKernel_continuous.comp continuous_fst).mul
      ((Real.continuous_exp.comp ((continuous_const.sub continuous_fst).pow 2).neg).mul
        (Real.continuous_cos.comp (hF.mul (continuous_const.sub continuous_fst))))
  have hI : Integrable (Function.uncurry F) (volume.prod boxFour) := by
    apply (sechKernel_integrable_mass.1.mul_prod (integrable_const (1:ℝ))).mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    rintro ⟨u,p⟩
    change ‖sechKernel u*(Real.exp (-(x-u)^2)*Real.cos ((l*(5+freq₄ p))*(x-u)))‖ ≤ sechKernel u*1
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (sechKernel_positive u),
      abs_of_pos (Real.exp_pos _),mul_one]
    apply mul_le_of_le_one_right (sechKernel_positive u).le
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hPre (u : ℝ) : sechKernel u*stabilityOscillation l (x-u) =
      (l⁻¹/16)*(∫ p, F u p ∂boxFour) := by
    unfold stabilityOscillation
    rw [modulatedSincWindow_frequency]
    unfold F
    simp_rw [← mul_assoc,integral_const_mul]
    ring
  have hPost (p : BoxFour) : |∫ u, F u p| ≤ C*Real.exp (-l/32) := by
    change |stabilityConv sechKernel (fun y => Real.exp (-y^2)*Real.cos ((l*(5+freq₄ p))*y)) x| ≤ _
    apply hPacket hl _ x
    have hv := (abs_le.mp (freq₄_bound p)).1
    rw [abs_of_nonneg (show 0 ≤ l*(5+freq₄ p) by nlinarith only [mul_nonneg (sub_nonneg.mpr hv) hl₀.le,hl₀])]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) hl₀.le]
  unfold stabilityConv
  simp_rw [hPre,integral_const_mul,integral_integral_swap hI]
  rw [abs_mul,abs_of_pos (show 0 < l⁻¹/16 by positivity),← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (μ:=boxFour) (integrable_const (C*Real.exp (-l/32)))
    (Eventually.of_forall (fun p => by rw [Real.norm_eq_abs]; exact hPost p))
  rw [integral_const,smul_eq_mul,boxFour_mass] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l⁻¹/16)).trans_eq (by ring)

end FHKL.MarkovV091.Spectral
