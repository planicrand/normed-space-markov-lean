import FHKLSechDistribution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Complex MeasureTheory Set
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Unnormalized-frequency convention, as in the manuscript. -/
def sechAngularTransform (ξ : ℝ) : ℂ :=
  ∫ u : ℝ, (sechKernel u : ℂ) * Complex.exp (-I*(ξ:ℂ)*(u:ℂ))

private def betaParam (ξ : ℝ) : ℂ := (1-I*(ξ:ℂ))/2
private def invUnitLog (t : ℝ) : ℝ := Real.log (t/(1-t))/2

private theorem invUnitLog_hasDeriv {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt invUnitLog (1/(2*t*(1-t))) t := by
  have h1 : 0 < 1-t := sub_pos.mpr ht.2
  have ht0 : 0 < t := ht.1
  have h' := (((hasDerivAt_id t).div ((hasDerivAt_id t).const_sub 1) h1.ne').log
    (div_ne_zero ht0.ne' h1.ne')).div_const 2
  convert h' using 1
  simp only [Pi.div_apply,id_eq,one_mul,mul_neg_one,sub_neg_eq_add]
  field_simp
  ring

private theorem invUnitLog_image : invUnitLog '' Ioo (0:ℝ) 1 = (univ : Set ℝ) := by
  apply Set.eq_univ_iff_forall.mpr
  intro u
  let v := Real.exp (2*u)
  have hv : 0 < v := Real.exp_pos _
  refine ⟨v/(1+v),⟨div_pos hv (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩,?_⟩
  have hp : 1+v ≠ 0 := by positivity
  have he : (v/(1+v))/(1-v/(1+v)) = v := by
    field_simp [hp]
    ring
  rw [invUnitLog,he,show v = Real.exp (2*u) from rfl,Real.log_exp]
  ring

private theorem invUnitLog_injOn : InjOn invUnitLog (Ioo (0:ℝ) 1) := by
  intro x hx y hy h
  have hx₀ : 0 < x := hx.1
  have hy₀ : 0 < y := hy.1
  have hx₁ : 0 < 1-x := sub_pos.mpr hx.2
  have hy₁ : 0 < 1-y := sub_pos.mpr hy.2
  have h' : Real.log (x/(1-x)) = Real.log (y/(1-y)) := by
    unfold invUnitLog at h
    linarith
  have he := Real.log_injOn_pos (div_pos hx₀ hx₁) (div_pos hy₀ hy₁) h'
  linarith [(div_eq_div_iff hx₁.ne' hy₁.ne').mp he]

private theorem sech_beta_point (ξ : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ((abs (1/(2*t*(1-t)) : ℝ) : ℝ) : ℂ) *
      ((sechKernel (invUnitLog t) : ℂ) * Complex.exp (-I*(ξ:ℂ)*(invUnitLog t:ℂ))) =
      (Real.pi : ℂ)⁻¹ *
        ((t:ℂ) ^ (betaParam ξ - 1) * (1-(t:ℂ)) ^ ((1-betaParam ξ)-1)) := by
  let u := invUnitLog t
  have ht₀ : 0 < t := ht.1
  have ht₁ : 0 < 1-t := sub_pos.mpr ht.2
  have htt : 0 < t/(1-t) := div_pos ht₀ ht₁
  have hden : 1-(t:ℂ) = ((1-t:ℝ):ℂ) := by push_cast; rfl
  have hE : Real.exp u ^ 2 = t/(1-t) := by
    rw [← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    have hu : (2:ℝ)*u = Real.log (t/(1-t)) := by unfold u invUnitLog; ring
    rw [hu,Real.exp_log htt]
  have hK : sechKernel u = 2 * Real.exp u * (1-t)/Real.pi := by
    unfold sechKernel
    rw [Real.cosh_eq,Real.exp_neg]
    have hne := Real.exp_ne_zero u
    have hS : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by positivity
    have he := (eq_div_iff ht₁.ne').mp hE
    field_simp [Real.pi_ne_zero,hne,hS]
    linear_combination -he
  have hF : 1/(2*t*(1-t))*sechKernel u = Real.pi⁻¹ * (Real.exp u/t) := by
    rw [hK]
    field_simp [ht₀.ne',ht₁.ne',Real.pi_ne_zero]
  change ((abs (1/(2*t*(1-t)) : ℝ) : ℝ) : ℂ) *
      ((sechKernel u : ℂ) * Complex.exp (-I*(ξ:ℂ)*(u:ℂ))) = _
  rw [abs_of_pos (by positivity),← mul_assoc,← Complex.ofReal_mul,hF,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div, mul_assoc]
  congr 1
  rw [hden,Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht₀.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht₁.ne'),← Complex.exp_add,
    ← Complex.ofReal_log ht₀.le,← Complex.ofReal_log ht₁.le,
    Complex.ofReal_exp]
  have hExpT : (t:ℂ) = Complex.exp (Real.log t : ℂ) := by
    rw [← Complex.ofReal_exp,Real.exp_log ht₀]
  nth_rw 1 [hExpT]
  rw [← Complex.exp_sub,← Complex.exp_add]
  congr 1
  have hu : (u:ℂ) = ((Real.log t:ℝ):ℂ)/2-((Real.log (1-t):ℝ):ℂ)/2 := by
    unfold u invUnitLog
    rw [Real.log_div ht₀.ne' ht₁.ne']
    push_cast
    ring
  rw [hu]
  unfold betaParam
  ring

/-- The real sech transform is a beta integral, with all Jacobian factors exact. -/
theorem sechAngularTransform_eq_beta (ξ : ℝ) :
    sechAngularTransform ξ = (Real.pi:ℂ)⁻¹ *
      Complex.betaIntegral (betaParam ξ) (1-betaParam ξ) := by
  let f := fun u : ℝ => (sechKernel u : ℂ) * Complex.exp (-I*(ξ:ℂ)*(u:ℂ))
  have hD (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivWithinAt invUnitLog (1/(2*t*(1-t))) (Ioo 0 1) t :=
    (invUnitLog_hasDeriv ht).hasDerivWithinAt
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD invUnitLog_injOn f
  rw [invUnitLog_image,Measure.restrict_univ] at h
  calc
    sechAngularTransform ξ = ∫ t in Ioo (0:ℝ) 1, |1/(2*t*(1-t))| • f (invUnitLog t) := h
    _ = ∫ t in Ioo (0:ℝ) 1, (Real.pi:ℂ)⁻¹ *
        ((t:ℂ) ^ (betaParam ξ - 1) * (1-(t:ℂ)) ^ ((1-betaParam ξ)-1)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      exact sech_beta_point ξ ht
    _ = _ := by
      rw [integral_const_mul,Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]

/-- Exact hyperbolic-secant multiplier in the paper's angular convention. -/
theorem sechAngularTransform_formula (ξ : ℝ) :
    sechAngularTransform ξ = ((Real.cosh (Real.pi*ξ/2))⁻¹ : ℝ) := by
  let z := betaParam ξ
  have hz : z.re = 1/2 := by
    unfold z betaParam
    rw [div_eq_mul_inv]
    norm_num [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.inv_re,Complex.inv_im]
  have h₁ : 0 < z.re := by rw [hz]; norm_num
  have h₂ : 0 < (1-z).re := by rw [Complex.sub_re,Complex.one_re,hz]; norm_num
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral h₁ h₂
  rw [show z+(1-z)=1 by ring, Complex.Gamma_one,one_mul,
    Complex.Gamma_mul_Gamma_one_sub] at hB
  have hs : Complex.sin ((Real.pi:ℂ)*z) = (Real.cosh (Real.pi*ξ/2):ℂ) := by
    have he : (Real.pi:ℂ)*z = (((Real.pi/2:ℝ):ℂ)) + ((-(Real.pi*ξ/2):ℝ):ℂ)*I := by
      unfold z betaParam
      push_cast
      ring
    rw [he,Complex.sin_add_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,
      Real.sin_pi_div_two,Real.cos_pi_div_two,Complex.ofReal_one,Complex.ofReal_zero,
      one_mul,zero_mul,zero_mul,add_zero,← Complex.ofReal_cosh,Real.cosh_neg]
  rw [sechAngularTransform_eq_beta,← hB,hs,Complex.ofReal_inv]
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),one_mul]

end FHKL.MarkovV091.Spectral
