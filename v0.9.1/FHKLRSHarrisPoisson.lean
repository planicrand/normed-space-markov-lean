import FHKLSmoothCircleExact
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set Polynomial MeasureTheory FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091

def harrisLog (t : ℝ) : ℝ := Real.log (1+|t|)

theorem harrisLog_poissonH1 : poissonH1 harrisLog := by
  apply poissonH1_of_log_bounds
  · exact Real.measurable_log.comp (continuous_const.add continuous_abs).measurable
  · intro t
    refine ⟨le_trans (neg_nonpos.mpr (Real.log_nonneg (by norm_num))) ?_,le_rfl⟩
    exact Real.log_nonneg (le_add_of_nonneg_right (abs_nonneg t))

private theorem smoothCircleWeight_nonneg (t : ℝ) : 0 ≤ smoothCircleWeight t := by
  rw [smoothCircleWeight_formula]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg t)))

private theorem log_circle_integral (t : ℝ) :
    Integrable (fun s : ℝ => (1+s^2)⁻¹*smoothCircleWeight (|s| *t)) ∧
    (∫ s : ℝ, (1+s^2)⁻¹*smoothCircleWeight (|s| *t)) = Real.pi*harrisLog t := by
  by_cases ht : t=0
  · subst t
    simp [smoothCircleWeight_formula,harrisLog]
  · let r := |t|
    have hr : 0 < r := abs_pos.mpr ht
    let H (s : ℝ) := kernel 0 r s*smoothCircleWeight s
    have h := smoothCircle_poisson_formula 0 r hr
    have he (s : ℝ) : (1+s^2)⁻¹*smoothCircleWeight (|s| *t) = r*H (r*s) := by
      have he' : (|s| *t)^2 = (r*s)^2 := by simp [r,mul_pow,sq_abs,mul_comm]
      have hk : r*kernel 0 r (r*s) = (1+s^2)⁻¹ := by
        unfold kernel
        field_simp [hr.ne',show (1+s^2:ℝ)≠0 by positivity]
        ring
      unfold H
      rw [← mul_assoc,hk]
      simp only [smoothCircleWeight_formula,he']
    simp_rw [he,integral_const_mul,Measure.integral_comp_mul_left H r,smul_eq_mul,abs_of_pos (inv_pos.mpr hr)]
    refine ⟨(h.1.comp_mul_left' hr.ne').const_mul r,?_⟩
    rw [← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    have hB : ‖upperPoint 0 r+Complex.I‖ = 1+r := by
      have hC : upperPoint 0 r+Complex.I = (↑(1+r):ℂ)*Complex.I := by
        simp [upperPoint,add_mul,add_comm]
      rw [hC,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1+r),
        Complex.norm_I,mul_one]
    have eh := h.2
    rw [hB] at eh
    change _ = Real.pi*Real.log (1+r)
    field_simp [Real.pi_ne_zero] at eh
    simpa only [H,mul_comm Real.pi] using eh.symm

private theorem scaled_circle_Poisson (x y s : ℝ) (hy : 0 < y) :
    Integrable (fun t : ℝ => kernel x y t*smoothCircleWeight (|s| *t)) ∧
    (∫ t : ℝ, kernel x y t*smoothCircleWeight (|s| *t)) =
      Real.pi*Real.log ‖((|s|:ℝ):ℂ)*upperPoint x y+Complex.I‖ := by
  let p : ℂ[X] := Polynomial.C (((|s|:ℝ):ℂ))*Polynomial.X+Polynomial.C Complex.I
  have hzero (w : ℂ) (hw : 0 ≤ w.im) : p.eval w ≠ 0 := by
    intro h
    have hh := congrArg Complex.im h
    simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_im,Complex.zero_im,zero_mul,add_zero] at hh
    linarith only [hh,mul_nonneg (abs_nonneg s) hw]
  obtain ⟨hI,he⟩ := polynomial_log_eq_poisson_of_upperHalfPlane_zeroFree p x y hy hzero
  have ht (t : ℝ) : p.eval (t:ℂ) = ((|s| *t:ℝ):ℂ)+Complex.I := by
    simp [p,Complex.ofReal_mul]
  have hw : p.eval (upperPoint x y) = ((|s|:ℝ):ℂ)*upperPoint x y+Complex.I := by simp [p]
  simp only [ht,hw] at hI he
  change Integrable (fun t => kernel x y t*smoothCircleWeight (|s| * t)) at hI
  change Real.log ‖((|s|:ℝ):ℂ)*upperPoint x y+Complex.I‖ =
      (1/Real.pi)*(∫ t, kernel x y t*smoothCircleWeight (|s| * t)) at he
  refine ⟨hI,?_⟩
  field_simp [Real.pi_ne_zero] at he
  simpa only [mul_comm Real.pi] using he.symm

/-- The Poisson extension of the Harris weight is a positive mixture of
single-root logarithmic potentials. -/
theorem harris_poisson_positive_mix (x y : ℝ) (hy : 0 < y) :
    Integrable (fun s : ℝ => (1+s^2)⁻¹*Real.log ‖((|s|:ℝ):ℂ)*upperPoint x y+Complex.I‖) ∧
    generalPoisson harrisLog x y =
      (1/Real.pi)*(∫ s : ℝ, (1+s^2)⁻¹*Real.log ‖((|s|:ℝ):ℂ)*upperPoint x y+Complex.I‖) := by
  let F (t s : ℝ) := kernel x y t*((1+s^2)⁻¹*smoothCircleWeight (|s| *t))
  let G (s : ℝ) := (1+s^2)⁻¹*Real.log ‖((|s|:ℝ):ℂ)*upperPoint x y+Complex.I‖
  have hF (t s : ℝ) : 0 ≤ F t s := by
    unfold F
    exact mul_nonneg (by unfold kernel; positivity)
      (mul_nonneg (by positivity) (smoothCircleWeight_nonneg _))
  have hFint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hw : Continuous smoothCircleWeight :=
      continuous_iff_continuousAt.mpr (fun t => (smoothCircle_hasDerivAt t).continuousAt)
    have hk : Continuous (kernel x y) := by
      unfold kernel
      exact continuous_const.div (by fun_prop) (fun t => by positivity)
    have hc : Measurable (Function.uncurry F) := by
      show Measurable (fun z : ℝ × ℝ => kernel x y z.1*((1+z.2^2)⁻¹*smoothCircleWeight (|z.2| *z.1)))
      refine (hk.measurable.comp measurable_fst).mul
        ((measurable_const.add (measurable_snd.pow_const 2)).inv.mul (hw.measurable.comp ?_))
      exact (continuous_abs.measurable.comp measurable_snd).mul measurable_fst
    apply (integrable_prod_iff hc.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun t => ?_),?_⟩
    · change Integrable (fun s => F t s)
      exact (log_circle_integral t).1.const_mul (kernel x y t)
    ·
      change Integrable (fun t => ∫ s, ‖F t s‖)
      simp_rw [Real.norm_eq_abs,fun t s => abs_of_nonneg (hF t s),F,integral_const_mul,
        fun t => (log_circle_integral t).2]
      simpa only [mul_left_comm] using (kernel_integrable_of_H1 harrisLog_poissonH1 x y hy).const_mul Real.pi
  have hG (s : ℝ) : (∫ t : ℝ, F t s) = Real.pi*G s := by
    simp_rw [F,← mul_left_comm ((1+s^2)⁻¹),integral_const_mul,(scaled_circle_Poisson x y s hy).2]
    unfold G
    ring
  have hGI := hFint.swap.integral_prod_left
  change Integrable (fun s => ∫ t, F t s) at hGI
  simp_rw [hG] at hGI
  have hG' : Integrable G := by
    simpa only [← mul_assoc,inv_mul_cancel₀ Real.pi_ne_zero,one_mul] using hGI.const_mul Real.pi⁻¹
  refine ⟨hG',?_⟩
  have he := integral_integral_swap hFint
  simp_rw [hG,integral_const_mul] at he
  have hval (t : ℝ) : (∫ s : ℝ, F t s) = Real.pi*(kernel x y t*harrisLog t) := by
    unfold F
    rw [integral_const_mul,(log_circle_integral t).2]
    ring
  simp_rw [hval,integral_const_mul] at he
  unfold generalPoisson
  rw [mul_left_cancel₀ Real.pi_ne_zero he]

end FHKL.MarkovV091
