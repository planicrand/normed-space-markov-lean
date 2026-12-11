import FHKLCompletion

open Polynomial MeasureTheory Set Filter
noncomputable section
namespace FHKL.MarkovV091
open FHKL.Completion

/-- (H1), with absolute integrability and measurability made explicit. -/
def poissonH1 (Q : ℝ → ℝ) : Prop :=
  Measurable Q ∧ Integrable (fun t : ℝ => |Q t|/(1+t^2))

theorem kernel_integrable_of_H1 {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    (x y : ℝ) (hy : 0 < y) : Integrable (fun t : ℝ => kernel x y t * Q t) := by
  let C := 2+(1+2*x^2)/y^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hk : Continuous (kernel x y) := by
    unfold kernel
    apply continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    intro t
    positivity
  apply (hQ.2.const_mul (y*C)).mono' (hk.measurable.mul hQ.1).aestronglyMeasurable
  filter_upwards with t
  have hden : 0 < (t-x)^2+y^2 := by positivity
  have hC' : C*y^2 = 2*y^2+(1+2*x^2) := by
    unfold C
    rw [add_mul,div_mul_cancel₀ _ (pow_ne_zero _ hy.ne')]
  have hh : 1+t^2 ≤ C*((t-x)^2+y^2) := by
    have h0 : 1+t^2 ≤ 2*(t-x)^2+(1+2*x^2) := by nlinarith [sq_nonneg (t-2*x)]
    have h1 : 2 ≤ C := by unfold C; exact le_add_of_nonneg_right (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (t-x))
    rw [mul_add,hC']
    nlinarith [sq_nonneg y]
  have hK : kernel x y t ≤ (y*C)/(1+t^2) := by
    unfold kernel
    apply (div_le_div_iff₀ hden (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hh hy.le]
  have hKn : 0 ≤ kernel x y t := by unfold kernel; positivity
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hKn]
  calc
    _ ≤ ((y*C)/(1+t^2))*|Q t| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)
    _ = _ := by ring

def generalPoisson (Q : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1/Real.pi) * ∫ t : ℝ, kernel x y t*Q t

/-- The numbered general Poisson lemma, including (H1) and complex coefficients. -/
theorem paper_general_poisson_majorant {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {d : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ d)
    (hp : ∀ t : ℝ, ‖p.eval (t:ℂ)‖ ≤ Real.exp ((d:ℝ)*Q t))
    (z : ℂ) (hz : 0 < z.im) :
    ‖p.eval z‖ ≤ Real.exp ((d:ℝ)*generalPoisson Q z.re z.im) := by
  have hW (t : ℝ) (ht : p.eval (t:ℂ) ≠ 0) :=
    (Real.log_le_iff_le_exp (norm_pos_iff.mpr ht)).2 (hp t)
  have h := poisson_upper_majorant_complex_of_weight d p hd Q hW z.re z.im hz
    (kernel_integrable_of_H1 hQ z.re z.im hz)
  have hZ : upperPoint z.re z.im = z := Complex.re_add_im z
  rw [hZ] at h
  unfold generalPoisson
  convert h using 2
  ring

end FHKL.MarkovV091
