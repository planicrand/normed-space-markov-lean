import FHKLUniformWeightExact
import FHKLGeneralPoissonExact
import FHKLScalarPoissonBoundary
open MeasureTheory FHKL.Completion
namespace FHKL.MarkovV091
open FHKL

theorem poissonH1_of_log_bounds {Q : ℝ → ℝ} (hm : Measurable Q)
    (hQ : ∀ t, -Real.log 2 ≤ Q t ∧ Q t ≤ Real.log (1+|t|)) : poissonH1 Q := by
  refine ⟨hm,?_⟩
  have hi := (integrable_kernel_and_mass 0 1 zero_lt_one).1
  have hk := integrable_kernel_weightLog 0 1 zero_lt_one
  have H := (hi.const_mul (Real.log 2)).add hk
  have hnorm (t : ℝ) : |Q t| ≤ Real.log 2 + weightLog t := by
    rw [abs_le]
    have hv : 0 ≤ weightLog t := Real.log_nonneg (le_max_left _ _)
    refine ⟨by linarith [(hQ t).1],(hQ t).2.trans ?_⟩
    have hp : 0 < max (1:ℝ) |t| := zero_lt_one.trans_le (le_max_left _ _)
    rw [weightLog, ← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hp.ne']
    exact Real.log_le_log (by positivity)
      (by linarith [le_max_left (1:ℝ) |t|,le_max_right (1:ℝ) |t|])
  apply H.mono' ((continuous_abs.measurable.comp hm).div (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,Function.comp_apply,id_eq,abs_of_nonneg (div_nonneg (abs_nonneg (Q t)) (by positivity))]
  change |Q t| / (1+t^2) ≤ Real.log 2 * kernel 0 1 t + kernel 0 1 t * weightLog t
  unfold kernel
  simp only [sub_zero,one_pow,add_comm (t^2) 1]
  calc
    _ ≤ (Real.log 2+weightLog t)/(1+t^2) := div_le_div_of_nonneg_right (hnorm t) (by positivity)
    _ = _ := by ring

open FHKL.NormGeometry FHKL.NormMarkov

theorem choppedLogWeight_poissonH1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hs : UniformSmooth X) {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    poissonH1 (choppedLogWeight x y) := by
  apply poissonH1_of_log_bounds
  · exact Real.measurable_log.comp
      (continuous_const.max
        (continuous_const.add (continuous_id.smul continuous_const)).norm).measurable
  · exact (paper_uniform_weight hs hx hy).2.1

end FHKL.MarkovV091
