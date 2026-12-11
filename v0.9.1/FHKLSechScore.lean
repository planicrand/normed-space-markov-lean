import FHKLPlanarSlopeCrossing

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

def sechScore (x : ℝ) : ℝ := -Real.sinh x/Real.cosh x

theorem sechScore_continuous : Continuous sechScore :=
  Real.continuous_sinh.neg.div Real.continuous_cosh (fun _ => (Real.cosh_pos _).ne')

theorem sechScore_abs_le_one (x : ℝ) : |sechScore x| ≤ 1 := by
  unfold sechScore
  rw [abs_div,abs_neg,abs_of_pos (Real.cosh_pos x),div_le_one (Real.cosh_pos x)]
  exact abs_le_of_sq_le_sq (by linarith [Real.cosh_sq_sub_sinh_sq x]) (Real.cosh_pos x).le

theorem sechScore_strictAnti : StrictAnti sechScore := by
  have hEq (x : ℝ) : sechScore x =
      (1-Real.exp (2*x))/(1+Real.exp (2*x)) := by
    unfold sechScore
    rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg, two_mul,Real.exp_add]
    have hd : 1 + Real.exp x * Real.exp x ≠ 0 := by positivity
    have hd' : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
    field_simp [Real.exp_ne_zero,hd,hd']
    ring
  intro a b hab
  rw [hEq,hEq,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := Real.exp_lt_exp.mpr (show 2*a < 2*b by linarith)
  linarith only [h]

theorem sechKernel_hasDerivAt (u : ℝ) :
    HasDerivAt sechKernel (sechKernel u * sechScore u) u := by
  have hh := (hasDerivAt_const u (1:ℝ)).div
    ((Real.hasDerivAt_cosh u).const_mul Real.pi)
    (mul_pos Real.pi_pos (Real.cosh_pos u)).ne'
  convert hh using 1
  unfold sechKernel sechScore
  field_simp [Real.pi_ne_zero,(Real.cosh_pos u).ne']
  ring

theorem sechKernel_abs_deriv_le (u : ℝ) :
    |sechKernel u*sechScore u| ≤ sechKernel u := by
  rw [abs_mul,abs_of_pos (sechKernel_positive u)]
  exact (mul_le_mul_of_nonneg_left (sechScore_abs_le_one u) (sechKernel_positive u).le).trans_eq
    (mul_one _)

theorem sechKernel_shift_le (u v t : ℝ) :
    sechKernel (v-t) ≤ Real.exp |v-u| * sechKernel (u-t) := by
  have h₁ : Real.exp (u-t) ≤ Real.exp |v-u| * Real.exp (v-t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [neg_abs_le (v-u)]
  have h₂ : Real.exp (-(u-t)) ≤ Real.exp |v-u| * Real.exp (-(v-t)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [le_abs_self (v-u)]
  have hc : Real.cosh (u-t) ≤ Real.exp |v-u| * Real.cosh (v-t) := by
    rw [Real.cosh_eq,Real.cosh_eq]
    linarith only [h₁,h₂]
  unfold sechKernel
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left hc Real.pi_pos.le
  linarith only [hh]

theorem sechKernel_even (x : ℝ) : sechKernel (-x) = sechKernel x := by
  simp [sechKernel,Real.cosh_neg]

theorem sechKernel_shift_integrable (u : ℝ) :
    Integrable (fun a : ℝ => sechKernel (u-a)) := by
  have h := sechKernel_integrable_mass.1.comp_add_left (-u)
  have he (a : ℝ) : u-a = -(-u+a) := by ring
  simpa only [he,sechKernel_even] using h

theorem shiftedKernel_mul_integrable {p : ℝ → ℝ} (hp : Measurable p)
    {M : ℝ} (hM : ∀ t, |p t| ≤ M) (u : ℝ) :
    Integrable (fun a : ℝ => sechKernel (u-a)*p a) := by
  apply ((sechKernel_shift_integrable u).const_mul M).mono'
    (((sechKernel_continuous.comp (continuous_const.sub continuous_id)).measurable.mul hp).aestronglyMeasurable)
  filter_upwards with a
  simp only [Function.comp_apply,id_eq,Real.norm_eq_abs,abs_mul,abs_of_pos (sechKernel_positive _)]
  exact (mul_le_mul_of_nonneg_left (hM a) (sechKernel_positive (u-a)).le).trans_eq (mul_comm _ _)

theorem shiftedScore_mul_integrable {p : ℝ → ℝ} (hp : Measurable p)
    {M : ℝ} (hM : ∀ t, |p t| ≤ M) (u : ℝ) :
    Integrable (fun a : ℝ => (sechKernel (u-a)*p a)*sechScore (u-a)) := by
  have h := shiftedKernel_mul_integrable hp hM u
  apply h.norm.mono'
    (h.aestronglyMeasurable.mul ((sechScore_continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable))
  filter_upwards with a
  change ‖(sechKernel (u-a)*p a)*sechScore (u-a)‖ ≤ ‖sechKernel (u-a)*p a‖
  rw [norm_mul,Real.norm_eq_abs (sechScore _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (sechScore_abs_le_one _)

/-- Differentiate against the bounded measurable slope, by moving the
derivative to the kernel. The score is the signed logarithmic derivative. -/
theorem sech_shifted_hasDerivAt {p : ℝ → ℝ} (hp : Measurable p)
    {M : ℝ} (hM : ∀ t, |p t| ≤ M) (u : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ a : ℝ, sechKernel (u-a)*p a)
      (∫ a : ℝ, (sechKernel (u-a)*p a)*sechScore (u-a)) u := by
  let G (v a : ℝ) := sechKernel (v-a)*p a
  let G' (v a : ℝ) := (sechKernel (v-a)*p a)*sechScore (v-a)
  have hM₀ := (abs_nonneg (p 0)).trans (hM 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := G) (F' := G') (bound := fun a : ℝ => (M*Real.exp 1)*sechKernel (u-a))
    (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun v => (shiftedKernel_mul_integrable hp hM v).aestronglyMeasurable)
    (shiftedKernel_mul_integrable hp hM u)
    (shiftedScore_mul_integrable hp hM u).aestronglyMeasurable ?_
    ((sechKernel_shift_integrable u).const_mul _) ?_).2
  · filter_upwards with a
    intro v hv
    have hdist : |v-u| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hv
    have hshift := (sechKernel_shift_le u v a).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hdist.le) (sechKernel_positive _).le)
    calc
      ‖G' v a‖ = (sechKernel (v-a)*|p a|)*|sechScore (v-a)| := by
        simp [G',norm_mul, Real.norm_eq_abs,abs_of_pos (sechKernel_positive _)]
      _ ≤ sechKernel (v-a)*|p a| := mul_le_of_le_one_right
        (mul_nonneg (sechKernel_positive _).le (abs_nonneg _)) (sechScore_abs_le_one _)
      _ ≤ (Real.exp 1 * sechKernel (u-a))*M :=
        mul_le_mul hshift (hM a) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (sechKernel_positive _).le)
      _ = _ := by ring
  · filter_upwards with a
    intro v hv
    have h := ((sechKernel_hasDerivAt (v-a)).comp v ((hasDerivAt_id v).sub_const a)).mul_const (p a)
    convert h using 1
    simp [G',mul_assoc,mul_comm]

theorem shiftedKernel_eq_original (p : ℝ → ℝ) (u : ℝ) :
    (∫ a : ℝ, sechKernel (u-a)*p a) = ∫ v : ℝ, sechKernel v*p (u+v) := by
  have h := integral_add_left_eq_self (fun a => sechKernel (u-a)*p a) u (μ := volume)
  simpa only [Function.comp_apply,show ∀ v : ℝ, u-(u+v) = -v by intro; ring,
    sechKernel_even] using h.symm

end FHKL.MarkovV091.Spectral
