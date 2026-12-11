import FHKLCircleLaplace
import FHKLStirlingUpper

open Filter Set MeasureTheory Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
namespace FHKL.MarkovV091

def circleLaplaceWeight (a : ℝ) : ℝ :=
  (exp (-a)/π)*(∫ t in -(π/2)..π/2, exp (a*cos t))

def circleLaplacePrefactor (k : ℕ) : ℝ :=
  ((k.factorial:ℝ)*exp (k:ℝ)/(k:ℝ)^k)*circleLaplaceWeight (k:ℝ)

private theorem abs_sin_integral_eq_cos (a : ℝ) :
    (∫ t in (0:ℝ)..2*π, exp (a*|sin t|)) =
      2*(∫ t in -(π/2)..π/2, exp (a*cos t)) := by
  let f (t : ℝ) := exp (a*|sin t|)
  let g (t : ℝ) := exp (a*cos t)
  have hf : Continuous f := by unfold f; fun_prop
  have hper (t : ℝ) : f (t+π) = f t := by simp [f,sin_add_pi]
  have hH : (∫ t in π..2*π, f t) = ∫ t in (0:ℝ)..π, f t := by
    have hh := intervalIntegral.integral_comp_add_right (f := f) (a:=0) (b:=π) π
    simpa only [hper,zero_add,two_mul] using hh.symm
  have hG : (∫ t in (0:ℝ)..π, f t) = ∫ t in (-(π/2))..π/2, g t := by
    have hh := intervalIntegral.integral_comp_add_right (f := f) (a:= -(π/2)) (b:=π/2) (π/2)
    rw [neg_add_cancel,show π/2+π/2 = π by ring] at hh
    refine hh.symm.trans ?_
    apply intervalIntegral.integral_congr
    intro t ht
    have hle : -(π/2) ≤ π/2 := by linarith [pi_pos]
    rw [uIcc_of_le hle] at ht
    simp [f,g,sin_add_pi_div_two,abs_of_nonneg (cos_nonneg_of_mem_Icc ht)]
  change (∫ t in (0:ℝ)..2*π, f t) = 2*(∫ t in -(π/2)..π/2, g t)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π (2*π)),hH,hG,two_mul]

theorem circle_average_le_exact_laplace {a k : ℝ} (hk : k ≤ a) :
    (∫ t in (0:ℝ)..(2*π), exp (a*|sin t|))/(2*π) ≤ exp a*circleLaplaceWeight k := by
  let f (t : ℝ) := exp (a*|sin t|)
  let g (t : ℝ) := exp (k*|sin t|)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hgc : Continuous (fun t => exp (a-k)*g t) := continuous_const.mul hg
  have hp (t : ℝ) : f t ≤ exp (a-k)*g t := by
    unfold f g
    rw [← exp_add]
    apply exp_le_exp.mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr (abs_sin_le_one t))]
  have h := intervalIntegral.integral_mono_on (μ:=volume) (show (0:ℝ) ≤ 2*π by positivity)
    (hf.intervalIntegrable _ _) (hgc.intervalIntegrable _ _) (fun t _ => hp t)
  rw [intervalIntegral.integral_const_mul] at h
  change _ ≤ exp a*circleLaplaceWeight k
  refine (div_le_div_of_nonneg_right h Real.two_pi_pos.le).trans_eq ?_
  dsimp only [g]
  rw [abs_sin_integral_eq_cos, circleLaplaceWeight, sub_eq_add_neg, exp_add]
  ring

theorem circleLaplacePrefactor_tendsto :
    Tendsto circleLaplacePrefactor atTop (𝓝 2) := by
  have hid : Tendsto (id : ℕ → ℕ) atTop atTop := tendsto_id
  have hp : Tendsto (fun n : ℕ => (n:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_self (Nat.cast_ne_zero.mpr hn.ne')).symm
  simpa only [circleLaplacePrefactor,circleLaplaceWeight,mul_assoc] using
    normalized_cosine_prefactor_tendsto id (fun n => (n:ℝ)) hid hp


theorem circleLaplaceWeight_le_gaussian {a : ℝ} (ha : 0 < a) :
    circleLaplaceWeight a ≤ sqrt π/(2*sqrt a) := by
  have hh := exp_abs_sin_average_le ha
  rw [abs_sin_integral_eq_cos] at hh
  have h : (∫ t in -(π/2)..π/2, exp (a*cos t))/π ≤ exp a*sqrt π/(2*sqrt a) := by
    convert hh using 1; ring
  unfold circleLaplaceWeight
  convert mul_le_mul_of_nonneg_left h (exp_nonneg (-a)) using 1
  · ring
  · rw [← mul_div_assoc, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero,one_mul]

theorem circleLaplacePrefactor_le {k : ℕ} (hk : 0 < k) :
    circleLaplacePrefactor k ≤ π/sqrt 2*exp (1/(12*(k:ℝ))) ∧
      π/sqrt 2*exp (1/(12*(k:ℝ))) ≤ 243/100 := by
  have hkP : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨?_,robbins_prefactor_le hk⟩
  unfold circleLaplacePrefactor
  refine (mul_le_mul_of_nonneg_left (circleLaplaceWeight_le_gaussian hkP) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (factorial_robbins_upper hk) (by positivity)).trans_eq ?_
  rw [sqrt_mul (by positivity : 0 ≤ 2*π),sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hSq2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hSqπ := sq_sqrt pi_pos.le
  field_simp [(sqrt_pos.2 hkP).ne',(sqrt_pos.2 (by norm_num : 0 < (2:ℝ))).ne']
  rw [hSq2,hSqπ]

end FHKL.MarkovV091
