import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic

/-! A rational-pole cancellation used in the Bernstein contour formula. -/
open Metric
noncomputable section
namespace FHKL.Completion

private theorem bern_circle_pos {a : ℂ} {r : ℝ} (ha : a ∈ Metric.ball (0 : ℂ) r) :
    0 < r := dist_nonneg.trans_lt ha

private theorem bern_circle_avoid {a : ℂ} {r : ℝ} (ha : a ∈ Metric.ball (0 : ℂ) r)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) : z ≠ 0 ∧ z - a ≠ 0 := by
  have hn : ‖z‖ = r := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  have han : ‖a‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using ha
  constructor
  · intro h
    rw [h,norm_zero] at hn
    exact (bern_circle_pos ha).ne' hn.symm
  · intro h
    have hza := sub_eq_zero.mp h
    rw [hza] at hn
    exact han.ne hn

theorem bern_circle_integrable_pole {a : ℂ} {r : ℝ}
    (ha : a ∈ Metric.ball (0 : ℂ) r) (_ha0 : a ≠ 0) (c : ℂ) :
    CircleIntegrable (fun z : ℂ => (z^2)⁻¹ * (c/(z-a))) 0 r := by
  apply ContinuousOn.circleIntegrable (bern_circle_pos ha).le
  have h1 : ContinuousOn (fun z : ℂ => (z^2)⁻¹) (Metric.sphere 0 r) :=
    (continuousOn_id.pow 2).inv₀ fun z hz => pow_ne_zero _ (bern_circle_avoid ha hz).1
  have h2 : ContinuousOn (fun z : ℂ => c/(z-a)) (Metric.sphere 0 r) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      fun z hz => (bern_circle_avoid ha hz).2
  exact h1.mul h2

/-- The residues of the weighted simple pole at a and of the induced simple
pole at zero cancel; a double pole at zero has zero circle integral. -/
theorem bern_circle_pole_integral_zero {a : ℂ} {r : ℝ}
    (ha : a ∈ Metric.ball (0 : ℂ) r) (ha0 : a ≠ 0) (c : ℂ) :
    circleIntegral (fun z : ℂ => (z^2)⁻¹ * (c/(z-a))) 0 r = 0 := by
  have hr : 0 < r := bern_circle_pos ha
  have h0ball : (0 : ℂ) ∈ Metric.ball 0 r := Metric.mem_ball_self hr
  let A : ℂ := c/a^2
  let B : ℂ := c/a
  let f1 (z : ℂ) := A*(z-a)⁻¹
  let f2 (z : ℂ) := A*z⁻¹
  let f3 (z : ℂ) := B*(z^2)⁻¹
  have ic1 : CircleIntegrable f1 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
      fun z hz => (bern_circle_avoid ha hz).2)
  have ic2 : CircleIntegrable f2 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul (continuousOn_id.inv₀
      fun z hz => (bern_circle_avoid ha hz).1)
  have ic3 : CircleIntegrable f3 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀
      fun z hz => pow_ne_zero _ (bern_circle_avoid ha hz).1)
  have ic12 : CircleIntegrable (fun z => f1 z - f2 z) 0 r :=
    IntervalIntegrable.sub ic1 ic2
  have he := circleIntegral.integral_congr (c := (0:ℂ)) (R := r) hr.le
    (f := fun z : ℂ => (z^2)⁻¹ * (c/(z-a)))
    (g := fun z => f1 z - f2 z - f3 z)
  rw [he (fun z hz => by
      have h := bern_circle_avoid ha hz
      dsimp [f1,f2,f3,A,B]
      field_simp [ha0,h.1,h.2]
      ring),
    circleIntegral.integral_sub ic12 ic3, circleIntegral.integral_sub ic1 ic2]
  have hi1 := circleIntegral.integral_sub_inv_of_mem_ball ha
  have hi2 : circleIntegral (fun z : ℂ => z⁻¹) 0 r = 2 * (Real.pi : ℂ) * Complex.I := by
    simpa only [sub_zero] using circleIntegral.integral_sub_inv_of_mem_ball h0ball
  have hi3 : circleIntegral (fun z : ℂ => (z^2)⁻¹) 0 r = 0 := by
    simpa only [sub_zero, zpow_neg, zpow_ofNat] using
      circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2 : ℤ) ≠ -1) 0 0 r
  simp only [f1,f2,f3,circleIntegral.integral_const_mul,hi1,hi2,hi3,
    mul_zero,sub_self]

end FHKL.Completion
end
