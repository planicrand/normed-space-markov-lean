import FHKLUniformScaleExact
import FHKLNormPoisson

open Set MeasureTheory Filter FHKL.Completion
open scoped Topology ENNReal
set_option maxHeartbeats 1800000
noncomputable section
namespace FHKL.MarkovV091

theorem unitKernel_remainder_general {Q : ℝ → ℝ} {c h r δ : ℝ} {ω : ℝ → ℝ}
    (hh : 0 < h) (hr : 0 < r) (hcut : 2*r ≤ δ) (hc : |c| ≤ r)
    (hF : ∀ u v, IntervalIntegrable (fun t => unitKernel c h t*Q t) volume u v) (hω : MonotoneOn ω (Ioc 0 δ))
    (hrem : ∀ t, |t| ≤ δ → |Q t| ≤ |t| * ω |t|) :
    (0 ≤ ∫ t in 2*r..δ, ω t/t) ∧
    |∫ t in (-δ:ℝ)..δ, unitKernel c h t*(Q t)| ≤
      2*r*ω (2*r)+(8*h/Real.pi)*(∫ t in 2*r..δ, ω t/t) := by
  have hp : 0 < 2*r := by positivity
  have hωn (t : ℝ) (ht : 0 < t) (ht' : t ≤ δ) : 0 ≤ ω t := by
    have he := (abs_nonneg (Q t)).trans (hrem t (by rw [abs_of_pos ht]; exact ht'))
    rw [abs_of_pos ht] at he
    exact nonneg_of_mul_nonneg_right he ht
  let F (t : ℝ) := unitKernel c h t*(Q t)
  let W (t : ℝ) := ω t/t
  let B := 4*h/Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFC : ∀ u v, IntervalIntegrable F volume u v := hF
  have hWI : IntervalIntegrable W volume (2*r) δ := by
    have hO : IntervalIntegrable ω volume (2*r) δ := by
      apply MonotoneOn.intervalIntegrable
      rw [uIcc_of_le hcut]
      exact hω.mono (fun t ht => ⟨hp.trans_le ht.1,ht.2⟩)
    have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc (2*r) δ) := by
      rw [uIcc_of_le hcut]
      exact continuousOn_id.inv₀ (fun t ht => (hp.trans_le ht.1).ne')
    simpa only [W,div_eq_mul_inv] using hO.mul_continuousOn hInv
  have hBI := hWI.const_mul B
  have hBIn : IntervalIntegrable (fun t : ℝ => B*W (-t)) volume (-δ) (-(2*r)) := by
    exact (IntervalIntegrable.iff_comp_neg (f := fun t : ℝ => B*W t) (a := δ) (b := 2*r) (by exact enorm_ne_top)).mp hBI.symm
  have hWn : 0 ≤ ∫ t in 2*r..δ, W t :=
    intervalIntegral.integral_nonneg hcut (by
      intro t ht
      exact div_nonneg (hωn t (hp.trans_le ht.1) ht.2) (hp.trans_le ht.1).le)
  have hm (t : ℝ) (ht : 2*r ≤ |t|) (ht' : |t| ≤ δ) : ‖F t‖ ≤ B*W |t| := by
    have ht₀ := hp.trans_le ht
    have hk := tail_kernel_bound hh ht₀ (by linarith : |c| ≤ |t|/2)
    rw [Real.norm_eq_abs,show F t = unitKernel c h t*(Q t) by rfl,abs_mul,
      abs_of_nonneg (unitKernel_nonneg hh t)]
    calc
      _ ≤ (1/Real.pi*(4*h/t^2))*(|t| * ω |t|) := by
        have hK : unitKernel c h t ≤ 1/Real.pi*(4*h/t^2) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        exact mul_le_mul hK (hrem t ht') (abs_nonneg _) (by positivity)
      _ = _ := by
        change _ = (4*h/Real.pi)*(ω |t|/|t|)
        rw [← sq_abs t]
        field_simp [ht₀.ne',Real.pi_ne_zero]
  have hRight : |∫ t in 2*r..δ, F t| ≤ B*(∫ t in 2*r..δ, W t) := by
    rw [← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hcut (Filter.Eventually.of_forall ?_) hBI
    intro t ht
    have ht₀ := hp.trans ht.1
    simpa only [abs_of_pos ht₀] using hm t (by simpa [abs_of_pos ht₀] using ht.1.le)
      (by simpa [abs_of_pos ht₀] using ht.2)
  have hLeft : |∫ t in (-δ:ℝ)..(-(2*r)), F t| ≤ B*(∫ t in 2*r..δ, W t) := by
    rw [← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
    have hle : -δ ≤ -(2*r) := neg_le_neg hcut
    have h := intervalIntegral.norm_integral_le_of_norm_le (f := F) hle (Filter.Eventually.of_forall ?_) hBIn
    · have he := intervalIntegral.integral_comp_neg (fun x : ℝ => B*W x)
        (a := -δ) (b := -(2*r))
      simp only [neg_neg] at he
      exact h.trans_eq he
    · intro t ht
      have ht₀ : t < 0 := by linarith [ht.2]
      simpa only [abs_of_neg ht₀] using hm t (by rw [abs_of_neg ht₀]; linarith [ht.2])
        (by rw [abs_of_neg ht₀]; linarith [ht.1])
  have hNearC : 0 ≤ 2*r*ω (2*r) := mul_nonneg hp.le (hωn _ hp hcut)
  have hNear : |∫ t in (-(2*r):ℝ)..(2*r), F t| ≤ 2*r*ω (2*r) := by
    have hle : -(2*r) ≤ 2*r := by linarith
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in (-(2*r):ℝ)..(2*r), (2*r*ω (2*r))*unitKernel c h t := by
        refine intervalIntegral.norm_integral_le_of_norm_le hle (Filter.Eventually.of_forall ?_)
          ((unitKernel_continuous hh).intervalIntegrable _ _ |>.const_mul _)
        intro t ht
        have ht' : |t| ≤ 2*r := abs_le.mpr ⟨ht.1.le,ht.2⟩
        rw [Real.norm_eq_abs,show F t = unitKernel c h t*(Q t) by rfl,abs_mul,
          abs_of_nonneg (unitKernel_nonneg hh t),mul_comm (unitKernel c h t)]
        apply mul_le_mul_of_nonneg_right _ (unitKernel_nonneg hh t)
        refine (hrem t (ht'.trans hcut)).trans ?_
        by_cases he : t = 0
        · simpa [he] using hNearC
        · have htn := abs_pos.mpr he
          exact mul_le_mul ht' (hω ⟨htn,ht'.trans hcut⟩ ⟨hp,hcut⟩ ht') (hωn _ htn (ht'.trans hcut)) hp.le
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hle]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (unitKernel_set_mass (c:=c) hh (Ioc (-(2*r)) (2*r))) hNearC
  have ha := intervalIntegral.integral_add_adjacent_intervals (hFC (-δ) (-(2*r))) (hFC (-(2*r)) (2*r))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hFC (-δ) (2*r)) (hFC (2*r) δ)
  refine ⟨hWn,?_⟩
  change |∫ t in (-δ:ℝ)..δ, F t| ≤ _
  rw [← hb,← ha]
  have hh' := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hLeft hNear)) hRight)
  dsimp only [B] at hh'
  linarith only [hh',show 4*h/Real.pi*(∫ t in 2*r..δ, W t)+4*h/Real.pi*(∫ t in 2*r..δ, W t)
    = (8*h/Real.pi)*(∫ t in 2*r..δ, ω t/t) by unfold W; ring]



end FHKL.MarkovV091
