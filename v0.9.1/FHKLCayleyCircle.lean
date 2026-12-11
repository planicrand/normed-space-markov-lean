import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open scoped BigOperators
noncomputable section
namespace FHKL.MarkovV091

/-- Uniform complex Cayley distortion on a circle; the small parameter is the
actual absolute value `e * ‖w‖`, not an unspecified remainder. -/
theorem cayley_circle_geometry (e : ℝ) (w : ℂ) (d : ℕ) (he : 0 ≤ e)
    (hsmall : e * ‖w‖ ≤ 1/32) :
    let v := 1-(e:ℂ)*w
    let z := (2:ℂ)*w/v
    v ≠ 0 ∧
    ‖v‖^d ≤ Real.exp ((d:ℝ)*e*‖w‖) ∧
    ‖z‖ ≤ 2*‖w‖/(1-e*‖w‖) ∧
    |z.im| ≤ 2 * |w.im| *(1+4*(e*‖w‖)) := by
  let t := e*‖w‖
  let v := 1-(e:ℂ)*w
  let z := (2:ℂ)*w/v
  have ht : 0 ≤ t := mul_nonneg he (norm_nonneg _)
  have ht' : 0 < 1-t := by change t ≤ 1/32 at hsmall; linarith
  have hnorm : ‖(e:ℂ)*w‖ = t := by simp [t, abs_of_nonneg he]
  have hvlow : 1-t ≤ ‖v‖ := by
    simpa only [v, norm_one, hnorm] using (norm_sub_norm_le (1:ℂ) ((e:ℂ)*w))
  have hvpos := ht'.trans_le hvlow
  have hv : v ≠ 0 := norm_pos_iff.mp hvpos
  have hvhigh : ‖v‖ ≤ 1+t := by
    simpa only [v, norm_one, hnorm] using (norm_sub_le (1:ℂ) ((e:ℂ)*w))
  have htwo : ‖(2:ℂ)*w‖ = 2*‖w‖ := by
    rw [norm_mul, show (2:ℂ) = ((2:ℕ):ℂ) by norm_num, Complex.norm_natCast]
    norm_num
  have him : z.im = 2*w.im / ‖v‖^2 := by
    dsimp only [z]
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    simp [v, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re]
    ring
  have hpoly : 1 ≤ (1+4*t)*(1-t)^2 := by
    have hc : 0 ≤ 2-7*t+4*t^2 := by change t ≤ 1/32 at hsmall; nlinarith [sq_nonneg t]
    nlinarith only [mul_nonneg ht hc]
  have hr : 1 / ‖v‖^2 ≤ 1+4*t := by
    apply (div_le_iff₀ (pow_pos hvpos _)).mpr
    exact hpoly.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le hvlow 2) (by positivity))
  refine ⟨hv, ?_, ?_, ?_⟩
  · have h := (pow_le_pow_left₀ hvpos.le (hvhigh.trans (by simpa [add_comm] using Real.add_one_le_exp t)) d)
    rwa [← Real.exp_nat_mul, show (d:ℝ)*t = (d:ℝ)*e*‖w‖ by dsimp [t]; ring] at h
  · change ‖z‖ ≤ 2*‖w‖/(1-t)
    unfold z
    rw [norm_div, htwo]
    exact div_le_div_of_nonneg_left (by positivity) ht' hvlow
  · change |z.im| ≤ 2 * |w.im| *(1+4*t)
    rw [him, abs_div, abs_pow, abs_of_nonneg (norm_nonneg _), abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hr (by positivity)

end FHKL.MarkovV091
