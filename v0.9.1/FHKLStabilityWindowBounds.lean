import FHKLStabilityWindow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

open Complex MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1700000
namespace FHKL.MarkovV091.Spectral

theorem sincWindow_nonneg (x : ℝ) : 0 ≤ sincWindow x := by unfold sincWindow; positivity

theorem sincWindow_continuous : Continuous sincWindow := Real.continuous_sinc.pow 4

theorem sincWindow_weighted_bound (x : ℝ) :
    sincWindow x ≤ 2*(1+x^2)⁻¹ ∧ |x| *sincWindow x ≤ 2*(1+x^2)⁻¹ := by
  let q := |x|
  have hq : 0 ≤ q := abs_nonneg x
  have hxq : x^2=q^2 := (sq_abs x).symm
  have hW : sincWindow x = |Real.sinc x|^4 := by
    unfold sincWindow
    rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  rw [hxq]
  change sincWindow x ≤ 2*(1+q^2)⁻¹ ∧ q*sincWindow x ≤ 2*(1+q^2)⁻¹
  have hlim : sincWindow x ≤ 1 := by
    rw [hW,← one_pow 4]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one x) _
  by_cases h : q ≤ 1
  · have hD : (1:ℝ) ≤ 2*(1+q^2)⁻¹ := by
      rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      have hsq : q^2 ≤ 1 := (pow_le_pow_left₀ hq h 2).trans_eq (one_pow _)
      linarith
    exact ⟨hlim.trans hD,(mul_le_of_le_one_left (sincWindow_nonneg x) h).trans (hlim.trans hD)⟩
  · have h₁ := le_of_not_ge h
    have hq0 : 0 < q := zero_lt_one.trans_le h₁
    have hx0 : x ≠ 0 := abs_pos.mp hq0
    have hs : sincWindow x ≤ (q⁻¹)^4 := by
      rw [hW,Real.sinc_of_ne_zero hx0,abs_div,div_eq_mul_inv]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_left (inv_nonneg.mpr hq) (Real.abs_sin_le_one x)) _
    have hx4 : q ≤ q^4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg q),
        mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ q^3 by positivity),
        mul_nonneg (sub_nonneg.mpr h₁) hq]
    have hq3 : 1+q^2 ≤ 2*q^3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg q),
        pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h₁ 2]
    have hp : q*(q⁻¹)^4 ≤ 2*(1+q^2)⁻¹ := by
      rw [← div_eq_mul_inv,inv_pow,← div_eq_mul_inv]
      apply (div_le_div_iff₀ (pow_pos hq0 4) (by positivity)).mpr
      have hq4 := mul_le_mul_of_nonneg_left hq3 hq
      nlinarith only [hq4]
    exact ⟨(le_mul_of_one_le_left (sincWindow_nonneg x) h₁).trans
      ((mul_le_mul_of_nonneg_left hs hq).trans hp),(mul_le_mul_of_nonneg_left hs hq).trans hp⟩

theorem sincWindow_integrable : Integrable sincWindow := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' sincWindow_continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sincWindow_nonneg x)]
    exact (sincWindow_weighted_bound x).1)

theorem sincWindow_first_moment : Integrable (fun x : ℝ => |x| *sincWindow x) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono'
    (continuous_abs.mul sincWindow_continuous).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg _) (sincWindow_nonneg x))]
    exact (sincWindow_weighted_bound x).2)

theorem sincWindow_mass_pos : 0 < ∫ x, sincWindow x :=
  integral_pos_of_integrable_nonneg_nonzero sincWindow_continuous sincWindow_integrable
    sincWindow_nonneg (x:=0) (by simp [sincWindow])

theorem complex_norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hh := norm_sub_le (Complex.exp (-z*I)) (Complex.exp (z*I))
  have h₂ : ‖(2:ℂ)*Complex.sin z‖ ≤ 2*Real.exp |z.im| := by
    rw [Complex.two_sin,norm_mul,Complex.norm_I,mul_one,two_mul]
    refine hh.trans ?_
    rw [Complex.norm_exp,Complex.norm_exp]
    simp [Complex.mul_re]
    exact add_le_add (Real.exp_le_exp.mpr (le_abs_self _)) (Real.exp_le_exp.mpr (neg_le_abs _))
  rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at h₂
  linarith only [h₂]

private theorem complex_shifted_sinc_fourth {R x v : ℝ} (hR : 1 ≤ R) (hv : |v| = Real.pi/2) :
    ‖(complexSinc ((R:ℂ)*((x:ℂ)+(v:ℂ)*I)))^4‖ ≤
      (4*Real.exp (2*Real.pi*R))*(1+x^2)⁻¹ := by
  let z := (R:ℂ)*((x:ℂ)+(v:ℂ)*I)
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hzi : |z.im| = R*(Real.pi/2) := by
    have he : z.im = R*v := by simp [z,Complex.mul_im]
    rw [he,abs_mul,abs_of_pos hR0,hv]
  have hzr : |z.re| = R*|x| := by
    have he : z.re = R*x := by simp [z,Complex.mul_re]
    rw [he,abs_mul,abs_of_pos hR0]
  have hz1 : 1 ≤ ‖z‖ := by
    have h := Complex.abs_im_le_norm z
    rw [hzi] at h
    nlinarith only [h,Real.pi_gt_three,mul_le_mul_of_nonneg_right hR (show 0 ≤ Real.pi/2 by positivity)]
  have hx1 : |x| ≤ ‖z‖ := by
    have h := Complex.abs_re_le_norm z
    rw [hzr] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hR).trans h
  have hzp : 0 < ‖z‖ := zero_lt_one.trans_le hz1
  have hz : z ≠ 0 := norm_pos_iff.mp hzp
  have hnum := pow_le_pow_left₀ (norm_nonneg (Complex.sin z)) (complex_norm_sin_le z) 4
  have hf : 1+x^2 ≤ 4*‖z‖^4 := by
    have hxs := pow_le_pow_left₀ (abs_nonneg x) hx1 2
    rw [sq_abs] at hxs
    have hs : 1 ≤ ‖z‖^2 := by nlinarith
    have h₄ : ‖z‖^2 ≤ ‖z‖^4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg ‖z‖)]
    linarith only [hxs,hs,h₄]
  change ‖(complexSinc z)^4‖ ≤ _
  rw [norm_pow,complexSinc,if_neg hz,norm_div,div_pow]
  have hr := div_le_div_of_nonneg_right hnum (pow_nonneg hzp.le 4)
  rw [← Real.exp_nat_mul,hzi,Nat.cast_ofNat,show (4:ℝ)*(R*(Real.pi/2)) = 2*Real.pi*R by ring] at hr
  refine hr.trans ?_
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos hzp 4) (by positivity)).mpr
  calc
    _ ≤ Real.exp (2*Real.pi*R)*(4*‖z‖^4) := mul_le_mul_of_nonneg_left hf (Real.exp_nonneg _)
    _ = _ := by ring

theorem inverseSincWindow_bound {R x : ℝ} (hR : 1 ≤ R) :
    |inverseSincWindow R x| ≤ (4*Real.exp (2*Real.pi*R))*(1+x^2)⁻¹ := by
  let z₁ := (R:ℂ)*((x:ℂ)-((Real.pi/2:ℝ):ℂ)*I)
  let z₂ := (R:ℂ)*((x:ℂ)+((Real.pi/2:ℝ):ℂ)*I)
  have hv : 0 < Real.pi/2 := by positivity
  have h₁ := complex_shifted_sinc_fourth (x:=x) (v:= -(Real.pi/2)) hR (by rw [abs_neg,abs_of_pos hv])
  have h₂ := complex_shifted_sinc_fourth (x:=x) (v:= Real.pi/2) hR (abs_of_pos hv)
  rw [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] at h₁
  unfold inverseSincWindow
  rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply (div_le_iff₀ (by norm_num)).mpr
  have h := (Complex.abs_re_le_norm _).trans (norm_add_le ((complexSinc z₁)^4) ((complexSinc z₂)^4))
  exact h.trans (by dsimp only [z₁,z₂] at *; linarith only [h₁,h₂])

end FHKL.MarkovV091.Spectral
