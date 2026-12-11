import FHKLScalarCornerUniform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

open Set Filter Metric MeasureTheory Real FHKL
open scoped Topology NNReal
noncomputable section
set_option maxHeartbeats 2000000
namespace FHKL.MarkovV091

theorem norm_iteratedDeriv_le_circle_average {f : ℂ → ℂ} {r : ℝ} {G : ℝ → ℝ}
    (hr : 0 < r) (hf : Differentiable ℂ f) (hG : Continuous G)
    (hM : ∀ θ, ‖f (circleMap 0 r θ)‖ ≤ G θ) (k : ℕ) :
    ‖iteratedDeriv k f 0‖ ≤ (k.factorial:ℝ) *
      ((∫ θ in (0:ℝ)..2*π, G θ)/(2*π*r^k)) := by
  let rr : ℝ≥0 := ⟨r, hr.le⟩
  have hrr : 0 < rr := hr
  have hs := hf.hasFPowerSeriesOnBall (0:ℂ) hrr
  have heq := hs.factorial_smul (1:ℂ) k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at heq
  simp only [Finset.prod_const_one,one_smul] at heq
  rw [← heq,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖cauchyPowerSeries f 0 r k (fun _ => 1)‖ ≤ _
  have hb := (cauchyPowerSeries f 0 r k).le_opNorm (fun _ => (1:ℂ))
  simp only [norm_one,Finset.prod_const_one,mul_one] at hb
  refine hb.trans ((norm_cauchyPowerSeries_le f 0 r k).trans ?_)
  rw [abs_of_pos hr]
  have hInt := intervalIntegral.integral_mono_on (μ:=volume) Real.two_pi_pos.le
    ((hf.continuous.comp (continuous_circleMap _ _)).norm.intervalIntegrable _ _)
    (hG.intervalIntegrable _ _) (fun t _ => hM t)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInt
    (inv_nonneg.mpr Real.two_pi_pos.le)) (by positivity : 0 ≤ r⁻¹^k)
  refine hh.trans_eq ?_
  rw [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

theorem sin_chord_quarter {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ π/4) :
    (2*sqrt 2/π)*x ≤ sin x := by
  let s : ℝ := x/(π/4)
  have hs₀ : 0 ≤ s := div_nonneg hx (by positivity)
  have hs₁ : s ≤ 1 := (div_le_one (by positivity : 0 < π/4)).mpr hπ
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show π/4 ∈ Icc 0 π from ⟨by positivity,by linarith [pi_pos]⟩)
    (show 0 ≤ 1-s by linarith) hs₀ (show 1-s+s=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.sin_zero,Real.sin_pi_div_four] at h
  have hev : s*(π/4) = x := by dsimp [s]; field_simp [pi_ne_zero]
  rw [hev] at h
  convert h using 1
  unfold s
  ring

theorem cosine_quadratic_upper {t : ℝ} (ht : |t| ≤ π/2) :
    cos t ≤ 1-4*t^2/π^2 := by
  let x := |t|/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ π/4 := by dsimp [x]; linarith
  have h := pow_le_pow_left₀ (show 0 ≤ (2*sqrt 2/π)*x by positivity)
    (sin_chord_quarter hx hx') 2
  have he : cos t = 1-2*sin x^2 := by
    rw [← Real.cos_abs,show |t| = 2*x by dsimp [x]; ring,Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq x]
  have h' : ((2*sqrt 2/π)*x)^2 = 2*t^2/π^2 := by
    unfold x
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      div_pow,sq_abs]
    ring
  rw [he]
  rw [h'] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ) by norm_num)) 1).trans_eq (by ring)

theorem exp_abs_sin_average_le {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..(2*π), exp (a*|sin t|))/(2*π) ≤ exp a*sqrt π/(2*sqrt a) := by
  let f (t : ℝ) := exp (a*|sin t|)
  let g (t : ℝ) := exp (a*cos t)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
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
  let b := 4*a/π^2
  have hp : 0 < b := by dsimp [b]; positivity
  let j (t : ℝ) := exp (-b*t^2)
  have hj : Integrable j := integrable_exp_neg_mul_sq hp
  have hjc : Continuous j := by unfold j; fun_prop
  have hm : (∫ t in -(π/2)..π/2, g t) ≤ exp a*(∫ t : ℝ, j t) := by
    have hle : -(π/2) ≤ π/2 := by linarith [pi_pos]
    have hh := intervalIntegral.integral_mono_on (μ:=volume) hle (hg.intervalIntegrable _ _)
      ((continuous_const.mul hjc).intervalIntegrable _ _) (f:=g) (g:=fun t => exp a*j t)
      (fun t ht => by
        change exp (a*cos t) ≤ exp a*exp (-b*t^2)
        rw [← exp_add]
        apply exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_left (cosine_quadratic_upper (abs_le.mpr ht)) ha.le
        exact hh.trans_eq (by dsimp [b]; ring))
    rw [intervalIntegral.integral_const_mul] at hh
    rw [show (∫ t in -(π/2)..π/2, j t) = (∫ t in Ioc (-(π/2)) (π/2), j t) from intervalIntegral.integral_of_le hle] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (setIntegral_le_integral hj
      (Eventually.of_forall fun _ => exp_nonneg _)) (exp_nonneg _))
  change (∫ t in (0:ℝ)..2*π, f t)/(2*π) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 π)
    (hf.intervalIntegrable π (2*π)),hH,hG]
  refine (div_le_div_of_nonneg_right (add_le_add hm hm) Real.two_pi_pos.le).trans_eq ?_
  have he : (∫ t : ℝ, j t) = π*sqrt π/(2*sqrt a) := by
    unfold j b
    rw [integral_gaussian]
    have he : π/(4*a/π^2)=π*π^2/(4*a) := by field_simp [pi_ne_zero,ha.ne']
    rw [he,sqrt_div (by positivity),sqrt_mul pi_pos.le,sqrt_sq pi_pos.le,
      sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num
    ring
  rw [he]
  field_simp [pi_ne_zero,(sqrt_pos.2 ha).ne']; ring

end FHKL.MarkovV091
