import FHKLSmoothJetUpper
import FHKLSmoothCircleWitness
import FHKLUniformWeightH1

open Filter Set MeasureTheory FHKL FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000
namespace FHKL.MarkovV091

def smoothCircleSlope (x : ℝ) : ℝ := x/(1+x^2)

theorem smoothCircle_hasDerivAt (x : ℝ) :
    HasDerivAt smoothCircleWeight (smoothCircleSlope x) x := by
  have heq : smoothCircleWeight = fun t => (1/2:ℝ)*Real.log (1+t^2) :=
    funext smoothCircleWeight_formula
  rw [heq]
  have h := (((hasDerivAt_id x).pow 2).const_add 1).log
    (by positivity : (1+x^2:ℝ) ≠ 0)
  convert h.const_mul (1/2:ℝ) using 1
  unfold smoothCircleSlope
  simp only [Pi.pow_apply,id_eq]
  ring

theorem smoothCircle_poissonH1 : poissonH1 smoothCircleWeight := by
  apply poissonH1_of_log_bounds
  · exact (continuous_iff_continuousAt.mpr
      (fun x => (smoothCircle_hasDerivAt x).continuousAt)).measurable
  · intro t
    have hn : 1 ≤ ‖(t:ℂ)+Complex.I‖ := by
      simpa using Complex.abs_im_le_norm ((t:ℂ)+Complex.I)
    refine ⟨(neg_nonpos.mpr (Real.log_nonneg (by norm_num))).trans (Real.log_nonneg hn),?_⟩
    apply Real.log_le_log (zero_lt_one.trans_le hn)
    simpa [add_comm,Real.norm_eq_abs] using norm_add_le (t:ℂ) Complex.I

private theorem circleSlope_lipschitz (x y : ℝ) :
    |smoothCircleSlope y-smoothCircleSlope x| ≤ |y-x| := by
  have hD (z : ℝ) : HasDerivAt smoothCircleSlope ((1-z^2)/(1+z^2)^2) z := by
    have h := (hasDerivAt_id z).div (((hasDerivAt_id z).pow 2).const_add 1)
      (by positivity : (1+z^2:ℝ)≠0)
    convert h using 1
    simp only [Pi.pow_apply,id_eq]
    ring
  have hD₁ (z : ℝ) : ‖deriv smoothCircleSlope z‖ ≤ 1 := by
    rw [(hD z).deriv,Real.norm_eq_abs,abs_div,abs_of_nonneg (a:=(1+z^2)^2) (sq_nonneg (1+z^2))]
    apply (div_le_iff₀ (show 0 < (1+z^2)^2 by positivity)).mpr
    rw [one_mul,abs_le]
    constructor <;> nlinarith only [sq_nonneg z,sq_nonneg (z^2)]
  simpa only [Real.norm_eq_abs,one_mul] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hD z).differentiableAt)
      (fun z _ => hD₁ z) convex_univ (mem_univ x) (mem_univ y)

theorem circle_quadratic_remainder (x t : ℝ) :
    |centeredWeight smoothCircleWeight x t-smoothCircleSlope x*t| ≤ |t|^2 := by
  let F (u : ℝ) := smoothCircleWeight (x+u*t)
  have hD (u : ℝ) : HasDerivAt F (smoothCircleSlope (x+u*t)*t) u := by
    have hA : HasDerivAt (fun y : ℝ => x+y*t) t u := by
      simpa only [one_mul] using ((hasDerivAt_id u).mul_const t).const_add x
    exact HasDerivAt.comp (h₂:=smoothCircleWeight) u (smoothCircle_hasDerivAt (x+u*t)) hA
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun u => (hD u).continuousAt)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F _ (by norm_num : (0:ℝ)<1)
    hcont.continuousOn (fun u _ => hD u)
  have hf : centeredWeight smoothCircleWeight x t = smoothCircleSlope (x+u*t)*t := by
    simpa [F,centeredWeight] using he.symm
  have h := circleSlope_lipschitz x (x+u*t)
  rw [add_sub_cancel_left] at h
  have hw : |u*t| ≤ |t| := by
    rw [abs_mul,abs_of_pos hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2.le
  rw [hf,← sub_mul,abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_right (h.trans hw) (abs_nonneg _)

theorem circle_holder_remainder (x t : ℝ) (ht : |t| ≤ 1) :
    |centeredWeight smoothCircleWeight x t-smoothCircleSlope x*t| ≤ (1:ℝ)*|t|^(1+(1/2:ℝ)) := by
  rw [one_mul]
  apply (circle_quadratic_remainder x t).trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ht (by norm_num) (by norm_num)

theorem circle_smoothBeta (x : ℝ) :
    smoothBeta smoothCircleWeight x (smoothCircleSlope x) 1 = 1/(1+x^2) := by
  let e (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
  have he (n : ℕ) : 0 < e n := inv_pos.mpr (by positivity)
  have h₀ : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hP := smooth_poisson_first_variation smoothCircle_poissonH1 (x:=x) (a:=smoothCircleSlope x)
    (δ:=1) (C:=1) (α:=1/2) (u:=0) (v:=1) zero_lt_one zero_le_one (by norm_num)
    zero_lt_one (circle_holder_remainder x) he h₀
  simp only [mul_zero,add_zero,mul_one,zero_add] at hP
  let F (y : ℝ) := (1/2:ℝ)*Real.log (x^2+(y+1)^2)
  have hD : HasDerivAt F (1/(1+x^2)) 0 := by
    have h := ((((hasDerivAt_id (0:ℝ)).add_const 1).pow 2).const_add (x^2)).log
      (by positivity : (x^2+(0+1)^2:ℝ)≠0)
    convert h.const_mul (1/2:ℝ) using 1
    simp only [Pi.pow_apply,id_eq,zero_add,one_pow,mul_one]
    ring
  have hre : Tendsto e atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h₀,Eventually.of_forall he⟩
  have hF := hD.tendsto_slope_zero_right.comp hre
  apply tendsto_nhds_unique hP
  apply hF.congr'
  exact Eventually.of_forall fun n => by
    change (e n)⁻¹ • (F (0+e n)-F 0) = _
    rw [smul_eq_mul,zero_add,mul_comm]
    change (F (e n)-F 0)/e n = _
    have hE (y : ℝ) (hy : 0 < y) : generalPoisson smoothCircleWeight x y = F y := by
      have hP' := (smoothCircle_poisson_formula x y hy).2.symm
      change generalPoisson smoothCircleWeight x y = _ at hP'
      rw [hP']
      have hs : ‖upperPoint x y+Complex.I‖^2 = x^2+(y+1)^2 := by
        rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
        simp [upperPoint,Complex.mul_re,Complex.mul_im,pow_two]
      unfold F
      rw [← hs,Real.log_pow]
      ring
    change (F (e n)-F 0)/e n = (generalPoisson smoothCircleWeight x (e n)-smoothCircleWeight x)/e n
    rw [hE (e n) (he n)]
    unfold F
    rw [smoothCircleWeight_formula]
    ring_nf


theorem circle_sharp_constant (x : ℝ) :
    Real.sqrt ((smoothCircleSlope x)^2+(1/(1+x^2))^2) =
      ‖(x:ℂ)+Complex.I‖⁻¹ := by
  have hn : 1 ≤ ‖(x:ℂ)+Complex.I‖ := by
    simpa using Complex.abs_im_le_norm ((x:ℂ)+Complex.I)
  have he : ‖(x:ℂ)+Complex.I‖^2 = 1+x^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [add_comm,pow_two]
  have hx : (1+x^2:ℝ) ≠ 0 := by positivity
  have hsq : (smoothCircleSlope x)^2+(1/(1+x^2))^2 =
      (‖(x:ℂ)+Complex.I‖⁻¹)^2 := by
    rw [inv_pow,he]
    unfold smoothCircleSlope
    field_simp [hx]
    ring
  rw [hsq,Real.sqrt_sq (inv_nonneg.mpr (zero_le_one.trans hn))]

theorem paper_smooth_circle_sharp (x : ℝ) :
    Tendsto (fun d : ℕ => Weighted.jet smoothCircleWeight x d 1 /
      (Real.exp ((d:ℝ)*smoothCircleWeight x)*(d:ℝ))) atTop
      (𝓝 (Real.sqrt ((smoothCircleSlope x)^2+(1/(1+x^2))^2))) := by
  let B := ‖(x:ℂ)+Complex.I‖
  have hB : 0 < B := zero_lt_one.trans_le (by
    simpa [B] using Complex.abs_im_le_norm ((x:ℂ)+Complex.I))
  have hu := (paper_smooth_jet_asymptotics smoothCircle_poissonH1 zero_lt_one le_rfl zero_le_one
    (show 0 < (1/2:ℝ) by norm_num) (circle_holder_remainder x) 1).2
  rw [circle_smoothBeta] at hu
  have hu' := hu (by positivity)
  rw [circle_sharp_constant]
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro η hη
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have hJ := smoothCircle_jet_lower x n
    have hD : (0:ℝ) < (n+1:ℕ) := by positivity
    have hA : Real.exp (((n+1:ℕ):ℝ)*smoothCircleWeight x) = B^(n+1) := by
      rw [smoothCircleWeight,show Real.log ‖(x:ℂ)+Complex.I‖ = Real.log B from rfl,
        ← Real.log_pow,Real.exp_log (pow_pos hB _)]
    rw [hA]
    apply hη.trans_le
    apply (le_div_iff₀ (mul_pos (pow_pos hB _) hD)).mpr
    convert hJ using 1
    change B⁻¹*(B^(n+1)*((n+1:ℕ):ℝ)) = ((n+1:ℕ):ℝ)*B^n
    rw [pow_succ]
    field_simp [hB.ne']
  · intro η hη
    have hm : B⁻¹ < (B⁻¹+η)/2 := by linarith
    have hh := hu' ((B⁻¹+η)/2) (by simpa only [pow_one,circle_sharp_constant] using hm)
    filter_upwards [hh] with d hd
    have hl : (B⁻¹+η)/2 < η := by
      change B⁻¹ < η at hη
      linarith
    exact (by simpa only [pow_one] using hd : _ ≤ (B⁻¹+η)/2).trans_lt hl
end FHKL.MarkovV091
