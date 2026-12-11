import FHKLGeneralCornerRemainder

open Set MeasureTheory Filter FHKL.Completion
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091

def halfCornerIntegral (δ c h : ℝ) := ∫ t in (0:ℝ)..δ, unitKernel c h t*t

theorem halfCornerIntegral_split {δ c h : ℝ} (hh : 0 < h) :
    halfCornerIntegral δ c h =
      h/(2*Real.pi)*(Real.log ((δ-c)^2+h^2)-Real.log (c^2+h^2)) +
        c*(∫ t in (0:ℝ)..δ, unitKernel c h t) := by
  let H := unitKernel c h
  let f (t : ℝ) := H t*(t-c)
  let F (t : ℝ) := h/(2*Real.pi)*Real.log ((t-c)^2+h^2)
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have hp : 0 < (t-c)^2+h^2 := by positivity
    have hD := ((((hasDerivAt_id t).sub_const c).pow 2).add_const (h^2)).log hp.ne'
    have h := hD.const_mul (h/(2*Real.pi))
    convert h using 1
    dsimp [f,H,unitKernel,kernel]
    field_simp [hp.ne',Real.pi_ne_zero]
  have hfc : Continuous f := (unitKernel_continuous hh).mul (continuous_id.sub continuous_const)
  have hhi : IntervalIntegrable H volume 0 δ := (unitKernel_continuous hh).intervalIntegrable _ _
  have he : (fun t => H t*t) = fun t => f t+c*H t := by
    funext t
    dsimp [f]
    ring
  unfold halfCornerIntegral
  change (∫ t in (0:ℝ)..δ, H t*t) = _
  rw [he,intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hhi.const_mul c),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hfc.intervalIntegrable _ _)]
  dsimp [F]
  rw [zero_sub,neg_sq]
  ring

def halfLogBudget (δ : ℝ) : ℝ :=
  |Real.log (δ^2/4)|+|Real.log (4*δ^2)|

def halfCornerBudget (δ R : ℝ) : ℝ :=
  R+R/(2*Real.pi)*halfLogBudget δ+(1+(2*R)^2)/Real.pi

theorem halfCornerBudget_nonneg {δ R : ℝ} (hR : 0 ≤ R) : 0 ≤ halfCornerBudget δ R := by
  unfold halfCornerBudget halfLogBudget
  positivity

/-- The one-sided leading term, with an explicit (not optimized) uniform constant. -/
theorem halfCornerIntegral_estimate {δ R e c h : ℝ} (he : 0 < e) (hR : 1 ≤ R)
    (hh : 0 < h) (hh' : h ≤ R*e) (hc : |c| ≤ R*e) (heR : R*e ≤ δ/4) :
    |halfCornerIntegral δ c h - h/Real.pi*Real.log (1/e)| ≤ halfCornerBudget δ R*e := by
  have hRp : 0 < R := by linarith
  have hd : 0 < δ := by nlinarith [mul_pos hRp he]
  have hc' : -R*e ≤ c ∧ c ≤ R*e := by have h := abs_le.mp hc; constructor <;> linarith
  have h₀ : δ^2/4 ≤ (δ-c)^2+h^2 := by
    have hp : δ/2 ≤ δ-c := by linarith [hc'.2]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ δ/2) hp 2,sq_nonneg h]
  have h₁ : (δ-c)^2+h^2 ≤ 4*δ^2 := by
    have hp : δ-c ≤ 3*δ/2 := by linarith [hc'.1]
    have hhδ : h ≤ δ/2 := by linarith
    nlinarith [pow_le_pow_left₀ (by linarith [hc'.2] : 0 ≤ δ-c) hp 2,
      pow_le_pow_left₀ hh.le hhδ 2,sq_nonneg δ]
  have hlog : |Real.log ((δ-c)^2+h^2)| ≤ halfLogBudget δ := by
    have hl := Real.log_le_log (by positivity : 0 < δ^2/4) h₀
    have hu := Real.log_le_log (by positivity : 0 < (δ-c)^2+h^2) h₁
    unfold halfLogBudget
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith [neg_abs_le (Real.log (δ^2/4)),abs_nonneg (Real.log (4*δ^2))]
    · linarith [le_abs_self (Real.log (4*δ^2)),abs_nonneg (Real.log (δ^2/4))]
  let z := Real.sqrt (c^2+h^2)
  let u := z/e
  have hz : 0 < z := Real.sqrt_pos.2 (by positivity)
  have hzsq : z^2 = c^2+h^2 := Real.sq_sqrt (by positivity)
  have huz : 0 < u := div_pos hz he
  have hzupper : z ≤ 2*(R*e) := by
    have hcs := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rw [sq_abs] at hcs
    have hhs := pow_le_pow_left₀ hh.le hh' 2
    exact (sq_le_sq₀ hz.le (by positivity)).mp (by nlinarith [sq_nonneg (R*e)])
  have huupper : u ≤ 2*R := (div_le_iff₀ he).mpr (by linarith)
  have hhz : h ≤ z := (sq_le_sq₀ hh.le hz.le).mp (by nlinarith [sq_nonneg c])
  have hLogU : u*|Real.log u| ≤ 1+(2*R)^2 := by
    rcases le_or_gt 1 u with hu | hu
    · rw [abs_of_nonneg (Real.log_nonneg hu)]
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos huz) huz.le
      have h' := pow_le_pow_left₀ huz.le huupper 2
      nlinarith only [h,h',huz.le]
    · rw [abs_of_nonpos (Real.log_nonpos huz.le hu.le),← Real.log_inv]
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr huz)) huz.le
      rw [mul_sub,mul_inv_cancel₀ huz.ne',mul_one] at h
      nlinarith only [h,huz.le,sq_nonneg (2*R)]
  have eh : h*|Real.log u| ≤ e*(1+(2*R)^2) := by
    have heq : e*u = z := by dsimp [u]; field_simp [he.ne']
    calc
      _ ≤ (e*u)*|Real.log u| := mul_le_mul_of_nonneg_right (hhz.trans_eq heq.symm) (abs_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hLogU he.le
  have hLogEq : -(h/(2*Real.pi))*Real.log (c^2+h^2)-h/Real.pi*Real.log (1/e)
      = -(h/Real.pi)*Real.log u := by
    rw [← hzsq,Real.log_pow,Real.log_div one_ne_zero he.ne']
    unfold u
    rw [Real.log_div hz.ne' he.ne',Real.log_one]
    ring
  have hI₀ : 0 ≤ ∫ t in (0:ℝ)..δ, unitKernel c h t :=
    intervalIntegral.integral_nonneg hd.le fun t _ => unitKernel_nonneg hh t
  have hI₁ : (∫ t in (0:ℝ)..δ, unitKernel c h t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le hd.le]
    exact unitKernel_set_mass hh _
  rw [halfCornerIntegral_split hh]
  set J : ℝ := ∫ t in (0:ℝ)..δ, unitKernel c h t
  rw [show h/(2*Real.pi)*(Real.log ((δ-c)^2+h^2)-Real.log (c^2+h^2)) + c*J -
      h/Real.pi*Real.log (1/e) =
      h/(2*Real.pi)*Real.log ((δ-c)^2+h^2) +
        (-(h/(2*Real.pi))*Real.log (c^2+h^2)-h/Real.pi*Real.log (1/e))+c*J by ring,
      hLogEq]
  have hA : |h/(2*Real.pi)*Real.log ((δ-c)^2+h^2)| ≤ (R*e)/(2*Real.pi)*halfLogBudget δ := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < h/(2*Real.pi))]
    exact mul_le_mul (div_le_div_of_nonneg_right hh' (by positivity)) hlog (abs_nonneg _) (by positivity)
  have hB : |-(h/Real.pi)*Real.log u| ≤ e*(1+(2*R)^2)/Real.pi := by
    rw [abs_mul,abs_neg,abs_of_pos (by positivity : 0 < h/Real.pi),div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right eh Real.pi_pos.le
  have hC : |c*J| ≤ R*e := by
    rw [abs_mul,abs_of_nonneg hI₀]
    simpa only [mul_one] using mul_le_mul hc hI₁ hI₀ (by positivity)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA hB)) hC)).trans_eq ?_
  unfold halfCornerBudget
  ring

end FHKL.MarkovV091
