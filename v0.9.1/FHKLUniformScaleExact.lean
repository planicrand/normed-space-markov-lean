import FHKLUniformScaleKernel

open Set MeasureTheory FHKL.Completion
set_option maxHeartbeats 1400000
noncomputable section
namespace FHKL.MarkovV091

def unitKernel (c h t : ℝ) : ℝ := (1/Real.pi)*kernel c h t

theorem unitKernel_nonneg {c h : ℝ} (hh : 0 < h) (t : ℝ) : 0 ≤ unitKernel c h t := by
  unfold unitKernel kernel
  positivity

theorem unitKernel_continuous {c h : ℝ} (hh : 0 < h) : Continuous (unitKernel c h) := by
  have hK : Continuous (kernel c h) := continuous_const.div
    (((continuous_id.sub continuous_const).pow 2).add continuous_const) (fun _ => by positivity)
  exact continuous_const.mul hK

theorem unitKernel_mass {c h : ℝ} (hh : 0 < h) :
    Integrable (unitKernel c h) ∧ (∫ t, unitKernel c h t) = 1 := by
  obtain ⟨hi,hm⟩ := integrable_kernel_and_mass c h hh
  refine ⟨hi.const_mul _,?_⟩
  unfold unitKernel
  rw [integral_const_mul,hm,one_div,inv_mul_cancel₀ Real.pi_ne_zero]

theorem unitKernel_set_mass {c h : ℝ} (hh : 0 < h) (s : Set ℝ) :
    (∫ t in s, unitKernel c h t) ≤ 1 := by
  have h := unitKernel_mass (c := c) hh
  rw [← h.2]
  exact setIntegral_le_integral h.1 (Filter.Eventually.of_forall (unitKernel_nonneg hh))

theorem unitKernel_linear {c h : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8) (hc : |c| ≤ 1/8) :
    |∫ t in (-(1/2):ℝ)..(1/2), unitKernel c h t * t| ≤ 2*|c| := by
  let F (t : ℝ) := unitKernel c h t * (t-c)
  let rho : ℝ := 1/2-|c|
  let l := c-rho
  let r := c+rho
  have hρ : 3/8 ≤ rho := by dsimp [rho]; linarith
  have habs := abs_le.mp (le_refl |c|)
  have hl : -(1/2:ℝ) ≤ l := by dsimp [l,rho]; linarith [habs.1]
  have hr : r ≤ (1/2:ℝ) := by dsimp [r,rho]; linarith [habs.2]
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hFin : ∀ u v, IntervalIntegrable F volume u v :=
    fun u v => ((unitKernel_continuous hh).mul (continuous_id.sub continuous_const)).intervalIntegrable u v
  have hsym : (∫ t in l..r, F t) = 0 := by
    let G (t : ℝ) := unitKernel 0 h t * t
    have hG (t : ℝ) : G (-t) = -G t := by dsimp [G,unitKernel,kernel]; ring_nf
    have he : F = fun t => G (t-c) := by funext t; simp [F,G,unitKernel,kernel]
    rw [he,intervalIntegral.integral_comp_sub_right,show l-c = -rho by dsimp [l]; ring,
      show r-c = rho by dsimp [r]; ring]
    have h := intervalIntegral.integral_comp_neg G (a := -rho) (b := rho)
    rw [neg_neg] at h
    simp_rw [hG,intervalIntegral.integral_neg] at h
    linarith
  have hL : |∫ t in (-(1/2):ℝ)..l, F t| ≤ (1/2)*(l+1/2) := by
    rw [← Real.norm_eq_abs]
    convert intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := 1/2)
      (a := -(1/2)) (b := l) ?_ using 1
    · rw [abs_of_nonneg (by linarith)]
      ring
    · intro t ht
      rw [uIoc_of_le hl] at ht
      rw [Real.norm_eq_abs]
      apply linearKernel_abs_le_half hh hh'
      have ht' := ht.2
      dsimp [l] at ht'
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hR : |∫ t in r..(1/2:ℝ), F t| ≤ (1/2)*(1/2-r) := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := 1/2)
      (a := r) (b := 1/2) (by
        intro t ht
        rw [uIoc_of_le hr] at ht
        rw [Real.norm_eq_abs]
        apply linearKernel_abs_le_half hh hh'
        have ht' := ht.1
        dsimp [r] at ht'
        rw [abs_of_nonneg (by linarith)]
        linarith)).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hr)])
  have hSum := intervalIntegral.integral_add_adjacent_intervals (hFin (-(1/2)) l) (hFin l r)
  rw [hsym,add_zero] at hSum
  have hFull := intervalIntegral.integral_add_adjacent_intervals (hFin (-(1/2)) r) (hFin r (1/2))
  rw [← hSum] at hFull
  have hF : |∫ t in (-(1/2):ℝ)..(1/2), F t| ≤ |c| := by
    rw [← hFull]
    have h := (abs_add_le _ _).trans (add_le_add hL hR)
    dsimp [l,r,rho] at h
    linarith
  let H := unitKernel c h
  have hH : IntervalIntegrable H volume (-(1/2)) (1/2) := (unitKernel_continuous hh).intervalIntegrable _ _
  have hN : 0 ≤ ∫ t in (-(1/2):ℝ)..(1/2), H t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun t _ => unitKernel_nonneg hh t)
  have hM : (∫ t in (-(1/2):ℝ)..(1/2), H t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact unitKernel_set_mass hh _
  have he : (fun t => unitKernel c h t * t) = fun t => F t+c*H t := by
    funext t
    dsimp [F,H]
    ring
  rw [he,intervalIntegral.integral_add (hFin _ _) (hH.const_mul c),intervalIntegral.integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hN]
  linarith [mul_le_mul_of_nonneg_left hM (abs_nonneg c)]

def smoothOuterSet : Set ℝ := (Icc (-(1/2):ℝ) (1/2))ᶜ
def smoothOuterEnvelope (t : ℝ) : ℝ := (Real.log 2+Real.log (1+|t|))/t^2
def smoothOuterConstant : ℝ := (4/Real.pi)*∫ t in smoothOuterSet, smoothOuterEnvelope t

theorem smoothOuterEnvelope_nonneg (t : ℝ) : 0 ≤ smoothOuterEnvelope t := by
  unfold smoothOuterEnvelope
  exact div_nonneg (add_nonneg (Real.log_nonneg (by norm_num))
    (Real.log_nonneg (by linarith [abs_nonneg t]))) (sq_nonneg t)

theorem smoothOuterSet_abs {t : ℝ} (ht : t ∈ smoothOuterSet) : (1/2:ℝ) < |t| := by
  by_contra! he
  exact ht (abs_le.mp he)

theorem smoothOuterEnvelope_integrable : IntegrableOn smoothOuterEnvelope smoothOuterSet := by
  have hI₁ := (integrable_kernel_and_mass 0 1 zero_lt_one).1
  have hI₂ := integrable_kernel_weightLog 0 1 zero_lt_one
  have hD := ((hI₁.const_mul (2*Real.log 2)).add hI₂).const_mul 5
  have hM : Measurable smoothOuterEnvelope := by
    unfold smoothOuterEnvelope
    exact (measurable_const.add (Real.measurable_log.comp
      (measurable_const.add continuous_abs.measurable))).div (measurable_id.pow_const 2)
  apply hD.integrableOn.mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with t ht
  have ht' := smoothOuterSet_abs ht
  have hp : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp (by linarith : 0 < |t|))
  have hden : 1+t^2 ≤ 5*t^2 := by
    have hb := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) ht'.le 2
    rw [sq_abs] at hb
    linarith
  have hlog : Real.log (1+|t|) ≤ Real.log 2+FHKL.weightLog t := by
    unfold FHKL.weightLog
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : max 1 |t| ≠ 0)]
    exact Real.log_le_log (by positivity)
      (by linarith [le_max_left (1:ℝ) |t|,le_max_right (1:ℝ) |t|])
  have hU : 0 ≤ 2*Real.log 2+FHKL.weightLog t := by
    unfold FHKL.weightLog
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (le_max_left _ _))
  rw [Real.norm_eq_abs,abs_of_nonneg (smoothOuterEnvelope_nonneg t)]
  change smoothOuterEnvelope t ≤ 5*((2*Real.log 2)*kernel 0 1 t+kernel 0 1 t*FHKL.weightLog t)
  simp only [kernel,sub_zero,one_pow]
  calc
    _ ≤ (2*Real.log 2+FHKL.weightLog t)/t^2 :=
      div_le_div_of_nonneg_right (by linarith) hp.le
    _ ≤ 5*(2*Real.log 2+FHKL.weightLog t)/(1+t^2) := by
      apply (div_le_div_iff₀ hp (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hden hU]
    _ = _ := by ring

theorem smoothOuterConstant_nonneg : 0 ≤ smoothOuterConstant := by
  unfold smoothOuterConstant
  exact mul_nonneg (by positivity) (integral_nonneg fun t => smoothOuterEnvelope_nonneg t)

theorem unitKernel_outer {Q : ℝ → ℝ} {c h : ℝ} (hh : 0 < h) (hc : |c| ≤ 1/8)
    (hQ : ∀ t, -Real.log 2 ≤ Q t ∧ Q t ≤ Real.log (1+|t|)) :
    |∫ t in smoothOuterSet, unitKernel c h t * Q t| ≤ h*smoothOuterConstant := by
  have hI := smoothOuterEnvelope_integrable.const_mul (4*h/Real.pi)
  rw [← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le (f := fun t => unitKernel c h t * Q t) hI ?_
  · refine hi.trans_eq ?_
    unfold smoothOuterConstant
    rw [integral_const_mul]
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
    have hta := smoothOuterSet_abs ht
    have hK := tail_kernel_bound hh (by linarith : 0 < |t|) (by linarith : |c| ≤ |t|/2)
    have hQ' : |Q t| ≤ Real.log 2+Real.log (1+|t|) :=
      abs_le.mpr ⟨by linarith [(hQ t).1,Real.log_nonneg (show 1 ≤ 1+|t| from le_add_of_nonneg_right (abs_nonneg _))],
        by linarith [(hQ t).2, Real.log_nonneg (show 1 ≤ (2:ℝ) by norm_num)]⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (unitKernel_nonneg hh t)]
    calc
      _ ≤ ((1/Real.pi)*(4*h/t^2))*|Q t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (abs_nonneg _)
      _ ≤ ((1/Real.pi)*(4*h/t^2))*(Real.log 2+Real.log (1+|t|)) :=
        mul_le_mul_of_nonneg_left hQ' (by positivity)
      _ = _ := by unfold smoothOuterEnvelope; ring

theorem unitKernel_remainder {Q : ℝ → ℝ} {a c h r : ℝ} {ω : ℝ → ℝ}
    (hh : 0 < h) (hr : 0 < r) (hr' : r ≤ 1/8) (hc : |c| ≤ r)
    (hQ : poissonH1 Q) (hω : MonotoneOn ω (Ioi 0))
    (hrem : ∀ t, |t| ≤ 1/2 → |Q t-a*t| ≤ |t| * ω |t|) :
    (0 ≤ ∫ t in 2*r..(1/2), ω t/t) ∧
    |∫ t in (-(1/2):ℝ)..(1/2), unitKernel c h t*(Q t-a*t)| ≤
      2*r*ω (2*r)+(8*h/Real.pi)*(∫ t in 2*r..(1/2), ω t/t) := by
  have hp : 0 < 2*r := by positivity
  have hcut : 2*r ≤ 1/2 := by linarith
  have hωn (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) : 0 ≤ ω t := by
    have he := (abs_nonneg (Q t-a*t)).trans (hrem t (by rw [abs_of_pos ht]; exact ht'))
    rw [abs_of_pos ht] at he
    exact nonneg_of_mul_nonneg_right he ht
  let F (t : ℝ) := unitKernel c h t*(Q t-a*t)
  let W (t : ℝ) := ω t/t
  let B := 4*h/Real.pi
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFC : ∀ u v, IntervalIntegrable F volume u v := by
    intro u v
    have hi : Integrable (fun t => unitKernel c h t*Q t) := by
      unfold unitKernel
      simpa only [mul_assoc] using (kernel_integrable_of_H1 hQ c h hh).const_mul (1/Real.pi)
    have hj : IntervalIntegrable (fun t : ℝ => unitKernel c h t*(a*t)) volume u v :=
      ((unitKernel_continuous hh).mul (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have he : F = fun t => unitKernel c h t*Q t-unitKernel c h t*(a*t) := by
      funext t
      simp [F,mul_sub]
    rw [he]
    exact hi.intervalIntegrable.sub hj
  have hWI : IntervalIntegrable W volume (2*r) (1/2) := by
    have hO : IntervalIntegrable ω volume (2*r) (1/2) := by
      apply MonotoneOn.intervalIntegrable
      rw [uIcc_of_le hcut]
      exact hω.mono (fun t ht => hp.trans_le ht.1)
    have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc (2*r) (1/2)) := by
      rw [uIcc_of_le hcut]
      exact continuousOn_id.inv₀ (fun t ht => (hp.trans_le ht.1).ne')
    simpa only [W,div_eq_mul_inv] using hO.mul_continuousOn hInv
  have hBI := hWI.const_mul B
  have hBIn : IntervalIntegrable (fun t : ℝ => B*W (-t)) volume (-(1/2)) (-(2*r)) := by
    exact (IntervalIntegrable.iff_comp_neg (f := fun t : ℝ => B*W t) (a := 1/2) (b := 2*r) (by exact enorm_ne_top)).mp hBI.symm
  have hWn : 0 ≤ ∫ t in 2*r..(1/2), W t :=
    intervalIntegral.integral_nonneg hcut (by
      intro t ht
      exact div_nonneg (hωn t (hp.trans_le ht.1) ht.2) (hp.trans_le ht.1).le)
  have hm (t : ℝ) (ht : 2*r ≤ |t|) (ht' : |t| ≤ 1/2) : ‖F t‖ ≤ B*W |t| := by
    have ht₀ := hp.trans_le ht
    have hk := tail_kernel_bound hh ht₀ (by linarith : |c| ≤ |t|/2)
    rw [Real.norm_eq_abs,show F t = unitKernel c h t*(Q t-a*t) by rfl,abs_mul,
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
  have hRight : |∫ t in 2*r..(1/2), F t| ≤ B*(∫ t in 2*r..(1/2), W t) := by
    rw [← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hcut (Filter.Eventually.of_forall ?_) hBI
    intro t ht
    have ht₀ := hp.trans ht.1
    simpa only [abs_of_pos ht₀] using hm t (by simpa [abs_of_pos ht₀] using ht.1.le)
      (by simpa [abs_of_pos ht₀] using ht.2)
  have hLeft : |∫ t in (-(1/2):ℝ)..(-(2*r)), F t| ≤ B*(∫ t in 2*r..(1/2), W t) := by
    rw [← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
    have hle : -(1/2:ℝ) ≤ -(2*r) := neg_le_neg hcut
    have h := intervalIntegral.norm_integral_le_of_norm_le (f := F) hle (Filter.Eventually.of_forall ?_) hBIn
    · have he := intervalIntegral.integral_comp_neg (fun x : ℝ => B*W x)
        (a := -(1/2)) (b := -(2*r))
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
        rw [Real.norm_eq_abs,show F t = unitKernel c h t*(Q t-a*t) by rfl,abs_mul,
          abs_of_nonneg (unitKernel_nonneg hh t),mul_comm (unitKernel c h t)]
        apply mul_le_mul_of_nonneg_right _ (unitKernel_nonneg hh t)
        refine (hrem t (ht'.trans hcut)).trans ?_
        by_cases he : t = 0
        · simpa [he] using hNearC
        · have htn := abs_pos.mpr he
          exact mul_le_mul ht' (hω htn hp ht') (hωn _ htn (ht'.trans hcut)) hp.le
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hle]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (unitKernel_set_mass (c:=c) hh (Ioc (-(2*r)) (2*r))) hNearC
  have ha := intervalIntegral.integral_add_adjacent_intervals (hFC (-(1/2)) (-(2*r))) (hFC (-(2*r)) (2*r))
  have hb := intervalIntegral.integral_add_adjacent_intervals (hFC (-(1/2)) (2*r)) (hFC (2*r) (1/2))
  refine ⟨hWn,?_⟩
  change |∫ t in (-(1/2):ℝ)..(1/2), F t| ≤ _
  rw [← hb,← ha]
  have hh' := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hLeft hNear)) hRight)
  dsimp only [B] at hh'
  linarith only [hh',show 4*h/Real.pi*(∫ t in 2*r..(1/2), W t)+4*h/Real.pi*(∫ t in 2*r..(1/2), W t)
    = (8*h/Real.pi)*(∫ t in 2*r..(1/2), ω t/t) by unfold W; ring]


theorem uniform_scale_at_rect {Q ω : ℝ → ℝ} {a c h r : ℝ} (hQm : Measurable Q)
    (hQ : ∀ t, -Real.log 2 ≤ Q t ∧ Q t ≤ Real.log (1+|t|))
    (ha : |a| ≤ 1) (hω : MonotoneOn ω (Ioi 0))
    (hrem : ∀ t, |t| ≤ 1/2 → |Q t-a*t| ≤ |t| *ω |t|)
    (hh : 0 < h) (hh' : h ≤ r) (hc : |c| ≤ r) (hr' : r ≤ 1/8) :
    |generalPoisson Q c h| ≤ r*(smoothOuterConstant+2)+2*r*ω (2*r)+
      (8*r/Real.pi)*(∫ t in 2*r..(1/2), ω t/t) := by
  have hr := hh.trans_le hh'
  have hH := poissonH1_of_log_bounds hQm hQ
  have hI : Integrable (fun t => unitKernel c h t*Q t) := by
    unfold unitKernel
    simpa only [mul_assoc] using (kernel_integrable_of_H1 hH c h hh).const_mul (1/Real.pi)
  have hE : generalPoisson Q c h = ∫ t, unitKernel c h t*Q t := by
    unfold generalPoisson unitKernel
    simp only [← integral_const_mul,mul_assoc]
  have hSplit := integral_add_compl (s := Icc (-(1/2):ℝ) (1/2)) measurableSet_Icc hI
  rw [hE,← hSplit]
  have hOut := unitKernel_outer hh (hc.trans hr') hQ
  have hLin := unitKernel_linear hh (hh'.trans hr') (hc.trans hr')
  obtain ⟨hn,hRem⟩ := unitKernel_remainder hh hr hr' hc hH hω hrem
  let u : ℝ := -(1/2)
  let v : ℝ := 1/2
  have huv : u ≤ v := by norm_num [u,v]
  have hCenter : (∫ t in Icc u v, unitKernel c h t*Q t) =
      a*(∫ t in u..v, unitKernel c h t*t)+(∫ t in u..v, unitKernel c h t*(Q t-a*t)) := by
    have hLinI : IntervalIntegrable (fun t => unitKernel c h t*t) volume u v :=
      ((unitKernel_continuous hh).mul continuous_id).intervalIntegrable _ _
    have hQI := hI.intervalIntegrable (a := u) (b := v)
    have hRemI : IntervalIntegrable (fun t => unitKernel c h t*(Q t-a*t)) volume u v := by
      have he : (fun t => unitKernel c h t*(Q t-a*t)) =
          (fun t => unitKernel c h t*Q t-a*(unitKernel c h t*t)) := by
        funext t
        ring
      rw [he]
      exact hQI.sub (hLinI.const_mul a)
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le huv,
      ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add (hLinI.const_mul a) hRemI]
    congr 1
    funext t
    ring
  rw [hCenter]
  have hLin' : |a*(∫ t in u..v, unitKernel c h t*t)| ≤ 2*r := by
    rw [abs_mul]
    have hL : |∫ t in u..v, unitKernel c h t*t| ≤ 2*r :=
      hLin.trans (mul_le_mul_of_nonneg_left hc (by norm_num))
    simpa only [one_mul] using mul_le_mul ha hL (abs_nonneg _) zero_le_one
  have hO := mul_le_mul_of_nonneg_right hh' smoothOuterConstant_nonneg
  have hR := mul_le_mul_of_nonneg_right
    (show 8*h/Real.pi ≤ 8*r/Real.pi from
      div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) hn
  have hh₀ := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hLin' hRem)) hOut)
  exact hh₀.trans (by linarith only [hO,hR])

/-- The exact quantitative scale in the manuscript, with its original constants. -/
theorem paper_uniform_smooth_scaling {Q ω : ℝ → ℝ} {a R e : ℝ} (hQm : Measurable Q)
    (_hQ0 : Q 0 = 0) (hQ : ∀ t, -Real.log 2 ≤ Q t ∧ Q t ≤ Real.log (1+|t|))
    (ha : |a| ≤ 1) (hω : MonotoneOn ω (Ioi 0))
    (_hωb : ∀ t ∈ Ioc (0:ℝ) (1/2), ω t ≤ 3)
    (hrem : ∀ t, |t| ≤ 1/2 → |Q t-a*t| ≤ |t| *ω |t|)
    (hR : 1 ≤ R) (he : 0 < e) (he' : e ≤ 1/(8*R))
    (w : ℂ) (hW : ‖w‖ ≤ R) (hWi : 0 < w.im) :
    |generalPoisson Q ((e:ℂ)*w).re ((e:ℂ)*w).im| ≤
      R*e*(smoothOuterConstant+2)+2*(R*e)*ω (2*(R*e))+
        (8*(R*e)/Real.pi)*(∫ t in 2*(R*e)..(1/2), ω t/t) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hrad : R*e ≤ 1/8 := by
    have h := (le_div_iff₀ (show 0 < 8*R by positivity)).mp he'
    nlinarith only [h]
  have hir : 0 < e*w.im := mul_pos he hWi
  have hi := mul_le_mul_of_nonneg_left ((Complex.im_le_norm w).trans hW) he.le
  have hRe := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hW) he.le
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  apply uniform_scale_at_rect hQm hQ ha hω hrem hir _ _ hrad
  · simpa only [mul_comm e R] using hi
  · rw [abs_mul,abs_of_pos he]
    simpa only [mul_comm e R] using hRe

end FHKL.MarkovV091
