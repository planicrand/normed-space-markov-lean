import FHKLGeneralCornerAffine
open Set MeasureTheory Filter FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
namespace FHKL.MarkovV091

def centeredWeight (Q : ℝ → ℝ) (x : ℝ) (t : ℝ) := Q (x+t)-Q x

theorem centeredWeight_H1 {Q : ℝ → ℝ} (hQ : poissonH1 Q) (x : ℝ) :
    poissonH1 (centeredWeight Q x) := by
  have hs : Integrable (fun t => kernel 0 1 t*Q (x+t)) := by
    have h := (kernel_integrable_of_H1 hQ x 1 zero_lt_one).comp_add_left x
    convert h using 1
    funext t
    unfold kernel
    ring_nf
  have ht := hs.sub ((integrable_kernel_and_mass 0 1 zero_lt_one).1.mul_const (Q x))
  refine ⟨(hQ.1.comp (measurable_const.add measurable_id)).sub measurable_const,?_⟩
  convert ht.abs using 1
  funext t
  change |Q (x+t)-Q x|/(1+t^2) = |kernel 0 1 t*Q (x+t)-kernel 0 1 t*Q x|
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ kernel 0 1 t by unfold kernel; positivity)]
  unfold kernel
  simp only [sub_zero,one_pow]
  ring

theorem centeredWeight_Poisson {Q : ℝ → ℝ} (hQ : poissonH1 Q) (x c h : ℝ) (hh : 0 < h) :
    generalPoisson Q (x+c) h - Q x = ∫ t, unitKernel c h t * centeredWeight Q x t := by
  have hI : Integrable (fun t => unitKernel c h t*Q (x+t)) := by
    unfold unitKernel
    have ht := (kernel_integrable_of_H1 hQ (x+c) h hh).comp_add_left x
    have he : (fun t => (1/Real.pi)*(kernel (x+c) h (x+t)*Q (x+t))) =
        fun t => (1/Real.pi)*(kernel c h t*Q (x+t)) := by
      funext t
      unfold kernel
      ring_nf
    have hg : Integrable (fun t => (1/Real.pi)*(kernel c h t*Q (x+t))) :=
      he ▸ ht.const_mul (1/Real.pi)
    simpa only [mul_assoc] using hg
  have hM := unitKernel_mass (c:=c) hh
  have hshift : generalPoisson Q (x+c) h = ∫ t, unitKernel c h t*Q (x+t) := by
    unfold generalPoisson unitKernel
    rw [← integral_const_mul, ← integral_add_left_eq_self x
      (f := fun t => (1/Real.pi)*(kernel (x+c) h t*Q t))]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by unfold kernel; ring_nf
  unfold centeredWeight
  simp_rw [mul_sub]
  rw [integral_sub hI (hM.1.mul_const _),integral_mul_const,hM.2,one_mul,hshift]

def cornerOuter (Q : ℝ → ℝ) (δ : ℝ) : ℝ :=
  (4/Real.pi)*∫ t in (Icc (-δ) δ)ᶜ, |Q t|/t^2

theorem cornerOuter_nonneg (Q : ℝ → ℝ) (δ : ℝ) : 0 ≤ cornerOuter Q δ := by
  unfold cornerOuter
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem cornerOuter_bound {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {δ c h : ℝ} (hδ : 0 < δ) (hc : |c| ≤ δ/4) (hh : 0 < h) :
    |∫ t in (Icc (-δ) δ)ᶜ, unitKernel c h t*Q t| ≤ h*cornerOuter Q δ := by
  let S := (Icc (-δ) δ)ᶜ
  let A := 1+(δ^2)⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdom : IntegrableOn (fun t : ℝ => |Q t|/t^2) S := by
    apply (hQ.2.const_mul A).integrableOn.mono'
    · exact (((continuous_abs.measurable.comp hQ.1).div
        (measurable_id.pow_const 2))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
      have hta : δ < |t| := by
        by_contra! he
        exact ht (abs_le.mp he)
      have htp := hδ.trans hta
      have hD : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp htp)
      have hsq := pow_le_pow_left₀ hδ.le hta.le 2
      rw [sq_abs] at hsq
      have he : 1+t^2 ≤ A*t^2 := by
        have h := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (sq_nonneg δ))
        rw [mul_inv_cancel₀ (pow_ne_zero _ hδ.ne')] at h
        dsimp [A]
        nlinarith only [h]
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |Q t|/t^2)]
      change _ ≤ A*(|Q t|/(1+t^2))
      rw [← mul_div_assoc,div_le_div_iff₀ hD (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (Q t))]
  rw [← Real.norm_eq_abs]
  have he := norm_integral_le_of_norm_le (f := fun t => unitKernel c h t*Q t)
    (hdom.const_mul (4*h/Real.pi)) ?_
  · refine he.trans_eq ?_
    unfold cornerOuter
    rw [integral_const_mul]
    ring
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
    have hta : δ < |t| := by
      by_contra! he
      exact ht (abs_le.mp he)
    have hk := tail_kernel_bound hh (hδ.trans hta) (by linarith : |c| ≤ |t|/2)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (unitKernel_nonneg hh t)]
    change _ ≤ (4*h/Real.pi)*(|Q t|/t^2)
    calc
      _ ≤ ((1/Real.pi)*(4*h/t^2))*|Q t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) (abs_nonneg _)
      _ = _ := by ring


def cornerLinear (a b t : ℝ) : ℝ := a*max t 0-b*max (-t) 0

theorem cornerLinear_continuous (a b : ℝ) : Continuous (cornerLinear a b) := by
  unfold cornerLinear
  fun_prop

theorem integral_cornerLinear {δ c h a b : ℝ} (hδ : 0 ≤ δ) (hh : 0 < h) :
    (∫ t in -δ..δ, unitKernel c h t * cornerLinear a b t) =
      a*halfCornerIntegral δ c h-b*halfCornerIntegral δ (-c) h := by
  let f (t : ℝ) := unitKernel c h t*cornerLinear a b t
  have hf : Continuous f := (unitKernel_continuous hh).mul (cornerLinear_continuous a b)
  have hp : (∫ t in (0:ℝ)..δ, f t) = a*halfCornerIntegral δ c h := by
    rw [halfCornerIntegral,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hδ] at ht
    have hn : -t ≤ 0 := neg_nonpos.mpr ht.1
    simp only [f,cornerLinear,max_eq_left ht.1,max_eq_right hn,mul_zero,sub_zero]
    ring
  have hm : (∫ t in -δ..(0:ℝ), f t) = -(b*halfCornerIntegral δ (-c) h) := by
    have he := intervalIntegral.integral_comp_neg f (a := 0) (b := δ)
    simp only [neg_zero] at he
    rw [← he,halfCornerIntegral,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hδ] at ht
    have hn : -t ≤ 0 := neg_nonpos.mpr ht.1
    have hk : unitKernel c h (-t) = unitKernel (-c) h t := by
      unfold unitKernel kernel
      ring_nf
    simp only [f,cornerLinear,max_eq_right hn,neg_neg,max_eq_left ht.1,mul_zero,zero_sub,hk]
    ring
  change (∫ t in -δ..δ, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-δ) 0)
    (hf.intervalIntegrable 0 δ),hp,hm]
  ring

/-- The paper's (H2): two one-sided slopes, with common nondecreasing remainder modulus. -/
def CornerH2 (Q : ℝ → ℝ) (x δ a b : ℝ) (ω : ℝ → ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ MonotoneOn ω (Ioc 0 δ) ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
  ∀ t, |t| ≤ δ → |centeredWeight Q x t-cornerLinear a b t| ≤ |t| *ω |t|

def cornerScaleBudget (Q : ℝ → ℝ) (x δ a b R : ℝ) : ℝ :=
  R*cornerOuter (centeredWeight Q x) δ+(|a|+|b|)*halfCornerBudget δ R

theorem cornerScaleBudget_nonneg (Q : ℝ → ℝ) (x δ a b : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ cornerScaleBudget Q x δ a b R := by
  unfold cornerScaleBudget
  exact add_nonneg (mul_nonneg (by linarith) (cornerOuter_nonneg _ _))
    (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (halfCornerBudget_nonneg (by linarith)))

theorem paper_general_corner_estimate {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω)
    {R e : ℝ} (hR : 1 ≤ R) (he : 0 < e) (he' : e ≤ δ/(4*R))
    (w : ℂ) (hw : ‖w‖ ≤ R) (hwi : 0 < w.im) :
    |generalPoisson Q (x+e*w.re) (e*w.im)-Q x -
      (a-b)*(e*w.im)/Real.pi*Real.log (1/e)| ≤
      cornerScaleBudget Q x δ a b R*e + 2*(R*e)*ω (2*(R*e)) +
        (8*(e*w.im)/Real.pi)*(∫ t in 2*(R*e)..δ, ω t/t) := by
  obtain ⟨hδ,_,hω,_,hrem⟩ := hC
  let c := e*w.re
  let h := e*w.im
  let r := R*e
  let q := centeredWeight Q x
  let E (t : ℝ) := q t-cornerLinear a b t
  have hRp : 0 < R := by linarith
  have hr : 0 < r := mul_pos hRp he
  have hh : 0 < h := mul_pos he hwi
  have hrad : r ≤ δ/4 := by
    have h := (le_div_iff₀ (show 0 < 4*R by positivity)).mp he'
    dsimp [r]; nlinarith only [h]
  have hc : |c| ≤ r := by
    unfold c r
    rw [abs_mul,abs_of_pos he,mul_comm R e]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hw) he.le
  have hh' : h ≤ r := by
    unfold h r
    rw [mul_comm R e]
    exact mul_le_mul_of_nonneg_left ((Complex.im_le_norm w).trans hw) he.le
  have hq : poissonH1 q := centeredWeight_H1 hQ x
  have hI : Integrable (fun t => unitKernel c h t*q t) := by
    unfold unitKernel
    simpa only [mul_assoc] using (kernel_integrable_of_H1 hq c h hh).const_mul (1/Real.pi)
  have hLin := (unitKernel_continuous (c:=c) hh).mul (cornerLinear_continuous a b)
  have hFC : ∀ u v, IntervalIntegrable (fun t => unitKernel c h t*E t) volume u v := by
    intro u v
    simpa only [E,mul_sub] using hI.intervalIntegrable.sub (hLin.intervalIntegrable u v)
  have hErr := (unitKernel_remainder_general hh hr (show 2*r ≤ δ by linarith) hc hFC hω hrem).2
  have hO := cornerOuter_bound hq hδ (hc.trans hrad) hh
  let L := h/Real.pi*Real.log (1/e)
  have hA : |halfCornerIntegral δ c h-L| ≤ halfCornerBudget δ R*e :=
    halfCornerIntegral_estimate he hR hh hh' hc hrad
  have hB : |halfCornerIntegral δ (-c) h-L| ≤ halfCornerBudget δ R*e :=
    halfCornerIntegral_estimate he hR hh hh' (by simpa only [abs_neg] using hc) hrad
  have hsplit : (∫ t in Icc (-δ) δ, unitKernel c h t*q t) =
      (a*halfCornerIntegral δ c h-b*halfCornerIntegral δ (-c) h)+
        ∫ t in -δ..δ, unitKernel c h t*E t := by
    have heq : (fun t => unitKernel c h t*q t) =
        fun t => unitKernel c h t*cornerLinear a b t+unitKernel c h t*E t := by
      funext t
      unfold E
      ring
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ),
      heq,intervalIntegral.integral_add (hLin.intervalIntegrable _ _) (hFC _ _),
      integral_cornerLinear hδ.le hh]
  change |generalPoisson Q (x+c) h-Q x-(a-b)*h/Real.pi*Real.log (1/e)| ≤ _
  rw [centeredWeight_Poisson hQ x c h hh,
    ← integral_add_compl (s:=Icc (-δ) δ) measurableSet_Icc hI,hsplit]
  let I := ∫ t in -δ..δ, unitKernel c h t*E t
  let J := ∫ t in (Icc (-δ) δ)ᶜ, unitKernel c h t*q t
  change |((a*halfCornerIntegral δ c h-b*halfCornerIntegral δ (-c) h)+I)+J-
      (a-b)*h/Real.pi*Real.log (1/e)| ≤ _
  rw [show ((a*halfCornerIntegral δ c h-b*halfCornerIntegral δ (-c) h)+I)+J-
      (a-b)*h/Real.pi*Real.log (1/e) =
        ((a*(halfCornerIntegral δ c h-L)-b*(halfCornerIntegral δ (-c) h-L))+I)+J by
          unfold L; ring]
  have hAB : |a*(halfCornerIntegral δ c h-L)-b*(halfCornerIntegral δ (-c) h-L)| ≤
      |a| *(halfCornerBudget δ R*e)+|b| *(halfCornerBudget δ R*e) := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hA (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
  have hT := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hAB hErr)) hO)
  have hOb := mul_le_mul_of_nonneg_right hh' (cornerOuter_nonneg q δ)
  exact hT.trans (by dsimp only [r,q,cornerScaleBudget] at hOb ⊢; nlinarith only [hOb])

end FHKL.MarkovV091
