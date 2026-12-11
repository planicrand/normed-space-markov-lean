import FHKLGeneralCornerExact

open Set MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091

def cornerError (Q : ℝ → ℝ) (x a b e : ℝ) (w : ℂ) : ℝ :=
  generalPoisson Q (x+e*w.re) (e*w.im)-Q x-(a-b)*(e*w.im)/Real.pi*Real.log (1/e)

theorem corner_omega_nonneg {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hC : CornerH2 Q x δ a b ω) {t : ℝ} (ht : 0 < t) (ht' : t ≤ δ) : 0 ≤ ω t := by
  have he := (abs_nonneg _).trans (hC.2.2.2.2 t (by rw [abs_of_pos ht]; exact ht'))
  rw [abs_of_pos ht] at he
  exact nonneg_of_mul_nonneg_right he ht

theorem corner_omega_integrable {δ : ℝ} {ω : ℝ → ℝ} (hm : MonotoneOn ω (Ioc 0 δ))
    {u v : ℝ} (hu : 0 < u) (hv : v ≤ δ) (huv : u ≤ v) :
    IntervalIntegrable (fun t => ω t/t) volume u v := by
  have hO : IntervalIntegrable ω volume u v := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le huv]
    exact hm.mono (fun _ ht => ⟨hu.trans_le ht.1,ht.2.trans hv⟩)
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc u v) := by
    rw [uIcc_of_le huv]
    exact continuousOn_id.inv₀ (fun _ ht => (hu.trans_le ht.1).ne')
  simpa only [div_eq_mul_inv] using hO.mul_continuousOn hInv

def CornerDini (ω : ℝ → ℝ) (δ : ℝ) : Prop :=
  IntegrableOn (fun t => ω t/t) (Ioc 0 δ)

theorem paper_general_corner_dini {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hD : CornerDini ω δ)
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : ℝ, 0 < e → e ≤ δ/(4*R) →
      ∀ w : ℂ, ‖w‖ ≤ R → 0 < w.im → |cornerError Q x a b e w| ≤ C*e := by
  let M := ∫ t in Ioc (0:ℝ) δ, ω t/t
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) δ)] (fun t => ω t/t) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact div_nonneg (corner_omega_nonneg hC ht.1 ht.2) ht.1.le
  have hM : 0 ≤ M := integral_nonneg_of_ae hpos
  have hRp : 0 < R := by linarith
  have hωd := corner_omega_nonneg hC hC.1 le_rfl
  refine ⟨cornerScaleBudget Q x δ a b R+2*R*ω δ+(8*R/Real.pi)*M,?_,?_⟩
  · exact add_nonneg (add_nonneg (cornerScaleBudget_nonneg Q x δ a b hR) (by positivity)) (by positivity)
  intro e he he' w hw hwi
  have h := paper_general_corner_estimate hQ hC hR he he' w hw hwi
  have h2r : 2*(R*e) ≤ δ := by
    have ha := (le_div_iff₀ (show 0 < 4*R by positivity)).mp he'
    nlinarith [mul_pos hRp he]
  have hω := hC.2.2.1 (show 2*(R*e) ∈ Ioc 0 δ from ⟨by positivity,h2r⟩)
    ⟨hC.1,le_rfl⟩ h2r
  have htrim : (∫ t in 2*(R*e)..δ, ω t/t) ≤ M := by
    rw [intervalIntegral.integral_of_le h2r]
    exact setIntegral_mono_set hD hpos
      (Eventually.of_forall (Ioc_subset_Ioc_left (show 0 ≤ 2*(R*e) by positivity)))
  have hi : w.im ≤ R := (Complex.im_le_norm w).trans hw
  have hcoef : 8*(e*w.im)/Real.pi ≤ 8*(e*R)/Real.pi := by
    exact div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hi he.le]) Real.pi_pos.le
  have hT := (mul_le_mul_of_nonneg_left htrim (show 0 ≤ 8*(e*w.im)/Real.pi by positivity)).trans
    (mul_le_mul_of_nonneg_right hcoef hM)
  have hW := mul_le_mul_of_nonneg_left hω (show 0 ≤ 2*(R*e) by positivity)
  change |cornerError Q x a b e w| ≤ _ at h
  refine h.trans ((add_le_add (add_le_add_left hW _) hT).trans_eq ?_)
  ring

theorem corner_truncated_integral_log {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hC : CornerH2 Q x δ a b ω) {R : ℝ} (hR : 1 ≤ R) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ e : ℝ in (𝓝[>] 0),
      (∫ t in 2*(R*e)..δ, ω t/t) ≤ η*Real.log (1/e)+B := by
  have hsmall := (tendsto_order.mp hC.2.2.2.1).2 η hη
  obtain ⟨u,hu,hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  change 0 < u at hu
  let τ := min (u/2) δ
  have hτ : 0 < τ := lt_min (by linarith) hC.1
  have hτ' : τ ≤ δ := min_le_right _ _
  have hτu : τ < u := (min_le_left _ _).trans_lt (by linarith)
  have hR' : 0 < R := by linarith
  let B := ∫ t in τ..δ, ω t/t
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hτ' (fun t ht =>
    div_nonneg (corner_omega_nonneg hC (hτ.trans_le ht.1) ht.2) (hτ.trans_le ht.1).le)
  refine ⟨B,hB,?_⟩
  have hN : ∀ᶠ e : ℝ in (𝓝[>] 0), e < τ/(2*R) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [self_mem_nhdsWithin,hN] with e he he'
  have hep : 0 < e := he
  have hh : 2*(R*e) ≤ τ := by
    have h := (lt_div_iff₀ (show 0 < 2*R by positivity)).mp he'
    nlinarith only [h.le]
  have hq : 0 < 2*(R*e) := by positivity
  have hω := hC.2.2.1
  have hi := corner_omega_integrable hω hq hτ' hh
  have hj := corner_omega_integrable hω hτ le_rfl hτ'
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hj]
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc (2*(R*e)) τ) := by
    rw [uIcc_of_le hh]
    exact continuousOn_id.inv₀ (fun _ ht => (hq.trans_le ht.1).ne')
  have hcomp := intervalIntegral.integral_mono_on hh hi
    ((hinv.intervalIntegrable).const_mul η) (fun t ht => by
      have ht' := hq.trans_le ht.1
      have hb : ω t < η := hu' ⟨ht',ht.2.trans_lt hτu⟩
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb.le (inv_nonneg.mpr ht'.le))
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hq hτ] at hcomp
  have hratio : τ/(2*(R*e)) ≤ 1/e := by
    apply (div_le_div_iff₀ hq hep).mpr
    have ht : τ ≤ 1 := hτ'.trans hC.2.1
    nlinarith only [mul_le_mul_of_nonneg_right ht hep.le, mul_le_mul_of_nonneg_right hR hep.le,hep.le]
  have hl := Real.log_le_log (div_pos hτ hq) hratio
  exact add_le_add_right (hcomp.trans (mul_le_mul_of_nonneg_left hl hη.le)) B

/-- Uniform form of the non-Dini little-oh remainder in the paper. -/
theorem paper_general_corner_little_o {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω)
    {R : ℝ} (hR : 1 ≤ R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ e : ℝ in (𝓝[>] 0), ∀ w : ℂ, ‖w‖ ≤ R → 0 < w.im →
      |cornerError Q x a b e w| ≤ η*(e*Real.log (1/e)) := by
  have hRp : 0 < R := by linarith
  let m := η*Real.pi/(16*R)
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨B,hB,hE⟩ := corner_truncated_integral_log hC hR hm
  let A := cornerScaleBudget Q x δ a b R+2*R*ω δ+(8*R/Real.pi)*B
  have hSmall : ∀ᶠ e : ℝ in (𝓝[>] 0), e < δ/(4*R) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by have := hC.1; positivity))
  have hLog : Tendsto (fun e : ℝ => Real.log (1/e)) (𝓝[>] 0) atTop := by
    have ht := (tendsto_neg_atBot_atTop : Tendsto (fun x : ℝ => -x) atBot atTop).comp Real.tendsto_log_nhdsGT_zero
    simpa only [one_div, Real.log_inv,Function.comp_apply] using ht
  have hLarge : ∀ᶠ e : ℝ in (𝓝[>] 0), max 1 (2*A/η) ≤ Real.log (1/e) :=
    hLog.eventually (eventually_ge_atTop _)
  filter_upwards [self_mem_nhdsWithin,hSmall,hLarge,hE] with e he hs hl hI
  intro w hw hwi
  have hep : 0 < e := he
  have hC₀ := paper_general_corner_estimate hQ hC hR hep hs.le w hw hwi
  have h2r : 2*(R*e) ≤ δ := by
    have ha := (lt_div_iff₀ (show 0 < 4*R by positivity)).mp hs
    nlinarith [mul_pos hRp hep]
  have hω := hC.2.2.1 (show 2*(R*e) ∈ Ioc 0 δ from ⟨by positivity,h2r⟩)
    ⟨hC.1,le_rfl⟩ h2r
  have hLogP : 0 ≤ Real.log (1/e) := by linarith [le_max_left (1:ℝ) (2*A/η)]
  have hM : 0 ≤ m*Real.log (1/e)+B := add_nonneg (mul_nonneg hm.le hLogP) hB
  have hi : w.im ≤ R := (Complex.im_le_norm w).trans hw
  have hc : 8*(e*w.im)/Real.pi ≤ 8*(e*R)/Real.pi :=
    div_le_div_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hi hep.le]) Real.pi_pos.le
  have hT := (mul_le_mul_of_nonneg_left hI (show 0 ≤ 8*(e*w.im)/Real.pi by positivity)).trans
    (mul_le_mul_of_nonneg_right hc hM)
  have hW := mul_le_mul_of_nonneg_left hω (show 0 ≤ 2*(R*e) by positivity)
  have hA : A ≤ η/2*Real.log (1/e) := by
    have hh := (div_le_iff₀ hη).mp ((le_max_right _ _).trans hl)
    nlinarith only [hh]
  have heq : (8*R/Real.pi)*m = η/2 := by
    dsimp [m]
    field_simp [Real.pi_ne_zero,hRp.ne']
    norm_num
  have hSum : |cornerError Q x a b e w| ≤ e*(A+(η/2)*Real.log (1/e)) := by
    refine hC₀.trans ?_
    have h := add_le_add (add_le_add_left hW (cornerScaleBudget Q x δ a b R*e)) hT
    refine h.trans_eq ?_
    unfold A
    rw [← heq]
    ring
  refine hSum.trans ?_
  have h := mul_le_mul_of_nonneg_left hA hep.le
  nlinarith only [h]

end FHKL.MarkovV091
