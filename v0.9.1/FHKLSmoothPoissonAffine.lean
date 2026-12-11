import FHKLGeneralCornerExact
import FHKLGeneralCornerLimits
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open Set Filter MeasureTheory FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
namespace FHKL.MarkovV091

def clippedAffine (a δ : ℝ) : ℝ → ℝ :=
  (Icc (-δ) δ).indicator (fun t => a*t)

def smoothPoissonRemainder (Q : ℝ → ℝ) (x a δ : ℝ) : ℝ → ℝ :=
  fun t => centeredWeight Q x t - clippedAffine a δ t

private theorem clip_integrable (a δ : ℝ) : Integrable (clippedAffine a δ) := by
  unfold clippedAffine
  exact integrable_indicator_iff measurableSet_Icc |>.mpr
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc)

theorem clippedAffine_H1 (a δ : ℝ) : poissonH1 (clippedAffine a δ) := by
  have hm : Measurable (clippedAffine a δ) :=
    (measurable_const.mul measurable_id).indicator measurableSet_Icc
  refine ⟨hm,?_⟩
  apply (clip_integrable a δ).abs.mono'
  · exact ((continuous_abs.measurable.comp hm).div (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity))]
    exact div_le_self (abs_nonneg _) (by nlinarith only [sq_nonneg t])

theorem smoothPoissonRemainder_H1 {Q : ℝ → ℝ} (hQ : poissonH1 Q) (x a δ : ℝ) :
    poissonH1 (smoothPoissonRemainder Q x a δ) := by
  have h₁ := centeredWeight_H1 hQ x
  have h₂ := clippedAffine_H1 a δ
  refine ⟨h₁.1.sub h₂.1,?_⟩
  apply (h₁.2.add h₂.2).mono'
  · exact ((continuous_abs.measurable.comp (h₁.1.sub h₂.1)).div
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t
    change ‖|smoothPoissonRemainder Q x a δ t| / (1+t^2)‖ ≤ |centeredWeight Q x t| / (1+t^2) + |clippedAffine a δ t| / (1+t^2)
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (abs_nonneg _) (by positivity)),← add_div]
    exact div_le_div_of_nonneg_right
      (by simpa only [smoothPoissonRemainder,zero_sub,sub_zero,abs_neg] using
        abs_sub_le (centeredWeight Q x t) 0 (clippedAffine a δ t)) (by positivity)

private theorem integrable_abs_rpow_Icc {δ p : ℝ} (hδ : 0 < δ) (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => |t|^p) (Icc (-δ) δ) := by
  have hpos : IntervalIntegrable (fun t : ℝ => t^p) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hneg : IntervalIntegrable (fun t : ℝ => (-t)^p) volume (-δ) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f:=fun t : ℝ => t^p)
      (a:=0) (b:=δ) (by exact enorm_ne_top)).mp hpos
    simpa only [neg_zero] using h.symm
  have h₁ : IntervalIntegrable (fun t : ℝ => |t|^p) volume (-δ) 0 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hδ])).2
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hδ])).1 hneg).congr_fun
    · intro t ht
      dsimp only
      rw [abs_of_nonpos ht.2]
    · exact measurableSet_Ioc
  have h₂ : IntervalIntegrable (fun t : ℝ => |t|^p) volume 0 δ := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).2
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1 hpos).congr_fun
    · intro t ht
      dsimp only
      rw [abs_of_nonneg ht.1.le]
    · exact measurableSet_Ioc
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith only [hδ])).mp (h₁.trans h₂)

theorem integrable_remainder_over_sq {B : ℝ → ℝ} (hB : poissonH1 B)
    {δ C α : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hα : 0 < α)
    (hrem : ∀ t, |t| ≤ δ → |B t| ≤ C*|t|^(1+α)) :
    Integrable (fun t : ℝ => B t/t^2) := by
  let S := Icc (-δ) δ
  have hM : Measurable (fun t : ℝ => B t/t^2) := hB.1.div (measurable_id.pow_const 2)
  have hin : IntegrableOn (fun t : ℝ => B t/t^2) S := by
    apply ((integrable_abs_rpow_Icc hδ (show -1 < α-1 by linarith only [hα])).const_mul C).mono'
      hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
    by_cases hz : t=0
    · subst t
      simp only [zero_pow (by norm_num : (2:ℕ)≠0),div_zero,norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg t)]
    refine (div_le_div_of_nonneg_right (hrem t (abs_le.mpr ht)) (sq_nonneg t)).trans_eq ?_
    rw [← sq_abs t,mul_div_assoc,← Real.rpow_natCast,
      ← Real.rpow_sub (abs_pos.mpr hz),show (1+α)-(2:ℕ)=α-1 by push_cast; ring]
  have hout : IntegrableOn (fun t : ℝ => B t/t^2) Sᶜ := by
    let A := 1+(δ^2)⁻¹
    apply (hB.2.const_mul A).integrableOn.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with t ht
    have hta : δ < |t| := by by_contra! he; exact ht (abs_le.mp he)
    have htp := hδ.trans hta
    have hD : 0 < t^2 := sq_pos_of_ne_zero (abs_pos.mp htp)
    have hsq := pow_le_pow_left₀ hδ.le hta.le 2
    rw [sq_abs] at hsq
    have he : 1+t^2 ≤ A*t^2 := by
      have h := mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (sq_nonneg δ))
      rw [mul_inv_cancel₀ (pow_ne_zero _ hδ.ne')] at h
      unfold A
      nlinarith only [h]
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hD.le]
    change _ ≤ A*(|B t|/(1+t^2))
    rw [← mul_div_assoc,div_le_div_iff₀ hD (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (B t))]
  rw [← integrableOn_univ,← union_compl_self S]
  exact hin.union hout

private theorem affine_kernel_integral_formula {c h δ : ℝ} (hh : 0 < h) :
    (∫ t in -δ..δ, unitKernel c h t*t) =
      h/(2*Real.pi)*(Real.log ((δ-c)^2+h^2)-Real.log ((-δ-c)^2+h^2))+
      c*(∫ t in -δ..δ, unitKernel c h t) := by
  let H := unitKernel c h
  let F (t : ℝ) := h/(2*Real.pi)*Real.log ((t-c)^2+h^2)
  let f (t : ℝ) := H t*(t-c)
  have hF (t : ℝ) : HasDerivAt F (f t) t := by
    have hp : 0 < (t-c)^2+h^2 := by positivity
    have hD := ((((hasDerivAt_id t).sub_const c).pow 2).add_const (h^2)).log hp.ne'
    convert hD.const_mul (h/(2*Real.pi)) using 1
    dsimp [f,H,unitKernel,kernel]
    field_simp [hp.ne',Real.pi_ne_zero]
  have hfc : Continuous f := (unitKernel_continuous hh).mul (continuous_id.sub continuous_const)
  have hhi : IntervalIntegrable H volume (-δ) δ := (unitKernel_continuous hh).intervalIntegrable _ _
  have he : (fun t => H t*t) = fun t => f t+c*H t := by
    funext t
    dsimp [f]
    ring
  change (∫ t in -δ..δ, H t*t) = _
  rw [he,intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hhi.const_mul c),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) (hfc.intervalIntegrable _ _)]
  unfold F
  ring

private theorem poissonH1_one : poissonH1 (fun _ => 1) := by
  refine ⟨measurable_const,?_⟩
  have h : Integrable (fun t => kernel 0 1 t) := (integrable_kernel_and_mass 0 1 zero_lt_one).1
  simpa [kernel,add_comm] using h

theorem local_kernel_mass_tendsto {δ u v : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (h₀ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in -δ..δ, unitKernel (e n*u) (e n*v) t) atTop (𝓝 1) := by
  let S := Icc (-δ) δ
  let T (n : ℕ) := ∫ t in Sᶜ, unitKernel (e n*u) (e n*v) t
  have hl : Tendsto (fun n => |e n*u|) atTop (𝓝 0) := by
    simpa only [zero_mul,abs_zero] using (h₀.mul_const u).abs
  have htail : Tendsto T atTop (𝓝 0) := by
    have ht : Tendsto (fun n => (e n*v)*cornerOuter (fun _ => 1) δ) atTop (𝓝 0) := by
      simpa only [zero_mul] using (h₀.mul_const v).mul_const (cornerOuter (fun _ => 1) δ)
    apply squeeze_zero_norm' _ ht
    filter_upwards [(tendsto_order.mp hl).2 (δ/4) (by positivity)] with n hn
    have hh := cornerOuter_bound poissonH1_one hδ hn.le (mul_pos (he n) hv)
    simpa only [T,S,mul_one,Real.norm_eq_abs] using hh
  have hlim := htail.const_sub 1
  rw [sub_zero] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro n
  have hm := unitKernel_mass (c:=e n*u) (mul_pos (he n) hv)
  have heq := integral_add_compl (s:=S) measurableSet_Icc hm.1
  rw [hm.2] at heq
  change 1-T n = ∫ t in -δ..δ, unitKernel (e n*u) (e n*v) t
  rw [intervalIntegral.integral_of_le (show -δ ≤ δ by linarith only [hδ]),← integral_Icc_eq_integral_Ioc]
  linarith only [heq]

theorem affine_kernel_first_variation {δ u v : ℝ} (hδ : 0 < δ) (hv : 0 < v)
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (h₀ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => (∫ t in -δ..δ, unitKernel (e n*u) (e n*v) t*t)/(e n)) atTop (𝓝 u) := by
  have hc := h₀.mul_const u
  have hh := h₀.mul_const v
  have hpoly₁ := ((tendsto_const_nhds (x:=δ)).sub hc).pow 2 |>.add (hh.pow 2)
  have hpoly₂ := ((tendsto_const_nhds (x:=-δ)).sub hc).pow 2 |>.add (hh.pow 2)
  have L₁ : Tendsto (fun n => Real.log ((δ-e n*u)^2+(e n*v)^2)) atTop (𝓝 (Real.log (δ^2))) := by
    have h := (Real.continuousAt_log (pow_ne_zero _ hδ.ne')).tendsto.comp
      (show Tendsto _ atTop (𝓝 (δ^2)) by simpa using hpoly₁)
    exact h
  have L₂ : Tendsto (fun n => Real.log ((-δ-e n*u)^2+(e n*v)^2)) atTop (𝓝 (Real.log (δ^2))) := by
    have h := (Real.continuousAt_log (pow_ne_zero _ hδ.ne')).tendsto.comp
      (show Tendsto _ atTop (𝓝 (δ^2)) by simpa using hpoly₂)
    exact h
  have h := ((L₁.sub L₂).const_mul (v/(2*Real.pi))).add
    ((local_kernel_mass_tendsto (u:=u) hδ hv he h₀).const_mul u)
  rw [sub_self,mul_zero,mul_one,zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [affine_kernel_integral_formula (mul_pos (he n) hv)]
    field_simp [(he n).ne',Real.pi_ne_zero]

end FHKL.MarkovV091
