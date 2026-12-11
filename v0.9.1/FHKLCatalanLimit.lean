import FHKLProportionalSaddle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.Normed.Group.Tannery

open Set Filter MeasureTheory
open scoped Topology Interval

noncomputable section
namespace FHKL.MarkovV091.Proportional
set_option maxHeartbeats 1300000

private def zetaPoint (q t : ℝ) := (q:ℂ)*Complex.exp (((2*t:ℝ):ℂ)*Complex.I)
private def A (q t : ℝ) : ℝ := Real.log ‖1+zetaPoint q t‖
private def cterm (q : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (-1:ℝ)^(n+1)*q^n/(n:ℝ) * Real.cos (2*(n:ℝ)*t)
private def bterm (q : ℝ) (n : ℕ) : ℝ :=
  (-1:ℝ)^(n+1)*q^n * Real.sin ((n:ℝ)*Real.pi/2)/(2*(n:ℝ)^2)
private def B : ℝ := Real.pi/4

private theorem zetaPoint_norm {q : ℝ} (hq : 0 ≤ q) (t : ℝ) : ‖zetaPoint q t‖ = q := by
  simp [zetaPoint, Complex.norm_exp, Complex.mul_re, abs_of_nonneg hq]

private theorem A_hasSum {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (t : ℝ) :
    HasSum (fun n => cterm q n t) (A q t) := by
  have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_log (z := zetaPoint q t)
    (by simpa only [zetaPoint_norm hq t] using hq'))
  rw [Complex.log_re] at h
  convert h using 1
  funext n
  have hz : zetaPoint q t ^ n =
      ((q^n:ℝ):ℂ)*Complex.exp (((2*(n:ℝ)*t:ℝ):ℂ)*Complex.I) := by
    rw [zetaPoint,mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  rw [hz, ← mul_assoc]
  have he : (-1:ℂ)^(n+1) * ((q^n:ℝ):ℂ) / (n:ℂ) =
      (((-1:ℝ)^(n+1)*q^n/(n:ℝ):ℝ):ℂ) := by push_cast; rfl
  rw [show (-1:ℂ)^(n+1)*((q^n:ℝ):ℂ)*Complex.exp (((2*(n:ℝ)*t:ℝ):ℂ)*Complex.I)/(n:ℂ) =
      ((-1:ℂ)^(n+1)*((q^n:ℝ):ℂ)/(n:ℂ))*Complex.exp (((2*(n:ℝ)*t:ℝ):ℂ)*Complex.I) by ring]
  rw [he, Complex.re_ofReal_mul, Complex.exp_re]
  simp [cterm, Complex.mul_re, Complex.mul_im]

private theorem cterm_bound {q : ℝ} (hq : 0 ≤ q) (n : ℕ) (t : ℝ) :
    ‖cterm q n t‖ ≤ q^n := by
  by_cases hn : n = 0
  · simp [hn,cterm]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [cterm,Real.norm_eq_abs,abs_mul,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_nonneg (by positivity : 0 ≤ q^n),abs_of_nonneg (by positivity : 0 ≤ (n:ℝ))]
  calc
    _ ≤ q^n/(n:ℝ)*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact div_le_self (by positivity) hn'

private theorem cterm_continuous (q : ℝ) (n : ℕ) : Continuous (cterm q n) := by
  unfold cterm
  fun_prop

private theorem integral_cterm (q : ℝ) (n : ℕ) : (∫ t in 0..B, cterm q n t) = bterm q n := by
  by_cases hn : n = 0
  · simp [hn,cterm,bterm]
  have hd : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have he : 2*(n:ℝ) ≠ 0 := by positivity
  have hi : (∫ t in 0..B, Real.cos (2*(n:ℝ)*t)) =
      Real.sin ((n:ℝ)*Real.pi/2)/(2*(n:ℝ)) := by
    rw [intervalIntegral.integral_comp_mul_left _ he,integral_cos]
    have hb : (2*(n:ℝ))*B = (n:ℝ)*Real.pi/2 := by unfold B; ring
    simp only [mul_zero,Real.sin_zero,sub_zero, hb, smul_eq_mul, div_eq_mul_inv]
    ring
  unfold cterm bterm
  rw [intervalIntegral.integral_const_mul,hi]
  ring

private theorem abel_integral {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (∫ t in 0..B, A q t) = ∑' n, bterm q n := by
  have hb : (0:ℝ) ≤ B := by unfold B; positivity
  let μ := (volume : Measure ℝ).restrict (Ioc 0 B)
  have hint (n : ℕ) : Integrable (cterm q n) μ :=
    ((cterm_continuous q n).intervalIntegrable 0 B).1
  have hs : Summable (fun n => ∫ t, ‖cterm q n t‖ ∂μ) := by
    have hg : Summable (fun n : ℕ => B * q^n) :=
      (summable_geometric_of_lt_one hq hq').mul_left _
    refine hg.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
    have hconst : ∫ _ : ℝ, q^n ∂μ = B*q^n := by simp [μ, Real.volume_Ioc, hb,measureReal_def,smul_eq_mul]
    rw [← hconst]
    exact integral_mono (hint n).norm (integrable_const _) (cterm_bound hq n)
  have h := hasSum_integral_of_summable_integral_norm hint hs
  have hleft (n : ℕ) : (∫ t, cterm q n t ∂μ) = bterm q n := by
    rw [← intervalIntegral.integral_of_le hb]
    exact integral_cterm q n
  have hright : (∫ t, (∑' n, cterm q n t) ∂μ) = ∫ t in 0..B, A q t := by
    rw [intervalIntegral.integral_of_le hb]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => (A_hasSum hq hq' t).tsum_eq)
  simp_rw [hleft] at h
  rw [hright] at h
  exact h.tsum_eq.symm

private def qseq (j : ℕ) := 1 - ((j:ℝ)+1)⁻¹
private theorem qseq_unit (j : ℕ) : 0 ≤ qseq j ∧ qseq j < 1 := by
  have h1 : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold qseq
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h1), sub_lt_self _ (by positivity)⟩
private theorem qseq_tendsto : Tendsto qseq atTop (𝓝 1) := by
  have hi : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_inv_atTop_zero.comp hi)

private theorem bterm_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    ‖bterm q n‖ ≤ (1:ℝ)/(n:ℝ)^2 := by
  have hqpow : q^n ≤ 1 := pow_le_one₀ hq hq'
  unfold bterm
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (by positivity : 0 ≤ q^n),abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ)^2)]
  have h : q^n * |Real.sin ((n:ℝ)*Real.pi/2)| ≤ 1 :=
    mul_le_one₀ hqpow (abs_nonneg _) (Real.abs_sin_le_one _)
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  by_cases hn : n=0
  · simp [hn]
  · have hp : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
    exact div_le_div_of_nonneg_left zero_le_one hp (by linarith)

private theorem A_tendsto (t : ℝ) (ht : t ∈ Ioc 0 B) :
    Tendsto (fun j => A (qseq j) t) atTop (𝓝 (A 1 t)) := by
  have cz : Continuous (fun q => 1+zetaPoint q t) := by unfold zetaPoint; fun_prop
  have hn : (1:ℂ)+zetaPoint 1 t ≠ 0 := by
    have hcos : 0 ≤ Real.cos (2*t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos], by
        linarith [ht.2,show B=Real.pi/4 from rfl]⟩
    intro hz
    have hr := congrArg Complex.re hz
    simp [zetaPoint, Complex.add_re,Complex.exp_re,Complex.mul_re] at hr
    linarith
  exact ((cz.continuousAt.norm.log (norm_ne_zero_iff.mpr hn)).tendsto.comp qseq_tendsto)

private theorem A_bound_on {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {t : ℝ} (ht : t ∈ Ioc 0 B) :
    ‖A q t‖ ≤ Real.log 2 := by
  have hcos : 0 ≤ Real.cos (2*t) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos], by
      linarith [ht.2,show B=Real.pi/4 from rfl]⟩
  have hl : 1 ≤ ‖1+zetaPoint q t‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [zetaPoint,Complex.add_re,Complex.exp_re,Complex.mul_re]
    exact mul_nonneg hq hcos
  have hu : ‖1+zetaPoint q t‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_one,zetaPoint_norm hq t]; linarith)
  rw [A,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hl)]
  exact Real.log_le_log (by positivity) hu

private theorem integral_A_eq_tsum :
    (∫ t in 0..B, A 1 t) = ∑' n, bterm 1 n := by
  have hb : (0:ℝ) ≤ B := by unfold B; positivity
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (F := fun j => A (qseq j)) (f := A 1) (a := 0) (b := B) (μ := volume)
    (fun _ => Real.log 2)
    (Eventually.of_forall (fun j => by
      have hf : Measurable (A (qseq j)) := by unfold A zetaPoint; fun_prop
      exact hf.aestronglyMeasurable))
    (Eventually.of_forall (fun j => Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le hb] at ht
      exact A_bound_on (qseq_unit j).1 (qseq_unit j).2.le ht)))
    (by simp) (Eventually.of_forall (fun t ht => by
      rw [uIoc_of_le hb] at ht
      exact A_tendsto t ht))
  have h' := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun j => bterm (qseq j)) (g := bterm 1)
    (Real.summable_one_div_nat_pow.mpr one_lt_two)
    (fun n => by
      have hf : Continuous (fun q : ℝ => bterm q n) := by unfold bterm; fun_prop
      exact (hf.continuousAt.tendsto.comp qseq_tendsto))
    (Eventually.of_forall (fun j n => bterm_le (qseq_unit j).1 (qseq_unit j).2.le n))
  apply tendsto_nhds_unique h
  exact h'.congr (fun j => (abel_integral (qseq_unit j).1 (qseq_unit j).2).symm)


/-- Catalan's constant via the standard odd inverse-square alternating series. -/
def catalanConstant : ℝ := ∑' n : ℕ, (-1:ℝ)^n / (2*(n:ℝ)+1)^2

private theorem integral_A_eq_catalan :
    (∫ t in 0..B, A 1 t) = catalanConstant / 2 := by
  rw [integral_A_eq_tsum]
  have hsum : Summable (bterm 1) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded
      (bterm_le zero_le_one le_rfl)
  have hev (n : ℕ) : bterm 1 (2*n) = 0 := by
    have h : (((2*n:ℕ):ℝ)*Real.pi/2) = (n:ℝ)*Real.pi := by push_cast; ring
    unfold bterm
    rw [h, Real.sin_nat_mul_pi, mul_zero,zero_div]
  have hod (n : ℕ) : bterm 1 (2*n+1) = (-1:ℝ)^n/(2*(n:ℝ)+1)^2 / 2 := by
    have h : (((2*n+1:ℕ):ℝ)*Real.pi/2) = Real.pi/2+(n:ℝ)*Real.pi := by push_cast; ring
    have he : 2*n+1+1 = 2*(n+1) := by omega
    have hp : (-1:ℝ)^(2*n+1+1) = 1 := by
      rw [he,pow_mul,show (-1:ℝ)^2=1 by norm_num,one_pow]
    unfold bterm
    rw [h, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, hp]
    simp only [one_pow,one_mul,mul_one,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    rw [div_div]
    ring
  have hs₀ : Summable (fun n : ℕ => bterm 1 (2*n)) :=
    hsum.comp_injective (by intro a b h; change 2*a = 2*b at h; omega)
  have hs₁ : Summable (fun n : ℕ => bterm 1 (2*n+1)) :=
    hsum.comp_injective (by intro a b h; change 2*a+1 = 2*b+1 at h; omega)
  rw [← tsum_even_add_odd hs₀ hs₁]
  simp only [hev,hod,tsum_zero,zero_add,tsum_div_const,catalanConstant]

private theorem A_one (t : ℝ) : A 1 t = Real.log |2 * Real.cos t| := by
  have he : (1:ℂ) + zetaPoint 1 t = (↑(2*Real.cos t):ℂ) *
      Complex.exp ((t:ℂ)*Complex.I) := by
    have h : Complex.exp ((t:ℂ)*Complex.I) + Complex.exp (-(t:ℂ)*Complex.I) =
        (↑(2*Real.cos t):ℂ) := by
      rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.cos]
      ring
    rw [← h, add_mul, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (t:ℂ)*Complex.I + (t:ℂ)*Complex.I = ↑(2*t)*Complex.I := by push_cast; ring
    rw [h1]
    simp [zetaPoint,add_comm]
  rw [A,he,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

private theorem A_one_even (t : ℝ) : A 1 (-t) = A 1 t := by simp [A_one,Real.cos_neg]

private theorem cos_shift_pos {t : ℝ} (ht : t ∈ Icc (-B) B) : 0 < Real.cos t := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [ht.1,Real.pi_pos,show B=Real.pi/4 from rfl],
    by linarith [ht.2,Real.pi_pos,show B=Real.pi/4 from rfl]⟩

private theorem A_shift_int :
    (∫ t in 0..(Real.pi/2), A 1 (t-B)) = 2*(∫ t in 0..B, A 1 t) := by
  have he : Real.pi/2-B=B := by unfold B; ring
  rw [intervalIntegral.integral_comp_sub_right,zero_sub,he]
  have hcont : ContinuousOn (A 1) (Icc (-B) B) := by
    have h : Continuous (fun t : ℝ => |2*Real.cos t|) := by fun_prop
    rw [show A 1 = fun t => Real.log |2*Real.cos t| from funext A_one]
    exact h.continuousOn.log (fun t ht => abs_ne_zero.mpr (by have := cos_shift_pos ht; positivity))
  have hb : (0:ℝ) ≤ B := by unfold B; positivity
  have h₁ : IntervalIntegrable (A 1) volume (-B) 0 :=
    (hcont.mono (Icc_subset_Icc le_rfl hb)).intervalIntegrable_of_Icc (by linarith)
  have h₂ : IntervalIntegrable (A 1) volume 0 B :=
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc hb
  have hflip : (∫ t in -B..0, A 1 t) = ∫ t in 0..B, A 1 t := by
    simpa only [neg_zero,A_one_even] using
      (intervalIntegral.integral_comp_neg (A 1) (a := 0) (b := B)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hflip,two_mul]

theorem cotIntegralPressure_one : cotIntegralPressure 1 = Real.log 2/2 + 2*catalanConstant/Real.pi := by
  let b := Real.pi/2
  have hb : 0 < b := by unfold b; positivity
  have he (t : ℝ) (ht : t ∈ Ioc 0 b) :
      Real.log (1+(1:ℝ)*Real.cot t) =
        A 1 (t-B)-Real.log 2/2-Real.log (Real.sin t) := by
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1
      (by linarith [ht.2,Real.pi_pos,show b=Real.pi/2 from rfl])
    have hcos : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1,Real.pi_pos], ht.2⟩
    have hpos := add_pos_of_nonneg_of_pos hcos hsin
    have hshift : t-B ∈ Icc (-B) B := ⟨by linarith [ht.1],by
      linarith [ht.2,show b=2*B by unfold b B; ring]⟩
    have hden : 0 < 2*Real.cos (t-B) := by have := cos_shift_pos hshift; positivity
    rw [one_mul,Real.cot_eq_cos_div_sin,A_one,abs_of_pos hden]
    rw [show 1+Real.cos t/Real.sin t = (Real.cos t+Real.sin t)/Real.sin t by
      field_simp [hsin.ne']; ring, Real.log_div hpos.ne' hsin.ne']
    have htr : 2*Real.cos (t-B) = Real.sqrt 2*(Real.cos t+Real.sin t) := by
      unfold B
      rw [Real.cos_sub,Real.cos_pi_div_four,Real.sin_pi_div_four]
      ring
    rw [htr,Real.log_mul (by positivity) hpos.ne',Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  have hA : IntervalIntegrable (fun t => A 1 (t-B)) volume 0 b := by
    have hcon : ContinuousOn (fun t => A 1 (t-B)) (Icc 0 b) := by
      rw [show (fun t => A 1 (t-B)) = fun t => Real.log |2*Real.cos (t-B)| from funext (fun _ => A_one _)]
      have hc : Continuous (fun t : ℝ => |2*Real.cos (t-B)|) := by fun_prop
      apply hc.continuousOn.log
      intro t ht
      have hshift : t-B ∈ Icc (-B) B := ⟨by linarith [ht.1],by
        linarith [ht.2,show b=2*B by unfold b B; ring]⟩
      have := cos_shift_pos hshift
      positivity
    exact hcon.intervalIntegrable_of_Icc hb.le
  unfold cotIntegralPressure
  change (2/Real.pi) * ∫ t in 0..b, Real.log (1+1*Real.cot t) = _
  have hrew : (∫ t in 0..b, Real.log (1+1*Real.cot t)) =
      ∫ t in 0..b, (A 1 (t-B)-Real.log 2/2-Real.log (Real.sin t)) := by
    apply intervalIntegral.integral_congr_ae
    exact Eventually.of_forall (fun t ht => he t (by rwa [uIoc_of_le hb.le] at ht))
  have hConst : IntervalIntegrable (fun _ : ℝ => Real.log 2/2) volume 0 b := by simp
  have hSin : IntervalIntegrable (fun t => Real.log (Real.sin t)) volume 0 b :=
    intervalIntegrable_log_sin
  rw [hrew, intervalIntegral.integral_sub (hA.sub hConst) hSin,
    intervalIntegral.integral_sub hA hConst,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  change (2/Real.pi)*((∫ t in 0..(Real.pi/2), A 1 (t-B)) -
      Real.pi/2*(Real.log 2/2) - ∫ t in 0..(Real.pi/2),Real.log (Real.sin t)) = _
  rw [A_shift_int,integral_A_eq_catalan,integral_log_sin_zero_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

theorem MOrder_half_tendsto_catalan {k : ℕ → ℕ}
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 (1/2))) :
    Tendsto (fun d => FHKL.MOrder d (k d) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
      atTop (𝓝 (Real.exp (4*catalanConstant/Real.pi-1))) := by
  have h := MOrder_half_tendsto_integral hk
  rw [cotIntegralPressure_one] at h
  have he : (2:ℝ)*(Real.log 2/2+2*catalanConstant/Real.pi) =
      Real.log 2+4*catalanConstant/Real.pi := by ring
  rw [he,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have hval : (1/2:ℝ)/Real.exp 1*(2*Real.exp (4*catalanConstant/Real.pi)) =
      Real.exp (4*catalanConstant/Real.pi-1) := by rw [Real.exp_sub]; ring
  rwa [hval] at h

end FHKL.MarkovV091.Proportional

namespace FHKL.MarkovV091.Proportional

/-- The entire manuscript theorem: both finite bounds, the unique saddle and the limit
for interior proportions, and the closed Catalan evaluation at one half. -/
theorem paper_proportional_MOrder :
    (∀ d k : ℕ, k ≤ d →
      (k.factorial:ℝ)*cotElementary d k ≤ FHKL.MOrder d k ∧
      FHKL.MOrder d k ≤ Real.sqrt (4*(d:ℝ)+2)*(d+1:ℝ)*((k.factorial:ℝ)*cotElementary d k)) ∧
    (∀ {α : ℝ}, 0 < α → α < 1 →
      (∃! r : ℝ, 0 < r ∧ r * deriv cotIntegralPressure r = α) ∧
      ∀ {r : ℝ}, 0 < r → r * deriv cotIntegralPressure r = α →
      ∀ {k : ℕ → ℕ}, Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α) →
      Tendsto (fun d => FHKL.MOrder d (k d) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
        atTop (𝓝 (α / Real.exp 1 * Real.exp (cotIntegralPressure r/α) / r))) ∧
    (∀ k : ℕ → ℕ, Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 (1/2)) →
      Tendsto (fun d => FHKL.MOrder d (k d) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
        atTop (𝓝 (Real.exp (4*catalanConstant/Real.pi-1)))) := by
  refine ⟨fun _ _ hk => MOrder_finite_two_sided hk, ?_, fun _ hk => MOrder_half_tendsto_catalan hk⟩
  intro α ha hb
  exact ⟨existsUnique_cotIntegralRadius ha hb,
    fun {r} hr he {k} hk => MOrder_proportional_tendsto (r := r) (k := k) ha hb hk hr he⟩

end FHKL.MarkovV091.Proportional
