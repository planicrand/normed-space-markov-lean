import FHKLGeneralCornerExact
import FHKLScalarPoissonBoundary

open Set Filter MeasureTheory FHKL FHKL.Completion
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091

private def logTailPos (t : ℝ) : ℝ := Real.log (1+t)/t^2

theorem scalar_log_tail_integral :
    IntegrableOn logTailPos (Ioi (1/2:ℝ)) ∧
      (∫ t in Ioi (1/2:ℝ), logTailPos t) = 2*Real.log (3/2)+Real.log 3 := by
  let F (t : ℝ) := -Real.log (1+t)/t+(Real.log t-Real.log (1+t))
  have hD (t : ℝ) (ht : t ∈ Ici (1/2:ℝ)) : HasDerivAt F (logTailPos t) t := by
    have hp : 0 < t := lt_of_lt_of_le (by norm_num) ht
    have hp' : 0 < 1+t := by positivity
    have ha := ((hasDerivAt_id' t).const_add (1:ℝ)).log hp'.ne'
    have hb := (hasDerivAt_id' t).log hp.ne'
    have h := (ha.neg.div (hasDerivAt_id' t) hp.ne').add (hb.sub ha)
    convert h using 1
    unfold logTailPos
    simp only [Pi.neg_apply]
    field_simp [hp.ne',hp'.ne']
    ring
  have hN (t : ℝ) (ht : t ∈ Ioi (1/2:ℝ)) : 0 ≤ logTailPos t := by
    unfold logTailPos
    exact div_nonneg (Real.log_nonneg (by have : (1/2:ℝ)<t := ht; linarith)) (sq_nonneg t)
  have hT : Tendsto F atTop (𝓝 0) := by
    have hL := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have hA : Tendsto (fun t : ℝ => Real.log (1+t)/t) atTop (𝓝 0) := by
      convert hL using 1
      funext t
      simp
    have hR : Tendsto (fun t : ℝ => t/(1+t)) atTop (𝓝 1) := by
      have hInv : Tendsto (fun t : ℝ => (1+t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have he : Tendsto (fun t : ℝ => 1-(1+t)⁻¹) atTop (𝓝 1) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub hInv
      apply he.congr' 
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      field_simp [show 1+t ≠ 0 by positivity]
      ring
    have hB : Tendsto (fun t : ℝ => Real.log t-Real.log (1+t)) atTop (𝓝 0) := by
      apply (by simpa using (Real.continuousAt_log one_ne_zero).tendsto.comp hR :
        Tendsto (fun t : ℝ => Real.log (t/(1+t))) atTop (𝓝 0)).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact Real.log_div ht.ne' (by positivity)
    simpa only [F,neg_div,neg_zero,zero_add] using hA.neg.add hB
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hD hN hT,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hD hN hT]
  unfold F
  rw [show (1:ℝ)+1/2 = 3/2 by norm_num,
    show Real.log (1 / 2) - Real.log (3 / 2) = -Real.log 3 by
      rw [← Real.log_div (by norm_num) (by norm_num),← Real.log_inv]; norm_num]
  ring

private def logTailCut (t : ℝ) : ℝ := (Ioi (1/2:ℝ)).indicator logTailPos t
def logTailEven (t : ℝ) : ℝ := logTailCut t + logTailCut (-t)

theorem scalar_log_tail_even :
    Integrable logTailEven ∧ (∫ t, logTailEven t) = 2*(2*Real.log (3/2)+Real.log 3) := by
  have h : Integrable logTailCut := (integrable_indicator_iff measurableSet_Ioi).mpr scalar_log_tail_integral.1
  refine ⟨h.add h.comp_neg,?_⟩
  unfold logTailEven
  rw [integral_add h h.comp_neg,integral_neg_eq_self]
  unfold logTailCut
  rw [integral_indicator measurableSet_Ioi,scalar_log_tail_integral.2]
  ring

theorem scalar_log_tail_even_eq {t : ℝ} (ht : 1/2 < |t|) :
    logTailEven t = Real.log (1+|t|)/t^2 := by
  unfold logTailEven logTailCut
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    rw [indicator_of_mem (show t ∈ Ioi (1/2:ℝ) from ht),
      indicator_of_notMem (show -t ∉ Ioi (1/2:ℝ) by intro ht'; change 1/2 < -t at ht'; linarith),
      add_zero]
    rfl
  · rw [abs_of_neg h] at ht ⊢
    rw [indicator_of_notMem (show t ∉ Ioi (1/2:ℝ) by intro ht'; change 1/2 < t at ht'; linarith),
      indicator_of_mem (show -t ∈ Ioi (1/2:ℝ) from ht),zero_add]
    unfold logTailPos
    rw [neg_sq]

theorem scalar_log_tail_even_nonneg (t : ℝ) : 0 ≤ logTailEven t := by
  unfold logTailEven logTailCut
  apply add_nonneg <;> apply indicator_nonneg <;> intro u hu <;> unfold logTailPos
  all_goals exact div_nonneg (Real.log_nonneg (by change (1/2:ℝ)<u at hu; linarith)) (sq_nonneg _)

theorem scalar_log_tail_even_le : (∫ t, logTailEven t) ≤ 5 := by
  rw [scalar_log_tail_even.2,show (3:ℝ) = (3/2)*2 by ring,Real.log_mul (by norm_num) (by norm_num)]
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (3/2:ℝ) by norm_num)
  have h₂ := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  linarith

theorem weightLog_one_add_upper (t : ℝ) : weightLog (1+t) ≤ Real.log (1+|t|) := by
  unfold weightLog
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le (by linarith [abs_nonneg t]) (by simpa using abs_add_le (1:ℝ) t))

end FHKL.MarkovV091
