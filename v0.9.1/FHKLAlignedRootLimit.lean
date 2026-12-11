import FHKLNormMoving

open Set Filter Polynomial FHKL FHKL.Completion FHKL.NormMarkov
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2200000
namespace FHKL.MarkovV091

theorem aligned_root_evaluation (d : ℕ) (a b : ℝ) (w : ℂ)
    (hw : 1+(b:ℂ)*((epsScale d:ℂ)*w) ≠ 0) :
    homogeneousRoot d (1+(a:ℂ)*((epsScale d:ℂ)*w)) (1+(b:ℂ)*((epsScale d:ℂ)*w)) =
      projFactor d (-(b:ℂ)*w) *
        (RootWitness.Q d).eval (1+(epsScale d:ℂ)*movingArg d a b w) := by
  rw [homogeneousRoot_projective _ _ _ hw]
  have he : (1+(a:ℂ)*((epsScale d:ℂ)*w))/(1+(b:ℂ)*((epsScale d:ℂ)*w)) =
      1+(epsScale d:ℂ)*movingArg d a b w := by
    unfold movingArg
    apply (div_eq_iff hw).2
    rw [add_mul, one_mul, ← mul_div_assoc, div_mul_cancel₀ _ hw]
    push_cast
    ring
  rw [he]
  unfold projFactor
  congr 2
  ring

theorem moving_aligned_root_limit (a b : ℕ → ℝ) {γ B : ℝ} (hB : 0 < B) (hγ : |γ| ≤ B)
    (hbound : ∀ᶠ d in atTop, |b d| ≤ B ∧ |a d-b d| ≤ B)
    (hgap : Tendsto (fun d => a d-b d) atTop (𝓝 γ)) :
    diskConverges (fun d w => homogeneousRoot d
      (1+(a d:ℂ)*((epsScale d:ℂ)*w)) (1+(b d:ℂ)*((epsScale d:ℂ)*w)))
      (fun w => Complex.exp (Complex.I*((γ:ℂ)*w)/(Real.pi:ℂ))) := by
  intro R hR ε hε
  let R' := B*R
  have hR' : 0 < R' := by dsimp [R']; positivity
  let F := fun z : ℂ => Complex.exp (Complex.I*z/(Real.pi:ℂ))
  let K := Metric.closedBall (0:ℂ) (2*R')
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨η,hη,hEta⟩ := (Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn)) (ε/8) (by positivity)
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).1 (hK.image hF).isBounded
  let M' : ℝ := max 1 M
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnormF {z : ℂ} (hz : ‖z‖ ≤ 2*R') : ‖F z‖ ≤ M' := by
    have hz' : z ∈ K := by simpa [K,Metric.mem_closedBall,dist_zero_right]
    have hM'' : ‖F z‖ ≤ M := by
      simpa [Metric.mem_closedBall,dist_zero_right] using hM (Set.mem_image_of_mem F hz')
    exact hM''.trans (le_max_right _ _)
  obtain ⟨N0,hN0⟩ := root_local_limit_proved (2*R') (by positivity) (ε/8) (by positivity)
  have hpE := (tendsto_order.1 (projExp_lim R')).2 2 (by norm_num)
  have hpDiff := (tendsto_order.1 (projFactorError_lim R')).2 (ε/2/M') (by positivity)
  have haLim : Tendsto (fun d => 2*R'*(epsScale d*R') + R * |(a d-b d)-γ|) atTop (𝓝 0) := by
    have ha := (projective_eps_tendsto.mul_const R').const_mul (2*R')
    have hb := (hgap.sub_const γ).abs.const_mul R
    simpa using ha.add hb
  have haDiff := (tendsto_order.1 haLim).2 η hη
  obtain ⟨N1,hN1⟩ := eventually_atTop.1
    ((projDomain_event R').and (hpE.and (hpDiff.and (haDiff.and hbound))))
  refine ⟨max N0 N1, ?_⟩
  intro d hd w hw
  obtain ⟨⟨hd2,hsmall⟩,hdexp,hfdiff,hadiff,hbd,hab⟩ := hN1 d ((le_max_right _ _).trans hd)
  have he : 0 ≤ epsScale d := (inv_pos.mpr (FHKL.scale_pos hd2)).le
  obtain ⟨hne,hwarg,htwo,hdiff⟩ := movingArg_bounds hB hR hw hbd hab hγ he hsmall
  rw [mul_assoc] at hwarg htwo
  have hub := hN0 d ((le_max_left _ _).trans hd) _ hwarg
  have hg : ‖F (movingArg d (a d) (b d) w) - F ((γ:ℂ)*w)‖ < ε/8 := by
    rw [← dist_eq_norm]
    exact hEta _ (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hwarg)
      _ (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using htwo)
      (by rw [dist_eq_norm]; exact hdiff.trans_lt hadiff)
  change ‖homogeneousRoot d (1+(a d:ℂ)*((epsScale d:ℂ)*w))
    (1+(b d:ℂ)*((epsScale d:ℂ)*w)) - F ((γ:ℂ)*w)‖ < ε
  rw [aligned_root_evaluation _ _ _ _ hne]
  let f := (RootWitness.Q d).eval (1+(epsScale d:ℂ)*movingArg d (a d) (b d) w)
  let q := projFactor d (-(b d:ℂ)*w)
  have hfa : ‖f-F ((γ:ℂ)*w)‖ < ε/4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (movingArg d (a d) (b d) w)) _).trans_lt ?_
    change ‖f - F (movingArg d (a d) (b d) w)‖ + _ < _
    linarith
  have hbw : ‖-(b d:ℂ)*w‖ ≤ R' := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    dsimp [R']; gcongr
  have hq : ‖q‖ ≤ 2 := (projFactor_bound d hR' hbw he).trans hdexp.le
  have hq' : ‖q - 1‖ < ε/2/M' := (projFactor_diff d hR' hbw he).trans_lt hfdiff
  change ‖q*f-F ((γ:ℂ)*w)‖ < ε
  rw [show q*f-F ((γ:ℂ)*w) = q*(f-F ((γ:ℂ)*w)) + (q-1)*F ((γ:ℂ)*w) by ring]
  calc
    _ ≤ ‖q*(f-F ((γ:ℂ)*w))‖ + ‖(q-1)*F ((γ:ℂ)*w)‖ := norm_add_le _ _
    _ ≤ 2*‖f-F ((γ:ℂ)*w)‖ + ‖q-1‖*M' := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hnormF htwo) (norm_nonneg _))
    _ < _ := by
      have hm := mul_lt_mul_of_pos_right hq' hM'
      rw [div_mul_cancel₀ _ hM'.ne'] at hm
      linarith only [hfa,hm]


end FHKL.MarkovV091
