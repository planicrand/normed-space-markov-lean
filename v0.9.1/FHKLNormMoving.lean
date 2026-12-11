import FHKLNormJets
import FHKLNormRoots
import FHKLCompletionProjective
import FHKLCompletionPhase

/-! Locally uniform convergence under bounded moving projective changes of coordinates. -/
open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace FHKL.NormMarkov
open Completion

def affinePoly (a : ℝ) : ℝ[X] := 1 + C a * Polynomial.X

@[simp] theorem affinePoly_eval (a t : ℝ) : (affinePoly a).eval t = 1+a*t := by
  simp [affinePoly]

@[simp] theorem complexify_affinePoly_eval (a : ℝ) (w : ℂ) :
    (complexify (affinePoly a)).eval w = 1+(a:ℂ)*w := by
  simp [complexify, affinePoly]

def movingPoly (d : ℕ) (p : ℝ[X]) (a b : ℝ) : ℝ[X] :=
  projective d p (affinePoly a) (affinePoly b)

def movingArg (d : ℕ) (a b : ℝ) (w : ℂ) :=
  ((a-b : ℝ):ℂ)*w/(1+(b:ℂ)*((epsScale d:ℂ)*w))

theorem scaled_moving (d : ℕ) (p : ℝ[X]) (a b : ℝ) (w : ℂ)
    (hp : p.natDegree ≤ d) (hw : 1+(b:ℂ)*((epsScale d:ℂ)*w) ≠ 0) :
    scaled 0 d (movingPoly d p a b) w =
      projFactor d (-(b:ℂ)*w) * scaled 1 d p (movingArg d a b w) := by
  unfold movingPoly scaled
  simp only [Complex.ofReal_zero, zero_add]
  rw [projective_eval_complex d p (affinePoly a) (affinePoly b) _ hp
    (by simpa only [complexify_affinePoly_eval] using hw),
    complexify_affinePoly_eval, complexify_affinePoly_eval]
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

theorem movingArg_bounds {d : ℕ} {a b γ B R : ℝ} {w : ℂ}
    (hB : 0 < B) (hR : 0 < R) (hw : ‖w‖ ≤ R)
    (hb : |b| ≤ B) (hab : |a-b| ≤ B) (hγ : |γ| ≤ B)
    (he : 0 ≤ epsScale d) (hs : epsScale d*(B*R) ≤ 1/2) :
    1+(b:ℂ)*((epsScale d:ℂ)*w) ≠ 0 ∧
    ‖movingArg d a b w‖ ≤ 2*B*R ∧ ‖(γ:ℂ)*w‖ ≤ 2*B*R ∧
    ‖movingArg d a b w-(γ:ℂ)*w‖ ≤
      2*(B*R)*(epsScale d*(B*R)) + R * |(a-b)-γ| := by
  let q : ℂ := (b:ℂ)*((epsScale d:ℂ)*w)
  let u : ℂ := ((a-b : ℝ):ℂ)*w
  let v : ℂ := (γ:ℂ)*w
  have hq : ‖q‖ ≤ epsScale d*(B*R) := by
    dsimp [q]
    rw [norm_mul, norm_mul, norm_eps_complex d he, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ = epsScale d*(|b| * ‖w‖) := by ring
      _ ≤ _ := by gcongr
  have hu : ‖u‖ ≤ B*R := by
    dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hv : ‖v‖ ≤ B*R := by
    dsimp [v]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have hd : 1/2 ≤ ‖1+q‖ := by
    have ht := norm_sub_le ((1:ℂ)+q) q
    rw [add_sub_cancel_right, norm_one] at ht
    linarith
  have hdp : 0 < ‖1+q‖ := lt_of_lt_of_le (by norm_num) hd
  have hdn := norm_pos_iff.1 hdp
  change 1+q ≠ 0 ∧ ‖u/(1+q)‖ ≤ _ ∧ ‖v‖ ≤ _ ∧ ‖u/(1+q)-v‖ ≤ _
  refine ⟨hdn, ?_, hv.trans (by nlinarith), ?_⟩
  · rw [norm_div, div_le_iff₀ hdp]
    nlinarith [mul_nonneg (show 0 ≤ 2*B*R by positivity) (sub_nonneg.mpr hd)]
  · have hfrac : u/(1+q)-u = -(u*q)/(1+q) := by field_simp [hdn]; ring
    have hfrac' : ‖u/(1+q)-u‖ ≤ 2*(B*R)*(epsScale d*(B*R)) := by
      rw [hfrac, norm_div, norm_neg, norm_mul, div_le_iff₀ hdp]
      have hmul := mul_le_mul hu hq (norm_nonneg _) (by positivity : 0 ≤ B*R)
      have hden := mul_nonneg
        (show 0 ≤ 2*(B*R)*(epsScale d*(B*R)) by positivity) (sub_nonneg.mpr hd)
      linarith only [hmul, hden]
    have huv : ‖u-v‖ ≤ R * |(a-b)-γ| := by
      rw [show u-v = (((a-b)-γ : ℝ):ℂ)*w by dsimp [u,v]; push_cast; ring]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm R]
      gcongr
    exact (norm_sub_le_norm_sub_add_norm_sub _ u _).trans (add_le_add hfrac' huv)

theorem moving_phase_limit (a b : ℕ → ℝ) {γ B : ℝ} (hB : 0 < B) (hγ : |γ| ≤ B)
    (hbound : ∀ᶠ d in atTop, |b d| ≤ B ∧ |a d-b d| ≤ B)
    (hgap : Tendsto (fun d => a d-b d) atTop (𝓝 γ)) (k : ℕ) :
    diskConverges (fun d => scaled 0 d (movingPoly d (phaseWitness d k) (a d) (b d)))
      (phaseLimit (γ/Real.pi) k) := by
  intro R hR ε hε
  let R' := B*R
  have hR' : 0 < R' := by dsimp [R']; positivity
  let F := phaseLimit (1/Real.pi) k
  let K := Metric.closedBall (0:ℂ) (2*R')
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : Continuous F := by unfold F phaseLimit; fun_prop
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
  obtain ⟨hphase, hlocal⟩ := phase_witness_limit_proved root_local_limit_proved k
  obtain ⟨N0,hN0⟩ := hlocal (2*R') (by positivity) (ε/8) (by positivity)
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
  have hph : phaseLimit (γ/Real.pi) k w = F ((γ:ℂ)*w) := by
    unfold F phaseLimit
    push_cast
    congr 1
    ring
  change ‖scaled 0 d (movingPoly d (phaseWitness d k) (a d) (b d)) w - phaseLimit (γ/Real.pi) k w‖ < ε
  rw [hph, scaled_moving _ _ (a d) (b d) _ (hphase d).1 hne]
  let f := scaled 1 d (phaseWitness d k) (movingArg d (a d) (b d) w)
  let q := projFactor d (-(b d:ℂ)*w)
  have hfa : ‖f-F ((γ:ℂ)*w)‖ < ε/4 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (movingArg d (a d) (b d) w)) _).trans_lt ?_
    change ‖scaled 1 d (phaseWitness d k) (movingArg d (a d) (b d) w) -
      phaseLimit (1/Real.pi) k (movingArg d (a d) (b d) w)‖ + _ < _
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

end FHKL.NormMarkov
