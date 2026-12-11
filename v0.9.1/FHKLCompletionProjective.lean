import FHKLAnalytic

/-! Transfer at a scaled Möbius map: exact polynomial identity and uniform limits. -/
open Polynomial Filter Finset
open scoped Topology BigOperators
noncomputable section
namespace FHKL.Completion

theorem projective_eval_complex (d : ℕ) (p U V : ℝ[X]) (z : ℂ)
    (hp : p.natDegree ≤ d) (hv : (complexify V).eval z ≠ 0) :
    (complexify (projective d p U V)).eval z =
      ((complexify V).eval z)^d *
        (complexify p).eval ((complexify U).eval z / (complexify V).eval z) := by
  have hp' : (complexify p).natDegree < d+1 :=
    (Polynomial.natDegree_map_le.trans hp).trans_lt (Nat.lt_succ_self _)
  unfold projective
  have hm : complexify (∑ k ∈ Finset.range (d+1), C (p.coeff k) * U^k * V^(d-k)) =
      ∑ k ∈ Finset.range (d+1), C ((complexify p).coeff k) *
        (complexify U)^k * (complexify V)^(d-k) := by
    simp only [complexify, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.coeff_map]
  rw [hm, Polynomial.eval_finset_sum, Polynomial.eval_eq_sum_range' hp', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : ((complexify V).eval z)^d =
        ((complexify V).eval z)^k * ((complexify V).eval z)^(d-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  rw [hpow]
  field_simp [hv]

private theorem reverse_eval_complex (d : ℕ) (p : ℝ[X]) (z : ℂ)
    (hp : p.natDegree ≤ d) (hz : 1-z ≠ 0) :
    (complexify (reverse d p)).eval z =
      (1-z)^d * (complexify p).eval ((1+z)/(1-z)) := by
  have hu : (complexify (1+X)).eval z = 1+z := by simp [complexify]
  have hv : (complexify (1-X)).eval z = 1-z := by simp [complexify]
  unfold reverse
  rw [projective_eval_complex d p _ _ z hp (by rwa [hv]), hu, hv]

/-- The exact inverse relation on the polynomial classes. -/
private theorem reverse_forward_eq (d : ℕ) (p : ℝ[X]) (hp : HarrisAdmissible d p) :
    reverse d (forward d p 1) = p := by
  have hF : FHKLAdmissible d (forward d p 1) := forward_admissible d p 1 hp (by norm_num)
  let A : Set ℝ := {x | (reverse d (forward d p 1)).eval x = p.eval x}
  have ha : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : ({1} : Set ℝ)ᶜ ⊆ A := by
    intro x hx
    have hx' : x ≠ 1 := by simpa using hx
    have h0 : 1-x ≠ 0 := sub_ne_zero.mpr hx'.symm
    let y := (1+x)/(1-x)
    have hy : y+1 = 2/(1-x) := by
      dsimp [y]
      field_simp [h0]
      ring
    have hc : (1/2 : ℝ)*(y+1) = (1-x)⁻¹ := by
      rw [hy]
      ring
    have hcn : (1/2 : ℝ)*(y+1) ≠ 0 := by rw [hc]; exact inv_ne_zero h0
    have harg : ((1/2 : ℝ)*(y-1))/((1/2)*(y+1)) = x := by
      rw [hc]
      dsimp [y]
      field_simp [h0]
      ring
    have hf : (forward d p 1).eval y = ((1/2 : ℝ)*(y+1))^d *
        p.eval (((1/2 : ℝ)*(y-1))/((1/2)*(y+1))) := by
      unfold forward
      rw [projective_eval d p _ _ y hp.1 (by simpa using hcn)]
      simp
    change (reverse d (forward d p 1)).eval x = p.eval x
    unfold reverse
    rw [projective_eval d _ _ _ x hF.1 (by simpa using h0)]
    simp only [eval_sub, eval_add, eval_one, eval_X]
    change (1-x)^d * (forward d p 1).eval y = p.eval x
    rw [hf, harg, hc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]
  have hd := closure_minimal hsub ha
  rw [(dense_compl_singleton (1 : ℝ)).closure_eq] at hd
  exact Polynomial.funext (fun x => hd (Set.mem_univ x))

def projArg (d : ℕ) (w : ℂ) := 2*w/(1-(epsScale d : ℂ)*w)
def projFactor (d : ℕ) (w : ℂ) := (1-(epsScale d : ℂ)*w)^d

/-- Exact identity for the scaled transformation, away from its pole. -/
theorem scaled_reverse_formula (d : ℕ) (p : ℝ[X]) (w : ℂ) (hp : p.natDegree ≤ d)
    (hw : 1-(epsScale d : ℂ)*w ≠ 0) :
    scaled 0 d (reverse d p) w =
      projFactor d w * scaled 1 d p (projArg d w) := by
  change (complexify (reverse d p)).eval ((0:ℂ) + (epsScale d:ℂ)*w) = _
  rw [zero_add, reverse_eval_complex d p _ hp hw]
  have he : (1+(epsScale d : ℂ)*w)/(1-(epsScale d : ℂ)*w) =
      1+(epsScale d : ℂ)*projArg d w := by
    unfold projArg
    field_simp [hw]
    ring
  rw [he]
  rfl

private theorem projective_log_nat_atTop :
    Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem projective_eps_tendsto :
    Tendsto epsScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ projective_log_nat_atTop)

private theorem projective_degree_mul_eps :
    Tendsto (fun d : ℕ => (d : ℝ) * epsScale d) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp projective_log_nat_atTop).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  change (Real.log (d : ℝ))⁻¹ = (d : ℝ) * ((d : ℝ) * Real.log (d : ℝ))⁻¹
  rw [mul_inv_rev, mul_left_comm (d : ℝ), mul_inv_cancel₀ hn, mul_one]

def projArgError (R : ℝ) (d : ℕ) := (4*R^2) * epsScale d
private def projExponent (R : ℝ) (d : ℕ) := (d : ℝ) * epsScale d * R
private def projFactorError (R : ℝ) (d : ℕ) :=
  projExponent R d * Real.exp (projExponent R d)

theorem projArgError_lim (R : ℝ) :
    Tendsto (projArgError R) atTop (𝓝 0) := by
  simpa [projArgError] using
    (tendsto_const_nhds (x := 4*R^2)).mul projective_eps_tendsto

private theorem projExponent_lim (R : ℝ) :
    Tendsto (projExponent R) atTop (𝓝 0) := by
  simpa [projExponent] using
    projective_degree_mul_eps.mul (tendsto_const_nhds (x := R))

theorem projFactorError_lim (R : ℝ) :
    Tendsto (projFactorError R) atTop (𝓝 0) := by
  simpa [projFactorError] using
    (projExponent_lim R).mul (Real.continuous_exp.continuousAt.tendsto.comp (projExponent_lim R))

theorem projExp_lim (R : ℝ) :
    Tendsto (fun d => Real.exp (projExponent R d)) atTop (𝓝 1) := by
  simpa using Real.continuous_exp.continuousAt.tendsto.comp (projExponent_lim R)

theorem projDomain_event (R : ℝ) :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ epsScale d * R ≤ 1/2 := by
  have hlim : Tendsto (fun d => epsScale d * R) atTop (𝓝 0) := by
    simpa using projective_eps_tendsto.mul (tendsto_const_nhds (x := R))
  filter_upwards [eventually_ge_atTop (2:ℕ), (tendsto_order.1 hlim).2 (1/2) (by norm_num)]
    with d hd hε
  exact ⟨hd, hε.le⟩

theorem norm_eps_complex (d : ℕ) (he : 0 ≤ epsScale d) :
    ‖(epsScale d : ℂ)‖ = epsScale d := by
  simp [Real.norm_eq_abs, abs_of_nonneg he]

theorem projDomain (d : ℕ) {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ R)
    (he : 0 ≤ epsScale d) (hsmall : epsScale d * R ≤ 1/2) :
    1-(epsScale d : ℂ)*w ≠ 0 ∧
      ‖projArg d w‖ ≤ 4*R ∧ ‖projArg d w - 2*w‖ ≤ projArgError R d := by
  let b : ℂ := (epsScale d : ℂ)*w
  have hb : ‖b‖ ≤ epsScale d * R := by
    dsimp [b]
    rw [norm_mul, norm_eps_complex d he]
    exact mul_le_mul_of_nonneg_left hw he
  have hden : (1:ℝ)/2 ≤ ‖1-b‖ := by
    have h := norm_add_le ((1:ℂ)-b) b
    rw [sub_add_cancel,norm_one] at h
    linarith
  have hpos : 0 < ‖1-b‖ := lt_of_lt_of_le (by norm_num) hden
  have hne : 1-b ≠ 0 := norm_pos_iff.mp hpos
  refine ⟨hne, ?_, ?_⟩
  · change ‖2*w/(1-b)‖ ≤ 4*R
    rw [norm_div, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    apply (div_le_iff₀ hpos).2
    have hp := mul_le_mul_of_nonneg_left hden (show 0 ≤ 4*R by positivity)
    linarith
  · have hform : projArg d w - 2*w = (2*w*b)/(1-b) := by
      change 2*w/(1-b) - 2*w = (2*w*b)/(1-b)
      field_simp [hne]
      ring
    rw [hform, norm_div]
    apply (div_le_iff₀ hpos).2
    have hmul : ‖2*w*b‖ ≤ (2*R)*(epsScale d * R) := by
      rw [norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hb
        (norm_nonneg _) (by positivity)
    have hp := mul_le_mul_of_nonneg_left hden
      (show 0 ≤ projArgError R d by unfold projArgError; positivity)
    unfold projArgError at hp ⊢
    linarith only [hmul,hp]

private theorem projBase_pow_bound (d n : ℕ) (hn : n ≤ d) {R : ℝ} (hR : 0 < R)
    {w : ℂ} (hw : ‖w‖ ≤ R) (he : 0 ≤ epsScale d) :
    ‖(1-(epsScale d : ℂ)*w)^n‖ ≤ Real.exp (projExponent R d) := by
  have h₁ : ‖1-(epsScale d : ℂ)*w‖ ≤ Real.exp (epsScale d * R) := by
    have htri := norm_sub_le (1:ℂ) ((epsScale d : ℂ)*w)
    rw [norm_one, norm_mul, norm_eps_complex d he] at htri
    have hmul := mul_le_mul_of_nonneg_left hw he
    linarith [Real.add_one_le_exp (epsScale d * R)]
  rw [norm_pow]
  calc
    _ ≤ (Real.exp (epsScale d * R))^n :=
      pow_le_pow_left₀ (norm_nonneg _) h₁ _
    _ = Real.exp ((n:ℝ)*(epsScale d * R)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold projExponent
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

theorem projFactor_bound (d : ℕ) {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ R)
    (he : 0 ≤ epsScale d) :
    ‖projFactor d w‖ ≤ Real.exp (projExponent R d) :=
  projBase_pow_bound d d le_rfl hR hw he

theorem projFactor_diff (d : ℕ) {R : ℝ} (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ R)
    (he : 0 ≤ epsScale d) :
    ‖projFactor d w - 1‖ ≤ projFactorError R d := by
  let z : ℂ := 1-(epsScale d : ℂ)*w
  change ‖z^d - 1‖ ≤ _
  rw [← mul_geom_sum z d, norm_mul, show z-1 = -((epsScale d:ℂ)*w) by dsimp [z]; ring,
    norm_neg, norm_mul, norm_eps_complex d he]
  have hsum : ‖∑ j ∈ Finset.range d, z^j‖ ≤ (d:ℝ)*Real.exp (projExponent R d) := by
    calc
      _ ≤ ∑ j ∈ Finset.range d, ‖z^j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range d, Real.exp (projExponent R d) :=
        Finset.sum_le_sum (fun j hj =>
          projBase_pow_bound d j (Nat.le_of_lt (Finset.mem_range.mp hj)) hR hw he)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (epsScale d * R) * ((d:ℝ)*Real.exp (projExponent R d)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw he) hsum (norm_nonneg _) (by positivity)
    _ = _ := by unfold projFactorError projExponent; ring

private theorem projArg_im_le (d : ℕ) (w : ℂ) :
    |(projArg d w).im| ≤ 2*|w.im| + ‖projArg d w - 2*w‖ := by
  have h := Complex.abs_im_le_norm (projArg d w - 2*w)
  have hform : (projArg d w - 2*w).im = (projArg d w).im - 2*w.im := by
    norm_num [Complex.sub_im, Complex.mul_im]
  rw [hform] at h
  calc
    _ = |2*w.im + ((projArg d w).im - 2*w.im)| := by congr 1; ring
    _ ≤ |2*w.im| + |(projArg d w).im - 2*w.im| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]; linarith

private theorem projective_envelope_transfer
    (hE : UniformEnvelope FHKLAdmissible 1 (1/Real.pi)) :
    UniformEnvelope HarrisAdmissible 0 (2/Real.pi) := by
  intro R hR δ hδ
  obtain ⟨N0,hN0⟩ := hE (4*R) (by positivity) (δ/3) (by positivity)
  have h1 := (tendsto_order.1 (projExponent_lim R)).2 (δ/3) (by positivity)
  have h2 := (tendsto_order.1 (projArgError_lim R)).2 ((δ/3)*Real.pi) (by positivity)
  obtain ⟨N1,hN1⟩ := eventually_atTop.1 ((projDomain_event R).and (h1.and h2))
  refine ⟨max N0 N1, ?_⟩
  intro d hd q hq w hw
  obtain ⟨⟨hd2,hsmall⟩,hpow,harg⟩ := hN1 d ((le_max_right _ _).trans hd)
  have he : 0 ≤ epsScale d := (inv_pos.mpr (scale_pos hd2)).le
  obtain ⟨hne,hwarg,hdiff⟩ := projDomain d hR hw he hsmall
  let p : ℝ[X] := forward d q 1
  have hp : FHKLAdmissible d p := forward_admissible d q 1 hq (by norm_num)
  have hinv : reverse d p = q := reverse_forward_eq d q hq
  rw [← hinv, scaled_reverse_formula d p w hp.1 hne, norm_mul]
  have hlim := hN0 d ((le_max_left _ _).trans hd) p hp _ hwarg
  have hfactor := projFactor_bound d hR hw he
  have him := (projArg_im_le d w).trans (add_le_add_left hdiff _)
  have hpi : (1/Real.pi) * projArgError R d < δ/3 := by
    rw [one_div, inv_mul_eq_div]
    exact (div_lt_iff₀ Real.pi_pos).2 harg
  calc
    _ ≤ Real.exp (projExponent R d) *
        Real.exp ((1/Real.pi)*|(projArg d w).im| + δ/3) :=
      mul_le_mul hfactor hlim (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (projExponent R d + ((1/Real.pi)*|(projArg d w).im| + δ/3)) :=
      (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hscaled : (1/Real.pi)*|(projArg d w).im| ≤
          (2/Real.pi)*|w.im| + (1/Real.pi)*projArgError R d := by
        calc
          _ ≤ (1/Real.pi)*(2*|w.im| + projArgError R d) :=
            mul_le_mul_of_nonneg_left him (by positivity)
          _ = _ := by ring
      linarith only [hscaled, hpi, hpow]

private theorem projective_phase_transfer (k : ℕ)
    (h : diskConverges (fun d => scaled 1 d (phaseWitness d k)) (phaseLimit (1/Real.pi) k)) :
    diskConverges (fun d => scaled 0 d (reverse d (phaseWitness d k))) (phaseLimit (2/Real.pi) k) := by
  intro R hR ε hε
  let F := phaseLimit (1/Real.pi) k
  let K := Metric.closedBall (0:ℂ) (4*R)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hF : Continuous F := by unfold F phaseLimit; fun_prop
  obtain ⟨η,hη,hEta⟩ := (Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hF.continuousOn)) (ε/8) (by positivity)
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).1
    (hK.image hF).isBounded
  let B : ℝ := max 1 M
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnormF {z : ℂ} (hz : ‖z‖ ≤ 4*R) : ‖F z‖ ≤ B := by
    have hz' : z ∈ K := by simpa [K,Metric.mem_closedBall,dist_zero_right]
    have hM' : ‖F z‖ ≤ M := by
      simpa [Metric.mem_closedBall,dist_zero_right] using hM (Set.mem_image_of_mem F hz')
    exact hM'.trans (le_max_right _ _)
  obtain ⟨N0,hN0⟩ := h (4*R) (by positivity) (ε/8) (by positivity)
  have hpE := (tendsto_order.1 (projExp_lim R)).2 2 (by norm_num)
  have hpDiff := (tendsto_order.1 (projFactorError_lim R)).2 (ε/2/B) (by positivity)
  have haDiff := (tendsto_order.1 (projArgError_lim R)).2 η hη
  obtain ⟨N1,hN1⟩ := eventually_atTop.1
    ((projDomain_event R).and (hpE.and (hpDiff.and haDiff)))
  refine ⟨max N0 N1, ?_⟩
  intro d hd w hw
  obtain ⟨⟨hd2,hsmall⟩,hdexp,hfdiff,hadiff⟩ := hN1 d ((le_max_right _ _).trans hd)
  have he : 0 ≤ epsScale d := (inv_pos.mpr (scale_pos hd2)).le
  obtain ⟨hne,hwarg,hdiff⟩ := projDomain d hR hw he hsmall
  have htwo : ‖(2:ℂ)*w‖ ≤ 4*R := by
    rw [norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith
  have hub := hN0 d ((le_max_left _ _).trans hd) _ hwarg
  have hg : ‖F (projArg d w) - F (2*w)‖ < ε/8 := by
    rw [← dist_eq_norm]
    exact hEta _ (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using hwarg)
      _ (by simpa only [K,Metric.mem_closedBall,dist_zero_right] using htwo)
      (by rw [dist_eq_norm]; exact hdiff.trans_lt hadiff)
  have hph : phaseLimit (2/Real.pi) k w = F (2*w) := by
    unfold F phaseLimit
    push_cast
    congr 1
    ring
  have hdeg : (phaseWitness d k).natDegree ≤ d := by
    unfold phaseWitness
    apply (RootWitness.imPoly_degree _).trans
    apply Polynomial.natDegree_mul_le.trans
    simpa only [Polynomial.natDegree_C,zero_add] using RootWitness.Q_degree d
  change ‖scaled 0 d (reverse d (phaseWitness d k)) w - phaseLimit (2/Real.pi) k w‖ < ε
  rw [hph, scaled_reverse_formula d _ w hdeg hne]
  let f := scaled 1 d (phaseWitness d k) (projArg d w)
  let a := projFactor d w
  have hfa : ‖f-F (2*w)‖ < ε/4 := by
    calc
      _ ≤ ‖f - F (projArg d w)‖ + ‖F (projArg d w) - F (2*w)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < _ := by change ‖scaled 1 d (phaseWitness d k) (projArg d w) -
          phaseLimit (1/Real.pi) k (projArg d w)‖ + _ < _; linarith
  have ha : ‖a‖ ≤ 2 := (projFactor_bound d hR hw he).trans hdexp.le
  have ha' : ‖a - 1‖ < ε/2/B := (projFactor_diff d hR hw he).trans_lt hfdiff
  change ‖a*f-F (2*w)‖ < ε
  rw [show a*f-F (2*w) = a*(f-F (2*w)) + (a-1)*F (2*w) by ring]
  calc
    _ ≤ ‖a*(f-F (2*w))‖ + ‖(a-1)*F (2*w)‖ := norm_add_le _ _
    _ ≤ 2*‖f-F (2*w)‖ + ‖a-1‖*B := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hnormF htwo) (norm_nonneg _))
    _ < _ := by
      have hm := mul_lt_mul_of_pos_right ha' hBpos
      rw [div_mul_cancel₀ _ hBpos.ne'] at hm
      linarith only [hfa,hm]

/-- Both locally uniform consequences of the scaled projective identity. -/
theorem projective_limit_transfer_proved : ProjectiveLimitTransfer :=
  ⟨projective_envelope_transfer, projective_phase_transfer⟩

end FHKL.Completion
end
