import FHKLNormMoving
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The sharp lower bound for each fixed positive derivative order. -/
open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace FHKL.NormMarkov
open NormGeometry Completion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def liftDelta (d : ℕ) : ℝ := ((d:ℝ)+1)⁻¹^2

theorem liftDelta_pos (d : ℕ) : 0 < liftDelta d := by unfold liftDelta; positivity

theorem liftDelta_lim : Tendsto liftDelta atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [liftDelta, Function.comp_def, zero_pow (by decide : (2:ℕ) ≠ 0)] using
    (tendsto_inv_atTop_zero.comp h).pow 2

theorem liftDelta_mul_degree_lim :
    Tendsto (fun d : ℕ => (d:ℝ)*liftDelta d) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun d => by dsimp [liftDelta]; positivity) (fun d => ?_)
    (tendsto_inv_atTop_zero.comp h)
  have hp : 0 < (d:ℝ)+1 := by positivity
  dsimp [liftDelta]
  field_simp [hp.ne']
  linarith

theorem liftScale_pow_lim :
    Tendsto (fun d : ℕ => (1-2*liftDelta d)^d) atTop (𝓝 1) := by
  have hδsmall := (tendsto_order.1 liftDelta_lim).2 (1/2) (by norm_num)
  have hl : Tendsto (fun d : ℕ => 1 + (d:ℝ)*(-2*liftDelta d)) atTop (𝓝 1) := by
    convert (liftDelta_mul_degree_lim.const_mul (-2 : ℝ)).const_add 1 using 1
    · ext d; ring
    · norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [hδsmall] with d hd
    have hh := one_add_mul_le_pow (show -2 ≤ -2*liftDelta d by linarith) d
    simpa only [sub_eq_add_neg, neg_mul] using hh
  · filter_upwards [hδsmall] with d hd
    exact pow_le_one₀ (by linarith) (by linarith [liftDelta_pos d])

theorem realized_le_width {δ : ℝ} {x y : X} {f g : X →L[ℝ] ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : Norms f (x+δ • y)) (hg : Norms g (x-δ • y)) :
    f y-g y ≤ width X δ := by
  let S := insert 0 {u : ℝ | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f (x+δ • y) ∧ Norms g (x-δ • y) ∧ u = f y-g y}
  change f y-g y ≤ sSup S
  have hm : f y-g y ∈ S := Set.mem_insert_of_mem _ (by exact ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩)
  apply le_csSup _ hm
  use 2
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · norm_num
  · obtain ⟨x',y',f',g',_,hy',hf',hg',rfl⟩ := hu
    have h₁ := (abs_le.mp (abs_apply_le f' hf'.1 y')).2
    have h₂ := (abs_le.mp (abs_apply_le g' hg'.1 y')).1
    linarith

theorem width_sequence_lim :
    Tendsto (fun d : ℕ => width X (liftDelta d)) atTop (𝓝 (2*initialSlope X)) := by
  apply (width_tendsto_twice_initialSlope X).comp
  exact tendsto_nhdsWithin_iff.2 ⟨liftDelta_lim,
    Eventually.of_forall (fun d => liftDelta_pos d)⟩

/-- Choose moving centers and contractions, with explicit slope bounds. -/
theorem moving_lifts (hL : 0 < initialSlope X) :
    ∃ (x y : ℕ → X) (T : ℕ → X →L[ℝ] ℝ × ℝ) (a b : ℕ → ℝ),
      (∀ᶠ d in atTop, ‖x d‖ = 1 ∧ ‖y d‖ = 1 ∧
        (∀ z, ‖T d z‖ ≤ ‖z‖) ∧
        (∀ t : ℝ, T d (x d+t • y d) =
          ((1-2*liftDelta d)*(1+a d*t), (1-2*liftDelta d)*(1+b d*t))) ∧
        |b d| ≤ 4 ∧ |a d-b d| ≤ 4) ∧
      Tendsto (fun d => a d-b d) atTop (𝓝 (2*initialSlope X)) := by
  have he := (tendsto_order.1 liftDelta_lim).2 (1/4) (by norm_num)
  have hw := (tendsto_order.1 (width_sequence_lim (X := X))).1
    (initialSlope X) (by linarith)
  have he' := (tendsto_order.1 liftDelta_lim).2 (initialSlope X) hL
  have hdata : ∀ᶠ d in atTop, ∃ (x y : X) (T : X →L[ℝ] ℝ × ℝ) (a b : ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ z, ‖T z‖ ≤ ‖z‖) ∧
      (∀ t : ℝ, T (x+t • y) =
        ((1-2*liftDelta d)*(1+a*t), (1-2*liftDelta d)*(1+b*t))) ∧
      |b| ≤ 4 ∧ |a-b| ≤ 4 ∧ |(a-b)-width X (liftDelta d)| ≤ 9*liftDelta d := by
    filter_upwards [he, hw, he'] with d hd hw hd'
    let δ := liftDelta d
    have hδ : 0 < δ := liftDelta_pos d
    have hc : 0 ≤ width X δ-δ := by dsimp [δ]; linarith
    obtain ⟨x,y,f,g,hx,hy,hf,hg,hgap⟩ := exists_large_slope_gap hc (by linarith)
    obtain ⟨T,a,b,hT,hs,he⟩ := nearby_plane_lift hx hy hδ.le (by dsimp [δ]; linarith) hf hg
    have hupper := realized_le_width hx hy hf hg
    have herr : 4*δ/(1-2*δ) ≤ 8*δ := by
      apply (div_le_iff₀ (by dsimp [δ]; linarith : 0 < 1-2*δ)).2
      nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1/4-δ by dsimp [δ]; linarith)]
    have hab : T y = ((1-2*δ)*a,(1-2*δ)*b) := by
      have h₁ := hs 1
      have h₀ := hs 0
      rw [one_smul, map_add] at h₁
      rw [zero_smul, add_zero] at h₀
      have hEq : T y = T (x+y) - T x := by rw [map_add, add_sub_cancel_left]
      rw [hEq, map_add, h₁, h₀]
      ext <;> simp <;> ring
    have hnorm := hT y
    rw [hy, hab, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff,
      abs_mul, abs_mul, abs_of_pos (by dsimp [δ]; linarith : 0 < 1-2*δ)] at hnorm
    have hc2 : 0 ≤ 1/2-2*δ := by dsimp [δ]; linarith
    have ha2 : |a| ≤ 2 := by
      nlinarith only [hnorm.1, mul_nonneg (abs_nonneg a) hc2]
    have hb2 : |b| ≤ 2 := by
      nlinarith only [hnorm.2, mul_nonneg (abs_nonneg b) hc2]
    refine ⟨x,y,T,a,b,hx,hy,hT,hs,by linarith, (abs_sub _ _).trans (by linarith),abs_le.2 ⟨?_,?_⟩⟩
    · linarith [(abs_le.1 he).1]
    · linarith [(abs_le.1 he).2]
  classical
  let P (d : ℕ) (x y : X) (T : X →L[ℝ] ℝ × ℝ) (a b : ℝ) :=
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ z, ‖T z‖ ≤ ‖z‖) ∧
      (∀ t : ℝ, T (x+t • y) =
        ((1-2*liftDelta d)*(1+a*t), (1-2*liftDelta d)*(1+b*t))) ∧
    |b| ≤ 4 ∧ |a-b| ≤ 4 ∧ |(a-b)-width X (liftDelta d)| ≤ 9*liftDelta d
  have ch : ∀ d, ∃ x y T a b, (∃ x y T a b, P d x y T a b) → P d x y T a b := by
    intro d
    by_cases H : ∃ x y T a b, P d x y T a b
    · obtain ⟨x,y,T,a,b,hh⟩ := H
      exact ⟨x,y,T,a,b,fun _ => hh⟩
    · exact ⟨0,0,0,0,0,fun h => (H h).elim⟩
  choose x y T a b hh using ch
  have hgood : ∀ᶠ d in atTop, P d (x d) (y d) (T d) (a d) (b d) :=
    hdata.mono fun d hd => hh d hd
  refine ⟨x,y,T,a,b,hgood.mono ?_,?_⟩
  · rintro d ⟨hx,hy,hT,hs,hb,hab,_⟩
    exact ⟨hx,hy,hT,hs,hb,hab⟩
  · have hzero : Tendsto (fun d => (a d-b d)-width X (liftDelta d)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hgood.mono fun d hd => by exact hd.2.2.2.2.2.2)
      simpa using liftDelta_lim.const_mul (9 : ℝ)
    convert hzero.add (width_sequence_lim (X := X)) using 1
    · ext d; ring
    · simp

theorem directional_moving {d : ℕ} (k : ℕ) (T : X →L[ℝ] ℝ × ℝ)
    (x y : X) {r a b : ℝ} (hr : r ≠ 0)
    (hT : ∀ t : ℝ, T (x+t • y) = (r*(1+a*t),r*(1+b*t))) :
    directional k (pullback T (rootProductForm ((Complex.I⁻¹)^k) (roots d))) x y =
      (polyDeriv k (C (r^d) * movingPoly d (phaseWitness d k) a b)).eval 0 := by
  rw [← congrFun (iteratedDeriv_eval_eq k _) 0]
  unfold directional
  apply Filter.EventuallyEq.iteratedDeriv_eq k
  have hne : ∀ᶠ t : ℝ in 𝓝 0, 1+b*t ≠ 0 := by
    have hh : Continuous (fun t : ℝ => 1+b*t) := by fun_prop
    apply (hh.continuousAt (x := (0:ℝ))).tendsto.eventually (p := fun x => x ≠ 0)
    rw [show 1+b*(0:ℝ) = 1 by ring]
    exact isOpen_ne.mem_nhds one_ne_zero
  filter_upwards [hne] with t ht
  rw [pullback_rootProduct_slice _ _ _ _ _ _ _ _ hT]
  change (((Complex.I⁻¹)^k) * homogeneousRoot d ((r*(1+a*t):ℝ):ℂ) ((r*(1+b*t):ℝ):ℂ)).re = _
  have hV : (affinePoly b).eval t ≠ 0 := by simpa using ht
  have hp := (phase_witness_limit_proved root_local_limit_proved k).1 d
  rw [Polynomial.eval_mul, Polynomial.eval_C, movingPoly, projective_eval _ _ _ _ _ hp.1 hV,
    affinePoly_eval, affinePoly_eval, phaseWitness, RootWitness.imPoly_eval,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hh : (r*(1+b*t)) ≠ 0 := mul_ne_zero hr ht
  rw [homogeneousRoot_projective _ _ _ (Complex.ofReal_ne_zero.mpr hh), ← Complex.ofReal_div,
    mul_div_mul_left _ _ hr, ← Complex.ofReal_pow, mul_pow, Complex.ofReal_mul,
    show (Complex.I * (Complex.I⁻¹)^k) * (RootWitness.Q d).eval (((1+a*t)/(1+b*t):ℝ):ℂ) =
      Complex.I * ((Complex.I⁻¹)^k * (RootWitness.Q d).eval (((1+a*t)/(1+b*t):ℝ):ℂ)) by ring,
    Complex.I_mul_im]
  rw [show (Complex.I⁻¹)^k *
      (((r^d:ℝ):ℂ)*(((1+b*t)^d:ℝ):ℂ) *
        (RootWitness.Q d).eval (((1+a*t)/(1+b*t):ℝ):ℂ)) =
      (((r^d:ℝ):ℂ)*(((1+b*t)^d:ℝ):ℂ)) *
        ((Complex.I⁻¹)^k * (RootWitness.Q d).eval (((1+a*t)/(1+b*t):ℝ):ℂ)) by ring,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

theorem diskConverges_coeff {p : ℕ → ℝ[X]} {F : ℂ → ℂ} {c : ℕ → ℝ}
    (hp : diskConverges (fun d => scaled 0 d (p d)) F)
    (hc : Tendsto c atTop (𝓝 1)) (hF : Continuous F) :
    diskConverges (fun d => scaled 0 d (C (c d) * p d)) F := by
  intro R hR ε hε
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).1
    ((isCompact_closedBall (0:ℂ) R).image hF).isBounded
  let B := max 1 M
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdist := (Metric.tendsto_atTop.1 hc) (min 1 (ε/2/B)) (by positivity)
  obtain ⟨N0,hN0⟩ := hdist
  obtain ⟨N1,hN1⟩ := hp R hR (ε/4) (by positivity)
  refine ⟨max N0 N1, ?_⟩
  intro d hd w hw
  have hcd : |c d-1| < min 1 (ε/2/B) := by
    simpa only [Real.dist_eq] using hN0 d ((le_max_left _ _).trans hd)
  have hc2 : ‖(c d:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hh := (abs_lt.mp (hcd.trans_le (min_le_left _ _))).2
    have hh' := (abs_lt.mp (hcd.trans_le (min_le_left _ _))).1
    exact abs_le.2 ⟨by linarith,by linarith⟩
  have hnorm : ‖F w‖ ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    have hw' : w ∈ Metric.closedBall (0:ℂ) R := by
      simpa [Metric.mem_closedBall,dist_zero_right]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hM (mem_image_of_mem F hw')
  have hpd := hN1 d ((le_max_right _ _).trans hd) w hw
  let z := scaled 0 d (p d) w
  have he : scaled 0 d (C (c d) * p d) w = (c d:ℂ)*z := by
    simp [z, scaled, complexify]
  change ‖scaled 0 d (C (c d) * p d) w - F w‖ < ε
  rw [he, show (c d:ℂ)*z - F w = (c d:ℂ)*(z-F w) + ((c d:ℂ)-1)*F w by ring]
  calc
    _ ≤ ‖(c d:ℂ)*(z-F w)‖ + ‖((c d:ℂ)-1)*F w‖ := norm_add_le _ _
    _ ≤ 2*‖z-F w‖ + |c d-1| * B := by
      rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hc2) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hnorm (abs_nonneg _))
    _ < ε := by
      have hh := mul_lt_mul_of_pos_right (hcd.trans_le (min_le_right _ _)) hB
      rw [div_mul_cancel₀ _ hB.ne'] at hh
      change ‖z-F w‖ < ε/4 at hpd
      linarith

theorem witnessJetLower_proved (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 0 < k) : WitnessJetLower X k := by
  intro ε hε
  by_cases hL : 0 < initialSlope X
  · obtain ⟨x,y,T,a,b,hgood,hgap⟩ := moving_lifts hL
    have hγ : |2*initialSlope X| ≤ 4 := by
      rw [abs_of_nonneg (by have := initialSlope_nonneg X; positivity)]
      have ht := le_of_tendsto (width_sequence_lim (X := X))
        (Eventually.of_forall fun d => width_le_two X (liftDelta d))
      linarith
    have hmov := moving_phase_limit a b (by norm_num : (0:ℝ)<4) hγ
      (hgood.mono fun _ h => ⟨h.2.2.2.2.1,h.2.2.2.2.2⟩) hgap k
    let P : ℕ → ℝ[X] := fun d =>
      C ((1-2*liftDelta d)^d) * movingPoly d (phaseWitness d k) (a d) (b d)
    let F := phaseLimit (2*initialSlope X/Real.pi) k
    have hc := diskConverges_coeff hmov liftScale_pow_lim (by unfold phaseLimit; fun_prop)
    obtain ⟨hdiff,hjet⟩ := phase_derivative_proved (2*initialSlope X/Real.pi) k
      (by have := initialSlope_nonneg X; positivity)
    have hj := jet_convergence_proved 0 id P F (fun _ => le_rfl) hdiff hc k
    have hsmall := (tendsto_order.1 liftDelta_lim).2 (1/4) (by norm_num)
    obtain ⟨Nj,hNj⟩ := hj ε hε
    obtain ⟨N1,hN1⟩ := eventually_atTop.1 (hgood.and hsmall)
    refine ⟨max Nj N1, fun d hd => ?_⟩
    obtain ⟨⟨hx,hy,hT,ha,_,_⟩,hδ⟩ := hN1 d ((le_max_right _ _).trans hd)
    let A := pullback (T d) (rootProductForm ((Complex.I⁻¹)^k) (roots d))
    have hA : admissible A := pullback_admissible _ hT (roots_admissible d (by simp [norm_pow]))
    refine ⟨|directional k A (x d) (y d)|, Set.mem_insert_of_mem _
      (by exact ⟨A,x d,y d,hA,hx.le,hy.le,rfl⟩), ?_⟩
    rw [directional_moving k _ _ _ (by linarith : 1-2*liftDelta d ≠ 0) ha]
    have hv := (abs_lt.mp (hNj d ((le_max_left _ _).trans hd))).1
    rw [hjet] at hv
    change -ε < |(polyDeriv k (P d)).eval 0| / (scale d)^k - target X k at hv
    change target X k - ε ≤ |(polyDeriv k (P d)).eval 0| / (scale d)^k
    linarith
  · have hn : initialSlope X = 0 := le_antisymm (le_of_not_gt hL) (initialSlope_nonneg X)
    have hz := (target_eq_zero_iff X hk).2 hn
    refine ⟨0,fun d _ => ⟨0,Set.mem_insert _ _,?_⟩⟩
    simpa [hz] using hε.le

end FHKL.NormMarkov
