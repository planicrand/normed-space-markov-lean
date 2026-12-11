import FHKLGeneralCornerUpper
import FHKLNormMoving

open Set Filter Polynomial FHKL FHKL.Completion FHKL.NormMarkov
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091

private theorem affinePoly_degree (s : ℝ) : (affinePoly s).natDegree ≤ 1 := by
  unfold affinePoly
  exact (Polynomial.natDegree_add_le ..).trans (max_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp)))

theorem movingPoly_bound {d : ℕ} {p : ℝ[X]} (hp : FHKLAdmissible d p) (a b t : ℝ) :
    |(movingPoly d p a b).eval t| ≤ (max |1+a*t| |1+b*t|)^d := by
  have h (u : ℝ) (hu : 1+b*u ≠ 0) :
      |(movingPoly d p a b).eval u| ≤ (max |1+a*u| |1+b*u|)^d := by
    rw [movingPoly,projective_eval _ _ _ _ _ hp.1 (by simpa using hu),affinePoly_eval,affinePoly_eval,
      abs_mul,abs_pow]
    refine (mul_le_mul_of_nonneg_left (hp.2 _) (by positivity)).trans_eq ?_
    rw [← mul_pow,mul_max_of_nonneg _ _ (abs_nonneg _),mul_one,abs_div,mul_div_cancel₀ _ (abs_ne_zero.mpr hu),max_comm]
  by_cases hb : b = 0
  · exact h t (by simp [hb])
  have hclosed : IsClosed {u : ℝ | |(movingPoly d p a b).eval u| ≤ (max |1+a*u| |1+b*u|)^d} := by
    apply isClosed_le
    · exact (Polynomial.continuous _).abs
    · fun_prop
  have hsub : ({-(1/b)}ᶜ : Set ℝ) ⊆
      {u : ℝ | |(movingPoly d p a b).eval u| ≤ (max |1+a*u| |1+b*u|)^d} := by
    intro u hu
    apply h u
    intro hz
    have he : u = -(1/b) := by
      calc
        u = (-1)/b := (eq_div_iff hb).mpr (by linarith only [hz])
        _ = _ := by ring
    exact hu (mem_singleton_iff.mpr he)
  have hd := (dense_compl_singleton (-(1/b))).closure_eq
  exact (closure_minimal hsub hclosed) (by rw [hd]; trivial)

theorem shift_eval_jet (p : ℝ[X]) (x : ℝ) (k : ℕ) :
    (polyDeriv k (p.comp (Polynomial.X-C x))).eval x = (polyDeriv k p).eval 0 := by
  have he : (fun t : ℝ => (p.comp (Polynomial.X-C x)).eval t) = fun t : ℝ => p.eval (t+(-x)) := by
    funext t
    simp [Polynomial.eval_comp,sub_eq_add_neg]
  rw [← congrFun (iteratedDeriv_eval_eq k (p.comp (Polynomial.X-C x))) x,
    ← congrFun (iteratedDeriv_eval_eq k p) 0,he,iteratedDeriv_comp_add_const k (fun t : ℝ => p.eval t) (-x)]
  simp

theorem cornerMinorant_eventual_lower {Q : ℝ → ℝ} {x a b : ℝ}
    (hκ : 0 < a-b) (hmin : ∀ t : ℝ,
      Q x+Real.log (max |1+a*(t-x)| |1+b*(t-x)|) ≤ Q t)
    (k : ℕ) {u : ℝ} (hu : u < ((a-b)/Real.pi)^k) :
    ∀ᶠ d : ℕ in atTop,
      u ≤ Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(FHKL.scale d)^k) := by
  let r (d : ℕ) := movingPoly d (phaseWitness d k) a b
  let s (d : ℕ) := (r d).comp (Polynomial.X-C x)
  let p (d : ℕ) := C (Real.exp ((d:ℝ)*Q x))*s d
  let B := 1+|b|+|a-b|
  have hB : 0 < B := by dsimp [B]; positivity
  have hgap : |a-b| ≤ B := by dsimp [B]; linarith [abs_nonneg b]
  have hconst : diskConverges (fun d => scaled 0 d (r d)) (phaseLimit ((a-b)/Real.pi) k) :=
    moving_phase_limit (fun _ => a) (fun _ => b) hB hgap
      (Eventually.of_forall (fun _ => ⟨by dsimp [B]; linarith [abs_nonneg (a-b)],hgap⟩)) tendsto_const_nhds k
  have hPhase := phase_derivative_proved ((a-b)/Real.pi) k (div_pos hκ Real.pi_pos).le
  have hL := jet_convergence_proved 0 id r (phaseLimit ((a-b)/Real.pi) k)
    (fun _ => le_rfl) hPhase.1 hconst k
  have hh : Tendsto (fun d => normalizedJet 0 d k (r d)) atTop (𝓝 (((a-b)/Real.pi)^k)) := by
    rw [← hPhase.2]
    exact realConverges_tendsto hL
  have hp (d : ℕ) : Weighted.admissible Q d (p d) := by
    have hd : (r d).natDegree ≤ d :=
      projective_degree _ _ _ _ (affinePoly_degree a) (affinePoly_degree b)
    have hd' : (s d).natDegree ≤ d :=
      Polynomial.natDegree_comp_le.trans (by
        have hde : (Polynomial.X-C x : ℝ[X]).natDegree ≤ 1 :=
          (by rw [sub_eq_add_neg]; exact (Polynomial.natDegree_add_le ..).trans (by simp))
        exact (Nat.mul_le_mul hd hde).trans_eq (Nat.mul_one d))
    refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hd',?_⟩
    intro t
    have hpos : 0 < max |1+a*(t-x)| |1+b*(t-x)| := by
      by_contra! hn
      have ha0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hn) (abs_nonneg _))
      have hb0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hn) (abs_nonneg _))
      have he : t-x = 0 := (mul_eq_zero.mp (show (a-b)*(t-x) = 0 by linarith only [ha0,hb0])).resolve_left hκ.ne'
      rw [he] at ha0
      norm_num at ha0
    unfold p s
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (movingPoly_bound
      ((phase_witness_limit_proved root_local_limit_proved k).1 d) a b (t-x)) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_log hpos,← Real.exp_nat_mul,← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left (hmin t) (Nat.cast_nonneg (α:=ℝ) d)])
  filter_upwards [hh.eventually (Ioi_mem_nhds hu),eventually_ge_atTop (2:ℕ)] with d hl hd
  have hJ : |(polyDeriv k (p d)).eval x| ≤ Weighted.jet Q x d k :=
    le_csSup (Weighted.jet_bddAbove Q x d k) ⟨p d,hp d,rfl⟩
  refine (mem_Ioi.mp hl).le.trans ?_
  refine (le_of_eq ?_).trans (div_le_div_of_nonneg_right hJ
    (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (FHKL.scale_pos hd).le _)))
  unfold p s normalizedJet
  rw [polyDeriv_C_mul,Polynomial.eval_mul,Polynomial.eval_C,abs_mul,abs_of_pos (Real.exp_pos _),
    shift_eval_jet,mul_div_mul_left _ _ (Real.exp_pos _).ne']


/-- The parallelogram minorant criterion for the actual extremal constants. -/
theorem paper_parallelogram_criterion {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hκ : 0 < a-b)
    (hmin : ∀ t : ℝ, Q x+Real.log (max |1+b*(t-x)| |1+a*(t-x)|) ≤ Q t)
    (k : ℕ) (_hk : 1 ≤ k) :
    Tendsto (fun d : ℕ =>
      Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(FHKL.scale d)^k))
      atTop (𝓝 (((a-b)/Real.pi)^k)) := by
  let c := ((a-b)/Real.pi)^k
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro v hv
    obtain ⟨u,hu,hu'⟩ := exists_between hv
    exact (cornerMinorant_eventual_lower hκ (by intro t; simpa only [max_comm] using hmin t) k hu').mono
      (fun _ h => hu.trans_le h)
  · intro v hv
    have hβ : 0 < (v-c)/2 := by change c < v at hv; linarith
    exact (general_corner_jet_eventual hQ hC hκ k hβ).mono (fun _ h =>
      h.trans_lt (by change c < v at hv; change c+(v-c)/2 < v; linarith))

end FHKL.MarkovV091
