import MarkovScalarSublinear
import MarkovNormSublinearLower

open scoped Topology
open Filter Polynomial Metric

noncomputable section

namespace FHKL.MarkovV09
open FHKL.NormMarkov FHKL.Completion

private theorem weightLog_majorized_K (t : ℝ) :
    FHKL.weightLog (1+t) ≤ affineWeight (1/2) 1 0 t := by
  unfold affineWeight
  by_cases ht : |t| ≤ 1/2
  · rw [if_pos ht]
    have hp : 0 < 1+t := by linarith [(abs_le.mp ht).1]
    by_cases ht0 : 0 ≤ t
    · rw [if_pos ht0, one_mul, FHKL.weightLog, abs_of_pos hp,
        max_eq_right (by linarith : (1:ℝ) ≤ 1+t)]
      exact (Real.log_le_sub_one_of_pos hp).trans_eq (by ring)
    · rw [if_neg ht0, zero_mul, FHKL.weightLog, abs_of_pos hp,
        max_eq_left (by linarith [le_of_not_ge ht0] : 1+t ≤ (1:ℝ)), Real.log_one]
  · rw [if_neg ht]
    exact weightLog_shift_le t

theorem KOrder_scalar_circle : ScalarCircleEnvelope FHKL.FHKLAdmissible 1 (1 / Real.pi) := by
  have he : ScalarCircleEnvelope FHKL.FHKLAdmissible 1 ((1-0) / Real.pi) := by
    apply scalar_circle_of_affine (δ := 1/2) (a := 1) (b := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · intro d p hp
      exact hp.1
    · intro d p hp t hne
      simp only [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X] at hne ⊢
      rw [add_comm t 1] at hne ⊢
      have hlog := (Real.log_le_log (abs_pos.mpr hne) (hp.2 (1+t)))
      rw [Real.log_pow] at hlog
      exact hlog.trans (mul_le_mul_of_nonneg_left (weightLog_majorized_K t) (by positivity))
  simpa using he


/-- The exact scalar K lower bound obtained from the actual product witness on
the max-norm plane. It remains admissible on the whole real line. -/
theorem KOrder_sublinear_tail {d k : ℕ} (hk : k ≤ d) (hAvail : 0 ≤ cotTailAvailable k d) :
    ((1/2 : ℝ) * cotTailAvailable k d)^k ≤ FHKL.KOrder d k := by
  let x : ℝ × ℝ := (1,1)
  let y : ℝ × ℝ := (1,0)
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hT : ∀ t : ℝ, T (x+t • y) = ((1:ℝ)*(1+1*t), (1:ℝ)*(1+0*t)) := by
    intro t
    simp [T,x,y,smul_eq_mul]
  obtain ⟨A,hA,hval⟩ := normed_moving_tail_witness (X := ℝ × ℝ) hk
    (T := T) (by simp [T]) (x := x) (y := y) (r := 1) (a := 1) (b := 0)
    (by norm_num) (by norm_num) hT hAvail
  let p := slicePoly A ((0,1) : ℝ × ℝ) y
  have hp : FHKL.FHKLAdmissible d p := by
    refine ⟨slicePoly_degree A _ _,?_⟩
    intro t
    dsimp only [p]
    rw [slicePoly_eval]
    simpa [y,smul_eq_mul,Prod.norm_def,Real.norm_eq_abs,max_comm]
      using hA ((t,1) : ℝ × ℝ)
  have hshift : (fun t : ℝ => diagonal A (x+t • y)) = (fun t : ℝ => p.eval (t+1)) := by
    funext t
    dsimp only [p]
    rw [slicePoly_eval]
    congr 1
    ext <;> simp [x,y,smul_eq_mul,add_comm]
  have hdir : directional k A x y = (FHKL.polyDeriv k p).eval 1 := by
    unfold directional
    rw [hshift,iteratedDeriv_comp_add_const k (fun u : ℝ => p.eval u) (1 : ℝ),
      iteratedDeriv_eval_eq]
    simp
  rw [hdir] at hval
  exact (by simpa using hval : ((1/2 : ℝ) * cotTailAvailable k d)^k ≤
    |(FHKL.polyDeriv k p).eval 1|).trans
      (le_csSup (FHKL.KOrder_bdd d k) ⟨p,hp,rfl⟩)

/-- The scalar K conclusion of the full sublinear transition theorem. -/
theorem KOrder_sublinear_tendsto {k : ℕ → ℕ} (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => normalizedScalar FHKL.KOrder d (k d)) atTop
      (𝓝 (1 / Real.pi)) := by
  exact scalar_markov_sublinear_of_tail_and_circle FHKL.FHKLAdmissible 1 (g := 1)
    (by norm_num) FHKL.zero_fhkl KOrder_scalar_circle
    (fun _ _ hkd hA => KOrder_sublinear_tail hkd hA)
    (fun j _ => (paper_main j).1) hk hsub

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.KOrder_scalar_circle
#print axioms FHKL.MarkovV09.KOrder_sublinear_tail
#print axioms FHKL.MarkovV09.KOrder_sublinear_tendsto

