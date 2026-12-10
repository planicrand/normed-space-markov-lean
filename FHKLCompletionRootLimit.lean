import FHKLCompletionCot
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open Polynomial Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace FHKL.Completion

private def rootGap (d j : ℕ) : ℂ := (1 - RootWitness.zeta d ^ (j+1))⁻¹

private theorem root_pow_trig (d k : ℕ) :
    RootWitness.zeta d ^ k = Complex.exp ((((2 * RootWitness.angle d k : ℝ)) : ℂ) * Complex.I) := by
  rw [RootWitness.zeta, ← Complex.exp_nat_mul]
  congr 1
  unfold RootWitness.angle
  push_cast
  ring

private theorem root_gap_nonzero {d j : ℕ} (hj : j < d) :
    1 - RootWitness.zeta d ^ (j+1) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((RootWitness.zeta_primitive d).pow_ne_one_of_pos_of_lt
    (by omega) (by omega)))

private theorem rootGap_re {d j : ℕ} (hj : j < d) : (rootGap d j).re = (1:ℝ)/2 := by
  have hz : ‖RootWitness.zeta d ^ (j+1)‖ = 1 := by
    rw [root_pow_trig, Complex.norm_exp_ofReal_mul_I]
  have hh := Complex.norm_sub_one_sq_eq_of_norm_one hz
  rw [← norm_sub_rev] at hh
  have hpos : 0 < 1 - (RootWitness.zeta d ^ (j+1)).re := by
    have := sq_pos_of_pos (norm_pos_iff.mpr (root_gap_nonzero hj))
    linarith
  rw [rootGap, Complex.inv_re, Complex.sub_re, Complex.one_re, Complex.normSq_eq_norm_sq, hh]
  field_simp [hpos.ne']

private theorem rootGap_bound {d j : ℕ} (hj : j < d) :
    ‖rootGap d j‖ ≤ (d:ℝ) / ((j:ℝ)+1) := by
  have hjd : (j:ℝ) + 1 ≤ (d:ℝ) := by exact_mod_cast (show j+1 ≤ d by omega)
  have h1d : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  let θ := RootWitness.angle d (j+1)
  have hθ_def : θ = Real.pi * ((j:ℝ)+1) / (2*(d:ℝ)+1) := by
    simp [θ, RootWitness.angle]
  have hθ : 0 ≤ θ := by rw [hθ_def]; positivity
  have hθ' : θ ≤ Real.pi / 2 := by
    rw [hθ_def, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hjd Real.pi_pos.le]
  have hz : ‖RootWitness.zeta d ^ (j+1)‖ = 1 := by
    rw [root_pow_trig, Complex.norm_exp_ofReal_mul_I]
  have hN := Complex.norm_sub_one_sq_eq_of_norm_one hz
  have hRe : (RootWitness.zeta d ^ (j+1)).re = Real.cos (2*θ) := by
    rw [root_pow_trig, Complex.exp_ofReal_mul_I_re]
  rw [← norm_sub_rev, hRe, Real.cos_two_mul] at hN
  have hn : ‖1 - RootWitness.zeta d ^ (j+1)‖ = 2 * Real.sin θ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi hθ
        (hθ'.trans (by linarith [Real.pi_pos]))))).1
    change _ = _
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hs : ((j:ℝ)+1) / (d:ℝ) ≤ ‖1 - RootWitness.zeta d ^ (j+1)‖ := by
    rw [hn]
    have hs' := Real.mul_le_sin hθ hθ'
    rw [hθ_def] at hs'
    have hh : 2 / Real.pi * (Real.pi * ((j:ℝ)+1) / (2*(d:ℝ)+1)) =
        2 * ((j:ℝ)+1) / (2*(d:ℝ)+1) := by
      field_simp [Real.pi_pos.ne']
    rw [hh] at hs'
    have hratio : ((j:ℝ)+1) / (d:ℝ) ≤ 4 * ((j:ℝ)+1) / (2*(d:ℝ)+1) := by
      apply (div_le_div_iff₀ (by linarith : 0 < (d:ℝ)) (by positivity : 0 < 2*(d:ℝ)+1)).2
      nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)+1 by positivity) (show 0 ≤ 2*(d:ℝ)-1 by linarith)]
    rw [show 4 * ((j:ℝ)+1) / (2*(d:ℝ)+1) =
      2 * (2*((j:ℝ)+1) / (2*(d:ℝ)+1)) by ring] at hratio
    rw [hθ_def]
    exact hratio.trans (mul_le_mul_of_nonneg_left hs' (by norm_num))
  rw [rootGap, norm_inv]
  calc
    _ ≤ (((j:ℝ)+1) / (d:ℝ))⁻¹ := inv_anti₀ (div_pos (by positivity) (by linarith)) hs
    _ = _ := inv_div _ _

private def gapSqSum : ℝ := ∑' j : ℕ, (1:ℝ) / ((j:ℝ)+1)^2

private theorem gapSq_summable : Summable (fun j : ℕ => (1:ℝ) / ((j:ℝ)+1)^2) := by
  have h := (summable_nat_add_iff 1).mpr <| Real.summable_one_div_nat_pow.mpr one_lt_two
  simpa using h

private theorem gapSqSum_nonneg : 0 ≤ gapSqSum :=
  tsum_nonneg (fun _ => by positivity)

private theorem rootGap_sq_sum (d : ℕ) :
    (∑ j ∈ Finset.range d, ‖rootGap d j‖^2) ≤ (d:ℝ)^2 * gapSqSum := by
  calc
    _ ≤ ∑ j ∈ Finset.range d, (d:ℝ)^2 * ((1:ℝ)/((j:ℝ)+1)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := pow_le_pow_left₀ (norm_nonneg _) (rootGap_bound (Finset.mem_range.mp hj)) 2
      rw [div_pow] at h
      simpa only [div_eq_mul_inv, one_mul] using h
    _ = (d:ℝ)^2 * ∑ j ∈ Finset.range d, (1:ℝ)/((j:ℝ)+1)^2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (gapSq_summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

private theorem eval_root_prod (d : ℕ) (v : ℂ) :
    (RootWitness.Q d).eval (1+v) = ∏ j ∈ Finset.range d, (1 + v * rootGap d j) := by
  rw [RootWitness.Q, Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [RootWitness.factor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, rootGap]
  have hn := root_gap_nonzero (Finset.mem_range.mp hj)
  rw [show 1+v-RootWitness.zeta d ^ (j+1) = (1-RootWitness.zeta d ^ (j+1))+v by ring,
    mul_add, inv_mul_cancel₀ hn, mul_comm v]


private theorem root_log_nat_atTop :
    Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem root_eps_tendsto : Tendsto epsScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ root_log_nat_atTop)

private theorem root_degree_eps_tendsto :
    Tendsto (fun d : ℕ => epsScale d * (d:ℝ)) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp root_log_nat_atTop).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  change (Real.log (d : ℝ))⁻¹ = ((d : ℝ) * Real.log (d : ℝ))⁻¹ * (d : ℝ)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

private theorem root_eps_log_mul {d : ℕ} (hd : 2 ≤ d) :
    epsScale d * Real.log (d:ℝ) = (d:ℝ)⁻¹ := by
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  unfold epsScale scale
  rw [mul_inv_rev, mul_comm ((Real.log (d:ℝ))⁻¹), mul_assoc,
    inv_mul_cancel₀ (Real.log_pos hd').ne', mul_one]

private theorem root_slope_tendsto (hRt : RootSecondTerm) :
    Tendsto (fun d : ℕ => epsScale d * (RootWitness.P d).derivative.eval 1)
      atTop (𝓝 (1/Real.pi)) := by
  obtain ⟨C, hC, herror⟩ := hRt
  let B : ℝ := Real.eulerMascheroniConstant + Real.log (2/Real.pi)
  let v : ℕ → ℝ := fun d => (RootWitness.P d).derivative.eval 1
  let A : ℕ → ℝ := fun d => (d:ℝ)/Real.pi * (Real.log (d:ℝ)+B)
  have hv : Tendsto (fun d => epsScale d * (v d - A d)) atTop (𝓝 0) := by
    have h_inv : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun d => C * (epsScale d + (d:ℝ)⁻¹))
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
      have he : 0 ≤ epsScale d := inv_nonneg.mpr (scale_pos hd).le
      simp only [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg he]
      have h := mul_le_mul_of_nonneg_left (herror d (by omega)) he
      have hrewrite : (epsScale d)*(C*(1+Real.log (d:ℝ))) =
          C * (epsScale d + (d:ℝ)⁻¹) := by
        rw [← root_eps_log_mul hd]
        ring
      rw [hrewrite] at h
      simpa [v, A, B, add_assoc] using h
    · simpa using (root_eps_tendsto.add h_inv).const_mul C
  have hA : Tendsto (fun d => epsScale d * A d) atTop (𝓝 (1/Real.pi)) := by
    have h : Tendsto (fun d : ℕ => 1 / Real.pi + (epsScale d * (d:ℝ)) * (B / Real.pi))
        atTop (𝓝 (1/Real.pi)) := by
      simpa using (tendsto_const_nhds (x := 1/Real.pi)).add
        (root_degree_eps_tendsto.mul_const (B/Real.pi))
    apply h.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
    have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hmul : epsScale d * Real.log (d:ℝ) * (d:ℝ) = 1 := by
      rw [root_eps_log_mul hd, inv_mul_cancel₀ hdn]
    dsimp only [A]
    linear_combination -hmul / Real.pi
  have h := hv.add hA
  simp only [zero_add] at h
  exact h.congr (fun d => by dsimp [v]; ring)

private theorem root_linear_limit :
    Tendsto (fun d : ℕ => (epsScale d:ℂ) * ∑ j ∈ Finset.range d, rootGap d j)
      atTop (𝓝 (Complex.I/(Real.pi:ℂ))) := by
  let S : ℕ → ℂ := fun d => ∑ j ∈ Finset.range d, rootGap d j
  have hre (d : ℕ) : (S d).re = (d:ℝ)/2 := by
    simp only [S, Complex.re_sum]
    have h : (∑ j ∈ Finset.range d, (rootGap d j).re) = ∑ _j ∈ Finset.range d, (1:ℝ)/2 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact rootGap_re (Finset.mem_range.mp hj)
    rw [h]
    simp [nsmul_eq_mul, div_eq_mul_inv]
  have him (d : ℕ) : (S d).im = (RootWitness.P d).derivative.eval 1 := by
    rw [RootWitness.P, RootWitness.imPoly_derivative, RootWitness.imPoly_eval,
      Complex.ofReal_one, RootWitness.Q_derivative]
    rfl
  have hR : Tendsto (fun d : ℕ => epsScale d * ((d:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [← mul_div_assoc, zero_div] using root_degree_eps_tendsto.div_const 2
  have hI := root_slope_tendsto (root_second_term_of_riemann cot_riemann_proved)
  have h := hR.ofReal.add (hI.ofReal.mul_const Complex.I)
  simp only [Complex.ofReal_zero, zero_add] at h
  have htarget : (((1/Real.pi : ℝ) : ℂ) * Complex.I) = Complex.I / (Real.pi:ℂ) := by
    push_cast
    ring
  rw [htarget] at h
  refine h.congr fun d => ?_
  rw [← hre d, ← him d, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc,
    ← mul_add, Complex.re_add_im]


private lemma gap_log_error {u : ℂ} (hu : ‖u‖ ≤ 1/2) :
    ‖Complex.log (1+u) - u‖ ≤ ‖u‖^2 := by
  have hinv : (1-‖u‖)⁻¹ ≤ 2 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith : 0 < 1-‖u‖)).2
    linarith
  calc
    _ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 :=
      Complex.norm_log_one_add_sub_self_le (by linarith)
    _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
    _ = _ := by ring

/-- Uniform local convergence of the scaled root-of-unity product. -/
theorem root_local_limit_proved : RootLocalLimit := by
  intro R hR ε hε
  let a : ℂ := Complex.I/(Real.pi:ℂ)
  let K := Real.exp (‖a‖*R)
  let η := min 1 (ε/(2*K+1))
  let S : ℕ → ℂ := fun d => (epsScale d:ℂ) * ∑ j ∈ Finset.range d, rootGap d j
  let t : ℕ → ℝ := fun d => R * (epsScale d * (d:ℝ))
  have hK : 0 < K := Real.exp_pos _
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηε : 2*K*η < ε := by
    have hb : η ≤ ε / (2*K+1) := min_le_right _ _
    have hx := (le_div_iff₀ (by positivity : 0 < 2*K+1)).1 hb
    nlinarith
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using root_degree_eps_tendsto.const_mul R
  have htsq : Tendsto (fun d => (t d)^2 * gapSqSum) atTop (𝓝 0) := by
    simpa using (ht.pow 2).mul_const gapSqSum
  have hS : Tendsto (fun d => R * ‖S d - a‖) atTop (𝓝 0) := by
    have h : Tendsto S atTop (𝓝 a) := root_linear_limit
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul R
  have hN : ∀ᶠ d in atTop, 2 ≤ d ∧ t d < 1/2 ∧
      (t d)^2 * gapSqSum < η/2 ∧ R * ‖S d - a‖ < η/2 := by
    filter_upwards [eventually_ge_atTop (2:ℕ),
      (tendsto_order.1 ht).2 (1/2) (by norm_num),
      (tendsto_order.1 htsq).2 _ (by positivity : 0 < η/2),
      (tendsto_order.1 hS).2 _ (by positivity : 0 < η/2)] with d hd htd hqd hsd
    exact ⟨hd, htd, hqd, hsd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  refine ⟨N, fun d hd z hz => ?_⟩
  obtain ⟨hd2, htd, hqd, hsd⟩ := hN d hd
  let u : ℕ → ℂ := fun j => (epsScale d:ℂ) * z * rootGap d j
  let L := ∑ j ∈ Finset.range d, Complex.log (1+u j)
  have he : 0 ≤ epsScale d := inv_nonneg.mpr (scale_pos hd2).le
  have hn : ‖(epsScale d:ℂ) * z‖ = epsScale d * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he]
  have hu (j : ℕ) (hj : j ∈ Finset.range d) : ‖u j‖ ≤ 1/2 := by
    have hg := rootGap_bound (Finset.mem_range.mp hj)
    have hden : (1:ℝ) ≤ (j:ℝ)+1 := by
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hg' : ‖rootGap d j‖ ≤ (d:ℝ) :=
      hg.trans (div_le_self (by positivity) hden)
    change ‖((epsScale d:ℂ) * z) * rootGap d j‖ ≤ _
    rw [norm_mul, hn]
    calc
      _ ≤ (epsScale d * R) * (d:ℝ) := by gcongr
      _ = t d := by dsimp [t]; ring
      _ ≤ _ := htd.le
  have huSq : ∑ j ∈ Finset.range d, ‖u j‖^2 ≤ (t d)^2 * gapSqSum := by
    calc
      _ = ‖(epsScale d:ℂ)*z‖^2 * ∑ j ∈ Finset.range d, ‖rootGap d j‖^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp [u, mul_pow]
      _ ≤ ‖(epsScale d:ℂ)*z‖^2 * ((d:ℝ)^2 * gapSqSum) :=
        mul_le_mul_of_nonneg_left (rootGap_sq_sum d) (by positivity)
      _ = (epsScale d * ‖z‖ * (d:ℝ))^2 * gapSqSum := by rw [hn]; ring
      _ ≤ (epsScale d * R * (d:ℝ))^2 * gapSqSum := by
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (by positivity) (by gcongr) 2) gapSqSum_nonneg
      _ = _ := by dsimp [t]; ring
  have hL : Complex.exp L = (RootWitness.Q d).eval (1+(epsScale d:ℂ)*z) := by
    dsimp only [L]
    rw [eval_root_prod, Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    dsimp only [u]
    apply Complex.exp_log
    intro hzero
    have hzj : u j = -1 := by
      change (1:ℂ) + u j = 0 at hzero
      linear_combination hzero
    have h := hu j hj
    rw [hzj, norm_neg, norm_one] at h
    norm_num at h
  have hsum : (∑ j ∈ Finset.range d, u j) = S d * z := by
    simp only [u, S, ← Finset.mul_sum]
    ring
  have hLsum : ‖L - S d * z‖ ≤ (t d)^2 * gapSqSum := by
    dsimp only [L]
    rw [← hsum, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j hj => gap_log_error (hu j hj))).trans huSq)
  have hSa : ‖S d*z - a*z‖ ≤ R * ‖S d-a‖ := by
    rw [← sub_mul, norm_mul, mul_comm R]
    gcongr
  have hdiff : ‖L - a*z‖ < η := by
    have hb := norm_add_le (L-S d*z) (S d*z-a*z)
    have heq : L-S d*z + (S d*z-a*z) = L-a*z := by ring
    rw [heq] at hb
    linarith
  have hKz : ‖Complex.exp (a*z)‖ ≤ K := by
    dsimp only [K]
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ‖a*z‖ := Complex.re_le_norm _
      _ ≤ _ := by rw [norm_mul]; gcongr
  have hfactor : Complex.exp L - Complex.exp (a*z) =
      Complex.exp (a*z) * (Complex.exp (L-a*z)-1) := by
    rw [Complex.exp_sub, mul_sub, mul_one, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  change ‖(RootWitness.Q d).eval _ - Complex.exp (Complex.I*z/(Real.pi:ℂ))‖ < ε
  rw [← hL, show Complex.I*z/(Real.pi:ℂ) = a*z by dsimp [a]; ring, hfactor, norm_mul]
  calc
    _ ≤ K * (2 * ‖L-a*z‖) := by
      exact mul_le_mul hKz (Complex.norm_exp_sub_one_le (hdiff.le.trans hη1))
        (norm_nonneg _) hK.le
    _ < ε := by nlinarith

end FHKL.Completion
