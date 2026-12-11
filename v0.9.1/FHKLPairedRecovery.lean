import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter
open scoped Topology BigOperators

namespace FHKL.MarkovV091.Paired

/-- The reflection profile of a logarithmic affine slice at center s. -/
def profile (g : ℝ → ℝ) (s t : ℝ) : ℝ := g (s + t) + g (s - t)

theorem profile_step (g : ℝ → ℝ) (t : ℝ) :
    profile g 1 (t + 1) - profile g 0 t = g (t + 2) - g t := by
  unfold profile
  rw [show (1 : ℝ) + (t + 1) = t + 2 by ring,
    show (1 : ℝ) - (t + 1) = -t by ring, zero_add, zero_sub]
  ring

theorem profile_telescope (g : ℝ → ℝ) (t : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (profile g 1 (t + 2 * (j : ℝ) + 1) -
      profile g 0 (t + 2 * (j : ℝ)))) = g (t + 2 * (m : ℝ)) - g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, profile_step]
    rw [show t + 2 * ((m + 1 : ℕ) : ℝ) = (t + 2 * (m : ℝ)) + 2 by push_cast; ring]
    ring

private theorem tendsto_two_step (t : ℝ) :
    Tendsto (fun m : ℕ => t + 2 * (m : ℝ)) atTop atTop := by
  have h : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_atTop_add_const_left _ _ (h.const_mul_atTop (by norm_num : (0 : ℝ) < 2))

/-- The reconstruction limit of Section 14, once the reflection profiles are given. -/
theorem profile_reconstruct_tendsto (g : ℝ → ℝ) (t c : ℝ)
    (h : Tendsto (fun r : ℝ => g r - Real.log |r|) atTop (𝓝 c)) :
    Tendsto (fun m : ℕ => Real.log |t + 2 * (m : ℝ)| + c -
      ∑ j ∈ Finset.range m, (profile g 1 (t + 2 * (j : ℝ) + 1) -
        profile g 0 (t + 2 * (j : ℝ)))) atTop (𝓝 (g t)) := by
  have htail := h.comp (tendsto_two_step t)
  have hlim := (tendsto_const_nhds (x := c)).sub htail
  have hlim' := hlim.add (tendsto_const_nhds (x := g t))
  rw [sub_self, zero_add] at hlim'
  apply hlim'.congr
  intro m
  rw [profile_telescope]
  change c - (g (t + 2 * (m : ℝ)) - Real.log |t + 2 * (m : ℝ)|) + g t =
    Real.log |t + 2 * (m : ℝ)| + c - (g (t + 2 * (m : ℝ)) - g t)
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem log_norm_affine_tail (x y : E) (hy : y ≠ 0) :
    Tendsto (fun t : ℝ => Real.log ‖x + t • y‖ - Real.log |t|) atTop
      (𝓝 (Real.log ‖y‖)) := by
  have hs : Tendsto (fun t : ℝ => t⁻¹ • x + y) atTop (𝓝 y) := by
    simpa only [zero_smul, zero_add] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const x).add
      (tendsto_const_nhds (x := y))
  have hn : Tendsto (fun t : ℝ => ‖t⁻¹ • x + y‖) atTop (𝓝 ‖y‖) := hs.norm
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hl : Tendsto (fun t : ℝ => Real.log ‖t⁻¹ • x + y‖) atTop (𝓝 (Real.log ‖y‖)) :=
    (Real.continuousAt_log hp.ne').tendsto.comp hn
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hn.eventually (lt_mem_nhds hp)] with t ht hv
  have he : t • (t⁻¹ • x + y) = x + t • y := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [← he, norm_smul, Real.norm_eq_abs, Real.log_mul (abs_ne_zero.mpr ht.ne') hv.ne']
  ring

theorem profile_zero_tail (x y : E) (hy : y ≠ 0) :
    Tendsto (fun t : ℝ => profile (fun r => Real.log ‖x + r • y‖) 0 t / 2 -
      Real.log |t|) atTop (𝓝 (Real.log ‖y‖)) := by
  have hp := log_norm_affine_tail x y hy
  have hm := log_norm_affine_tail x (-y) (neg_ne_zero.mpr hy)
  rw [norm_neg] at hm
  have h := (hp.add hm).div_const 2
  rw [add_self_div_two] at h
  refine h.congr ?_
  intro t
  unfold profile
  simp only [zero_add, zero_sub, neg_smul, smul_neg]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exact determination of the plane norm from already recovered reflection profiles. -/
theorem affine_plane_norm_eq_of_profiles (x y : E) (x' y' : F)
    (hy : y ≠ 0) (hy' : y' ≠ 0)
    (hline : ∀ t : ℝ, x + t • y ≠ 0) (hline' : ∀ t : ℝ, x' + t • y' ≠ 0)
    (h0 : profile (fun t => Real.log ‖x + t • y‖) 0 =
      profile (fun t => Real.log ‖x' + t • y'‖) 0)
    (h1 : profile (fun t => Real.log ‖x + t • y‖) 1 =
      profile (fun t => Real.log ‖x' + t • y'‖) 1) :
    ∀ a b : ℝ, ‖a • x + b • y‖ = ‖a • x' + b • y'‖ := by
  let g : ℝ → ℝ := fun t => Real.log ‖x + t • y‖
  let g' : ℝ → ℝ := fun t => Real.log ‖x' + t • y'‖
  change profile g 0 = profile g' 0 at h0
  change profile g 1 = profile g' 1 at h1
  have hleft := profile_zero_tail x y hy
  have hright := profile_zero_tail x' y' hy'
  change Tendsto (fun t : ℝ => profile g 0 t / 2 - Real.log |t|) atTop _ at hleft
  change Tendsto (fun t : ℝ => profile g' 0 t / 2 - Real.log |t|) atTop _ at hright
  rw [h0] at hleft
  have hc := tendsto_nhds_unique hleft hright
  have haxis : ‖y‖ = ‖y'‖ := by
    simpa [Real.exp_log (norm_pos_iff.mpr hy), Real.exp_log (norm_pos_iff.mpr hy')] using
      congrArg Real.exp hc
  have hs (t : ℝ) : ‖x + t • y‖ = ‖x' + t • y'‖ := by
    have h₁ := profile_reconstruct_tendsto g t (Real.log ‖y‖) (log_norm_affine_tail x y hy)
    have h₂ := profile_reconstruct_tendsto g' t (Real.log ‖y'‖) (log_norm_affine_tail x' y' hy')
    rw [h0, h1, hc] at h₁
    have heq : g t = g' t := tendsto_nhds_unique h₁ h₂
    have he := congrArg Real.exp heq
    change Real.exp (Real.log ‖x + t • y‖) = Real.exp (Real.log ‖x' + t • y'‖) at he
    rwa [Real.exp_log (norm_pos_iff.mpr (hline t)),
      Real.exp_log (norm_pos_iff.mpr (hline' t))] at he
  intro a b
  by_cases ha : a = 0
  · simp [ha, norm_smul, haxis]
  have hab : a * (b / a) = b := by field_simp
  have hE : a • (x + (b / a) • y) = a • x + b • y := by rw [smul_add, smul_smul, hab]
  have hF : a • (x' + (b / a) • y') = a • x' + b • y' := by rw [smul_add, smul_smul, hab]
  rw [← hE, ← hF, norm_smul, norm_smul, hs]

end FHKL.MarkovV091.Paired

#print axioms FHKL.MarkovV091.Paired.profile_telescope
#print axioms FHKL.MarkovV091.Paired.profile_reconstruct_tendsto
#print axioms FHKL.MarkovV091.Paired.log_norm_affine_tail
#print axioms FHKL.MarkovV091.Paired.affine_plane_norm_eq_of_profiles
