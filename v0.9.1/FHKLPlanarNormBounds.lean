import FHKLPlanarFactor

/-! The coordinate bounds of normalized sign-invariant planes. -/

open Module Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- A sign-invariant normalized real plane is squeezed between the max norm
and the sum norm in its coordinate basis. -/
theorem signInvariant_normalized_planar_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    (t : ℝ) : max 1 |t| ≤ ‖x + t • y‖ ∧ ‖x + t • y‖ ≤ 1+|t| := by
  have h₁ : ‖(2:ℝ) • x‖ ≤ 2 * ‖x + t • y‖ := by
    have hh := norm_add_le (x + t • y) (x + (-t) • y)
    rw [he] at hh
    have heq : (x + t • y) + (x + (-t) • y) = (2:ℝ) • x := by
      rw [neg_smul, two_smul]
      abel
    rw [heq] at hh
    linarith
  have h₂ : ‖(2:ℝ) • (t • y)‖ ≤ 2 * ‖x + t • y‖ := by
    have hh := norm_sub_le (x + t • y) (x + (-t) • y)
    rw [he] at hh
    have heq : (x + t • y) - (x + (-t) • y) = (2:ℝ) • (t • y) := by
      rw [neg_smul, two_smul]
      abel
    rw [heq] at hh
    linarith
  simp only [norm_smul, hx, mul_one] at h₁
  simp only [norm_smul, hy, mul_one, Real.norm_eq_abs] at h₂
  norm_num at h₁ h₂
  refine ⟨max_le (by linarith) (by linarith), ?_⟩
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, hx, hy, mul_one, Real.norm_eq_abs])

/-- The normalized log-profile has the stated affine asymptotes. -/
theorem normalized_logProfile_asymptotes {W : ℝ → ℝ}
    (hl : ∀ t : ℝ, max 1 |t| ≤ W t) (hu : ∀ t : ℝ, W t ≤ 1+|t|) :
    Tendsto (fun u : ℝ => Real.log (W (Real.exp u))) atBot (𝓝 0) ∧
    Tendsto (fun u : ℝ => Real.log (W (Real.exp u)) - u) atTop (𝓝 0) := by
  have h₁ (u : ℝ) : 0 ≤ Real.log (W (Real.exp u)) :=
    Real.log_nonneg ((le_max_left _ _).trans (hl _))
  have h₂ (u : ℝ) : Real.log (W (Real.exp u)) ≤ Real.log (1 + Real.exp u) := by
    have hp : 0 < W (Real.exp u) := zero_lt_one.trans_le ((le_max_left _ _).trans (hl _))
    exact Real.log_le_log hp (by simpa [abs_of_pos (Real.exp_pos u)] using hu (Real.exp u))
  have h₃ (u : ℝ) : u ≤ Real.log (W (Real.exp u)) := by
    have hbound := (le_max_right (1:ℝ) _).trans (hl (Real.exp u))
    rw [abs_of_pos (Real.exp_pos u)] at hbound
    have he := Real.log_le_log (Real.exp_pos u) hbound
    rw [Real.log_exp] at he
    exact he
  have h₄ : Tendsto (fun u : ℝ => Real.log (1 + Real.exp u)) atBot (𝓝 0) := by
    have he := (tendsto_const_nhds (x := (1:ℝ))).add Real.tendsto_exp_atBot
    rw [add_zero] at he
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp he
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₄ h₁ h₂, ?_⟩
  have he : ∀ u : ℝ, Real.log (1 + Real.exp u) - u = Real.log (1 + Real.exp (-u)) := by
    intro u
    have ht : 1 + Real.exp (-u) = (1 + Real.exp u) / Real.exp u := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero]
      ring
    rw [ht, Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h₄.comp tendsto_neg_atTop_atBot) (fun u => sub_nonneg.mpr (h₃ u))
    (fun u => (sub_le_sub_right (h₂ u) u).trans_eq (he u))

end FHKL.MarkovV091.Spectral
