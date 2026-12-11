import FHKLStieltjesInjective

open MeasureTheory Filter Set
open scoped Topology unitInterval
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- The inverse compactification of an even profile continuously vanishing
at infinity. Value zero fills in the one compactification endpoint. -/
theorem exists_compact_profile {h : ℝ → ℝ} (hh : Continuous h)
    (he : ∀ t, h (-t) = h t) {c : ℝ} (hinf : Tendsto h atTop (𝓝 c))
    {x₀ : ℝ} (h₀ : 0 < x₀) :
    ∃ g : C(I,ℝ), ∀ t : ℝ, g (compactResolvent x₀ h₀ t) = h t := by
  let b : ℝ → ℝ := fun x => if x = 0 then c else h (Real.sqrt (x₀/x-x₀))
  have hb : ContinuousOn b (Icc 0 1) := by
    intro x hx
    by_cases hzero : x = 0
    · subst x
      rw [← continuousWithinAt_diff_self]
      have hsub : Icc (0:ℝ) 1 \ {0} ⊆ Ioi 0 := by
        intro t ht
        exact lt_of_le_of_ne ht.1.1 (by simpa [eq_comm] using ht.2)
      apply ContinuousWithinAt.mono _ hsub
      change Tendsto b (𝓝[>] 0) (𝓝 (b 0))
      have hdiv : Tendsto (fun x : ℝ => x₀ / x) (𝓝[>] 0) atTop := by
        simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop h₀
      have hs : Tendsto (fun x : ℝ => Real.sqrt (x₀/x-x₀)) (𝓝[>] 0) atTop := by
        apply tendsto_atTop.mpr
        intro a
        filter_upwards [(tendsto_atTop.mp hdiv) (a^2+x₀)] with x hx
        exact Real.le_sqrt_of_sq_le (by linarith)
      have hlim := hinf.comp hs
      rw [show b 0 = c by simp [b]]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ (0:ℝ) := (show 0 < z from hz).ne'
      simp [b,hz']
    · have hc : ContinuousAt (fun t : ℝ => h (Real.sqrt (x₀/t-x₀))) x :=
        hh.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp
          ((continuousAt_const.div continuousAt_id hzero).sub continuousAt_const))
      exact (hc.congr (by
        filter_upwards [eventually_ne_nhds hzero] with t ht
        simp [b,ht])).continuousWithinAt
  let g : C(I,ℝ) := ⟨fun x => b x, hb.restrict⟩
  refine ⟨g,fun t => ?_⟩
  have hpos : 0 < x₀ * resolvent x₀ t := mul_pos h₀ (resolvent_pos h₀ t)
  change b (x₀ * resolvent x₀ t) = h t
  simp only [b,if_neg hpos.ne']
  have harg : x₀ / (x₀ * resolvent x₀ t) - x₀ = t^2 := by
    unfold resolvent
    have hd : x₀+t^2 ≠ 0 := by positivity
    field_simp [h₀.ne']
    ring
  rw [harg,Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg ht, he]

theorem even_stieltjes_profile_injective {h : ℝ → ℝ} (hh : Continuous h)
    (he : ∀ t, h (-t) = h t) {c : ℝ} (hinf : Tendsto h atTop (𝓝 c))
    {M : ℝ} (hM : ∀ t, |h t| ≤ M) {l x₀ r : ℝ}
    (hl : 0 < l) (hx₀ : x₀ ∈ Ioo l r)
    (hzero : ∀ x ∈ Ioo l r, J h x₀ 0 x = 0) :
    ∀ t, h t = 0 := by
  obtain ⟨g,hg⟩ := exists_compact_profile hh he hinf (hl.trans hx₀.1)
  exact stieltjes_profile_injective hh hM hl hx₀ g hg hzero

end FHKL.MarkovV091.Spectral
