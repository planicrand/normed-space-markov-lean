import FHKLStabilityNormRealization
import Mathlib.Analysis.Convex.Deriv

open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000
namespace FHKL.MarkovV091.Spectral

private theorem tangent_below_positive {W p : ℝ → ℝ} (hW : ConvexOn ℝ (Ioi 0) W)
    (hD : ∀ t, 0 < t → HasDerivAt W (p t) t)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    W s-p s*s+p s*t ≤ W t := by
  rcases lt_trichotomy s t with h|h|h
  · have hh := hW.le_slope_of_hasDerivAt hs ht h (hD s hs)
    rw [slope_def_field] at hh
    have hv := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith only [hv]
  · subst t; ring_nf; rfl
  · have hh := hW.slope_le_of_hasDerivAt ht hs h (hD s hs)
    rw [slope_def_field] at hh
    have hv := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    linarith only [hv]

/-- The positive-axis tangent family of a convex graph with the normalized
horizontal and vertical asymptotes. -/
theorem exists_supportingLines_of_tangents {W p : ℝ → ℝ}
    (hW : ConvexOn ℝ (Ioi 0) W)
    (hD : ∀ t, 0 < t → HasDerivAt W (p t) t)
    (hp : ∀ t, 0 < t → 0 ≤ p t ∧ 0 ≤ W t-p t*t)
    (h0 : Tendsto W (𝓝[>] 0) (𝓝 1))
    (hInf : Tendsto (fun t => W t/t) atTop (𝓝 1)) :
    ∃ S : SupportingLines (Ioi (0:ℝ)), ∀ t, 0 < t → supportNorm S (1,t)=W t := by
  let a (s : Ioi (0:ℝ)) := W s-p s*s
  let b (s : Ioi (0:ℝ)) := p s
  have hT (s : Ioi (0:ℝ)) (t : ℝ) (ht : 0 < t) : a s+b s*t ≤ W t :=
    tangent_below_positive hW hD s.property ht
  have ha₀ (s : Ioi (0:ℝ)) : 0 ≤ a s := (hp _ s.property).2
  have hb₀ (s : Ioi (0:ℝ)) : 0 ≤ b s := (hp _ s.property).1
  have ha₁ (s : Ioi (0:ℝ)) : a s ≤ 1 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h0
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (le_add_of_nonneg_right (mul_nonneg (hb₀ s) (show 0 < t from ht).le)).trans (hT s t ht)
  have hb₁ (s : Ioi (0:ℝ)) : b s ≤ 1 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hInf
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact (le_div_iff₀ ht).mpr ((le_add_of_nonneg_left (ha₀ s)).trans (hT s t ht))
  have haBd : BddAbove (range a) := ⟨1,by rintro _ ⟨s,rfl⟩; exact ha₁ s⟩
  have hbBd : BddAbove (range b) := ⟨1,by rintro _ ⟨s,rfl⟩; exact hb₁ s⟩
  have haEq : sSup (range a) = 1 := by
    apply le_antisymm (csSup_le (range_nonempty a) (by rintro _ ⟨s,rfl⟩; exact ha₁ s))
    have ht : Tendsto (fun t : ℝ => sSup (range a)+t) (𝓝[>] 0) (𝓝 (sSup (range a))) := by
      simpa only [add_zero] using
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add _
    apply le_of_tendsto_of_tendsto h0 ht
    filter_upwards [self_mem_nhdsWithin] with t hpT
    let i : Ioi (0:ℝ) := ⟨t,hpT⟩
    have h : W t = a i+b i*t := by unfold a b i; dsimp; ring
    rw [h]
    exact add_le_add (le_csSup haBd (mem_range_self i))
      (mul_le_of_le_one_left (show 0 < t from hpT).le (hb₁ i))
  have hbEq : sSup (range b) = 1 := by
    apply le_antisymm (csSup_le (range_nonempty b) (by rintro _ ⟨s,rfl⟩; exact hb₁ s))
    have ht := tendsto_inv_atTop_zero.add_const (sSup (range b))
    rw [zero_add] at ht
    apply le_of_tendsto_of_tendsto hInf ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t hpT
    let i : Ioi (0:ℝ) := ⟨t,hpT⟩
    have h : W t = a i+b i*t := by unfold a b i; dsimp; ring
    change _ ≤ t⁻¹+sSup (range b)
    rw [h,add_div,mul_div_cancel_right₀ _ hpT.ne']
    exact add_le_add (by rw [← one_div]; exact div_le_div_of_nonneg_right (ha₁ i) hpT.le)
      (le_csSup hbBd (mem_range_self i))
  let S : SupportingLines (Ioi (0:ℝ)) :=
    ⟨a,b,fun i => ⟨ha₀ i,ha₁ i⟩,fun i => ⟨hb₀ i,hb₁ i⟩,haEq,hbEq⟩
  refine ⟨S,fun t ht => ?_⟩
  rw [support_plane_profile,abs_of_pos ht]
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact hT i t ht
  · have hub : BddAbove (range (fun i => S.a i+S.b i*t)) := by
      refine ⟨W t,?_⟩
      rintro _ ⟨i,rfl⟩
      exact hT i t ht
    let i : Ioi (0:ℝ) := ⟨t,ht⟩
    have hEq : W t = S.a i+S.b i*t := by unfold S i a b; dsimp; ring
    exact hEq.le.trans (le_csSup hub (mem_range_self i))

end FHKL.MarkovV091.Spectral
