import FHKLPlanarPressureSlope
import Mathlib.MeasureTheory.Measure.Stieltjes

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Even if the norm is nonsmooth, the right slope is the right-continuous
cumulative distribution function used by the curvature argument. -/
theorem profileSlope_rightContinuous {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hc : Continuous f) (x : ℝ) :
    ContinuousWithinAt (profileSlope f) (Ici x) x := by
  let p := profileSlope f
  have hm : Monotone p := profileSlope_monotone hf
  have hT := hm.tendsto_rightLim x
  have hlow : p x ≤ Function.rightLim p x := by
    apply ge_of_tendsto hT
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hm (show x ≤ t from (show x < t from ht).le)
  have hu (y : ℝ) (hxy : x < y) : Function.rightLim p x ≤ slope f x y := by
    have hh : ContinuousAt (fun t : ℝ => slope f t y) x := by
      simp only [slope_def_field]
      exact (continuousAt_const.sub hc.continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hxy.ne')
    apply le_of_tendsto_of_tendsto hT (hh.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hxy)] with t ht
    exact (profileSlope_secant hf ht).1
  have hh : Function.rightLim p x ≤ p x := by
    change _ ≤ derivWithin f (Ioi x) x
    rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior (by simp)]
    apply le_csInf
    · exact ⟨_, x+1, ⟨mem_univ _,by linarith⟩,rfl⟩
    · rintro _ ⟨y,⟨_,hy⟩,rfl⟩
      exact hu y hy
  rw [← continuousWithinAt_Ioi_iff_Ici, hm.continuousWithinAt_Ioi_iff_rightLim_eq]
  exact le_antisymm hh hlow

theorem profileSlope_endpoints {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hsec : ∀ {u v}, u ≤ v → 0 ≤ f v-f u ∧ f v-f u ≤ v-u)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto (fun u => f u-u) atTop (𝓝 0)) :
    Tendsto (profileSlope f) atBot (𝓝 0) ∧ Tendsto (profileSlope f) atTop (𝓝 1) := by
  have h₀ : Tendsto (fun u : ℝ => f (u+1)-f u) atBot (𝓝 0) := by
    have ht : Tendsto (fun u : ℝ => u+1) atBot atBot :=
      tendsto_atBot_add_const_right _ 1 tendsto_id
    simpa only [zero_sub, neg_zero] using (hbot.comp ht).sub hbot
  have h₁ : Tendsto (fun u : ℝ => f u-f (u-1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun u : ℝ => u-1) atTop atTop := by
      simpa only [sub_eq_add_neg] using (tendsto_atTop_add_const_right _ (-1)
        (tendsto_id : Tendsto id atTop (atTop : Filter ℝ)))
    have h := ((htop.sub (htop.comp ht)).const_add 1)
    rw [sub_self,add_zero] at h
    apply h.congr
    intro t
    simp only [Function.comp_apply]
    ring
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₀
      (fun u => (profileSlope_bounds hf hsec u).1)
    intro u
    have h := (profileSlope_secant hf (show u < u+1 by linarith)).1
    simpa only [slope_def_field, add_sub_cancel_left, div_one] using h
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le h₁ tendsto_const_nhds ?_
      (fun u => (profileSlope_bounds hf hsec u).2)
    intro u
    have h := (profileSlope_secant hf (show u-1 < u by linarith)).2
    rw [slope_def_field, show u-(u-1)=1 by ring,div_one] at h
    exact h

def profileStieltjes {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hc : Continuous f) :
    StieltjesFunction :=
  ⟨profileSlope f,profileSlope_monotone hf,profileSlope_rightContinuous hf hc⟩

theorem profileStieltjes_probability {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hc : Continuous f)
    (hsec : ∀ {u v}, u ≤ v → 0 ≤ f v-f u ∧ f v-f u ≤ v-u)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto (fun u => f u-u) atTop (𝓝 0)) :
    IsProbabilityMeasure (profileStieltjes hf hc).measure := by
  obtain ⟨hb,ht⟩ := profileSlope_endpoints hf hsec hbot htop
  exact (profileStieltjes hf hc).isProbabilityMeasure hb ht

end FHKL.MarkovV091.Spectral
