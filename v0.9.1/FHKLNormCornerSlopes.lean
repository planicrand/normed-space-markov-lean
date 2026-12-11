import FHKLNormConsequences

open Filter Set FHKL.NormGeometry
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem normingFace_compact (x : E) : IsCompact {f : E →L[ℝ] ℝ | Norms f x} := by
  have he : {f : E →L[ℝ] ℝ | Norms f x} =
      Metric.closedBall 0 1 ∩ {f | f x = ‖x‖} := by
    ext f
    simp [Norms,Metric.mem_closedBall,dist_zero_right]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right
    (isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const)

/-- The right directional derivative of a finite-dimensional norm is the
maximum of the evaluation on its exact norming face. -/
theorem right_norm_support_slope (x y : E) :
    ∃ f : E →L[ℝ] ℝ, Norms f x ∧
      (∀ g : E →L[ℝ] ℝ, Norms g x → g y ≤ f y) ∧
      Tendsto (fun t : ℝ => (‖x+t • y‖-‖x‖)/t) (𝓝[>] 0) (𝓝 (f y)) := by
  have hcont (z : E) : Continuous (fun f : E →L[ℝ] ℝ => f z) :=
    continuous_id.clm_apply continuous_const
  obtain ⟨f,hf,hmax⟩ := (normingFace_compact x).exists_isMaxOn (norms_exists x) (hcont y).continuousOn
  have hmax' (g : E →L[ℝ] ℝ) (hg : Norms g x) : g y ≤ f y := hmax hg
  refine ⟨f,hf,hmax',?_⟩
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    have hb := (abs_le.mp (abs_apply_le f hf.1 (x+s • y))).2
    rw [map_add,map_smul,smul_eq_mul,hf.2] at hb
    exact ha.trans_le ((le_div_iff₀ hs).2 (by linarith only [hb]))
  · intro b hb
    let C : Set (E →L[ℝ] ℝ) := Metric.closedBall 0 1 ∩ {g | b ≤ g y}
    have hC : IsCompact C := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (hcont y))
    by_cases hne : C.Nonempty
    · obtain ⟨m,hm,hM⟩ := hC.exists_isMaxOn hne (hcont x).continuousOn
      have hm1 : ‖m‖ ≤ 1 := by
        have h := hm.1
        rwa [Metric.mem_closedBall,dist_zero_right] at h
      have hgap : m x < ‖x‖ := by
        have hle := (abs_le.mp (abs_apply_le m hm1 x)).2
        apply lt_of_le_of_ne hle
        intro heq
        exact (not_le_of_gt hb) (hm.2.trans (hmax' m ⟨hm1,heq⟩))
      let δ := (‖x‖-m x)/(2*‖y‖+1)
      have hδ : 0 < δ := div_pos (sub_pos.mpr hgap) (by positivity)
      have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, s < δ :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
      filter_upwards [self_mem_nhdsWithin,hsmall] with s hs hsd
      change 0 < s at hs
      obtain ⟨g,hg⟩ := norms_exists (x+s • y)
      have he := hg.2
      rw [map_add,map_smul,smul_eq_mul] at he
      have hnx := norm_sub_le (x+s • y) (s • y)
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs] at hnx
      have hgy := (abs_le.mp (abs_apply_le g hg.1 y)).2
      have hdelta : s*(2*‖y‖+1) < ‖x‖-m x :=
        (lt_div_iff₀ (by positivity : 0 < 2*‖y‖+1)).mp hsd
      have hxlt : m x < g x := by
        nlinarith only [he,hnx,hdelta,hs,mul_le_mul_of_nonneg_left hgy hs.le]
      have hgb : g y < b := by
        by_contra! hab
        exact (not_le_of_gt hxlt) (hM ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hg.1,hab⟩)
      have hgx := (abs_le.mp (abs_apply_le g hg.1 x)).2
      exact ((div_le_iff₀ hs).2 (by linarith only [he,hgx])).trans_lt hgb
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      obtain ⟨g,hg⟩ := norms_exists (x+s • y)
      have he := hg.2
      rw [map_add,map_smul,smul_eq_mul] at he
      have hgb : g y < b := by
        by_contra! hab
        exact hne ⟨g,by simpa [Metric.mem_closedBall,dist_zero_right] using hg.1,hab⟩
      have hgx := (abs_le.mp (abs_apply_le g hg.1 x)).2
      exact ((div_le_iff₀ hs).2 (by linarith only [he,hgx])).trans_lt hgb


/-- Both one-sided supporting slopes, parametrized by positive increments.
The derivative on the left of zero is the negative of the reflected slope. -/
theorem two_norm_support_slopes (x y : E) :
    ∃ f g : E →L[ℝ] ℝ, Norms f x ∧ Norms g x ∧
      (∀ u : E →L[ℝ] ℝ, Norms u x → g y ≤ u y ∧ u y ≤ f y) ∧
      HasDerivWithinAt (fun t : ℝ => ‖x+t • y‖) (f y) (Ioi 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ => ‖x+(-t) • y‖) (-g y) (Ioi 0) 0 := by
  obtain ⟨f,hf,hmax,hf'⟩ := right_norm_support_slope x y
  obtain ⟨g,hg,hmin,hg'⟩ := right_norm_support_slope x (-y)
  refine ⟨f,g,hf,hg,fun u hu => ⟨?_,hmax u hu⟩,?_,?_⟩
  · have h := hmin u hu
    simp only [map_neg] at h
    linarith only [h]
  · apply (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).2
    convert hf' using 1
    funext t
    simp [slope_def_field]
  · apply (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).2
    rw [map_neg] at hg'
    convert hg' using 1
    funext t
    simp [slope_def_field]

end FHKL.MarkovV091
