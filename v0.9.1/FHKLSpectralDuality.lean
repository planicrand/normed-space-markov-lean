import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

namespace FHKL.MarkovV091.Spectrum

/-- The coefficient-rate Legendre transform in Section 12. -/
noncomputable def spectrum (p : ℝ → ℝ) (a : ℝ) : ℝ :=
  sInf (Set.range (fun u : ℝ => p u - a*u))

/-- The pressure recovered from rates at order ratios in (0,1). -/
noncomputable def pressureFrom (S : ℝ → ℝ) (u : ℝ) : ℝ :=
  sSup ((fun a : ℝ => S a + a*u) '' Set.Ioo 0 1)

theorem slope_support (p : ℝ → ℝ) (hp : ConvexOn ℝ univ p)
    {a u : ℝ} (hd : HasDerivAt p a u) (v : ℝ) :
    p u - a*u ≤ p v - a*v := by
  rcases lt_trichotomy u v with hlt | rfl | hlt
  · have h := hp.le_slope_of_hasDerivAt (mem_univ u) (mem_univ v) hlt hd
    rw [slope_def_field] at h
    have hh := (le_div_iff₀ (sub_pos.mpr hlt)).mp h
    linarith only [hh]
  · rfl
  · have h := hp.slope_le_of_hasDerivAt (mem_univ v) (mem_univ u) hlt hd
    rw [slope_def_field] at h
    have hh := (div_le_iff₀ (sub_pos.mpr hlt)).mp h
    linarith only [hh]

theorem bddBelow_of_support (p : ℝ → ℝ) (hp : ConvexOn ℝ univ p)
    {a u : ℝ} (hd : HasDerivAt p a u) :
    BddBelow (Set.range (fun v : ℝ => p v - a*v)) := by
  refine ⟨p u - a*u, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact slope_support p hp hd v

theorem spectrum_at_support (p : ℝ → ℝ) (hp : ConvexOn ℝ univ p)
    {a u : ℝ} (hd : HasDerivAt p a u) :
    spectrum p a = p u - a*u := by
  apply le_antisymm
  · exact csInf_le (bddBelow_of_support p hp hd) ⟨u, rfl⟩
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨v, rfl⟩
    exact slope_support p hp hd v

/-- Exact inverse Legendre transform, assuming the pressure has slope precisely in
the open order-ratio interval, with every such slope attained. -/
theorem pressureFrom_spectrum (p : ℝ → ℝ) (hp : ConvexOn ℝ univ p)
    (hcover : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ v, HasDerivAt p a v)
    (u : ℝ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hd : HasDerivAt p a u) :
    pressureFrom (spectrum p) u = p u := by
  have hub : ∀ z ∈ ((fun b : ℝ => spectrum p b + b*u) '' Ioo 0 1), z ≤ p u := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨v,hv⟩ := hcover b hb
    have hh := csInf_le (bddBelow_of_support p hp hv)
      (Set.mem_range_self u : p u - b*u ∈ Set.range (fun v : ℝ => p v - b*v))
    change spectrum p b ≤ p u - b*u at hh
    linarith
  have hmem : p u ∈ ((fun b : ℝ => spectrum p b + b*u) '' Ioo 0 1) := by
    refine ⟨a, ha, ?_⟩
    change spectrum p a + a*u = p u
    rw [spectrum_at_support p hp hd]
    ring
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨p u, hub⟩ hmem)

private theorem inf_diff_le {f g : ℝ → ℝ} {a e : ℝ}
    (hf : BddBelow (Set.range fun v : ℝ => f v - a*v))
    (h : ∀ v, f v ≤ g v + e) :
    spectrum f a ≤ spectrum g a + e := by
  have hInf : spectrum f a - e ≤ spectrum g a := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨v, rfl⟩
    have hfv : spectrum f a ≤ f v - a*v := csInf_le hf ⟨v, rfl⟩
    linarith [h v]
  linarith

theorem spectrum_nonexpansive (f g : ℝ → ℝ)
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) {a u v e : ℝ}
    (hfu : HasDerivAt f a u) (hgv : HasDerivAt g a v)
    (h : ∀ x, |f x - g x| ≤ e) :
    |spectrum f a - spectrum g a| ≤ e := by
  have hfg : ∀ x, f x ≤ g x + e := fun x => by linarith [(abs_le.mp (h x)).2]
  have hgf : ∀ x, g x ≤ f x + e := fun x => by linarith [(abs_le.mp (h x)).1]
  have hf' := bddBelow_of_support f hf hfu
  have hg' := bddBelow_of_support g hg hgv
  exact abs_le.mpr ⟨by linarith [inf_diff_le hg' hgf],
    by linarith [inf_diff_le hf' hfg]⟩

/-- A pointwise uniform error bound on all order ratios implies precisely the same
error bound on the pressures. Together with spectrum_nonexpansive this gives
the sup-distance identity used by the stability upper bound. -/
theorem pressure_nonexpansive (f g : ℝ → ℝ)
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (hfc : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ v, HasDerivAt f a v)
    (hgc : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ v, HasDerivAt g a v)
    {u a b e : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hfa : HasDerivAt f a u) (hgb : HasDerivAt g b u)
    (h : ∀ c ∈ Ioo (0 : ℝ) 1, |spectrum f c - spectrum g c| ≤ e) :
    |f u - g u| ≤ e := by
  have fA := spectrum_at_support f hf hfa
  have gB := spectrum_at_support g hg hgb
  obtain ⟨v, hgv⟩ := hgc a ha
  obtain ⟨w, hfw⟩ := hfc b hb
  have gA : spectrum g a ≤ g u - a*u := csInf_le (bddBelow_of_support g hg hgv) ⟨u,rfl⟩
  have fB : spectrum f b ≤ f u - b*u := csInf_le (bddBelow_of_support f hf hfw) ⟨u,rfl⟩
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h b hb)).1],
    by linarith [(abs_le.mp (h a ha)).2]⟩

end FHKL.MarkovV091.Spectrum

#print axioms FHKL.MarkovV091.Spectrum.pressureFrom_spectrum
#print axioms FHKL.MarkovV091.Spectrum.spectrum_nonexpansive
#print axioms FHKL.MarkovV091.Spectrum.pressure_nonexpansive
