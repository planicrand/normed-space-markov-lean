import FHKLPlanarSpectrumExact

open Set Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectrum

/-- The derivative of a strict pressure's interior spectrum is minus
its unique optimizing log-radius. No inverse differentiability assumption. -/
theorem hasDerivAt_spectrum {P : ℝ → ℝ}
    (hd : Differentiable ℝ P) (hm : StrictMono (deriv P))
    (hex : ∀ a ∈ Ioo (0:ℝ) 1, ∃ u, deriv P u = a)
    {a u : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hu : deriv P u = a) :
    HasDerivAt (spectrum P) (-u) a := by
  have hc : ConvexOn ℝ univ P := hm.monotone.convexOn_univ_of_deriv hd
  have hua : HasDerivAt P a u := hu ▸ (hd u).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h₁ : deriv P (u-ε) < a := (hm (show u-ε < u by linarith)).trans_eq hu
  have h₂ : a < deriv P (u+ε) := hu.symm.trans_lt (hm (show u < u+ε by linarith))
  have hmem : ∀ᶠ b in 𝓝[≠] a, b ∈ Ioo (0:ℝ) 1 ∩ Ioo (deriv P (u-ε)) (deriv P (u+ε)) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.inter isOpen_Ioo).mem_nhds ⟨ha,h₁,h₂⟩)
  filter_upwards [hmem, self_mem_nhdsWithin] with b hb hba
  have hne : b ≠ a := hba
  obtain ⟨v,hv⟩ := hex b hb.1
  have hvb : HasDerivAt P b v := hv ▸ (hd v).hasDerivAt
  have hv₁ : u-ε < v := hm.lt_iff_lt.mp (hb.2.1.trans_eq hv.symm)
  have hv₂ : v < u+ε := hm.lt_iff_lt.mp (hv.trans_lt hb.2.2)
  have hSa := spectrum_at_support P hc hua
  have hSb := spectrum_at_support P hc hvb
  have hab : spectrum P b ≤ P u-b*u := csInf_le (bddBelow_of_support P hc hvb) ⟨u,rfl⟩
  have hba' : spectrum P a ≤ P v-a*v := csInf_le (bddBelow_of_support P hc hua) ⟨v,rfl⟩
  have hL : -(b-a)*v ≤ spectrum P b-spectrum P a := by linarith only [hSb,hba']
  have hU : spectrum P b-spectrum P a ≤ -(b-a)*u := by linarith only [hSa,hab]
  rw [Real.dist_eq, slope_def_field, abs_lt]
  rcases hne.lt_or_gt with h | h
  · have hp : b-a < 0 := sub_neg.mpr h
    have hA : -u ≤ (spectrum P b-spectrum P a)/(b-a) := by
      apply (le_div_iff_of_neg hp).mpr
      linarith only [hU]
    have hB : (spectrum P b-spectrum P a)/(b-a) ≤ -v := by
      apply (div_le_iff_of_neg hp).mpr
      linarith only [hL]
    constructor
    · linarith
    · linarith
  · have hp : 0 < b-a := sub_pos.mpr h
    have hA : -v ≤ (spectrum P b-spectrum P a)/(b-a) := by
      apply (le_div_iff₀ hp).mpr
      linarith only [hL]
    have hB : (spectrum P b-spectrum P a)/(b-a) ≤ -u := by
      apply (div_le_iff₀ hp).mpr
      linarith only [hU]
    constructor
    · linarith
    · linarith

/-- Exact spectral agreement on an interior interval gives actual
pressure agreement on a nonempty interval of log-radii. -/
theorem pressure_eq_on_open_of_spectrum_eq {P Q : ℝ → ℝ}
    (hP : Differentiable ℝ P) (hQ : Differentiable ℝ Q)
    (hPm : StrictMono (deriv P)) (hQm : StrictMono (deriv Q))
    (hPe : ∀ a ∈ Ioo (0:ℝ) 1, ∃ u, deriv P u = a)
    (hQe : ∀ a ∈ Ioo (0:ℝ) 1, ∃ u, deriv Q u = a)
    {l r : ℝ} (hl : 0 < l) (hr : r < 1) (hlr : l < r)
    (he : EqOn (spectrum P) (spectrum Q) (Ioo l r)) :
    ∃ x y, x < y ∧ EqOn P Q (Ioo x y) := by
  obtain ⟨x,hx⟩ := hPe l ⟨hl,hlr.trans hr⟩
  obtain ⟨y,hy⟩ := hPe r ⟨hl.trans hlr,hr⟩
  refine ⟨x,y,hPm.lt_iff_lt.mp (hx.trans_lt (hlr.trans_le hy.symm.le)),?_⟩
  intro u hu
  let a := deriv P u
  have ha : a ∈ Ioo l r := ⟨hx.symm.trans_lt (hPm hu.1),(hPm hu.2).trans_eq hy⟩
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨hl.trans ha.1,ha.2.trans hr⟩
  obtain ⟨v,hv⟩ := hQe a ha'
  have hdu := hasDerivAt_spectrum hP hPm hPe ha' (rfl : deriv P u = a)
  have hdv := hasDerivAt_spectrum hQ hQm hQe ha' hv
  have hloc : spectrum P =ᶠ[𝓝 a] spectrum Q :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds ha) he
  have huv : u = v := by
    have h := (hdu.congr_of_eventuallyEq hloc.symm).unique hdv
    linarith
  have hSu := spectrum_at_support P (hPm.monotone.convexOn_univ_of_deriv hP)
    (show HasDerivAt P a u from (hP u).hasDerivAt)
  have hSv := spectrum_at_support Q (hQm.monotone.convexOn_univ_of_deriv hQ)
    (hv ▸ (hQ v).hasDerivAt)
  have hS := he ha
  subst v
  rw [hSu,hSv] at hS
  linarith

end FHKL.MarkovV091.Spectrum
