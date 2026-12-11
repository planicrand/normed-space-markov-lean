import FHKLBlockReflexive
import FHKLNearbyExact

open Filter Set Real FHKL FHKL.NormGeometry FHKL.NormMarkov
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000
namespace FHKL.MarkovV091

theorem exact_geometry_markov_dichotomy (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ => markovConstant X d k/(NormMarkov.scale d)^k)
      atTop (𝓝 ((kappaSharp X/π)^k)) ∧
    kappaSharp X = 2*initialSlope X ∧
    0 ≤ faceDiameter X ∧ faceDiameter X ≤ kappaSharp X ∧ kappaSharp X ≤ 2 ∧
    (((kappaSharp X/π)^k = 0) ↔ UniformSmooth X) ∧
    (diniMass X < ⊤ → UniformSmooth X → ∀ d j : ℕ, 8 ≤ d → 1 ≤ j →
      markovConstant X d j ≤ (j.factorial:ℝ)*exp (diniConstant X)*(d:ℝ)^j) := by
  have hkS := kappaSharp_eq_twice_initialSlope X
  have h1 : initialSlope X ≤ 1 := by
    have h := initialSlope_le_ratio X (show (0:ℝ)<1 by norm_num)
    simpa using h.trans (by simpa using modulus_le X (show (0:ℝ) ≤ 1 by norm_num))
  refine ⟨?_,hkS,faceDiameter_nonneg X,?_,?_,?_,?_⟩
  · rw [hkS]
    exact markov_asymptotic X k (by omega)
  · rw [hkS]; exact faceDiameter_le_twice_initialSlope X
  · rw [hkS]; linarith only [h1]
  · rw [hkS,← show target X k = ((2*initialSlope X)/π)^k from rfl,
      target_eq_zero_iff X (by omega),uniformSmooth_iff_initialSlope_zero X]
  · intro hD hs d j hd hj
    exact normed_dini_finite hs hD d j hd hj

theorem kappaSharp_finite_dimensional_eq_faceDiameter (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    kappaSharp X = faceDiameter X := by
  rw [kappaSharp_eq_twice_initialSlope,← faceWidth_eq_faceDiameter,faceWidth_eq_twice_initialSlope]

private def explicitBlockExponent (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1+((n:ℝ)+1)⁻¹)

private instance explicitBlockExponent_ge (n : ℕ) : Fact (1 ≤ explicitBlockExponent n) :=
  ⟨ENNReal.one_le_ofReal.mpr (le_add_of_nonneg_right (by positivity))⟩

private theorem explicitBlockExponent_gt (n : ℕ) : 1 < (explicitBlockExponent n).toReal := by
  unfold explicitBlockExponent
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact lt_add_of_pos_right _ (by positivity)

private theorem explicitBlockExponent_tendsto :
    Tendsto (fun n : ℕ => (explicitBlockExponent n).toReal) atTop (𝓝 1) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have h := (tendsto_atTop.mp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)) b
    exact h.mono (fun n hn => by linarith only [hn])
  have h := ((tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp hN).const_add 1
  simpa only [add_zero] using h.congr' (Eventually.of_forall (fun n => by
    rw [explicitBlockExponent,ENNReal.toReal_ofReal (by positivity)]
    rfl))

/-- The example in the dichotomy, including both geometric invariants. -/
theorem exists_smooth_reflexive_sharp :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      NormSmooth X ∧ IsReflexiveReal X ∧ faceDiameter X = 0 ∧ kappaSharp X = 2 ∧
      ∀ d k, markovConstant X d k = MOrder d k := by
  let X := PowerBlockSum explicitBlockExponent
  obtain ⟨hs,hr,he,hl⟩ := paper_smooth_reflexive_bad explicitBlockExponent
    explicitBlockExponent_gt explicitBlockExponent_tendsto
  have hk1 := (exact_geometry_markov_dichotomy X 1 (by norm_num)).1
  have h := tendsto_nhds_unique hk1 (hl 1)
  have hsharp : kappaSharp X = 2 := by
    simp only [pow_one] at h
    exact (div_left_inj' Real.pi_ne_zero).mp h
  exact ⟨X,inferInstance,inferInstance,hs,hr,(faceDiameter_eq_zero_iff_smooth X).2 hs,hsharp,he⟩

end FHKL.MarkovV091
