import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Uniform norming nets for arbitrary finite-dimensional real normed spaces.
The packing calculation generalizes the volume argument in
`Besicovitch.card_le_of_separated` to arbitrary mesh size. -/

open Metric Set Module MeasureTheory
open scoped ENNReal Function
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem separated_card_le (ε : ℝ) (hε : 0 < ε) (s : Finset E)
    (hs : ∀ c ∈ s, ‖c‖ ≤ 1)
    (hsep : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → ε ≤ dist c d) :
    (s.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ := ε / 2
  let ρ := δ + 1
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let A := ⋃ c ∈ s, ball (c : E) δ
  have hdisj : Set.Pairwise (s : Set E) (Disjoint on fun c => ball (c : E) δ) := by
    intro a ha b hb hab
    apply ball_disjoint_ball
    have h := hsep a ha b hb hab
    dsimp [δ]
    linarith
  have hsub : A ⊆ ball (0 : E) ρ := by
    refine iUnion₂_subset fun c hc => ball_subset_ball' ?_
    rw [dist_zero_right]
    exact add_le_add_left (hs c hc) δ
  have hvol :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) * μ (ball 0 1) ≤
        ENNReal.ofReal (ρ ^ finrank ℝ E) * μ (ball 0 1) := calc
    _ = μ A := by
      rw [show A = ⋃ c ∈ s, ball (c : E) δ from rfl,
        measure_biUnion_finset hdisj fun c _ => measurableSet_ball]
      simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ μ (ball (0 : E) ρ) := measure_mono hsub
    _ = _ := by rw [μ.addHaar_ball_of_pos _ hρ]
  have hcancel :
      (s.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ finrank ℝ E) ≤
        ENNReal.ofReal (ρ ^ finrank ℝ E) :=
    (ENNReal.mul_le_mul_right (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne).1 hvol
  have hreal := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hcancel
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hreal
  have he : ρ / δ = 1 + 2 / ε := by
    dsimp [ρ, δ]
    field_simp
  rw [← he, div_pow, le_div_iff₀ (pow_pos hδ _)]
  exact hreal

/-- An epsilon-net of the closed unit ball, with a uniform volumetric size bound. -/
theorem exists_unitBall_norm_net (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset E, (∀ a ∈ s, ‖a‖ ≤ 1) ∧
      (s.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E ∧
      ∀ x : E, ‖x‖ ≤ 1 → ∃ a ∈ s, dist x a < ε := by
  classical
  let Good : Finset E → Prop := fun s =>
    (∀ a ∈ s, ‖a‖ ≤ 1) ∧ (∀ a ∈ s, ∀ b ∈ s, a ≠ b → ε ≤ dist a b)
  let sizes : Set ℕ := {k | ∃ s, s.card = k ∧ Good s}
  have hnonempty : sizes.Nonempty := ⟨0, ∅, by simp [Good]⟩
  have hbd : BddAbove sizes := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 + 2 / ε) ^ finrank ℝ E)
    refine ⟨M, ?_⟩
    rintro k ⟨s, rfl, hs⟩
    exact_mod_cast ((separated_card_le ε hε s hs.1 hs.2).trans hM.le)
  obtain ⟨s, hs, hgood⟩ : sSup sizes ∈ sizes := Nat.sSup_mem hnonempty hbd
  refine ⟨s, hgood.1, separated_card_le ε hε s hgood.1 hgood.2, ?_⟩
  intro x hx
  by_contra! hh
  have hxs : x ∉ s := fun hm => (not_le_of_gt hε) (by simpa using hh x hm)
  have hg : Good (insert x s) := by
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hx
      · exact hgood.1 a ha
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha | ha <;>
        rcases Finset.mem_insert.mp hb with hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · subst a
        exact hh b hb
      · subst b
        rw [dist_comm]
        exact hh a ha
      · exact hgood.2 a ha b hb hab
  have hnext : (insert x s).card ∈ sizes := ⟨_, rfl, hg⟩
  have hle := le_csSup hbd hnext
  rw [Finset.card_insert_of_notMem hxs, hs] at hle
  omega

private theorem dual_finrank :
    finrank ℝ (E →L[ℝ] ℝ) = finrank ℝ E := by
  let e : (Module.Dual ℝ E) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  exact e.symm.finrank_eq.trans Subspace.dual_finrank_eq

/-- A finite family of real continuous linear forms norms every vector up to
(1-arepsilon), with cardinality controlled solely by the dimension. -/
theorem exists_dual_unitBall_norming_family (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset (E →L[ℝ] ℝ), s.Nonempty ∧ (∀ a ∈ s, ‖a‖ ≤ 1) ∧
      (s.card : ℝ) ≤ (1 + 2 / ε) ^ finrank ℝ E ∧
      ∀ x : E, ∃ a ∈ s, (1 - ε) * ‖x‖ ≤ |a x| := by
  obtain ⟨s, hs, hcard, hcover⟩ := exists_unitBall_norm_net (E := E →L[ℝ] ℝ) ε hε
  rw [dual_finrank] at hcard
  refine ⟨s, ?_, hs, hcard, ?_⟩
  · obtain ⟨a, ha, _⟩ := hcover 0 (by simp)
    exact ⟨a, ha⟩
  intro x
  obtain ⟨l, hl, hlx⟩ := exists_dual_vector'' ℝ x
  obtain ⟨a, ha, hdist⟩ := hcover l hl
  refine ⟨a, ha, ?_⟩
  have he := (l - a).le_opNorm x
  rw [← dist_eq_norm] at he
  change ‖l x - a x‖ ≤ dist l a * ‖x‖ at he
  have hb : l x - a x ≤ ε * ‖x‖ :=
    ((le_abs_self _).trans he).trans (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg _))
  change l x = ‖x‖ at hlx
  rw [hlx] at hb
  exact (by nlinarith : (1 - ε) * ‖x‖ ≤ a x).trans (le_abs_self _)

end FHKL.MarkovV091.Spectral
