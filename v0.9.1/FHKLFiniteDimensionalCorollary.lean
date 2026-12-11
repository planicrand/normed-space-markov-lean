import FHKLFiniteLpDini
import FHKLHarrisExamples
import FHKLNonsmoothExact
import FHKLCompletion

open Filter Set FHKL FHKL.NormGeometry FHKL.NormMarkov
open scoped Topology ENNReal Asymptotics
noncomputable section
namespace FHKL.MarkovV091

/-- Smoothness (unique supporting norm-one functional) at every nonzero point,
expressed on the unit sphere. -/
def NormSmooth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ x : X, ‖x‖ = 1 → ∀ f g : X →L[ℝ] ℝ, Norms f x → Norms g x → f=g

theorem faceDiameter_eq_zero_iff_smooth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    faceDiameter X = 0 ↔ NormSmooth X := by
  constructor
  · intro h x hx f g hf hg
    have hh : ‖f-g‖ ≤ faceDiameter X :=
      le_csSup (faceDiameter_bdd X) (mem_insert_of_mem _ ⟨x,f,g,hx,hf,hg,rfl⟩)
    rw [h] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  · intro h
    apply le_antisymm _ (faceDiameter_nonneg X)
    apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | ⟨x,f,g,hx,hf,hg,rfl⟩)
    · exact le_rfl
    · simp [h x hx f g hf hg]

/-- A positive d log d leading constant is equivalent to nonsmoothness. -/
theorem paper_finite_dimensional_corollary (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (k : ℕ) (hk : 1 ≤ k) :
    (0 < (faceDiameter X/Real.pi)^k ↔ ¬NormSmooth X) ∧
    Tendsto (fun d : ℕ => markovConstant X d k / (NormMarkov.scale d)^k) atTop
      (𝓝 ((faceDiameter X/Real.pi)^k)) := by
  refine ⟨?_,markov_asymptotic_finiteDimensional X k (by omega)⟩
  have hnon := faceDiameter_nonneg X
  constructor
  · intro h hs
    simp [(faceDiameter_eq_zero_iff_smooth X).2 hs,zero_pow (show k ≠ 0 by omega)] at h
  · intro h
    have hne : faceDiameter X ≠ 0 := fun he => h ((faceDiameter_eq_zero_iff_smooth X).1 he)
    exact pow_pos (div_pos (lt_of_le_of_ne hnon hne.symm) Real.pi_pos) _

private theorem harrisLift_scalar_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : HarrisLift X) (d k : ℕ) : markovConstant X d k = MOrder d k := by
  obtain ⟨u,v,x,y,hx,hy,hux,huy,hvx,hvy,hc⟩ := h
  exact Harris.normed_markov_eq_MOrder_of_unit_lifts d k u v x y hx hy hux huy hvx hvy hc

theorem paper_finite_lp_endpoints (ι : Type*) [Fintype ι] [Nontrivial ι] (k : ℕ) :
    Tendsto (fun d : ℕ => markovConstant (PiLp 1 (fun _ : ι => ℝ)) d k /
      (NormMarkov.scale d)^k) atTop (𝓝 ((2/Real.pi)^k)) ∧
    Tendsto (fun d : ℕ => markovConstant (ι → ℝ) d k /
      (NormMarkov.scale d)^k) atTop (𝓝 ((2/Real.pi)^k)) := by
  constructor
  · simp_rw [harrisLift_scalar_eq (harrisLift_finite_l1 ι)]
    exact (Completion.paper_main k).2
  · simp_rw [harrisLift_scalar_eq (harrisLift_finite_max ι)]
    exact (Completion.paper_main k).2

theorem paper_finite_lp_interior (ι : Type*) [Fintype ι]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p.toReal) (k : ℕ) (hk : 1 ≤ k) :
    (fun d : ℕ => markovConstant (PiLp p (fun _ : ι => ℝ)) d k) =O[atTop]
      (fun d : ℕ => (d:ℝ)^k) := by
  let X := PiLp p (fun _ : ι => ℝ)
  obtain ⟨hs,hD⟩ := finite_lp_uniformSmooth_dini ι p hp
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨(k.factorial:ℝ)*Real.exp (diniConstant X),?_⟩
  filter_upwards [eventually_ge_atTop 8] with d hd
  have hmc : 0 ≤ markovConstant X d k :=
    le_csSup (bounded_derivativeValues X d k) (mem_insert _ _)
  rw [Real.norm_eq_abs,abs_of_nonneg hmc,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^k)]
  exact normed_dini_finite hs hD d k hd hk

end FHKL.MarkovV091
