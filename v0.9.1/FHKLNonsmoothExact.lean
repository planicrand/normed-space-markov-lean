import FHKLNearbyExact

open Filter Set FHKL FHKL.NormGeometry FHKL.NormMarkov
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091

theorem faceDiameter_bdd (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    BddAbove (insert 0 {v | ∃ (x : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ Norms f x ∧ Norms g x ∧ v = ‖f-g‖}) := by
  use 2
  intro v hv
  rcases mem_insert_iff.mp hv with rfl | hv
  · norm_num
  obtain ⟨x,f,g,_,hf,hg,rfl⟩ := hv
  exact (norm_sub_le f g).trans (by linarith [hf.1,hg.1])

theorem faceDiameter_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    0 ≤ faceDiameter X := le_csSup (faceDiameter_bdd X) (mem_insert _ _)

theorem faceDiameter_le_twice_initialSlope (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    faceDiameter X ≤ 2*initialSlope X := by
  rw [← faceWidth_eq_faceDiameter]
  exact faceWidth_le_twice_initialSlope X

theorem evaluation_gap_le_faceDiameter {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1)
    {f g : X →L[ℝ] ℝ} (hf : Norms f x) (hg : Norms g x) :
    |f y-g y| ≤ faceDiameter X := by
  have hnorm := (f-g).le_opNorm y
  rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at hnorm
  exact hnorm.trans (((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_one _)).trans
    (le_csSup (faceDiameter_bdd X) (mem_insert_of_mem _ ⟨x,f,g,hx,hf,hg,rfl⟩)))

/-- Theorem on non-smooth spaces, in fact including the same normalized
two-sided statement for every real normed space. -/
theorem paper_nonsmooth_bounds (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 1 ≤ k) :
    let S := fun d : ℕ => markovConstant X d k / ((d:ℝ)*Real.log (d:ℝ))^k
    (faceDiameter X/Real.pi)^k ≤ liminf S atTop ∧
    liminf S atTop ≤ limsup S atTop ∧ limsup S atTop ≤ (2/Real.pi)^k := by
  have h := markov_asymptotic X k hk
  dsimp only
  rw [show liminf (fun d : ℕ => markovConstant X d k / ((d:ℝ)*Real.log (d:ℝ))^k) atTop =
      (2*initialSlope X/Real.pi)^k from h.liminf_eq,
    show limsup (fun d : ℕ => markovConstant X d k / ((d:ℝ)*Real.log (d:ℝ))^k) atTop =
      (2*initialSlope X/Real.pi)^k from h.limsup_eq]
  refine ⟨?_,le_rfl,?_⟩
  · exact pow_le_pow_left₀ (div_nonneg (faceDiameter_nonneg X) Real.pi_pos.le)
      (div_le_div_of_nonneg_right (faceDiameter_le_twice_initialSlope X) Real.pi_pos.le) _
  · have h1 : initialSlope X ≤ 1 := (initialSlope_le_ratio X zero_lt_one).trans
      (by simpa using modulus_le X (t := 1) zero_le_one)
    exact pow_le_pow_left₀ (by have hu := initialSlope_nonneg X; positivity)
      (div_le_div_of_nonneg_right (by linarith) Real.pi_pos.le) _

/-- The stronger directional-gap lower bound at every strict relative
tolerance, equivalent to the paper's (1 - o(1)) lower bound. -/
theorem paper_nonsmooth_directional_gap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1)
    {f g : X →L[ℝ] ℝ} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hfx : f x = 1) (hgx : g x = 1) (hne : f y ≠ g y)
    (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      (1-ε)*(|f y-g y|/Real.pi)^k * ((d:ℝ)*Real.log (d:ℝ))^k ≤ markovConstant X d k := by
  have hgap := evaluation_gap_le_faceDiameter hx hy
    (f := f) (g := g) ⟨hf.le,hfx.trans hx.symm⟩ ⟨hg.le,hgx.trans hx.symm⟩
  have h₀ : 0 < (|f y-g y|/Real.pi)^k :=
    pow_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) Real.pi_pos) _
  have hc : (|f y-g y|/Real.pi)^k ≤ (2*initialSlope X/Real.pi)^k :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
      (hgap.trans (faceDiameter_le_twice_initialSlope X)) Real.pi_pos.le) _
  have hlt : (1-ε)*(|f y-g y|/Real.pi)^k < (2*initialSlope X/Real.pi)^k := by
    exact (mul_lt_mul_of_pos_right (show 1-ε < 1 by linarith) h₀).trans_le
      (by simpa only [one_mul] using hc)
  have h := (markov_asymptotic X k hk).eventually_const_lt hlt
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with d hd hd₂
  have hR : (2:ℝ) ≤ d := by exact_mod_cast hd₂
  have hp : 0 < (FHKL.scale d)^k :=
    pow_pos (mul_pos (by linarith) (Real.log_pos (by linarith))) _
  exact (le_div_iff₀ hp).mp hd.le

end FHKL.MarkovV091
