import FHKLNormGeometry
import FHKLNormConsequences
import Mathlib.Topology.Order.LiminfLimsup

open Filter Set FHKL.NormGeometry
open scoped Topology
namespace FHKL.MarkovV091

/-- All parts of the nearby norming functionals lemma, including the
arbitrary dilation parameter and the right-hand limit of the exact width. -/
theorem paper_nearby_norming_functionals
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (_ : δ ≤ 1/2)
    {f g : X →L[ℝ] ℝ}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hf' : f (x+δ • y) = ‖x+δ • y‖) (hg' : g (x-δ • y) = ‖x-δ • y‖) :
    |f y| ≤ 1 ∧ |g y| ≤ 1 ∧ g y ≤ f y ∧
    (∀ t ∈ Icc (0:ℝ) δ, ‖x+t • y‖ ≤ 1+f y*t) ∧
    (∀ t ∈ Icc (-δ) 0, ‖x+t • y‖ ≤ 1+g y*t) ∧
    2 * modulus X δ / δ ≤ width X δ ∧
    (∀ b > 1, width X δ ≤ 2 * modulus X (b*δ) / ((b-1)*δ)) ∧
    Tendsto (width X) (𝓝[Ioi 0] 0) (𝓝 (2*initialSlope X)) := by
  have hF : Norms f (x+δ • y) := ⟨hf.le,hf'⟩
  have hG : Norms g (x-δ • y) := ⟨hg.le,hg'⟩
  have hyf : |f y| ≤ 1 := (abs_apply_le f hf.le y).trans_eq hy
  have hyg : |g y| ≤ 1 := (abs_apply_le g hg.le y).trans_eq hy
  have hplus := norm_le_one_add_slope hx hF hδ hδ.le le_rfl
  have hminus := norm_sub_le_one_sub_slope hx hG hδ hδ.le le_rfl
  have hsym := symmetricIncrement_nonneg (y := y) hx δ
  unfold symmetricIncrement at hsym
  refine ⟨hyf,hyg,?_,?_,?_,?_,?_,width_tendsto_twice_initialSlope X⟩
  · by_contra! h
    nlinarith [mul_pos hδ (sub_pos.mpr h)]
  · intro t ht
    simpa only [mul_comm (f y)] using norm_le_one_add_slope hx hF hδ ht.1 ht.2
  · intro t ht
    have h := norm_sub_le_one_sub_slope hx hG hδ (show 0 ≤ -t by linarith [ht.2])
      (show -t ≤ δ by linarith [ht.1])
    simpa [sub_eq_add_neg, mul_comm (g y)] using h
  · rw [div_le_iff₀ hδ, mul_comm (width X δ)]
    exact twice_modulus_le_mul_width X hδ
  · intro b hb
    rw [le_div_iff₀ (mul_pos (sub_pos.mpr hb) hδ), mul_comm (width X δ)]
    exact dilation_mul_width_le X hδ hb


open FHKL FHKL.NormMarkov

/-- On the nonzero-space domain of the manuscript, the implementation's
adjoined zero is redundant, and norming functionals have norm exactly one. -/
theorem width_eq_normOne (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    width X δ = sSup {a : ℝ | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖f‖ = 1 ∧ ‖g‖ = 1 ∧
      f (x+δ • y) = ‖x+δ • y‖ ∧ g (x-δ • y) = ‖x-δ • y‖ ∧ a = f y-g y} := by
  have hn (f : X →L[ℝ] ℝ) {z : X} (hz : z ≠ 0) (hf : Norms f z) : ‖f‖ = 1 := by
    refine le_antisymm hf.1 ?_
    apply (le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hz))
    rw [one_mul]
    calc
      ‖z‖ = f z := hf.2.symm
      _ ≤ |f z| := le_abs_self _
      _ ≤ _ := by simpa [Real.norm_eq_abs] using f.le_opNorm z
  have hp {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      x+δ • y ≠ 0 ∧ x-δ • y ≠ 0 := by
    have hnorm : ‖δ • y‖ = δ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ, hy]
    constructor
    · intro h
      have eq : x = -(δ • y) := eq_neg_of_add_eq_zero_left h
      have hv := congrArg norm eq
      rw [hx,norm_neg,hnorm] at hv
      linarith
    · intro h
      have hv := congrArg norm (sub_eq_zero.mp h)
      rw [hx,hnorm] at hv
      linarith
  obtain ⟨z,hz⟩ := exists_ne (0:X)
  have hzp := norm_pos_iff.mpr hz
  let x : X := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    simp [x, norm_smul, hzp.ne']
  obtain ⟨f,hf⟩ := norms_exists x
  have hfor (a : ℝ) (ha : 0 ≤ a) : f (a • x) = ‖a • x‖ := by
    simp [map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, hf.2]
  have f₁ : ‖f‖ = 1 := hn f (by intro h; simp [h] at hx) hf
  have h0 : ∃ (x y : X) (f g : X →L[ℝ] ℝ), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ‖f‖ = 1 ∧ ‖g‖ = 1 ∧ f (x+δ • y) = ‖x+δ • y‖ ∧
      g (x-δ • y) = ‖x-δ • y‖ ∧ (0:ℝ) = f y-g y := by
    refine ⟨x,x,f,f,hx,hx,f₁,f₁,?_,?_,by ring⟩
    · simpa only [add_smul, one_smul] using hfor (1+δ) (by linarith)
    · simpa only [sub_smul, one_smul] using hfor (1-δ) (by linarith)
  unfold width
  congr 1
  ext a
  constructor
  · intro ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact h0
    · obtain ⟨x,y,f,g,hx,hy,hF,hG,rfl⟩ := ha
      exact ⟨x,y,f,g,hx,hy,hn f (hp hx hy).1 hF,hn g (hp hx hy).2 hG,hF.2,hG.2,rfl⟩
  · rintro ⟨x,y,f,g,hx,hy,hf,hg,hF,hG,rfl⟩
    exact Set.mem_insert_of_mem _ ⟨x,y,f,g,hx,hy,⟨hf.le,hF⟩,⟨hg.le,hG⟩,rfl⟩

noncomputable def kappaSharp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  liminf (width X) (𝓝[Ioi 0] 0)

theorem kappaSharp_eq_twice_initialSlope (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    kappaSharp X = 2 * initialSlope X :=
  (width_tendsto_twice_initialSlope X).liminf_eq

/-- The finite-dimensional comparison, for the literal upper limit
and the supremum of actual dual norming-face diameters. -/
theorem paper_nearby_finite_dimensional (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    limsup (width X) (𝓝[Ioi 0] 0) ≤ faceDiameter X := by
  rw [(width_tendsto_twice_initialSlope X).limsup_eq, ← faceWidth_eq_faceDiameter,
    faceWidth_eq_twice_initialSlope]

/-- The normalized fixed-order upper-limit bound in the manuscript. -/
theorem paper_nearby_markov_upper (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 1 ≤ k) :
    limsup (fun d : ℕ => markovConstant X d k / ((d:ℝ)*Real.log (d:ℝ))^k) atTop
      ≤ (kappaSharp X / Real.pi)^k := by
  rw [kappaSharp_eq_twice_initialSlope]
  exact (markov_asymptotic X k hk).limsup_eq.le

/-- The matching lower-limit bound in the same normalization. -/
theorem paper_nearby_markov_lower (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 1 ≤ k) :
    (kappaSharp X / Real.pi)^k ≤
      liminf (fun d : ℕ => markovConstant X d k / ((d:ℝ)*Real.log (d:ℝ))^k) atTop := by
  rw [kappaSharp_eq_twice_initialSlope]
  exact (markov_asymptotic X k hk).liminf_eq.ge

end FHKL.MarkovV091
