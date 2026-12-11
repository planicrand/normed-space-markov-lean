import FHKLPlanarSlopeCrossing
import FHKLNormConsequences

open Module Set Filter MeasureTheory Polynomial
open scoped Topology ENNReal
noncomputable section
namespace FHKL.MarkovV091
open FHKL.NormGeometry FHKL.NormMarkov

def choppedLogWeight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x y : X) (t : ℝ) : ℝ := Real.log (max (1/2) ‖x+t • y‖)

def smoothRemainder (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : ℝ) : ℝ := 2*(modulus X t/t)+t

def diniMass (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Ioc 0 (1/2), ENNReal.ofReal (modulus X t/t^2)

private theorem log_one_add_ge_quadratic {u : ℝ} (hu : u ∈ Icc (-1/2:ℝ) (1/2)) :
    u-u^2 ≤ Real.log (1+u) := by
  let F (v : ℝ) := Real.log (1+v)-v+v^2
  have hD (v : ℝ) (hv : -1 < v) :
      HasDerivAt F (v*(1+2*v)/(1+v)) v := by
    have hp : 1+v ≠ 0 := by linarith
    have hh := (((((hasDerivAt_id v).const_add (1:ℝ)).log hp).sub
      (hasDerivAt_id v)).add ((hasDerivAt_id v).pow 2))
    convert hh using 1
    simp only [id_eq]
    field_simp
    ring
  have hF : 0 ≤ F u := by
    rcases le_or_gt u 0 with hu₀ | hu₀
    · have hA : AntitoneOn F (Icc (-1/2:ℝ) 0) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        · intro v hv
          exact (hD v (by linarith [hv.1])).continuousAt.continuousWithinAt
        · intro v hv
          have hv' := interior_subset hv
          exact (hD v (by linarith [hv'.1])).hasDerivWithinAt
        · intro v hv
          have hv' := interior_subset hv
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hv'.2 (by linarith [hv'.1]))
            (by linarith [hv'.1])
      have hh := hA (show u ∈ Icc (-1/2:ℝ) 0 from ⟨hu.1,hu₀⟩)
        (show (0:ℝ) ∈ Icc (-1/2) 0 by norm_num) hu₀
      simpa [F] using hh
    · have hA : MonotoneOn F (Icc (0:ℝ) (1/2)) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        · intro v hv
          exact (hD v (by linarith [hv.1])).continuousAt.continuousWithinAt
        · intro v hv
          have hv' := interior_subset hv
          exact (hD v (by linarith [hv'.1])).hasDerivWithinAt
        · intro v hv
          have hv' := interior_subset hv
          exact div_nonneg (mul_nonneg hv'.1 (by linarith [hv'.1])) (by linarith [hv'.1])
      have hh := hA (show (0:ℝ) ∈ Icc 0 (1/2) by norm_num)
        (show u ∈ Icc (0:ℝ) (1/2) from ⟨hu₀.le,hu.2⟩) hu₀.le
      simpa [F] using hh
  unfold F at hF
  linarith

theorem smoothRemainder_integral (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    (∫⁻ t : ℝ in Ioc 0 (1/2), ENNReal.ofReal (smoothRemainder X t/t)) =
      2*diniMass X+(1/2:ℝ≥0∞) := by
  have he : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) (1/2)),
      ENNReal.ofReal (smoothRemainder X t/t) =
        2*ENNReal.ofReal (modulus X t/t^2)+1 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    have hpos : 0 < t := ht.1
    have hnon := div_nonneg (modulus_nonneg X t) (sq_nonneg t)
    have heq : smoothRemainder X t/t = 2*(modulus X t/t^2)+1 := by
      unfold smoothRemainder
      field_simp
    rw [heq,ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [lintegral_congr_ae he,lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ (by simp),lintegral_const,one_mul,diniMass,
    Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  congr 1
  norm_num [ENNReal.ofReal_div_of_pos]

/-- All clauses of the uniform weight lemma. The Dini identity is an equality
of extended nonnegative integrals, also valid for divergent Dini mass. -/
theorem paper_uniform_weight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hs : UniformSmooth X) {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    let Q := choppedLogWeight x y
    let ω := smoothRemainder X
    Q 0 = 0 ∧ (∀ t : ℝ, -Real.log 2 ≤ Q t ∧ Q t ≤ Real.log (1+|t|)) ∧
    (∃ a ∈ Icc (-1:ℝ) 1, ∀ s : ℝ, |s| ≤ 1/2 →
      |Q s-a*s| ≤ |s| *ω |s|) ∧
    MonotoneOn ω (Ioi (0:ℝ)) ∧ (∀ t ∈ Ioc (0:ℝ) (1/2), ω t ≤ 3) ∧
    Tendsto ω (𝓝[Ioi 0] 0) (𝓝 0) ∧
    ((∫⁻ t : ℝ in Ioc 0 (1/2), ENNReal.ofReal (ω t/t)) = 2*diniMass X+(1/2:ℝ≥0∞)) ∧
    (∀ (d : ℕ) (A : Form X d), admissible A →
      Weighted.admissible Q d (slicePoly A x y)) := by
  let Q := choppedLogWeight x y
  let W := fun t : ℝ => ‖x+t • y‖
  let ω := smoothRemainder X
  have hUp (t : ℝ) : W t ≤ 1+|t| := by
    simpa only [W,norm_smul,Real.norm_eq_abs,hx,hy,mul_one] using norm_add_le x (t • y)
  have hLow (t : ℝ) : 1-|t| ≤ W t := by
    have h := norm_sub_le (x+t • y) (t • y)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,hx,hy,mul_one] at h
    linarith
  have hQ0 : Q 0 = 0 := by norm_num [Q,choppedLogWeight,hx]
  refine ⟨hQ0,?_,?_,?_,?_,?_,smoothRemainder_integral X,?_⟩
  · intro t
    constructor
    · unfold choppedLogWeight
      rw [← Real.log_inv,show (2:ℝ)⁻¹ = 1/2 by norm_num]
      exact Real.log_le_log (by norm_num) (le_max_left _ _)
    · exact Real.log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))
        (max_le (by linarith [abs_nonneg t]) (hUp t))
  · obtain ⟨f,hf⟩ := norms_exists x
    have hf₁ : f x = 1 := hf.2.trans hx
    have ha : |f y| ≤ 1 := (abs_apply_le f hf.1 y).trans_eq hy
    refine ⟨f y,abs_le.mp ha,?_⟩
    intro s hsmall
    have hsmall' : (1/2:ℝ) ≤ W s := by linarith [hLow s]
    have hQ : Q s = Real.log (W s) := by unfold Q choppedLogWeight W; rw [max_eq_right hsmall']
    have hsupport (t : ℝ) : 1+f y*t ≤ W t := by
      have ha := (le_abs_self _).trans (abs_apply_le f hf.1 (x+t • y))
      simpa [hf₁,W,mul_comm] using ha
    have hρ : W s+W (-s)-2 ≤ 2*modulus X |s| := by
      have hB : BddAbove (insert 0 {v : ℝ | ∃ x y : X,
          ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ v = symmetricIncrement x y |s|}) := by
        use |s|
        intro a ha
        rcases mem_insert_iff.mp ha with rfl | ha
        · positivity
        · obtain ⟨v,w,hv,hw,rfl⟩ := ha
          exact symmetricIncrement_le hv hw (abs_nonneg _)
      have hle : symmetricIncrement x y |s| ≤ modulus X |s| :=
        le_csSup hB (mem_insert_of_mem _ ⟨x,y,hx,hy,rfl⟩)
      unfold symmetricIncrement at hle
      have h' : W s+W (-s) = ‖x+|s| • y‖+‖x-|s| • y‖ := by
        rcases le_or_gt 0 s with h | h
        · rw [abs_of_nonneg h]
          simp [W,sub_eq_add_neg,neg_smul]
        · rw [abs_of_neg h]
          simp [W,sub_eq_add_neg,neg_smul,add_comm]
      linarith only [hle,h']
    have hsqr : (W s-1)^2 ≤ |s|^2 :=
      by
        rw [sq_le_sq, abs_abs]
        exact abs_le.mpr ⟨by linarith [hLow s],by linarith [hUp s]⟩
    have hL := log_one_add_ge_quadratic (show W s-1 ∈ Icc (-1/2:ℝ) (1/2) from
      ⟨by linarith,by linarith [hUp s]⟩)
    rw [add_sub_cancel] at hL
    have hU := Real.log_le_sub_one_of_pos (by linarith : 0 < W s)
    change |Q s-f y*s| ≤ |s| *ω |s|
    rw [hQ]
    by_cases hzero : s = 0
    · simp [hzero,W,hx]
    have hω : |s| *ω |s| = 2*modulus X |s|+|s|^2 := by
      unfold ω smoothRemainder
      field_simp [abs_ne_zero.mpr hzero]
    rw [hω,abs_le]
    exact ⟨by linarith [hsupport s,modulus_nonneg X |s|],
      by linarith [hsupport (-s),sq_nonneg |s|]⟩
  · intro u hu v hv huv
    unfold smoothRemainder
    linarith [modulus_ratio_mono X hu huv]
  · intro t ht
    unfold smoothRemainder
    linarith [(div_le_one ht.1).mpr (modulus_le X ht.1.le),ht.2]
  · have h := (hs.const_mul 2).add (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[Ioi 0] (0:ℝ) ≤ 𝓝 0))
    simpa only [ω,smoothRemainder,mul_zero,add_zero] using h
  · intro d A hA
    refine ⟨slicePoly_degree A _ _,fun t => ?_⟩
    change |(slicePoly A x y).eval t| ≤ Real.exp ((d:ℝ)*Q t)
    rw [slicePoly_eval,Real.exp_nat_mul]
    unfold Q choppedLogWeight
    rw [Real.exp_log (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ _))]
    exact (hA _).trans (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)

end FHKL.MarkovV091
