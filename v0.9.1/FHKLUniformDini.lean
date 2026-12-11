import FHKLUniformScaleExact
import FHKLNormUpper
import FHKLInactiveCorner

open Set MeasureTheory Filter Polynomial FHKL FHKL.Completion
open scoped Topology ENNReal ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091
open FHKL.NormGeometry FHKL.NormMarkov

def diniConstant (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  smoothOuterConstant+8+(8/Real.pi)*(2*(diniMass X).toReal+1/2)

theorem smoothRemainder_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : ℝ} (ht : 0 < t) : 0 ≤ smoothRemainder X t :=
  add_nonneg (mul_nonneg (by norm_num) (div_nonneg (modulus_nonneg X t) ht.le)) ht.le

theorem diniConstant_ge_eight (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    8 ≤ diniConstant X := by
  unfold diniConstant
  linarith [smoothOuterConstant_nonneg,show 0 ≤ (8/Real.pi)*(2*(diniMass X).toReal+1/2) by positivity]

theorem smoothRemainder_truncIntegral_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hD : diniMass X < ⊤) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2) :
    (∫ t in l..(1/2), smoothRemainder X t/t) ≤ 2*(diniMass X).toReal+1/2 := by
  let g (t : ℝ) := smoothRemainder X t/t
  have hf : 2*diniMass X+1/2 < ⊤ := by
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hD,by norm_num⟩
  have hS : (∫⁻ t in Ioc l (1/2), ENNReal.ofReal (g t)) ≤ 2*diniMass X+1/2 := by
    rw [← smoothRemainder_integral X]
    exact lintegral_mono_set (Ioc_subset_Ioc_left hl.le)
  have hInt : IntervalIntegrable g volume l (1/2) := by
    have hmono : MonotoneOn (smoothRemainder X) (uIcc l (1/2)) := by
      rw [uIcc_of_le hl']
      intro s hs t ht hst
      have hsp := hl.trans_le hs.1
      unfold smoothRemainder
      linarith only [modulus_ratio_mono X hsp hst,hst]
    have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (uIcc l (1/2)) := by
      rw [uIcc_of_le hl']
      exact continuousOn_id.inv₀ (fun x hx => (hl.trans_le hx.1).ne')
    simpa only [g,div_eq_mul_inv] using hmono.intervalIntegrable.mul_continuousOn hInv
  rw [intervalIntegral.integral_of_le hl']
  change (∫ t in Ioc l (1/2), g t) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact div_nonneg (smoothRemainder_nonneg X (hl.trans ht.1)) (hl.trans ht.1).le)
    hInt.1.aestronglyMeasurable]
  have hh := ENNReal.toReal_mono hf.ne hS
  rw [ENNReal.toReal_add (ENNReal.mul_lt_top (by norm_num) hD).ne (by norm_num),
    ENNReal.toReal_mul] at hh
  norm_num at hh ⊢
  exact hh

theorem complexify_eval_ofReal' (p : ℝ[X]) (t : ℝ) :
    (complexify p).eval (t:ℂ) = ((p.eval t : ℝ):ℂ) := by
  unfold complexify
  rw [Polynomial.eval_map]
  change p.eval₂ Complex.ofRealHom (Complex.ofRealHom t) = _
  rw [Polynomial.eval₂_at_apply]
  rfl

theorem norm_iteratedDeriv_complexify (p : ℝ[X]) (k : ℕ) :
    ‖iteratedDeriv k (fun z : ℂ => (complexify p).eval z) 0‖ = |(polyDeriv k p).eval 0| := by
  rw [Weighted.iteratedDeriv_eval_complex]
  change ‖((Polynomial.derivative^[k]) (complexify p)).eval 0‖ = _
  unfold complexify
  rw [Polynomial.iterate_derivative_map,← polyDeriv_eq_iterate]
  change ‖(complexify (polyDeriv k p)).eval ((0:ℝ):ℂ)‖ = _
  rw [complexify_eval_ofReal',Complex.norm_real,Real.norm_eq_abs]

theorem dini_unit_slice_circle {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hs : UniformSmooth X) (hD : diniMass X < ⊤)
    {d : ℕ} (hd : 8 ≤ d) {A : Form X d} (hA : admissible A)
    {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {z : ℂ} (hz : ‖z‖ ≤ 1/(d:ℝ)) :
    ‖(complexify (slicePoly A x y)).eval z‖ ≤ Real.exp (diniConstant X) := by
  let p := slicePoly A x y
  let Q := choppedLogWeight x y
  let ω := smoothRemainder X
  let r : ℝ := 1/(d:ℝ)
  have hdR : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hdP : 0 < (d:ℝ) := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r ≤ 1/8 := by
    dsimp [r]
    exact one_div_le_one_div_of_le (by norm_num) hdR
  obtain ⟨hQ0,hQ,⟨a,ha,hrm⟩,hω,hωb,_,_,hP⟩ := paper_uniform_weight hs hx hy
  have hH := choppedLogWeight_poissonH1 hs hx hy
  have hp' : ∀ t : ℝ, ‖(complexify p).eval (t:ℂ)‖ ≤ Real.exp ((d:ℝ)*Q t) := by
    intro t
    rw [complexify_eval_ofReal',Complex.norm_real,Real.norm_eq_abs]
    exact (hP d A hA).2 t
  have hC (w : ℂ) (hw : ‖w‖ ≤ r) (hwi : 0 < w.im) :
      ‖(complexify p).eval w‖ ≤ Real.exp (diniConstant X) := by
    have h := paper_general_poisson_majorant hH (Polynomial.natDegree_map_le.trans
      (slicePoly_degree A x y)) hp' w hwi
    have hIm := (Complex.im_le_norm w).trans hw
    have hRe := (Complex.abs_re_le_norm w).trans hw
    have hΦ := uniform_scale_at_rect hH.1 hQ (abs_le.mpr ha) hω hrm hwi hIm hRe hr'
    have h2r : 2*r ≤ 1/2 := by linarith
    have hW : ω (2*r) ≤ 3 := hωb _ ⟨by positivity,h2r⟩
    have hD' := smoothRemainder_truncIntegral_le hD (show 0 < 2*r by positivity) h2r
    have hB : 0 ≤ 8*r/Real.pi := by positivity
    have he : (d:ℝ)*r = 1 := by dsimp [r]; field_simp [hdP.ne']
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hI : generalPoisson Q w.re w.im ≤ r*(smoothOuterConstant+2)+2*r*3+
        (8*r/Real.pi)*(2*(diniMass X).toReal+1/2) :=
      (le_abs_self _).trans (hΦ.trans (add_le_add (add_le_add_left
        (mul_le_mul_of_nonneg_left hW (by positivity)) _) (mul_le_mul_of_nonneg_left hD' hB)))
    refine (mul_le_mul_of_nonneg_left hI hdP.le).trans_eq ?_
    unfold diniConstant
    linear_combination (smoothOuterConstant+8+(8/Real.pi)*(2*(diniMass X).toReal+1/2))*he
  rcases lt_trichotomy z.im 0 with hm | h0 | hp
  · have h := hC (conj z) (by simpa only [Complex.norm_conj] using hz)
        (by simp [hm])
    simpa only [complexify_eval_conj,Complex.norm_conj] using h
  · have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [h0]
    have habs : |z.re| ≤ r := (Complex.abs_re_le_norm z).trans hz
    rw [he]
    refine (hp' _).trans (Real.exp_le_exp.mpr ?_)
    have hQ' : Q z.re ≤ |z.re| := (hQ z.re).2.trans (by
      have h := Real.log_le_sub_one_of_pos (show 0 < 1+|z.re| by positivity)
      linarith)
    have hmul : (d:ℝ)*r = 1 := by dsimp [r]; field_simp [hdP.ne']
    have h := mul_le_mul_of_nonneg_left (hQ'.trans habs) hdP.le
    rw [hmul] at h
    exact h.trans ((by norm_num : (1:ℝ) ≤ 8).trans (diniConstant_ge_eight X))
  · exact hC z hz hp


theorem normed_dini_finite {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hs : UniformSmooth X) (hD : diniMass X < ⊤)
    (d k : ℕ) (hd : 8 ≤ d) (hk : 1 ≤ k) :
    markovConstant X d k ≤ (k.factorial:ℝ)*Real.exp (diniConstant X)*(d:ℝ)^k := by
  let B := (k.factorial:ℝ)*Real.exp (diniConstant X)*(d:ℝ)^k
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdR : (8:ℝ) ≤ d := by exact_mod_cast hd
  have hdP : 0 < (d:ℝ) := by linarith
  have hUnit (A : Form X d) (hA : admissible A) {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      |directional k A x y| ≤ B := by
    let p := slicePoly A x y
    let q := complexify p
    have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) (1/(d:ℝ))) : ‖q.eval z‖ ≤ Real.exp (diniConstant X) :=
      dini_unit_slice_circle hs hD hd hA hx hy (by
        have hh : ‖z‖ = 1/(d:ℝ) := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
        exact hh.le)
    have h := FHKL.MarkovV09.norm_iteratedDeriv_le_circle (one_div_pos.mpr hdP)
      q.differentiable hcircle k
    rw [directional_eq_eval,← norm_iteratedDeriv_complexify]
    refine h.trans_eq ?_
    simp [B,div_inv_eq_mul, mul_comm, mul_left_comm]
  change sSup (FHKL.NormMarkov.derivativeValues X d k) ≤ B
  apply csSup_le (Set.insert_nonempty _ _)
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact hB
  obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hv
  by_cases hK : d < k
  · rw [directional_eq_eval,polyDeriv_eq_iterate,Polynomial.iterate_derivative_eq_zero
      ((slicePoly_degree A x y).trans_lt hK)]
    simpa using hB
  by_cases hy₀ : y = 0
  · simpa [hy₀,directional_zero_direction (show 0 < k by omega)] using hB
  by_cases hx₀ : x = 0
  · subst x
    rcases lt_or_eq_of_le (le_of_not_gt hK) with hkd | heq
    · rw [directional_zero_center hkd,abs_zero]
      exact hB
    · subst k
      have he : slicePoly A 0 y = C (diagonal A y) * Polynomial.X^d := by
        apply Polynomial.funext
        intro t
        rw [slicePoly_eval,zero_add,diagonal_smul,Polynomial.eval_mul,Polynomial.eval_C,
          Polynomial.eval_pow,Polynomial.eval_X,mul_comm]
      rw [directional_eq_eval,he,polyDeriv_C_mul,polyDeriv_eq_iterate,
        Polynomial.iterate_derivative_X_pow_eq_C_mul,Polynomial.eval_mul,Polynomial.eval_mul,
        Polynomial.eval_pow,Polynomial.eval_X,Nat.sub_self,pow_zero,mul_one,Polynomial.eval_C,
        Nat.descFactorial_self,Polynomial.eval_C,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d.factorial)]
      have hA' := (hA y).trans (pow_le_one₀ (norm_nonneg y) hy)
      have hE : 1 ≤ Real.exp (diniConstant X) :=
        Real.one_le_exp_iff.mpr ((by norm_num : (0:ℝ) ≤ 8).trans (diniConstant_ge_eight X))
      have hd1 : 1 ≤ (d:ℝ)^d := one_le_pow₀ (by linarith)
      calc
        _ ≤ (d.factorial:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg (α:=ℝ) d.factorial)]
        _ ≤ _ := by
          have he : 1 ≤ Real.exp (diniConstant X)*(d:ℝ)^d := by
            simpa only [one_mul] using mul_le_mul hE hd1 zero_le_one (by positivity)
          simpa only [B,mul_one,mul_assoc] using
            mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d.factorial)
  obtain ⟨u,w,hu,hw,h⟩ := normed_directional_comparison (le_of_not_gt hK) A hx hy hx₀ hy₀
  exact h.trans (hUnit A hA hu hw)

/-- Both uniform-smoothness clauses with the explicit Dini constant. -/
theorem paper_uniformly_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hs : UniformSmooth X) :
    (∀ k ≥ 1, Tendsto (fun d : ℕ => markovConstant X d k / (FHKL.scale d)^k) atTop (𝓝 0)) ∧
    (diniMass X < ⊤ → ∀ d k : ℕ, 8 ≤ d → 1 ≤ k →
      markovConstant X d k ≤ (k.factorial:ℝ)*Real.exp (diniConstant X)*(d:ℝ)^k) :=
  ⟨fun k hk => (markov_vanishes_iff_uniformSmooth X k (by omega)).2 hs,
    fun hD d k hd hk => normed_dini_finite hs hD d k hd hk⟩

end FHKL.MarkovV091
