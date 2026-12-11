import FHKLNormUpper
import MarkovCotangentTail
import MarkovSublinearSaddle

open Filter Polynomial Set Metric
open scoped Topology

noncomputable section

namespace FHKL.MarkovV09
open FHKL.NormMarkov FHKL.NormGeometry
open FHKL.Completion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The original two-sided affine envelope, at an arbitrary small radius and
with the sharp slope coefficient enlarged by any positive amount. -/
theorem normed_slice_small_circle (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {η : ℝ} (hη : 0 < η) :
    ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧
      ∀ {d : ℕ} {A : Form X d} {x y : X}, admissible A → ‖x‖ = 1 → ‖y‖ = 1 →
        ∀ {r : ℝ}, 0 < r → r ≤ τ → ∀ z ∈ sphere (0 : ℂ) r,
          ‖(complexify (slicePoly A x y)).eval z‖ ≤
            Real.exp ((d : ℝ) * (((2 * initialSlope X + η) / Real.pi) * r *
                Real.log r⁻¹ + C * r)) := by
  obtain ⟨R, hR, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (width_tendsto_twice_initialSlope X) η hη
  let δ := min (R/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδR : δ < R := (min_le_left _ _).trans_lt (by linarith)
  have hgap : width X δ ≤ 2 * initialSlope X + η := by
    have h := @hclose δ hδ (by simpa [Real.dist_eq,abs_of_pos hδ] using hδR)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  obtain ⟨C,τ,hC,hτ,henv⟩ := affine_polynomial_envelope hδ hδ1.le (R := 1) (by norm_num)
  refine ⟨C,min τ 1,hC,lt_min hτ (by norm_num),?_⟩
  intro d A x y hA hx hy r hr hrτ z hz
  obtain ⟨f,hf⟩ := norms_exists (x+δ • y)
  obtain ⟨g,hg⟩ := norms_exists (x-δ • y)
  have hf1 : |f y| ≤ 1 := by simpa [hy] using abs_apply_le f hf.1 y
  have hg1 : |g y| ≤ 1 := by simpa [hy] using abs_apply_le g hg.1 y
  have hz' : ‖z‖ = r := by simpa [mem_sphere,dist_zero_right] using hz
  let w := (r : ℂ)⁻¹ * z
  have hw : ‖w‖ ≤ 1 := by
    dsimp [w]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, hz',
      inv_mul_cancel₀ hr.ne']
  have hzw : (r : ℂ) * w = z := by
    dsimp [w]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),one_mul]
  have he := henv r hr (hrτ.trans (min_le_left _ _)) d (slicePoly A x y)
    (f y) (g y) (slicePoly_degree A x y) hf1 hg1 (slice_log_majorant hA hx hy hf hg hδ hδ1) w hw
  rw [hzw] at he
  refine he.trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  have hr1 : r ≤ 1 := hrτ.trans (min_le_right _ _)
  have hrl : 0 ≤ Real.log r⁻¹ :=
    Real.log_nonneg (by simpa using inv_anti₀ hr hr1)
  have hfrac : (f y - g y) / Real.pi ≤ (2 * initialSlope X + η) / Real.pi :=
    div_le_div_of_nonneg_right ((realized_le_width hx hy hf hg).trans hgap) Real.pi_pos.le
  have hnon : 0 ≤ (2 * initialSlope X + η) / Real.pi :=
    div_nonneg (by linarith [initialSlope_nonneg X]) Real.pi_pos.le
  apply mul_le_mul_of_nonneg_right _ hrl
  calc
    _ ≤ ((2 * initialSlope X + η) / Real.pi) * (r * |w.im|) :=
      mul_le_mul_of_nonneg_right hfrac (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hr.le ((Complex.abs_im_le_norm w).trans hw)) hnon

private theorem iterated_eval_complex (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => p.eval z) =
      fun z => (Polynomial.derivative^[k] p).eval z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext z
    exact Polynomial.deriv _

private theorem norm_complex_slice_deriv {d : ℕ} (A : Form X d) (x y : X) (k : ℕ) :
    ‖iteratedDeriv k (fun z : ℂ => (complexify (slicePoly A x y)).eval z) 0‖ =
      |directional k A x y| := by
  rw [iterated_eval_complex, directional_eq_eval, polyDeriv_eq_iterate, complexify,
    Polynomial.iterate_derivative_map]
  change ‖((Polynomial.derivative^[k] (slicePoly A x y)).map (algebraMap ℝ ℂ)).eval 0‖ = _
  rw [Polynomial.eval_zero_map]
  change ‖(((Polynomial.derivative^[k] (slicePoly A x y)).eval 0 : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- The upper half of the sublinear transition theorem for diverging orders.
All Markov constants and Poisson envelopes are those of the v0.7 project. -/
theorem eventually_normed_sublinear_upper_large_orders (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ → ℕ} (hkpos : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ d in atTop, K ≤ k d →
      (markovConstant X d (k d)) ^ ((k d : ℝ)⁻¹) /
          ((d : ℝ) * Real.log ((d : ℝ) / (k d : ℝ))) ≤
        2 * initialSlope X / Real.pi + ε := by
  let η := ε * Real.pi / 2
  let a := (2 * initialSlope X + η) / Real.pi
  have hη : 0 < η := by dsimp [η]; positivity
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (by linarith [initialSlope_nonneg X]) Real.pi_pos
  obtain ⟨C,τ,hC,hτ,henv⟩ := normed_slice_small_circle X hη
  have hlt : ∀ᶠ d in atTop, k d < d := by
    have h := (tendsto_order.mp hsub).2 1 zero_lt_one
    filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with d hd hd0
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd0
    exact_mod_cast (div_lt_one hp).mp hd
  have hrad := sublinearRadius_tendsto (A := a) hkpos hsub
  have hsmall := (tendsto_order.mp hrad).2 τ hτ
  have ha_eps : a < 2 * initialSlope X / Real.pi + ε := by
    dsimp [a,η]
    rw [add_div, show (ε * Real.pi / 2) / Real.pi = ε / 2 by field_simp [Real.pi_ne_zero]]
    linarith
  let Bfinal := 2 * initialSlope X / Real.pi + ε
  have hfinal : 0 < Bfinal := ha.trans ha_eps
  let q := Real.log (Bfinal / a)
  have hq : 0 < q := Real.log_pos ((one_lt_div ha).mpr ha_eps)
  let ℒ := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
  have hL : Tendsto ℒ atTop atTop := tendsto_sublinear_log hkpos hsub
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpart : Tendsto (fun j : ℕ => (1 + Real.log (j : ℝ)) / (j : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, one_div, zero_add, Function.comp_def] using
      tendsto_inverse_atTop_nhds_zero_nat.add (hlog.comp tendsto_natCast_atTop_atTop)
  have hAL : Tendsto (fun d => a * ℒ d) atTop atTop := hL.const_mul_atTop ha
  have hpart2 : Tendsto (fun d : ℕ => Real.log (a * ℒ d) / ℒ d) atTop (𝓝 0) := by
    have hm := (hlog.comp hAL).const_mul a
    simp only [mul_zero,Function.comp_def] at hm
    refine hm.congr fun j => ?_
    rw [← mul_div_assoc, mul_div_mul_left _ _ ha.ne']
  have hpart3 : Tendsto (fun d : ℕ => C / (a * ℒ d)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp hAL).const_mul C
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp hpart).2 (q/2) (by positivity))
  have hrest := (tendsto_order.mp (by simpa using hpart2.add hpart3 :
    Tendsto (fun d : ℕ => Real.log (a * ℒ d) / ℒ d + C / (a * ℒ d)) atTop (𝓝 0))).2
      (q/2) (by positivity)
  refine ⟨K,?_⟩
  filter_upwards [hkpos,hlt,hsmall,hrest] with d hkd hkd' hsmall' hrest' hbig
  have herror : sublinearUpperError d (k d) a C < q := by
    have hh := hK (k d) hbig
    dsimp only [sublinearUpperError,ℒ] at *
    linarith
  have hgood' : a * Real.exp (sublinearUpperError d (k d) a C) < Bfinal := by
    have hh := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr herror) ha
    dsimp [q] at hh
    rwa [Real.exp_log (div_pos hfinal ha), mul_div_cancel₀ _ ha.ne'] at hh
  let L := Real.log ((d : ℝ) / (k d : ℝ))
  let S := (d : ℝ) * L
  let E := sublinearUpperError d (k d) a C
  let r := sublinearRadius d (k d) a
  let B := a * S * Real.exp E
  have hkr : 0 < (k d : ℝ) := by exact_mod_cast hkd
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hkd.trans hkd'
  have hL : 0 < L := Real.log_pos ((one_lt_div hkr).mpr (by exact_mod_cast hkd'))
  have hS : 0 < S := mul_pos hdr hL
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : 0 < r := by unfold r sublinearRadius; positivity
  have hup (A : Form X d) (x y : X) (hA : admissible A) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      |directional (k d) A x y| ≤ B ^ (k d) := by
    have he := henv hA hx hy hr hsmall'.le
    have hder := norm_iteratedDeriv_le_sublinear_saddle hkd hkd' ha
      ((Polynomial.differentiable _) :
        Differentiable ℂ (fun z : ℂ => (complexify (slicePoly A x y)).eval z)) he
    rw [norm_complex_slice_deriv] at hder
    simpa only [B,S,L,E,mul_assoc] using hder
  have hb : ∀ v ∈ FHKL.NormMarkov.derivativeValues X d (k d), v ≤ B^(k d) := by
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact pow_nonneg hB _
    obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hv
    by_cases hx0 : x = 0
    · rw [hx0,directional_zero_center hkd',abs_zero]
      exact pow_nonneg hB _
    by_cases hy0 : y = 0
    · rw [hy0,directional_zero_direction hkd,abs_zero]
      exact pow_nonneg hB _
    obtain ⟨u,w,hu,hw,hm⟩ := normed_directional_comparison hkd'.le A hx hy hx0 hy0
    exact hm.trans (hup A u w hA hu hw)
  have hsup : markovConstant X d (k d) ≤ B^(k d) :=
    csSup_le (Set.insert_nonempty _ _) hb
  have h0 : 0 ≤ markovConstant X d (k d) :=
    le_csSup ⟨_,hb⟩ (Set.mem_insert _ _)
  have he := Real.rpow_le_rpow h0 hsup (inv_nonneg.mpr hkr.le)
  rw [← Real.rpow_natCast_mul hB, mul_inv_cancel₀ hkr.ne', Real.rpow_one] at he
  change (markovConstant X d (k d)) ^ ((k d : ℝ)⁻¹) / S ≤ _
  refine (div_le_div_of_nonneg_right he hS.le).trans ?_
  have hBS : B / S = a * Real.exp E := by
    dsimp [B]
    field_simp [hS.ne']
  rw [hBS]
  exact hgood'.le


/-- The upper half restricted to a diverging sequence, as a special case of the
uniform large-order assertion. -/
theorem eventually_normed_sublinear_upper (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop,
      (markovConstant X d (k d)) ^ ((k d : ℝ)⁻¹) /
          ((d : ℝ) * Real.log ((d : ℝ) / (k d : ℝ))) ≤
        2 * initialSlope X / Real.pi + ε := by
  obtain ⟨K,hK⟩ := eventually_normed_sublinear_upper_large_orders X
    (hk.eventually (eventually_gt_atTop (0 : ℕ))) hsub hε
  filter_upwards [hK,hk.eventually (eventually_ge_atTop K)] with d hd hd'
  exact hd hd'

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.normed_slice_small_circle
#print axioms FHKL.MarkovV09.eventually_normed_sublinear_upper_large_orders

