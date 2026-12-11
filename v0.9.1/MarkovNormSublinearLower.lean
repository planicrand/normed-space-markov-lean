import FHKLNormUpper
import MarkovCotangentWitness

open Polynomial Filter
open scoped Topology BigOperators Nat ComplexConjugate

noncomputable section

namespace FHKL.MarkovV09
open FHKL.NormMarkov FHKL.NormGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem root_gap_ne_zero {d j : ℕ} (hj : j < d) :
    1 - FHKL.RootWitness.zeta d ^ (j + 1) ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm ((FHKL.RootWitness.zeta_primitive d).pow_ne_one_of_pos_of_lt
    (by omega) (by omega)))

private theorem root_gap_formula {d j : ℕ} (hj : j < d) :
    (1 - FHKL.RootWitness.zeta d ^ (j + 1))⁻¹ =
      (1 / 2 : ℂ) + Complex.I * ((cotWeight d j / 2 : ℝ) : ℂ) := by
  let θ : ℝ := Real.pi * ((j : ℝ) + 1) / (2 * (d : ℝ) + 1)
  let ζ := FHKL.RootWitness.zeta d ^ (j + 1)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθπ : θ < Real.pi := by
    dsimp [θ]
    have h : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hz : ζ = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp [ζ]
    rw [FHKL.RootWitness.zeta, ← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring
  have hRe : ζ.re = Real.cos (2 * θ) := by rw [hz, Complex.exp_ofReal_mul_I_re]
  have hIm : ζ.im = Real.sin (2 * θ) := by rw [hz, Complex.exp_ofReal_mul_I_im]
  have hn : ‖ζ‖ = 1 := by rw [hz, Complex.norm_exp_ofReal_mul_I]
  have hnorm : Complex.normSq (1 - ζ) = 4 * (Real.sin θ)^2 := by
    have hnorm' := Complex.norm_sub_one_sq_eq_of_norm_one hn
    rw [Complex.normSq_eq_norm_sq, norm_sub_rev, hnorm', hRe, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  change (1 - ζ)⁻¹ = _
  apply Complex.ext
  · rw [Complex.inv_re, Complex.sub_re, Complex.one_re, hRe, hnorm, Real.cos_two_mul]
    simp
    field_simp [hs.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · rw [Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg, hIm,
      Real.sin_two_mul, hnorm]
    rw [Complex.add_im, Complex.mul_im]
    norm_num
    change _ = Real.cot θ / 2
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hs.ne']
    ring

private def affineLiftPolynomial (d : ℕ) (a b : ℝ) : Polynomial ℂ :=
  ∏ j ∈ Finset.range d,
    (1 + C (((((a+b)/2 : ℝ)) : ℂ) +
      Complex.I * ((((a-b)/2 * cotWeight d j : ℝ)) : ℂ)) * Polynomial.X)

private theorem normalized_root_factor {d j : ℕ} (hj : j < d) (r a b t : ℝ) :
    ((((r*(1+a*t) : ℝ)) : ℂ) - FHKL.RootWitness.zeta d ^ (j+1) *
      (((r*(1+b*t) : ℝ)) : ℂ)) / (1-FHKL.RootWitness.zeta d ^ (j+1)) =
      (r : ℂ) * (1 + (((((a+b)/2 : ℝ)) : ℂ) +
        Complex.I * ((((a-b)/2 * cotWeight d j : ℝ)) : ℂ)) * (t : ℂ)) := by
  let ζ := FHKL.RootWitness.zeta d ^ (j+1)
  change ((((r*(1+a*t) : ℝ)) : ℂ) - ζ * (((r*(1+b*t) : ℝ)) : ℂ)) / (1-ζ) = _
  have hn : 1-ζ ≠ 0 := root_gap_ne_zero hj
  calc
   _ = (r : ℂ) * (1 + ((b : ℂ) + ((a-b : ℝ) : ℂ) * (1-ζ)⁻¹) * (t : ℂ)) := by
      push_cast
      field_simp [hn]
      ring
   _ = _ := by
      dsimp [ζ]
      rw [root_gap_formula hj]
      push_cast
      ring

private theorem affine_root_product (d : ℕ) (r a b t : ℝ) :
    homogeneousRoot d ((r*(1+a*t) : ℝ) : ℂ) ((r*(1+b*t) : ℝ) : ℂ) =
      ((r^d : ℝ) : ℂ) * (affineLiftPolynomial d a b).eval (t : ℂ) := by
  classical
  unfold homogeneousRoot affineLiftPolynomial FHKL.NormMarkov.roots
  let f : ℕ → ℂ := fun j => 
    ((((r*(1+a*t) : ℝ)) : ℂ) - FHKL.RootWitness.zeta d ^ (j+1) *
      (((r*(1+b*t) : ℝ)) : ℂ)) / (1-FHKL.RootWitness.zeta d ^ (j+1))
  change (∏ j : Fin d, f j.val) = _
  rw [Fin.prod_univ_eq_prod_range f d, Polynomial.eval_prod,
    ← show (∏ _ ∈ Finset.range d, (r : ℂ)) = ((r^d : ℝ) : ℂ) from by simp,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  dsimp [f]
  rw [normalized_root_factor (Finset.mem_range.mp hj)]
  simp

private theorem exists_phase_re (z : ℂ) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧ (c*z).re = ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    exact ⟨0,by simp,by simp⟩
  have hpos := norm_pos_iff.mpr hz
  refine ⟨conj z / (‖z‖ : ℂ),?_,?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self hpos.ne']
  · rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp [hpos.ne']

private theorem imPoly_iterate_derivative (p : Polynomial ℂ) (k : ℕ) :
    Polynomial.derivative^[k] (FHKL.RootWitness.imPoly p) =
      FHKL.RootWitness.imPoly (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      FHKL.RootWitness.imPoly_derivative]

/-- A fully realized normed-space witness, not just a coefficient inequality.
The contractive plane lift supplied by the v0.7 construction is the only mapping data. -/
theorem normed_moving_tail_witness {d k : ℕ} (hk : k ≤ d)
    {T : X →L[ℝ] ℝ × ℝ} (hTnorm : ∀ x, ‖T x‖ ≤ ‖x‖)
    {x y : X} {r a b : ℝ} (hr : 0 ≤ r) (hg : 0 ≤ a-b)
    (hT : ∀ t : ℝ, T (x+t • y) = (r*(1+a*t),r*(1+b*t)))
    (hAvail : 0 ≤ cotTailAvailable k d) :
    ∃ A : Form X d, admissible A ∧
      r^d * (((a-b)/2) * cotTailAvailable k d)^k ≤ |directional k A x y| := by
  let p := affineLiftPolynomial d a b
  let z := (Polynomial.derivative^[k] p).eval 0
  obtain ⟨c,hc,he⟩ := exists_phase_re z
  refine ⟨pullback T (rootProductForm c (FHKL.NormMarkov.roots d)),
    pullback_admissible T hTnorm (roots_admissible d hc),?_⟩
  let q := FHKL.RootWitness.imPoly (C (Complex.I * c) * (C ((r^d : ℝ) : ℂ) * p))
  have hq : ∀ t : ℝ, q.eval t =
      diagonal (pullback T (rootProductForm c (FHKL.NormMarkov.roots d))) (x+t • y) := by
    intro t
    rw [pullback_rootProduct_slice _ _ _ _ _ _ _ _ hT]
    change q.eval t = (c * homogeneousRoot d ((r*(1+a*t) : ℝ) : ℂ)
      ((r*(1+b*t) : ℝ) : ℂ)).re
    rw [affine_root_product]
    dsimp [q]
    simp only [FHKL.RootWitness.imPoly_eval, Polynomial.eval_mul, Polynomial.eval_C]
    rw [show Complex.I * c * (((r^d : ℝ) : ℂ) * p.eval (t : ℂ)) =
      Complex.I * (c * (((r^d : ℝ) : ℂ) * p.eval (t : ℂ))) by ring, Complex.I_mul_im]
    rfl
  have hcoef : ‖z‖ = (k ! : ℝ) * ‖p.coeff k‖ := by
    dsimp [z]
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  have hb := cotangent_affine_coeff_lower hk ((a+b)/2) (a-b) hg hAvail
  have hgoal : directional k (pullback T (rootProductForm c (FHKL.NormMarkov.roots d))) x y =
      r^d * ‖z‖ := by
    unfold directional
    simp_rw [← hq, FHKL.NormMarkov.iteratedDeriv_eval_eq, polyDeriv_eq_iterate]
    dsimp [q]
    rw [imPoly_iterate_derivative, Polynomial.iterate_derivative_C_mul,
      Polynomial.iterate_derivative_C_mul, FHKL.RootWitness.imPoly_eval, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, Complex.ofReal_zero]
    change (Complex.I * c * (((r^d : ℝ) : ℂ) * z)).im = _
    rw [show Complex.I * c * (((r^d : ℝ) : ℂ) * z) =
      Complex.I * ((((r^d : ℝ) : ℂ)) * (c*z)) by ring, Complex.I_mul_im,
      Complex.re_ofReal_mul, he]
  rw [hgoal, abs_of_nonneg (by positivity), hcoef]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg hr _)

/-- The lower half of the full sublinear transition theorem, valid for every
eventually positive sequence of orders k=o(d), whether or not it diverges. -/
theorem eventually_normed_sublinear_lower (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ → ℕ} (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop,
      2 * initialSlope X / Real.pi - ε ≤
        (markovConstant X d (k d)) ^ ((k d : ℝ)⁻¹) /
          ((d : ℝ) * Real.log ((d : ℝ) / (k d : ℝ))) := by
  let L := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
  let S := fun d : ℕ => (d : ℝ) * L d
  have hLp : ∀ᶠ d in atTop, 0 < L d :=
    (tendsto_sublinear_log hk hsub).eventually (eventually_gt_atTop (0 : ℝ))
  have hS : ∀ᶠ d in atTop, 0 < S d := by
    filter_upwards [hLp,eventually_gt_atTop (0 : ℕ)] with d hL hd
    exact mul_pos (by exact_mod_cast hd) hL
  have hlt : ∀ᶠ d in atTop, k d ≤ d := by
    have h := (tendsto_order.mp hsub).2 1 zero_lt_one
    filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with d hd hd0
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd0
    have h' : (k d : ℝ) < (d : ℝ) := (div_lt_one hp).mp hd
    exact (show k d < d by exact_mod_cast h').le
  have hmarkov_nonneg (d : ℕ) : 0 ≤ markovConstant X d (k d) :=
    le_csSup (bounded_derivativeValues X d (k d)) (Set.mem_insert _ _)
  by_cases hp : 0 < initialSlope X
  · obtain ⟨x,y,T,a,b,hlift,hgap⟩ := moving_lifts (X := X) hp
    let r := fun d : ℕ => 1 - 2 * liftDelta d
    let g := fun d : ℕ => (a d - b d) / 2
    let W := fun d : ℕ => g d * cotTailAvailable (k d) d
    have hδ := (tendsto_order.mp liftDelta_lim).2 (1/2) (by norm_num)
    have hposgap := (tendsto_order.mp hgap).1 0 (by positivity)
    have hTail := cotTailAvailable_tendsto hk hlt hsub
    have hTailPos := (tendsto_order.mp hTail).1 0 (show 0 < 2 / Real.pi by positivity)
    have hlim : Tendsto (fun d : ℕ => r d ^ d * g d * (cotTailAvailable (k d) d / S d))
        atTop (𝓝 (2 * initialSlope X / Real.pi)) := by
      have hlim' := (liftScale_pow_lim.mul (hgap.div_const 2)).mul hTail
      have heq : (1 : ℝ) * ((2 * initialSlope X) / 2) * (2 / Real.pi) =
          2 * initialSlope X / Real.pi := by ring
      rw [heq] at hlim'
      exact hlim'
    have hlow := (tendsto_order.mp hlim).1 _ (sub_lt_self _ hε)
    filter_upwards [hk,hS,hlt,hlift,hδ,hposgap,hTailPos,hlow]
      with d hkd hSd hkd' hTd hd hg0 htail hbelow
    obtain ⟨hx,hy,hT,hline,_,_⟩ := hTd
    have hr : 0 ≤ r d := by dsimp [r]; linarith
    have hr1 : r d ≤ 1 := by dsimp [r]; linarith [liftDelta_pos d]
    have hrd0 : 0 ≤ r d ^ d := pow_nonneg hr _
    have hrd1 : r d ^ d ≤ 1 := pow_le_one₀ hr hr1
    have hA : 0 ≤ cotTailAvailable (k d) d :=
      ((div_pos_iff_of_pos_right hSd).mp htail).le
    have hW : 0 ≤ W d := mul_nonneg (by dsimp [g]; positivity) hA
    obtain ⟨A,hA0,hB⟩ := normed_moving_tail_witness hkd' hT hr hg0.le hline hA
    have hm : |directional (k d) A (x d) (y d)| ≤ markovConstant X d (k d) :=
      le_csSup (bounded_derivativeValues X d (k d))
        (Set.mem_insert_of_mem _ ⟨A,x d,y d,hA0,hx.le,hy.le,rfl⟩)
    have hh : (r d ^ d * W d) ^ k d ≤ markovConstant X d (k d) := by
      rw [mul_pow]
      refine (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hW _)).trans (hB.trans hm)
      calc
        _ ≤ (r d ^ d) ^ (1 : ℕ) := pow_le_pow_of_le_one hrd0 hrd1 hkd
        _ = _ := pow_one _
    have hkr : 0 < (k d : ℝ) := by exact_mod_cast hkd
    have hlower := Real.rpow_le_rpow (pow_nonneg (mul_nonneg hrd0 hW) _) hh
      (inv_nonneg.mpr hkr.le)
    rw [← Real.rpow_natCast_mul (mul_nonneg hrd0 hW), mul_inv_cancel₀ hkr.ne',
      Real.rpow_one] at hlower
    refine hbelow.le.trans ?_
    change _ ≤ (markovConstant X d (k d)) ^ ((k d : ℝ)⁻¹) / S d
    rw [← mul_div_assoc, mul_assoc]
    change r d ^ d * W d / S d ≤ _
    exact div_le_div_of_nonneg_right hlower hSd.le
  · have hzero : initialSlope X = 0 := le_antisymm (le_of_not_gt hp) (initialSlope_nonneg X)
    filter_upwards [hS] with d hSd
    have h0 := div_nonneg (Real.rpow_nonneg (hmarkov_nonneg d) ((k d : ℝ)⁻¹)) hSd.le
    exact (show 2 * initialSlope X / Real.pi - ε ≤ 0 by simp [hzero,hε.le]).trans h0

/-- Cotangent spectral factor for the Harris weight, with negative imaginary slopes. -/
def harrisSpectralFactor (d : ℕ) : ℂ[X] := affineLiftPolynomial d (-1) 1

theorem harrisSpectralFactor_eq_prod (d : ℕ) :
    harrisSpectralFactor d =
      ∏ j ∈ Finset.range d, (1 + C (-Complex.I * (cotWeight d j : ℂ)) * Polynomial.X) := by
  unfold harrisSpectralFactor affineLiftPolynomial
  norm_num

theorem harrisSpectralFactor_eval_root (d : ℕ) (t : ℝ) :
    (harrisSpectralFactor d).eval (t:ℂ) =
      homogeneousRoot d ((1-t : ℝ):ℂ) ((1+t : ℝ):ℂ) := by
  simpa [harrisSpectralFactor] using (affine_root_product d 1 (-1) 1 t).symm

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.normed_moving_tail_witness

#print axioms FHKL.MarkovV09.eventually_normed_sublinear_lower

