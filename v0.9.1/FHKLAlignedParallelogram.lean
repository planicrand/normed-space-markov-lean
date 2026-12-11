import FHKLAlignedRootLimit
import FHKLWeightedLimits

open Set Filter Polynomial FHKL FHKL.Completion FHKL.NormMarkov
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2200000
namespace FHKL.MarkovV091

def affineAlign (u v : ℝ) : ℝ := if u = v then 1 else -1

@[simp] theorem affineAlign_abs (u v : ℝ) : |affineAlign u v| = 1 := by
  unfold affineAlign
  split <;> norm_num

theorem affineAlign_value {u v : ℝ} (h : |u| = |v|) : affineAlign u v*u = v := by
  rcases abs_eq_abs.mp h with he | he
  · simp [affineAlign,he]
  · by_cases h' : u = v
    · simp [affineAlign,h']
    · rw [affineAlign,if_neg h',he]; ring

def affinePairWeight (x u v a b t : ℝ) : ℝ :=
  Real.log (max |u+a*(t-x)| |v+b*(t-x)|)

def normalizedPairWeight (a b t : ℝ) : ℝ :=
  Real.log (max |1+a*t| |1+b*t|)

def affineComplexLine (x u a : ℝ) : ℂ[X] :=
  C (u:ℂ)+C (a:ℂ)*(Polynomial.X-C (x:ℂ))

@[simp] theorem affineComplexLine_eval (x u a : ℝ) (z : ℂ) :
    (affineComplexLine x u a).eval z = (u:ℂ)+(a:ℂ)*(z-(x:ℂ)) := by
  simp [affineComplexLine]

theorem affineComplexLine_degree (x u a : ℝ) : (affineComplexLine x u a).natDegree ≤ 1 := by
  have h : ((Polynomial.X:ℂ[X])-C (x:ℂ)).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Polynomial.natDegree_add_le ..).trans (by simp)
  exact (Polynomial.natDegree_add_le ..).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans h))

def alignedRootPolynomial (x u v a b : ℝ) (d : ℕ) : ℂ[X] :=
  ∏ j : Fin d, C ((1-roots d j)⁻¹)*
    (affineComplexLine x (affineAlign u v*u) (affineAlign u v*a) -
      C (roots d j)*affineComplexLine x v b)

theorem alignedRootPolynomial_eval (x u v a b : ℝ) (d : ℕ) (z : ℂ) :
    (alignedRootPolynomial x u v a b d).eval z =
      homogeneousRoot d
        (((affineAlign u v*u:ℝ):ℂ)+((affineAlign u v*a:ℝ):ℂ)*(z-(x:ℂ)))
        ((v:ℂ)+(b:ℂ)*(z-(x:ℂ))) := by
  unfold alignedRootPolynomial homogeneousRoot
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro j _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,affineComplexLine_eval]
  rw [div_eq_mul_inv,mul_comm]

theorem alignedRootPolynomial_degree (x u v a b : ℝ) (d : ℕ) :
    (alignedRootPolynomial x u v a b d).natDegree ≤ d := by
  unfold alignedRootPolynomial
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin d, (1:ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [sub_eq_add_neg]
      have hB : (-(C (roots d j)*affineComplexLine x v b)).natDegree ≤ 1 := by
        rw [Polynomial.natDegree_neg]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (affineComplexLine_degree _ _ _)
      exact (Polynomial.natDegree_add_le ..).trans (max_le (affineComplexLine_degree _ _ _) hB)
    _ ≤ d := by simp

theorem homogeneousRoot_scale (d : ℕ) (c z w : ℂ) :
    homogeneousRoot d (c*z) (c*w) = c^d*homogeneousRoot d z w := by
  unfold homogeneousRoot
  rw [show c^d = ∏ _j : Fin d, c by simp,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro j _
  ring

def normalizedAlignedProduct (x u v a b : ℝ) (d : ℕ) : ℂ[X] :=
  C (((|v|/v:ℝ):ℂ)^d)*alignedRootPolynomial x u v a b d

private theorem norm_affinePairWeight_pos {x u v a b t : ℝ} (_h : |u| = |v|)
    (hv : v ≠ 0) (hD : a*v-u*b ≠ 0) : 0 < max |u+a*(t-x)| |v+b*(t-x)| := by
  by_contra! hn
  have hu0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hn) (abs_nonneg _))
  have hv0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hn) (abs_nonneg _))
  have hzx := (mul_eq_zero.mp (show (a*v-u*b)*(t-x) = 0 by
      linear_combination v*hu0-u*hv0)).resolve_left hD
  rw [hzx,mul_zero,add_zero] at hv0
  exact hv hv0

theorem normalizedAlignedProduct_admissible {x u v a b : ℝ} (h : |u| = |v|)
    (hv : v ≠ 0) (hD : a*v-u*b ≠ 0) (d : ℕ) :
    (normalizedAlignedProduct x u v a b d).natDegree ≤ d ∧
      ∀ t : ℝ, ‖(normalizedAlignedProduct x u v a b d).eval (t:ℂ)‖ ≤
        Real.exp ((d:ℝ)*affinePairWeight x u v a b t) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (alignedRootPolynomial_degree _ _ _ _ _ _),?_⟩
  intro t
  have hnum : |(|v|/v)| = 1 := by
    rw [abs_div,abs_abs,div_self (abs_ne_zero.mpr hv)]
  unfold normalizedAlignedProduct
  rw [Polynomial.eval_mul,Polynomial.eval_C,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    hnum,one_pow,one_mul,alignedRootPolynomial_eval]
  have e₁ : ((affineAlign u v*u:ℝ):ℂ)+((affineAlign u v*a:ℝ):ℂ)*((t:ℂ)-(x:ℂ)) =
      ((affineAlign u v*u+affineAlign u v*a*(t-x):ℝ):ℂ) := by push_cast; ring
  have e₂ : (v:ℂ)+(b:ℂ)*((t:ℂ)-(x:ℂ)) = ((v+b*(t-x):ℝ):ℂ) := by push_cast; ring
  rw [e₁,e₂]
  refine (homogeneousRoot_bound d _ _).trans_eq ?_
  unfold affinePairWeight
  have he : affineAlign u v*u+affineAlign u v*a*(t-x) = affineAlign u v*(u+a*(t-x)) := by ring
  rw [he,abs_mul,affineAlign_abs,one_mul,Real.exp_nat_mul,
    Real.exp_log (norm_affinePairWeight_pos h hv hD)]

theorem normalizedAlignedProduct_scaled {x u v a b : ℝ} (h : |u| = |v|)
    (hv : v ≠ 0) (d : ℕ) (w : ℂ) :
    Weighted.scaledComplexWitness (affinePairWeight x u v a b) x
      (normalizedAlignedProduct x u v a b) d w =
        homogeneousRoot d
          (1+((affineAlign u v*a/v:ℝ):ℂ)*((epsScale d:ℂ)*w))
          (1+((b/v:ℝ):ℂ)*((epsScale d:ℂ)*w)) := by
  have hV : affinePairWeight x u v a b x = Real.log |v| := by
    simp [affinePairWeight,h]
  have hp : 0 < |v| := abs_pos.mpr hv
  have hS : (Weighted.degreeLog d)⁻¹ = epsScale d := rfl
  unfold Weighted.scaledComplexWitness normalizedAlignedProduct
  rw [hV,hS,Polynomial.eval_mul,Polynomial.eval_C,alignedRootPolynomial_eval,affineAlign_value h]
  have e₁ : (v:ℂ)+((affineAlign u v*a:ℝ):ℂ)*(((x:ℂ)+(epsScale d:ℂ)*w)-(x:ℂ)) =
      (v:ℂ)*(1+((affineAlign u v*a/v:ℝ):ℂ)*((epsScale d:ℂ)*w)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hv]
    ring
  have e₂ : (v:ℂ)+(b:ℂ)*(((x:ℂ)+(epsScale d:ℂ)*w)-(x:ℂ)) =
      (v:ℂ)*(1+((b/v:ℝ):ℂ)*((epsScale d:ℂ)*w)) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hv]
    ring
  rw [e₁,e₂,homogeneousRoot_scale,show -(d:ℝ)*Real.log |v| = -((d:ℝ)*Real.log |v|) by ring,
    Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp]
  have hc : (((|v|/v:ℝ):ℂ)^d)*(v:ℂ)^d = ((|v|^d:ℝ):ℂ) := by
    rw [← mul_pow,← Complex.ofReal_mul,div_mul_cancel₀ _ hv,Complex.ofReal_pow]
  rw [← mul_assoc (((|v|/v:ℝ):ℂ)^d) ((v:ℂ)^d),hc,← mul_assoc,
    ← Complex.ofReal_mul,inv_mul_cancel₀ (pow_ne_zero _ hp.ne'),Complex.ofReal_one,one_mul]

theorem normalizedAlignedProduct_limit {x u v a b : ℝ} (h : |u| = |v|) (hv : v ≠ 0) :
    diskConverges (Weighted.scaledComplexWitness (affinePairWeight x u v a b) x
      (normalizedAlignedProduct x u v a b))
      (fun w => Complex.exp (Complex.I*(((affineAlign u v*a/v-b/v:ℝ):ℂ)*w)/(Real.pi:ℂ))) := by
  let A := affineAlign u v*a/v
  let B := b/v
  let M := 1+|B|+|A-B|
  have hM : 0 < M := by dsimp [M]; positivity
  have hgap : |A-B| ≤ M := by dsimp [M]; linarith [abs_nonneg B]
  have hB : |B| ≤ M := by dsimp [M]; linarith [abs_nonneg (A-B)]
  have hL := moving_aligned_root_limit (fun _ => A) (fun _ => B) hM hgap
    (Eventually.of_forall fun _ => ⟨hB,hgap⟩) tendsto_const_nhds
  intro R hR ε hε
  obtain ⟨N,hN⟩ := hL R hR ε hε
  refine ⟨N,fun d hd w hw => ?_⟩
  rw [normalizedAlignedProduct_scaled h hv]
  exact hN d hd w hw


private theorem near_affine_positive (a : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+a*t := by
  have hc : Continuous (fun t : ℝ => 1+a*t) := by fun_prop
  exact hc.continuousAt.eventually (Ioi_mem_nhds (by norm_num : 0 < 1+a*(0:ℝ)))

private theorem log_affine_hasDerivAt (c : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1+c*t)) c 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul c).const_add 1).log (by norm_num)
  simpa using hd

theorem normalizedPair_slopes (a b : ℝ) :
    HasDerivWithinAt (normalizedPairWeight a b) (min a b) (Iio 0) 0 ∧
    HasDerivWithinAt (normalizedPairWeight a b) (max a b) (Ioi 0) 0 := by
  have hleft : ∀ᶠ t : ℝ in 𝓝[<] 0, normalizedPairWeight a b t = Real.log (1+min a b*t) := by
    filter_upwards [nhdsWithin_le_nhds (near_affine_positive a),
      nhdsWithin_le_nhds (near_affine_positive b),self_mem_nhdsWithin] with t ha hb ht
    have ht₀ : t < 0 := ht
    unfold normalizedPairWeight
    rw [abs_of_pos ha,abs_of_pos hb]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab,max_eq_left]
      exact add_le_add_left (mul_le_mul_of_nonpos_right hab ht₀.le) _
    · rw [min_eq_right hba,max_eq_right]
      exact add_le_add_left (mul_le_mul_of_nonpos_right hba ht₀.le) _
  have hright : ∀ᶠ t : ℝ in 𝓝[>] 0, normalizedPairWeight a b t = Real.log (1+max a b*t) := by
    filter_upwards [nhdsWithin_le_nhds (near_affine_positive a),
      nhdsWithin_le_nhds (near_affine_positive b),self_mem_nhdsWithin] with t ha hb ht
    have ht₀ : 0 < t := ht
    unfold normalizedPairWeight
    rw [abs_of_pos ha,abs_of_pos hb]
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab,max_eq_right]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hab ht₀.le) _
    · rw [max_eq_left hba,max_eq_left]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hba ht₀.le) _
  refine ⟨(log_affine_hasDerivAt (min a b)).hasDerivWithinAt.congr_of_eventuallyEq hleft ?_,
    (log_affine_hasDerivAt (max a b)).hasDerivWithinAt.congr_of_eventuallyEq hright ?_⟩ <;>
    simp [normalizedPairWeight]

theorem affinePairWeight_translate {x u v a b : ℝ} (h : |u| = |v|)
    (hv : v ≠ 0) (hD : a*v-u*b ≠ 0) (t : ℝ) :
    affinePairWeight x u v a b (x+t) =
      Real.log |v| + normalizedPairWeight (affineAlign u v*a/v) (b/v) t := by
  have hσ := affineAlign_abs u v
  have hp := norm_affinePairWeight_pos (x:=x) (t:=x+t) h hv hD
  have he₁ : |u+a*((x+t)-x)| = |v| *|1+(affineAlign u v*a/v)*t| := by
    have he : affineAlign u v*(u+a*((x+t)-x)) = v*(1+(affineAlign u v*a/v)*t) := by
      rw [mul_add,affineAlign_value h]
      field_simp [hv]
      ring
    have h' := congrArg abs he
    rw [abs_mul,hσ,one_mul,abs_mul] at h'
    exact h'
  have he₂ : |v+b*((x+t)-x)| = |v| *|1+(b/v)*t| := by
    rw [← abs_mul]
    congr 1
    field_simp [hv]
    ring
  unfold affinePairWeight at *
  rw [he₁,he₂,← mul_max_of_nonneg _ _ (abs_nonneg v)] at hp ⊢
  unfold normalizedPairWeight
  rw [Real.log_mul (abs_ne_zero.mpr hv)]
  exact ne_of_gt (pos_of_mul_pos_right hp (abs_nonneg v))

theorem affinePairSlope_jump {u v a b : ℝ} (h : |u| = |v|) (hv : v ≠ 0) :
    max (affineAlign u v*a/v) (b/v)-min (affineAlign u v*a/v) (b/v) =
      |a*v-u*b|/|v|^2 := by
  have hσ := affineAlign_value h
  have he : affineAlign u v*a/v-b/v = affineAlign u v*(a*v-u*b)/v^2 := by
    field_simp [hv]
    nlinarith only [mul_le_mul_of_nonneg_left (le_of_eq hσ) (abs_nonneg b),
      show (affineAlign u v*u)*b = v*b by rw [hσ]]
  rw [max_sub_min_eq_abs,abs_sub_comm,he,abs_div,abs_mul,affineAlign_abs,one_mul,abs_pow]

/-- Corrected general parallelogram statement: align at the center before
forming the root product. The signed local phase has modulus of slope κ/π. -/
theorem paper_parallelogram_aligned {x u v a b : ℝ}
    (h : |u| = |v|) (hv : v ≠ 0) (hD : a*v-u*b ≠ 0) :
    HasDerivWithinAt (fun t => affinePairWeight x u v a b (x+t))
      (min (affineAlign u v*a/v) (b/v)) (Iio 0) 0 ∧
    HasDerivWithinAt (fun t => affinePairWeight x u v a b (x+t))
      (max (affineAlign u v*a/v) (b/v)) (Ioi 0) 0 ∧
    max (affineAlign u v*a/v) (b/v)-min (affineAlign u v*a/v) (b/v) = |a*v-u*b|/|v|^2 ∧
    0 < |a*v-u*b|/|v|^2 ∧
    (∀ d, (normalizedAlignedProduct x u v a b d).natDegree ≤ d ∧
      ∀ t : ℝ, ‖(normalizedAlignedProduct x u v a b d).eval (t:ℂ)‖ ≤
        Real.exp ((d:ℝ)*affinePairWeight x u v a b t)) ∧
    diskConverges (Weighted.scaledComplexWitness (affinePairWeight x u v a b) x
      (normalizedAlignedProduct x u v a b))
      (fun w => Complex.exp (Complex.I*(((affineAlign u v*a/v-b/v:ℝ):ℂ)*w)/(Real.pi:ℂ))) := by
  obtain ⟨hL,hR⟩ := normalizedPair_slopes (affineAlign u v*a/v) (b/v)
  have he : (fun t => affinePairWeight x u v a b (x+t)) =
      fun t => Real.log |v|+normalizedPairWeight (affineAlign u v*a/v) (b/v) t :=
    funext (affinePairWeight_translate h hv hD)
  rw [he]
  exact ⟨hL.const_add _,hR.const_add _,affinePairSlope_jump h hv,
    div_pos (abs_pos.mpr hD) (pow_pos (abs_pos.mpr hv) _),
    normalizedAlignedProduct_admissible h hv hD,normalizedAlignedProduct_limit h hv⟩

end FHKL.MarkovV091
