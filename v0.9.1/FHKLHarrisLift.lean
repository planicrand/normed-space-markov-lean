import FHKLNormUpper
import MarkovNormSublinearLimit

open Filter Polynomial Finset
open scoped Topology BigOperators

noncomputable section
namespace FHKL.MarkovV091.Harris
open FHKL.NormMarkov FHKL.NormGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real scalar polynomial homogenized using fixed linear coordinates. -/
def scalarLift (d : ℕ) (p : ℝ[X]) (u v : E →L[ℝ] ℝ) : Form E d :=
  ∑ j ∈ Finset.range (d+1), p.coeff j •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℝ).compContinuousLinearMap
      (fun i : Fin d => if i.val < j then v else u)

theorem scalarLift_diag (d : ℕ) (p : ℝ[X]) (u v : E →L[ℝ] ℝ) (z : E) :
    diagonal (scalarLift d p u v) z =
      ∑ j ∈ Finset.range (d+1), p.coeff j * (v z)^j * (u z)^(d-j) := by
  classical
  unfold scalarLift diagonal
  simp only [ContinuousMultilinearMap.sum_apply, ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  let q : Fin d → Prop := fun i => i.val < j
  have hcard : ((Finset.univ : Finset (Fin d)).filter q).card = j := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_fin_lt_of_le hjd
  have hcomp : ((Finset.univ : Finset (Fin d)).filter (fun i => ¬ q i)).card = d-j := by
    have h := Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin d))) q
    rw [hcard, Finset.card_univ, Fintype.card_fin] at h
    omega
  rw [show (fun i : Fin d => (if ↑i < j then v else u) z) =
    (fun i : Fin d => if q i then v z else u z) from by funext i; split <;> rfl]
  rw [Finset.prod_ite (p := q) (fun _ => v z) (fun _ => u z),
    Finset.prod_const, Finset.prod_const, hcard, hcomp, mul_assoc]

theorem scalarLift_diag_div {d : ℕ} {p : ℝ[X]} (u v : E →L[ℝ] ℝ) (z : E)
    (hp : p.natDegree ≤ d) (hu : u z ≠ 0) :
    diagonal (scalarLift d p u v) z = (u z)^d * p.eval (v z / u z) := by
  rw [scalarLift_diag, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hDj : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : (u z)^d = (u z)^j * (u z)^(d-j) := by
    rw [← pow_add, Nat.add_sub_of_le hDj]
  rw [div_pow, hpow]
  field_simp [pow_ne_zero _ hu]

theorem scalarLift_bound_nonzero {d : ℕ} {p : ℝ[X]} (hp : FHKL.HarrisAdmissible d p)
    (u v : E →L[ℝ] ℝ) (z : E) (hu : u z ≠ 0) :
    |diagonal (scalarLift d p u v) z| ≤ (|u z| + |v z|)^d := by
  rw [scalarLift_diag_div u v z hp.1 hu, abs_mul, abs_pow]
  calc
    _ ≤ |u z|^d * (1 + |v z / u z|)^d :=
      mul_le_mul_of_nonneg_left (hp.2 _) (pow_nonneg (abs_nonneg _) _)
    _ = (|u z| + |v z|)^d := by
      rw [← mul_pow, abs_div, mul_add, mul_one, mul_div_cancel₀ _ (abs_ne_zero.mpr hu)]

theorem scalarLift_admissible {d : ℕ} {p : ℝ[X]} (hp : FHKL.HarrisAdmissible d p)
    (u v : E →L[ℝ] ℝ) (x₀ : E) (h₀ : u x₀ = 1)
    (hc : ∀ z, |u z| + |v z| ≤ ‖z‖) :
    admissible (scalarLift d p u v) := by
  intro z
  by_cases hu : u z = 0
  · have hdiag : Continuous (diagonal (scalarLift d p u v)) :=
      (scalarLift d p u v).cont.comp (continuous_pi fun _ => continuous_id)
    have hv : Tendsto (fun t : ℝ => z + t • x₀) (𝓝[Set.Ioi 0] 0) (𝓝 z) := by
      simpa using ((continuous_const.add (continuous_id.smul continuous_const)) :
        Continuous (fun t : ℝ => z + t • x₀)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0)
    have ha := ((hdiag.continuousAt.tendsto.comp hv).abs)
    have hb := hv.norm.pow d
    apply le_of_tendsto_of_tendsto ha hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have he : u (z + t • x₀) = t := by simp [hu, h₀]
    have hne : u (z + t • x₀) ≠ 0 := he.trans_ne ht'.ne'
    exact (scalarLift_bound_nonzero hp u v _ hne).trans
      (pow_le_pow_left₀ (by positivity) (hc _) d)
  · exact (scalarLift_bound_nonzero hp u v z hu).trans
      (pow_le_pow_left₀ (by positivity) (hc _) d)

theorem scalarLift_directional {d k : ℕ} {p : ℝ[X]} (hp : FHKL.HarrisAdmissible d p)
    (u v : E →L[ℝ] ℝ) (x y : E)
    (hux : u x = 1) (huy : u y = 0) (hvx : v x = 0) (hvy : v y = 1) :
    directional k (scalarLift d p u v) x y = (FHKL.polyDeriv k p).eval 0 := by
  unfold directional
  have he : (fun t : ℝ => diagonal (scalarLift d p u v) (x + t • y)) =
      fun t : ℝ => p.eval t := by
    funext t
    rw [scalarLift_diag_div u v _ hp.1 (by simp [hux, huy])]
    simp [hux,huy,hvx,hvy]
  rw [he, iteratedDeriv_eval_eq]

theorem normed_markov_le_MOrder (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (d k : ℕ) :
    markovConstant E d k ≤ FHKL.MOrder d k := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ht
  · apply le_csSup (FHKL.MOrder_bdd d k)
    refine ⟨0, FHKL.zero_harris d, by simp⟩
  · obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := ht
    apply le_csSup (FHKL.MOrder_bdd d k)
    exact ⟨_, slicePoly_harris A hA hx hy, congrArg abs (directional_eq_eval A x y k)⟩

/-- The scalar part of Harris's equality whenever an ℓ¹ coordinate retraction
with unit lifts is given (conditions of Proposition 1.1). -/
theorem normed_markov_eq_MOrder_of_unit_lifts (d k : ℕ)
    (u v : E →L[ℝ] ℝ) (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hux : u x = 1) (huy : u y = 0) (hvx : v x = 0) (hvy : v y = 1)
    (hc : ∀ z, |u z| + |v z| ≤ ‖z‖) :
    markovConstant E d k = FHKL.MOrder d k := by
  refine le_antisymm (normed_markov_le_MOrder E d k) ?_
  apply csSup_le (FHKL.derivativeValues_nonempty _ _ _ _ (FHKL.zero_harris d))
  rintro _ ⟨p,hp,rfl⟩
  apply le_csSup (bounded_derivativeValues E d k)
  exact Set.mem_insert_of_mem _ ⟨_,x,y,scalarLift_admissible hp u v x hux hc,hx,hy,
    (congrArg abs (scalarLift_directional hp u v x y hux huy hvx hvy)).symm⟩

private abbrev Plane := ℝ × ℝ

private def plus : Plane →L[ℝ] ℝ :=
  (1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
private def minus : Plane →L[ℝ] ℝ :=
  (1/2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem plus_minus_bound (z : Plane) : |plus z| + |minus z| ≤ ‖z‖ := by
  rcases z with ⟨a,b⟩
  change |(1/2 : ℝ)*(a+b)| + |(1/2 : ℝ)*(a-b)| ≤ max |a| |b|
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hla : |a| ≤ max |a| |b| := le_max_left _ _
  have hlb : |b| ≤ max |a| |b| := le_max_right _ _
  rcases le_total 0 (a+b) with h₁ | h₁ <;> rcases le_total 0 (a-b) with h₂ | h₂
  · rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
    linarith [le_abs_self a]
  · rw [abs_of_nonneg h₁, abs_of_nonpos h₂]
    linarith [le_abs_self b]
  · rw [abs_of_nonpos h₁, abs_of_nonneg h₂]
    linarith [neg_le_abs b]
  · rw [abs_of_nonpos h₁, abs_of_nonpos h₂]
    linarith [neg_le_abs a]

/-- The Harris extrema are exactly the Markov constants for the real max plane. -/
theorem plane_markov_eq_MOrder (d k : ℕ) :
    markovConstant Plane d k = FHKL.MOrder d k := by
  refine normed_markov_eq_MOrder_of_unit_lifts d k plus minus (1,1) (1,-1)
    ?_ ?_ ?_ ?_ ?_ ?_ plus_minus_bound
  · norm_num [Prod.norm_def, Real.norm_eq_abs]
  · norm_num [Prod.norm_def, Real.norm_eq_abs]
  · norm_num [plus]
  · norm_num [plus]
  · norm_num [minus]
  · norm_num [minus]

private theorem plane_increment (t : ℝ) (ht : 0 ≤ t) :
    symmetricIncrement ((1,1) : Plane) ((1,-1) : Plane) t = t := by
  have hab : |1-t| ≤ 1+t := abs_le.mpr ⟨by linarith, by linarith⟩
  change (max |1+t*1| |1+t*(-1)| + max |1-t*1| |1-t*(-1)|) / 2 - 1 = t
  simp only [mul_one, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [abs_of_nonneg (by positivity : 0 ≤ 1+t), max_eq_left hab, max_eq_right hab]
  ring

theorem plane_modulus (t : ℝ) (ht : 0 ≤ t) : modulus Plane t = t := by
  apply le_antisymm (modulus_le Plane ht)
  change t ≤ sSup (insert 0 {u | ∃ x y : Plane, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
    u = symmetricIncrement x y t})
  apply le_csSup
  · refine ⟨t, ?_⟩
    rintro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact ht
    · obtain ⟨x,y,hx,hy,rfl⟩ := ha
      exact symmetricIncrement_le hx hy ht
  · refine Set.mem_insert_of_mem _ ⟨(1,1),(1,-1),?_,?_, (plane_increment t ht).symm⟩
    · norm_num [Prod.norm_def, Real.norm_eq_abs]
    · norm_num [Prod.norm_def, Real.norm_eq_abs]

theorem plane_initialSlope : initialSlope Plane = 1 := by
  have h : (Set.range fun t : Set.Ioi (0:ℝ) => modulus Plane (t:ℝ) / (t:ℝ)) = {1} := by
    ext a
    constructor
    · rintro ⟨t,rfl⟩
      apply Set.mem_singleton_iff.mpr
      change modulus Plane (t:ℝ) / (t:ℝ) = 1
      rw [plane_modulus _ t.2.le, div_self t.2.ne']
    · intro ha
      subst a
      refine ⟨⟨1, by norm_num⟩, ?_⟩
      change modulus Plane 1 / 1 = 1
      rw [plane_modulus _ zero_le_one, div_one]
  rw [initialSlope,h,csInf_singleton]

/-- The scalar Harris-order assertion of Theorem 1.5 for every positive k=o(d). -/
theorem MOrder_sublinear_tendsto {k : ℕ → ℕ} (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (FHKL.MOrder d (k d)) ^ ((k d : ℝ)⁻¹) /
      ((d : ℝ) * Real.log ((d : ℝ) / (k d : ℝ)))) atTop (𝓝 (2 / Real.pi)) := by
  simpa only [FHKL.MarkovV09.normalizedSublinearMarkov, plane_markov_eq_MOrder,
    plane_initialSlope, mul_one] using FHKL.MarkovV09.normed_markov_sublinear_tendsto Plane hk hsub

end FHKL.MarkovV091.Harris

#print axioms FHKL.MarkovV091.Harris.normed_markov_eq_MOrder_of_unit_lifts

#print axioms FHKL.MarkovV091.Harris.plane_markov_eq_MOrder
#print axioms FHKL.MarkovV091.Harris.plane_initialSlope
#print axioms FHKL.MarkovV091.Harris.MOrder_sublinear_tendsto
