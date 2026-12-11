import FHKLHarrisLift

open Set Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091
open FHKL.NormMarkov FHKL.NormGeometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ X] [NormedSpace ℝ Y]

abbrev VectorForm (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (d : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin d => X) Y

def vectorDiag {d : ℕ} (A : VectorForm X Y d) (x : X) : Y := A (fun _ => x)

def vectorDirectional {d : ℕ} (k : ℕ) (A : VectorForm X Y d) (x y : X) : Y :=
  iteratedDeriv k (fun t : ℝ => vectorDiag A (x+t • y)) 0

def vectorAdmissible {d : ℕ} (A : VectorForm X Y d) : Prop :=
  ∀ z, ‖vectorDiag A z‖ ≤ ‖z‖^d

def vectorValues (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (d k : ℕ) : Set ℝ :=
  insert 0 {r | ∃ (A : VectorForm X Y d) (x y : X),
    vectorAdmissible A ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ r = ‖vectorDirectional k A x y‖}

def vectorMarkov (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (d k : ℕ) : ℝ :=
  sSup (vectorValues X Y d k)

private theorem map_iteratedDeriv {f : ℝ → X} {k : ℕ} (h : ContDiff ℝ k f)
    (g : X →L[ℝ] Y) (t : ℝ) : iteratedDeriv k (g ∘ f) t = g (iteratedDeriv k f t) := by
  simp only [iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_left h.contDiffAt (le_refl (k:WithTop ℕ∞))]
  rfl

theorem vectorDirectional_comp {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {d k : ℕ} (A : VectorForm X Y d) (g : Y →L[ℝ] Z) (x y : X) :
    vectorDirectional k (g.compContinuousMultilinearMap A) x y = g (vectorDirectional k A x y) := by
  unfold vectorDirectional
  change iteratedDeriv k (g ∘ fun t : ℝ => vectorDiag A (x+t • y)) 0 = _
  refine map_iteratedDeriv ?_ g 0
  have h : ContDiff ℝ k (fun t : ℝ => fun _ : Fin d => x+t • y) :=
    contDiff_pi.mpr fun _ => contDiff_const.add (contDiff_id.smul contDiff_const)
  exact (ContinuousMultilinearMap.contDiff A).comp h

theorem vectorValues_subset_real (d k : ℕ) :
    vectorValues X Y d k ⊆ FHKL.NormMarkov.derivativeValues X d k := by
  intro r hr
  rcases mem_insert_iff.mp hr with rfl | hr
  · exact mem_insert _ _
  obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hr
  obtain ⟨g,hg⟩ := norms_exists (vectorDirectional k A x y)
  let p : Form X d := g.compContinuousMultilinearMap A
  have hp : admissible p := by
    intro z
    change |g (vectorDiag A z)| ≤ ‖z‖^d
    exact (abs_apply_le g hg.1 _).trans (hA z)
  have he : |directional k p x y| = ‖vectorDirectional k A x y‖ := by
    change |vectorDirectional k (g.compContinuousMultilinearMap A) x y| = _
    rw [vectorDirectional_comp,hg.2,abs_of_nonneg (norm_nonneg _)]
  exact mem_insert_of_mem _ ⟨p,x,y,hp,hx,hy,he.symm⟩

theorem vectorMarkov_le_real (d k : ℕ) : vectorMarkov X Y d k ≤ markovConstant X d k :=
  csSup_le_csSup (bounded_derivativeValues X d k) (insert_nonempty _ _) (vectorValues_subset_real d k)

theorem vectorMarkov_eq_real [Nontrivial Y] (d k : ℕ) :
    vectorMarkov X Y d k = markovConstant X d k := by
  obtain ⟨e,he⟩ : ∃ e : Y, e ≠ 0 := exists_ne 0
  let u := ‖e‖⁻¹ • e
  have hu' := norm_pos_iff.mpr he
  have hu : ‖u‖ = 1 := by
    change ‖‖e‖⁻¹ • e‖ = 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hu'.le),inv_mul_cancel₀ hu'.ne']
  let L : ℝ →L[ℝ] Y := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hL (t : ℝ) : ‖L t‖ = |t| := by
    change ‖t • u‖ = |t|
    rw [norm_smul,hu,mul_one,Real.norm_eq_abs]
  refine le_antisymm (vectorMarkov_le_real d k) ?_
  apply csSup_le_csSup ((bounded_derivativeValues X d k).mono (vectorValues_subset_real d k))
    (insert_nonempty _ _)
  intro r hr
  rcases mem_insert_iff.mp hr with rfl | hr
  · exact mem_insert _ _
  obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hr
  have hB : vectorAdmissible (L.compContinuousMultilinearMap A) := by
    intro z
    change ‖L (diagonal A z)‖ ≤ ‖z‖^d
    rw [hL]
    exact hA z
  exact mem_insert_of_mem _ ⟨L.compContinuousMultilinearMap A,x,y,hB,hx,hy,by
    rw [vectorDirectional_comp,hL]; rfl⟩

def HarrisLift (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (u v : X →L[ℝ] ℝ) (x y : X), ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
    u x = 1 ∧ u y = 0 ∧ v x = 0 ∧ v y = 1 ∧ ∀ z, |u z| + |v z| ≤ ‖z‖

theorem harris_vector_bound (d k : ℕ) : vectorMarkov X Y d k ≤ FHKL.MOrder d k :=
  (vectorMarkov_le_real d k).trans (Harris.normed_markov_le_MOrder X d k)

theorem harris_vector_equality [Nontrivial Y] (lift : HarrisLift X) (d k : ℕ) :
    vectorMarkov X Y d k = FHKL.MOrder d k := by
  obtain ⟨u,v,x,y,hx,hy,hux,huy,hvx,hvy,hc⟩ := lift
  rw [vectorMarkov_eq_real]
  exact Harris.normed_markov_eq_MOrder_of_unit_lifts d k u v x y hx hy hux huy hvx hvy hc

structure RealNormedCarrier where
  Carrier : Type
  [norm : NormedAddCommGroup Carrier]
  [scalar : NormedSpace ℝ Carrier]

attribute [instance] RealNormedCarrier.norm RealNormedCarrier.scalar

def worstVectorMarkov (d k : ℕ) : ℝ :=
  sSup (Set.range fun xy : RealNormedCarrier × RealNormedCarrier =>
    vectorMarkov xy.1.Carrier xy.2.Carrier d k)

theorem worstVectorMarkov_eq_MOrder (d k : ℕ) : worstVectorMarkov d k = FHKL.MOrder d k := by
  let P : RealNormedCarrier := { Carrier := ℝ × ℝ }
  let R : RealNormedCarrier := { Carrier := ℝ }
  have hb : BddAbove (Set.range fun xy : RealNormedCarrier × RealNormedCarrier =>
      vectorMarkov xy.1.Carrier xy.2.Carrier d k) := ⟨FHKL.MOrder d k,by
    rintro _ ⟨xy,rfl⟩
    exact harris_vector_bound d k⟩
  unfold worstVectorMarkov
  haveI : Nonempty RealNormedCarrier := ⟨R⟩
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
  · rintro _ ⟨xy,rfl⟩
    exact harris_vector_bound d k
  have he : vectorMarkov P.Carrier R.Carrier d k = FHKL.MOrder d k := by
    change vectorMarkov (ℝ × ℝ) ℝ d k = _
    rw [vectorMarkov_eq_real,Harris.plane_markov_eq_MOrder]
  exact le_csSup hb ⟨(P,R),he⟩

theorem paper_vector_asymptotic (k : ℕ) (_hk : 1 ≤ k) :
    Tendsto (fun d : ℕ => worstVectorMarkov d k/(FHKL.scale d)^k) atTop (𝓝 ((2/Real.pi)^k)) ∧
    (∀ (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℝ X]
      [NormedSpace ℝ Y] [Nontrivial Y], HarrisLift X →
      Tendsto (fun d : ℕ => vectorMarkov X Y d k/(FHKL.scale d)^k) atTop (𝓝 ((2/Real.pi)^k))) := by
  refine ⟨?_,?_⟩
  · simpa only [worstVectorMarkov_eq_MOrder] using (FHKL.Completion.paper_main k).2
  · intro X Y _ _ _ _ _ h
    simpa only [harris_vector_equality h] using (FHKL.Completion.paper_main k).2

theorem harrisLift_of_max_evaluations (f g : X →L[ℝ] ℝ) (x y : X)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hfx : f x = 1) (hgx : g x = 1) (hfy : f y = 1) (hgy : g y = -1)
    (hfg : ∀ z, max |f z| |g z| ≤ ‖z‖) : HarrisLift X := by
  let u := (1/2:ℝ) • (f+g)
  let v := (1/2:ℝ) • (f-g)
  refine ⟨u,v,x,y,hx,hy,?_,?_,?_,?_,?_⟩
  · norm_num [u,hfx,hgx]
  · norm_num [u,hfy,hgy]
  · norm_num [v,hfx,hgx]
  · norm_num [v,hfy,hgy]
  intro z
  have he : |u z| + |v z| ≤ max |f z| |g z| := by
    let a := f z
    let b := g z
    change |(1/2:ℝ)*(a+b)| + |(1/2:ℝ)*(a-b)| ≤ max |a| |b|
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    have ha : |a| ≤ max |a| |b| := le_max_left _ _
    have hb : |b| ≤ max |a| |b| := le_max_right _ _
    rcases le_total 0 (a+b) with h₁ | h₁ <;> rcases le_total 0 (a-b) with h₂ | h₂
    · rw [abs_of_nonneg h₁,abs_of_nonneg h₂]; linarith [le_abs_self a]
    · rw [abs_of_nonneg h₁,abs_of_nonpos h₂]; linarith [le_abs_self b]
    · rw [abs_of_nonpos h₁,abs_of_nonneg h₂]; linarith [neg_le_abs b]
    · rw [abs_of_nonpos h₁,abs_of_nonpos h₂]; linarith [neg_le_abs a]
  exact he.trans (hfg z)

end FHKL.MarkovV091
