import FHKLNormUpper
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.LinearAlgebra.Isomorphisms

open Filter Set Module FHKL.NormGeometry FHKL.NormMarkov
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
namespace FHKL.MarkovV091

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

section Generic
variable (Z : Submodule ℝ X) [IsClosed (Z : Set X)]

/-- The canonical map with its actual quotient norm. -/
def normQuotientMap : X →L[ℝ] X ⧸ Z :=
  Z.mkQ.mkContinuous 1 fun x => by
    simpa only [one_mul] using Submodule.Quotient.norm_mk_le Z x

theorem normQuotientMap_apply (x : X) :
    normQuotientMap Z x = (Submodule.Quotient.mk x : X ⧸ Z) := rfl

theorem normQuotientMap_contract (x : X) : ‖normQuotientMap Z x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le Z x

theorem normQuotientMap_openBall (v : X ⧸ Z) (hv : ‖v‖ < 1) :
    ∃ x, normQuotientMap Z x = v ∧ ‖x‖ < 1 := by
  obtain ⟨x,hx,hn⟩ := Submodule.Quotient.norm_mk_lt v (sub_pos.mpr hv)
  exact ⟨x,hx,hn.trans_eq (by ring)⟩

def quotientDualLift (f : X →L[ℝ] ℝ) (hf : Z ≤ LinearMap.ker f.toLinearMap) :
    (X ⧸ Z) →L[ℝ] ℝ where
  toLinearMap := Z.liftQ f.toLinearMap hf
  cont := by
    apply Z.isOpenQuotientMap_mkQ.continuous_comp_iff.mp
    change Continuous (fun x : X => f x)
    exact f.continuous

theorem quotientDualLift_apply (f : X →L[ℝ] ℝ) (hf : Z ≤ LinearMap.ker f.toLinearMap) (x : X) :
    quotientDualLift Z f hf (normQuotientMap Z x) = f x := rfl

theorem norm_quotientDual_comp (u : (X ⧸ Z) →L[ℝ] ℝ) :
    ‖u.comp (normQuotientMap Z)‖ = ‖u‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) ?_) ?_
  · intro x
    exact (u.le_opNorm _).trans (mul_le_mul_of_nonneg_left (normQuotientMap_contract Z x) (norm_nonneg _))
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    apply le_of_forall_pos_le_add
    intro ε hε
    let C := ‖u.comp (normQuotientMap Z)‖
    have hC : 0 ≤ C := norm_nonneg _
    have hδ : 0 < ε/(C+1) := div_pos hε (by positivity)
    obtain ⟨x,hx,hx'⟩ := Submodule.Quotient.norm_mk_lt v hδ
    change normQuotientMap Z x = v at hx
    have hb : ‖u v‖ ≤ C*‖x‖ := by rw [← hx]; exact (u.comp (normQuotientMap Z)).le_opNorm x
    have hD : C*(ε/(C+1)) ≤ ε := by
      have h := mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) hδ.le
      exact h.trans_eq (by field_simp [show C+1 ≠ 0 by positivity])
    nlinarith only [hb,hD,mul_le_mul_of_nonneg_left hx'.le hC]

/-- Pulling back along the quotient preserves the diagonal values and all jets. -/
theorem quotient_directional {d : ℕ} (A : Form (X ⧸ Z) d) (x y : X) (k : ℕ) :
    directional k (pullback (normQuotientMap Z) A) x y =
      directional k A (normQuotientMap Z x) (normQuotientMap Z y) := by
  unfold directional
  congr 1

private def unitValues {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    (A : Form Y d) : Set ℝ := {v | ∃ y : Y, ‖y‖ ≤ 1 ∧ v = |diagonal A y|}

def polynomialUnitNorm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    (A : Form Y d) : ℝ := sSup (unitValues A)

private theorem unitValues_bdd {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d : ℕ}
    (A : Form Y d) : BddAbove (unitValues A) := by
  refine ⟨‖A‖,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  have hh := A.le_opNorm (fun _ : Fin d => y)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
  exact (by simpa only [NormMarkov.diagonal,Real.norm_eq_abs] using hh : |diagonal A y| ≤ ‖A‖*‖y‖^d).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy))

private theorem unitValues_nonempty {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ} (A : Form Y d) : (unitValues A).Nonempty := ⟨_,0,by simp,rfl⟩

theorem quotient_polynomial_norm {d : ℕ} (A : Form (X ⧸ Z) d) :
    polynomialUnitNorm (pullback (normQuotientMap Z) A) = polynomialUnitNorm A := by
  unfold polynomialUnitNorm
  refine le_antisymm (csSup_le (unitValues_nonempty _) ?_) (csSup_le (unitValues_nonempty _) ?_)
  · rintro _ ⟨x,hx,rfl⟩
    exact le_csSup (unitValues_bdd A) ⟨_,(normQuotientMap_contract Z x).trans hx,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    let B := pullback (normQuotientMap Z) A
    have hC : Continuous (fun r : ℝ => |diagonal A (r • y)|) :=
      (A.cont.comp (continuous_pi fun _ => continuous_id.smul continuous_const)).abs
    have hlim : Tendsto (fun r : ℝ => |diagonal A (r • y)|) (𝓝[<] 1) (𝓝 |diagonal A y|) := by
      simpa only [one_smul] using
        (hC.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1)
    apply le_of_tendsto hlim
    have hP : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 0 < r :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
    filter_upwards [hP,self_mem_nhdsWithin] with r hr hr'
    have hr1 : r < 1 := hr'
    have hv : ‖r • y‖ < 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact (mul_le_of_le_one_right hr.le hy).trans_lt hr1
    obtain ⟨x,hx,hxn⟩ := normQuotientMap_openBall Z _ hv
    rw [← hx]
    exact le_csSup (unitValues_bdd B) ⟨x,hxn.le,rfl⟩


/-- Comparison at a particular unit quotient center; open-ball lifting is
sufficient even for directions on the boundary. -/
theorem quotient_jet_le_markov {d k : ℕ} (x : X) (hx : ‖x‖ ≤ 1)
    (A : Form (X ⧸ Z) d) (hA : admissible A) (v : X ⧸ Z) (hv : ‖v‖ ≤ 1) :
    |directional k A (normQuotientMap Z x) v| ≤ markovConstant X d k := by
  let B := pullback (normQuotientMap Z) A
  have hB : admissible B := pullback_admissible _ (normQuotientMap_contract Z) hA
  have hs (r : ℝ) :
      directional k A (normQuotientMap Z x) (r • v) =
        r^k * directional k A (normQuotientMap Z x) v := by
    simpa only [one_smul,one_pow,div_one,one_mul] using
      directional_smul_both k A (normQuotientMap Z x) v one_ne_zero r
  have hC : Continuous (fun r : ℝ => |directional k A (normQuotientMap Z x) (r • v)|) := by
    simp_rw [hs]
    fun_prop
  apply le_of_tendsto (by simpa only [one_smul] using
    hC.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ) ≤ 𝓝 1))
  have hP : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ), 0 < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hP,self_mem_nhdsWithin] with r hr hr'
  have hr1 : r < 1 := hr'
  have hv' : ‖r • v‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hv).trans_lt hr1
  obtain ⟨y,hy,hyn⟩ := normQuotientMap_openBall Z _ hv'
  rw [← hy, ← quotient_directional]
  exact le_csSup (bounded_derivativeValues X d k) (mem_insert_of_mem _ ⟨B,x,y,hB,hx,hyn.le,rfl⟩)

end Generic

/-- Intersection of the kernels of the two norming functionals. -/
def normingQuotientKernel (f g : X →L[ℝ] ℝ) : Submodule ℝ X :=
  LinearMap.ker f.toLinearMap ⊓ LinearMap.ker g.toLinearMap

instance normingQuotient_closed (f g : X →L[ℝ] ℝ) :
    IsClosed (normingQuotientKernel f g : Set X) := by
  change IsClosed ({x : X | f x = 0} ∩ {x : X | g x = 0})
  exact (isClosed_eq f.continuous continuous_const).inter (isClosed_eq g.continuous continuous_const)

private theorem independent_coordinate_vectors {x : X} {f g : X →L[ℝ] ℝ}
    (hfx : f x = 1) (hgx : g x = 1) (hfg : f ≠ g) :
    ∃ u v, f u = 1 ∧ g u = 0 ∧ f v = 0 ∧ g v = 1 := by
  have hw : ∃ w : X, f w ≠ g w := by
    by_contra! h
    exact hfg (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hw
  let a := f w-g w
  have ha : a ≠ 0 := sub_ne_zero.mpr hw
  let u := a⁻¹ • (w-g w • x)
  have hfu : f u = 1 := by
    simp only [u,map_smul,map_sub,smul_eq_mul,hfx,mul_one]
    exact inv_mul_cancel₀ ha
  have hgu : g u = 0 := by simp [u,map_smul,smul_eq_mul,hgx]
  refine ⟨u,x-u,hfu,hgu,?_,?_⟩ <;> simp [map_sub,hfx,hgx,hfu,hgu]

theorem normingQuotient_finrank {x : X} {f g : X →L[ℝ] ℝ}
    (hfx : f x = 1) (hgx : g x = 1) (hfg : f ≠ g) :
    Module.finrank ℝ (X ⧸ normingQuotientKernel f g) = 2 := by
  obtain ⟨u,v,hfu,hgu,hfv,hgv⟩ := independent_coordinate_vectors hfx hgx hfg
  let F := f.toLinearMap.prod g.toLinearMap
  have hS : Function.Surjective F := by
    rintro ⟨a,b⟩
    refine ⟨a • u + b • v,?_⟩
    change (f (a • u+b • v),g (a • u+b • v)) = (a,b)
    simp [map_add,map_smul,smul_eq_mul,hfu,hfv,hgu,hgv]
  have hK : LinearMap.ker F = normingQuotientKernel f g := LinearMap.ker_prod _ _
  let T := (Submodule.quotEquivOfEq _ _ hK.symm).trans (LinearMap.quotKerEquivOfSurjective F hS)
  rw [T.finrank_eq,Module.finrank_prod]
  simp

/-- The pullback has exactly the two-dimensional span as its range. -/
theorem normingQuotient_dual_range {x : X} {f g : X →L[ℝ] ℝ}
    (hfx : f x = 1) (hgx : g x = 1) (hfg : f ≠ g) :
    Set.range (fun u : (X ⧸ normingQuotientKernel f g) →L[ℝ] ℝ =>
      u.comp (normQuotientMap (normingQuotientKernel f g))) =
      (Submodule.span ℝ ({f,g} : Set (X →L[ℝ] ℝ)) : Set (X →L[ℝ] ℝ)) := by
  let Z := normingQuotientKernel f g
  let q := normQuotientMap Z
  obtain ⟨u,v,hfu,hgu,hfv,hgv⟩ := independent_coordinate_vectors hfx hgx hfg
  ext h
  constructor
  · rintro ⟨φ,rfl⟩
    apply Submodule.mem_span_pair.mpr
    refine ⟨φ (q u), φ (q v),?_⟩
    ext z
    change φ (q u)*f z+φ (q v)*g z = φ (q z)
    let w := f z • u + g z • v
    have hw : z-w ∈ Z := by
      change f (z-w) = 0 ∧ g (z-w) = 0
      simp [w,map_sub,map_add,map_smul,smul_eq_mul,hfu,hgu,hfv,hgv]
    have hz : q z = q w := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hw
    rw [hz]
    simp only [w,map_add,map_smul,smul_eq_mul,mul_comm]
  · intro hh
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hh
    let l : X →L[ℝ] ℝ := a • f + b • g
    have hl : Z ≤ LinearMap.ker l.toLinearMap := by
      intro z hz
      change f z = 0 ∧ g z = 0 at hz
      simp [l,LinearMap.mem_ker,hz.1,hz.2]
    exact ⟨quotientDualLift Z l hl,ContinuousLinearMap.ext (quotientDualLift_apply Z l hl)⟩


theorem normingQuotient_dual_isometry (f g : X →L[ℝ] ℝ) :
    Isometry (fun u : (X ⧸ normingQuotientKernel f g) →L[ℝ] ℝ =>
      u.comp (normQuotientMap (normingQuotientKernel f g))) := by
  refine Isometry.of_dist_eq (fun u v => ?_)
  simp only [dist_eq_norm]
  have h : u.comp (normQuotientMap (normingQuotientKernel f g)) -
      v.comp (normQuotientMap (normingQuotientKernel f g)) =
      (u-v).comp (normQuotientMap (normingQuotientKernel f g)) := by ext z; rfl
  rw [h,norm_quotientDual_comp]
  exact (dist_eq_norm u v).symm

theorem normingQuotient_face {x : X} (hx : ‖x‖ = 1) {f g : X →L[ℝ] ℝ}
    (hf : Norms f x) (hg : Norms g x) (hfg : f ≠ g) :
    let Z := normingQuotientKernel f g
    let q := normQuotientMap Z
    ‖q x‖ = 1 ∧ ∃ u v : (X ⧸ Z) →L[ℝ] ℝ,
      u.comp q = f ∧ v.comp q = g ∧ u ≠ v ∧ Norms u (q x) ∧ Norms v (q x) ∧
      segment ℝ u v ⊆ {w | Norms w (q x)} := by
  let Z := normingQuotientKernel f g
  letI : IsClosed (Z : Set X) := normingQuotient_closed f g
  let q := normQuotientMap Z
  let u := quotientDualLift Z f inf_le_left
  let v := quotientDualLift Z g inf_le_right
  have hu : u.comp q = f := by ext z; rfl
  have hv : v.comp q = g := by ext z; rfl
  have hun : ‖u‖ ≤ 1 := by rw [← norm_quotientDual_comp Z u,hu]; exact hf.1
  have hvn : ‖v‖ ≤ 1 := by rw [← norm_quotientDual_comp Z v,hv]; exact hg.1
  have hux : u (q x) = 1 := hf.2.trans hx
  have hvx : v (q x) = 1 := hg.2.trans hx
  have hxq : ‖q x‖ = 1 := by
    apply le_antisymm ((normQuotientMap_contract Z x).trans_eq hx)
    have hh := (abs_le.mp (abs_apply_le u hun (q x))).2
    rwa [hux] at hh
  refine ⟨hxq,u,v,hu,hv,fun h => hfg (hu.symm.trans (h ▸ hv)),⟨hun,hux.trans hxq.symm⟩,
    ⟨hvn,hvx.trans hxq.symm⟩,?_⟩
  rintro w ⟨a,b,ha,hb,hab,rfl⟩
  refine ⟨?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound (a • u+b • v) zero_le_one
    intro z
    change ‖a*u z+b*v z‖ ≤ 1*‖z‖
    rw [Real.norm_eq_abs,one_mul]
    calc
      _ ≤ |a*u z|+|b*v z| := abs_add_le _ _
      _ = a*|u z|+b*|v z| := by simp only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*‖z‖+b*‖z‖ := add_le_add (mul_le_mul_of_nonneg_left (abs_apply_le u hun z) ha)
        (mul_le_mul_of_nonneg_left (abs_apply_le v hvn z) hb)
      _ = ‖z‖ := by rw [← add_mul,hab,one_mul]
  · change (a • u+b • v) (q x) = ‖q x‖
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,hux,hvx,
      mul_one,hab,hxq]

/-- Each of the four parts of the two-dimensional quotient lemma. -/
theorem paper_two_dimensional_quotient {x : X} (hx : ‖x‖ = 1) {f g : X →L[ℝ] ℝ}
    (hf : Norms f x) (hg : Norms g x) (hfg : f ≠ g) :
    let Z := normingQuotientKernel f g
    let q := normQuotientMap Z
    Module.finrank ℝ (X ⧸ Z) = 2 ∧
    Isometry (fun u : (X ⧸ Z) →L[ℝ] ℝ => u.comp q) ∧
    Set.range (fun u : (X ⧸ Z) →L[ℝ] ℝ => u.comp q) =
      (Submodule.span ℝ ({f,g} : Set (X →L[ℝ] ℝ)) : Set (X →L[ℝ] ℝ)) ∧
    ‖q x‖ = 1 ∧ (∃ u v : (X ⧸ Z) →L[ℝ] ℝ,
      u.comp q = f ∧ v.comp q = g ∧ u ≠ v ∧ Norms u (q x) ∧ Norms v (q x) ∧
      segment ℝ u v ⊆ {w | Norms w (q x)}) ∧
    (∀ d (A : Form (X ⧸ Z) d),
      polynomialUnitNorm (pullback q A) = polynomialUnitNorm A ∧
      ∀ k y, directional k (pullback q A) x y = directional k A (q x) (q y)) ∧
    ∀ d k : ℕ, sSup {v : ℝ | ∃ (A : Form (X ⧸ Z) d) (y : X ⧸ Z),
      admissible A ∧ ‖y‖ ≤ 1 ∧ v = |directional k A (q x) y|} ≤ markovConstant X d k := by
  let Z := normingQuotientKernel f g
  have heF := hf.2.trans hx
  have heG := hg.2.trans hx
  obtain ⟨hxq,hface⟩ := normingQuotient_face hx hf hg hfg
  refine ⟨normingQuotient_finrank heF heG hfg,normingQuotient_dual_isometry f g,
    normingQuotient_dual_range heF heG hfg,hxq,hface,
    fun d A => ⟨quotient_polynomial_norm Z A,fun k y => quotient_directional Z A x y k⟩,?_⟩
  intro d k
  apply csSup_le
  · refine ⟨_, 0, 0, ?_, by simp, rfl⟩
    intro y
    change |(0 : ℝ)| ≤ _
    simp
  · rintro _ ⟨A,y,hA,hy,rfl⟩
    exact quotient_jet_le_markov Z x hx.le A hA y hy

end FHKL.MarkovV091
