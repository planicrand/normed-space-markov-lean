import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

open Set
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- A family of nonnegative supporting lines whose two coordinate suprema are one. -/
structure SupportingLines (ι : Type*) where
  a : ι → ℝ
  b : ι → ℝ
  a_bounds : ∀ i, a i ∈ Icc (0:ℝ) 1
  b_bounds : ∀ i, b i ∈ Icc (0:ℝ) 1
  a_sup : sSup (range a) = 1
  b_sup : sSup (range b) = 1

def SupportPlane {ι : Type*} (_S : SupportingLines ι) := ℝ × ℝ
instance {ι : Type*} (S : SupportingLines ι) : AddCommGroup (SupportPlane S) :=
  inferInstanceAs (AddCommGroup (ℝ × ℝ))
instance {ι : Type*} (S : SupportingLines ι) : Module ℝ (SupportPlane S) :=
  inferInstanceAs (Module ℝ (ℝ × ℝ))

variable {ι : Type*} [Nonempty ι] (S : SupportingLines ι)

private def lineValue (z : SupportPlane S) (i : ι) : ℝ :=
  S.a i*|z.1|+S.b i*|z.2|

omit [Nonempty ι] in
private theorem lines_bdd (z : SupportPlane S) : BddAbove (range (lineValue S z)) := by
  refine ⟨|z.1|+|z.2|,?_⟩
  rintro _ ⟨i,rfl⟩
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (S.a_bounds i).2)
    (mul_le_of_le_one_left (abs_nonneg _) (S.b_bounds i).2)

def supportNorm (z : SupportPlane S) : ℝ := sSup (range (lineValue S z))

local instance : Norm (SupportPlane S) where
  norm := supportNorm S

private theorem support_sup_mul (f : ι → ℝ) (hf : BddAbove (range f))
    {c : ℝ} (hc : 0 ≤ c) : sSup (range (fun i => f i*c)) = sSup (range f)*c := by
  by_cases hz : c=0
  · subst c; simp
  have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hz)
  have h₁ : BddAbove (range (fun i => f i*c)) := by
    refine ⟨sSup (range f)*c,?_⟩
    rintro _ ⟨i,rfl⟩
    exact mul_le_mul_of_nonneg_right (le_csSup hf (mem_range_self i)) hc
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact mul_le_mul_of_nonneg_right (le_csSup hf (mem_range_self i)) hc
  · apply (le_div_iff₀ hp).mp
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact (le_div_iff₀ hp).mpr (le_csSup h₁ (mem_range_self i))

private theorem coord_le_sup (z : SupportPlane S) : |z.1| ≤ ‖z‖ ∧ |z.2| ≤ ‖z‖ := by
  have ha : (sSup (range S.a))*|z.1| = sSup (range (fun i => S.a i*|z.1|)) := by
    symm
    apply support_sup_mul _ ⟨1,?_⟩ (abs_nonneg z.1)
    rintro _ ⟨i,rfl⟩
    exact (S.a_bounds i).2
  have hb : (sSup (range S.b))*|z.2| = sSup (range (fun i => S.b i*|z.2|)) := by
    symm
    apply support_sup_mul _ ⟨1,?_⟩ (abs_nonneg z.2)
    rintro _ ⟨i,rfl⟩
    exact (S.b_bounds i).2
  rw [S.a_sup,one_mul] at ha
  rw [S.b_sup,one_mul] at hb
  constructor
  · rw [ha]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact (le_add_of_nonneg_right (mul_nonneg (S.b_bounds i).1 (abs_nonneg _))).trans
      (le_csSup (lines_bdd S z) (mem_range_self i))
  · rw [hb]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    exact (le_add_of_nonneg_left (mul_nonneg (S.a_bounds i).1 (abs_nonneg _))).trans
      (le_csSup (lines_bdd S z) (mem_range_self i))

private theorem support_core : NormedSpace.Core ℝ (SupportPlane S) := by
  refine ⟨⟨fun z => (abs_nonneg z.1).trans (coord_le_sup S z).1,?_,?_⟩,?_⟩
  · intro c z
    change sSup (range (lineValue S (c • z))) = |c| *sSup (range (lineValue S z))
    have he (i : ι) : lineValue S (c • z) i = |c| *lineValue S z i := by
      change S.a i*|c*z.1|+S.b i*|c*z.2| = _
      unfold lineValue
      rw [abs_mul,abs_mul]
      ring
    have hh : lineValue S (c • z) = fun i => lineValue S z i*|c| := by
      funext i
      rw [he,mul_comm]
    rw [hh,mul_comm |c|]
    exact support_sup_mul _ (lines_bdd S z) (abs_nonneg c)
  · intro z w
    apply csSup_le (range_nonempty _)
    rintro _ ⟨i,rfl⟩
    have hz := le_csSup (lines_bdd S z) (mem_range_self i)
    have hw := le_csSup (lines_bdd S w) (mem_range_self i)
    refine le_trans ?_ (add_le_add hz hw)
    change S.a i*|z.1+w.1|+S.b i*|z.2+w.2| ≤
      (S.a i*|z.1|+S.b i*|z.2|)+(S.a i*|w.1|+S.b i*|w.2|)
    calc
      _ ≤ S.a i*(|z.1|+|w.1|)+S.b i*(|z.2|+|w.2|) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (S.a_bounds i).1)
          (mul_le_mul_of_nonneg_left (abs_add_le _ _) (S.b_bounds i).1)
      _ = _ := by ring
  · intro z
    constructor
    · intro h
      have hz := coord_le_sup S z
      rw [h,abs_nonpos_iff,abs_nonpos_iff] at hz
      exact Prod.ext hz.1 hz.2
    · rintro rfl
      change sSup (range (lineValue S (0 : ℝ × ℝ))) = 0
      change sSup (range (fun i : ι => S.a i*|(0:ℝ)|+S.b i*|(0:ℝ)|)) = 0
      simp

instance supportNormedAddCommGroup : NormedAddCommGroup (SupportPlane S) :=
  NormedAddCommGroup.ofCore (support_core S)
instance supportNormedSpace : NormedSpace ℝ (SupportPlane S) :=
  NormedSpace.ofCore (support_core S)

omit [Nonempty ι] in
theorem support_axis_normalization :
    supportNorm S (1,0) = 1 ∧ supportNorm S (0,1) = 1 := by
  constructor
  · change sSup (range (lineValue S (1,0))) = 1
    have he : lineValue S (1,0) = S.a := by
      funext i
      change S.a i*|(1:ℝ)|+S.b i*|(0:ℝ)| = S.a i
      simp
    rw [he,S.a_sup]
  · change sSup (range (lineValue S (0,1))) = 1
    have he : lineValue S (0,1) = S.b := by
      funext i
      change S.a i*|(0:ℝ)|+S.b i*|(1:ℝ)| = S.b i
      simp
    rw [he,S.b_sup]

omit [Nonempty ι] in
theorem support_plane_profile (t : ℝ) :
    supportNorm S (1,t) = sSup (range (fun i => S.a i+S.b i*|t|)) := by
  change sSup (range (lineValue S (1,t))) = _
  have he : lineValue S (1,t) = fun i => S.a i+S.b i*|t| := by
    funext i
    change S.a i*|(1:ℝ)|+S.b i*|t| = _
    simp
  rw [he]

omit [Nonempty ι] in
theorem support_plane_signInvariant (x y : ℝ) :
    supportNorm S (-x,y) = supportNorm S (x,y) ∧
    supportNorm S (x,-y) = supportNorm S (x,y) := by
  change sSup (range (lineValue S (-x,y))) = _ ∧ sSup (range (lineValue S (x,-y))) = _
  have hx : lineValue S (-x,y) = lineValue S (x,y) := by
    funext i
    change S.a i*|-x| + S.b i*|y| = S.a i*|x| + S.b i*|y|
    rw [abs_neg]
  have hy : lineValue S (x,-y) = lineValue S (x,y) := by
    funext i
    change S.a i*|x| + S.b i*|-y| = S.a i*|x| + S.b i*|y|
    rw [abs_neg]
  rw [hx,hy]
  exact ⟨rfl,rfl⟩

end FHKL.MarkovV091.Spectral

#print axioms FHKL.MarkovV091.Spectral.supportNormedAddCommGroup
#print axioms FHKL.MarkovV091.Spectral.supportNormedSpace
#print axioms FHKL.MarkovV091.Spectral.support_axis_normalization
#print axioms FHKL.MarkovV091.Spectral.support_plane_profile
#print axioms FHKL.MarkovV091.Spectral.support_plane_signInvariant
