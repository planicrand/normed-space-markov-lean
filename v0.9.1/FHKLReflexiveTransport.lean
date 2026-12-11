import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

open NormedSpace
noncomputable section
namespace FHKL.MarkovV091

def IsReflexiveReal (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Function.Surjective (inclusionInDoubleDual ℝ X)

theorem real_hilbert_reflexive (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsReflexiveReal H := by
  intro f
  let r : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x := r.symm (f.comp r.toContinuousLinearMap)
  refine ⟨x,ContinuousLinearMap.ext fun u => ?_⟩
  obtain ⟨y,rfl⟩ := r.surjective u
  change r y x = f (r y)
  have hx : r x y = f (r y) := by
    dsimp only [x]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [← hx]
  change InnerProductSpace.toDual ℝ H y x = InnerProductSpace.toDual ℝ H x y
  rw [InnerProductSpace.toDual_apply,InnerProductSpace.toDual_apply,real_inner_comm]

theorem reflexive_of_continuous_equiv {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : X ≃L[ℝ] Y) (hy : IsReflexiveReal Y) : IsReflexiveReal X := by
  intro F
  let P : StrongDual ℝ Y →L[ℝ] StrongDual ℝ X :=
    (ContinuousLinearMap.compL ℝ X Y ℝ).flip e.toContinuousLinearMap
  obtain ⟨y,hy'⟩ := hy (F.comp P)
  refine ⟨e.symm y,ContinuousLinearMap.ext fun f => ?_⟩
  have h := DFunLike.congr_fun hy' (f.comp e.symm.toContinuousLinearMap)
  change f (e.symm y) = F (P (f.comp e.symm.toContinuousLinearMap)) at h
  have he : P (f.comp e.symm.toContinuousLinearMap) = f := by ext z; simp [P]
  rw [he] at h
  exact h

end FHKL.MarkovV091
