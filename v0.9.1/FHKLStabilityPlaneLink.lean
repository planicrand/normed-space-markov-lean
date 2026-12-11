import FHKLStabilityLogNorm
import FHKLStabilityUpperPlanar
import Mathlib.LinearAlgebra.Basis.Fin

open Module Set
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {ι : Type*} [Nonempty ι] (S : SupportingLines ι)

instance supportPlane_finiteDimensional : FiniteDimensional ℝ (SupportPlane S) :=
  inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ))

def supportBasis : Basis (Fin 2) ℝ (SupportPlane S) := Basis.finTwoProd ℝ

theorem support_basis_weight (t : ℝ) :
    planarWeight (supportBasis S) t = supportNorm S (1,t) := by
  change ‖supportBasis S 0+t • supportBasis S 1‖ = _
  have h₀ : supportBasis S 0 = (1,0) := Basis.finTwoProd_zero ℝ
  have h₁ : supportBasis S 1 = (0,1) := Basis.finTwoProd_one ℝ
  rw [h₀,h₁,show ((1,0):SupportPlane S)+t • ((0,1):SupportPlane S) = (1,t) by
    change (1+(t:ℝ)*0,0+t*1) = _
    simp]
  rfl

theorem support_basis_normalized :
    ‖supportBasis S 0‖ = 1 ∧ ‖supportBasis S 1‖ = 1 := by
  have h₀ : supportBasis S 0 = (1,0) := Basis.finTwoProd_zero ℝ
  have h₁ : supportBasis S 1 = (0,1) := Basis.finTwoProd_one ℝ
  rw [h₀,h₁]
  exact support_axis_normalization S

theorem support_basis_even (t : ℝ) :
    planarWeight (supportBasis S) (-t) = planarWeight (supportBasis S) t := by
  rw [support_basis_weight,support_basis_weight]
  simpa only [neg_one_mul] using (support_plane_signInvariant S 1 t).2

theorem support_log_profile_eq {f : ℝ → ℝ}
    (h : ∀ t, 0 < t → supportNorm S (1,t) = expLogProfile f t) (u : ℝ) :
    Real.log (planarWeight (supportBasis S) (Real.exp u)) = f u := by
  rw [support_basis_weight,h _ (Real.exp_pos u),expLogProfile,Real.log_exp,Real.log_exp]

end FHKL.MarkovV091.Spectral
