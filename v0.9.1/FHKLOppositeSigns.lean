import FHKLNormRoots
import Mathlib.Algebra.Ring.GeomSum

open Filter Polynomial
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091
open FHKL.NormMarkov

/-- For opposite affine values at the center (-1 and 1), the unaligned
root product does not have the claimed normalized value. -/
theorem oppositeSign_root_normSq (d : ℕ) :
    ‖homogeneousRoot d (-1) 1‖^2 = (1:ℝ)/(2*(d:ℝ)+1) := by
  rw [homogeneousRoot_projective d _ _ one_ne_zero,one_pow,div_one,one_mul,
    ← Complex.normSq_eq_norm_sq]
  have h := FHKL.RootWitness.Q_normSq d (-1)
  push_cast at h
  rw [h]
  have hs := geom_sum_mul (-1:ℝ) (2*d+1)
  have hw : (-1:ℝ)^(2*d+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [hw] at hs
  have he : (∑ j ∈ Finset.range (2*d+1), (-1:ℝ)^j) = 1 := by linarith only [hs]
  rw [he]

theorem oppositeSign_root_obstruction (sign : ℕ → ℂ) (hs : ∀ d, ‖sign d‖ = 1) :
    Tendsto (fun d : ℕ => ‖sign d*homogeneousRoot d (-1) 1‖^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun d : ℕ => 2*(d:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  apply (tendsto_inv_atTop_zero.comp ht).congr'
  exact Eventually.of_forall fun d => by
    change (2*(d:ℝ)+1)⁻¹ = ‖sign d*homogeneousRoot d (-1) 1‖^2
    rw [norm_mul,hs,one_mul,oppositeSign_root_normSq,one_div]

end FHKL.MarkovV091
