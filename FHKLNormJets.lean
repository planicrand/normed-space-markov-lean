import FHKLNormMarkov
import FHKLCompletionCalculus

/-! Polynomial and derivative bridges for genuine multilinear diagonals. -/

open Polynomial Set Filter
open scoped Topology
noncomputable section
namespace FHKL.NormMarkov

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Expand a multilinear diagonal on an affine slice, by subsets of the slots. -/
def slicePoly {d : ℕ} (A : Form X d) (x y : X) : ℝ[X] :=
  ∑ S : Finset (Fin d), C (A (S.piecewise (fun _ => y) (fun _ => x))) * Polynomial.X ^ S.card

theorem slicePoly_degree {d : ℕ} (A : Form X d) (x y : X) :
    (slicePoly A x y).natDegree ≤ d := by
  unfold slicePoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro S _
  calc
    _ ≤ (C (A (S.piecewise (fun _ => y) (fun _ => x)))).natDegree +
        (Polynomial.X ^ S.card : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
    _ = S.card := by simp
    _ ≤ d := by simpa using S.card_le_univ

theorem slicePoly_eval {d : ℕ} (A : Form X d) (x y : X) (t : ℝ) :
    (slicePoly A x y).eval t = diagonal A (x+t • y) := by
  classical
  rw [slicePoly, Polynomial.eval_finset_sum, diagonal]
  have hd := A.toMultilinearMap.map_add_univ (fun _ => t • y) (fun _ => x)
  change A (fun i => t • y+x) = ∑ S : Finset (Fin d),
    A (S.piecewise (fun _ => t • y) (fun _ => x)) at hd
  rw [show (fun _ : Fin d => x+t • y) = (fun _ => t • y+x) by ext; rw [add_comm], hd]
  apply Finset.sum_congr rfl
  intro S _
  have hp : S.piecewise (fun _ => t • y) (fun _ => x) =
      fun j => (if j ∈ S then t else 1) • (S.piecewise (fun _ => y) (fun _ => x)) j := by
    funext j
    by_cases hj : j ∈ S <;> simp [Finset.piecewise, hj]
  rw [hp, A.map_smul_univ]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul, Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [Finset.prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]

theorem iteratedDeriv_eval_eq (k : ℕ) (p : ℝ[X]) :
    iteratedDeriv k (fun t : ℝ => p.eval t) = fun t => (polyDeriv k p).eval t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, polyDeriv_succ]
    funext t
    exact Polynomial.deriv _

theorem directional_eq_eval {d : ℕ} (A : Form X d) (x y : X) (k : ℕ) :
    directional k A x y = (polyDeriv k (slicePoly A x y)).eval 0 := by
  unfold directional
  simp_rw [← slicePoly_eval A x y, iteratedDeriv_eval_eq]

theorem slicePoly_harris {d : ℕ} (A : Form X d) (hA : admissible A) {x y : X}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : HarrisAdmissible d (slicePoly A x y) := by
  refine ⟨slicePoly_degree A x y, fun t => ?_⟩
  rw [slicePoly_eval]
  refine (hA _).trans (pow_le_pow_left₀ (norm_nonneg _) ?_ _)
  calc
    ‖x+t • y‖ ≤ ‖x‖ + ‖t • y‖ := norm_add_le _ _
    _ ≤ 1 + |t| := by
      rw [norm_smul, Real.norm_eq_abs]
      nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr hy)]

theorem bounded_derivativeValues (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d k : ℕ) : BddAbove (derivativeValues X d k) := by
  have hb : BddAbove (FHKL.derivativeValues HarrisAdmissible 0 d k) :=
    FHKL.MOrder_bdd _ _
  obtain ⟨B, hB⟩ := hb
  use max 0 B
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · exact le_max_left _ _
  obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hv
  refine le_trans (hB ?_) (le_max_right _ _)
  exact ⟨slicePoly A x y, slicePoly_harris A hA hx hy, congrArg abs (directional_eq_eval A x y k)⟩

end FHKL.NormMarkov
