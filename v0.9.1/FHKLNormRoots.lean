import FHKLNormMarkov
import FHKLCompletionRootLimit

/-! The actual roots-of-unity witness is admissible on the max-norm plane,
including on the exceptional line where its projective formula has a pole. -/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace FHKL.NormMarkov

def roots (d : ℕ) (j : Fin d) : ℂ :=
  RootWitness.zeta d ^ ((j : ℕ)+1)

def homogeneousRoot (d : ℕ) (u v : ℂ) : ℂ :=
  ∏ j : Fin d, (u - roots d j * v) / (1-roots d j)

theorem homogeneousRoot_projective (d : ℕ) (u v : ℂ) (hv : v ≠ 0) :
    homogeneousRoot d u v = v^d * (RootWitness.Q d).eval (u/v) := by
  have hh : (∏ _ : Fin d, v) = v^d := by simp
  rw [homogeneousRoot, RootWitness.Q, Polynomial.eval_prod,
    ← Fin.prod_univ_eq_prod_range, ← hh, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [roots, RootWitness.factor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, div_eq_mul_inv]
  rw [show u - RootWitness.zeta d ^ ((j : ℕ)+1) * v =
    v * (u * v⁻¹ - RootWitness.zeta d ^ ((j : ℕ)+1)) by
      rw [mul_sub, mul_comm v (u * v⁻¹), mul_assoc u, inv_mul_cancel₀ hv, mul_one]
      ring]
  ring

theorem root_norm_le (d : ℕ) (x : ℝ) :
    ‖(RootWitness.Q d).eval (x:ℂ)‖ ≤ (max 1 |x|)^d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq, RootWitness.Q_normSq, ← pow_mul, mul_comm d 2]
  refine (div_le_iff₀ (by positivity)).2 ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range (2*d+1), (max 1 |x|)^(2*d) := by
      apply Finset.sum_le_sum
      intro j hj
      calc
        x^j ≤ |x^j| := le_abs_self _
        _ = |x|^j := abs_pow _ _
        _ ≤ (max 1 |x|)^j := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        _ ≤ (max 1 |x|)^(2*d) :=
          pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by simp [mul_comm]

theorem homogeneousRoot_bound (d : ℕ) (u v : ℝ) :
    ‖homogeneousRoot d (u:ℂ) (v:ℂ)‖ ≤ (max |u| |v|)^d := by
  have hne (b : ℝ) (hb : b ≠ 0) :
      ‖homogeneousRoot d (u:ℂ) (b:ℂ)‖ ≤ (max |u| |b|)^d := by
    rw [homogeneousRoot_projective d _ _ (Complex.ofReal_ne_zero.mpr hb),
      ← Complex.ofReal_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (root_norm_le d (u/b)) (by positivity)).trans ?_
    rw [← mul_pow, mul_max_of_nonneg _ _ (abs_nonneg _), mul_one, abs_div,
      mul_div_cancel₀ _ (abs_ne_zero.mpr hb), max_comm]
  have hclosed : IsClosed {b : ℝ | ‖homogeneousRoot d (u:ℂ) (b:ℂ)‖ ≤ (max |u| |b|)^d} := by
    apply isClosed_le
    · unfold homogeneousRoot
      fun_prop
    · fun_prop
  have hsubset : ({0}ᶜ : Set ℝ) ⊆
      {b : ℝ | ‖homogeneousRoot d (u:ℂ) (b:ℂ)‖ ≤ (max |u| |b|)^d} :=
    fun b hb => hne b (by simpa using hb)
  have hdense : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton _
  exact (closure_minimal hsubset hclosed) (by rw [hdense.closure_eq]; trivial)

theorem roots_admissible (d : ℕ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    admissible (rootProductForm c (roots d)) :=
  rootProduct_admissible_of_bound c (roots d) hc (homogeneousRoot_bound d)

end FHKL.NormMarkov
