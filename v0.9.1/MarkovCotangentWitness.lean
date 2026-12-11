import MarkovSublinear
import MarkovCotangentTail

open scoped BigOperators Nat
open Polynomial

noncomputable section

namespace FHKL.MarkovV09

/-- The full finite lower-bound chain: discard some weights, pay at most
(B) for each of the first (k-1) choices, and transfer the resulting weight
to the modulus of the actual complex coefficient. -/
theorem pow_le_factorial_norm_coeff_of_tail {ι : Type*} (s t : Finset ι)
    (w : ι → ℝ) (k : ℕ) (c B : ℝ) (hk : k ≤ s.card) (hst : t ⊆ s)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : 0 ≤ B) (hB' : ∀ i ∈ t, w i ≤ B)
    (hA : 0 ≤ (∑ i ∈ t, w i) - ((k - 1 : ℕ) : ℝ) * B) :
    ((∑ i ∈ t, w i) - ((k - 1 : ℕ) : ℝ) * B) ^ k ≤
      (k ! : ℝ) * ‖(∏ i ∈ s, (1 + C ((c : ℂ) + Complex.I * (w i : ℂ)) * X)).coeff k‖ := by
  classical
  have h0 := factorial_mul_elemSymm_ge_tail_mass t w k B hB
    (fun i hi => ⟨hw i (hst hi),hB' i hi⟩) hA
  refine h0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hprod0 (J : Finset ι) (hJ : J ⊆ s) : 0 ≤ ∏ i ∈ J, w i :=
    Finset.prod_nonneg (fun i hi => hw i (hJ hi))
  have es_le : (∑ J ∈ t.powersetCard k, ∏ i ∈ J, w i) ≤
      ∑ J ∈ s.powersetCard k, ∏ i ∈ J, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powersetCard_mono hst)
      (fun J hJ _ => hprod0 J (Finset.mem_powersetCard.mp hJ).1)
  refine es_le.trans ?_
  have hsum0 : 0 ≤ ∑ J ∈ s.powersetCard k, ∏ i ∈ J, w i :=
    Finset.sum_nonneg (fun J hJ => hprod0 J (Finset.mem_powersetCard.mp hJ).1)
  have heq :
      ‖(∏ i ∈ s, (1 + C (Complex.I * (w i : ℂ)) * X)).coeff k‖ =
        ∑ J ∈ s.powersetCard k, ∏ i ∈ J, w i := by
    rw [coeff_prod_one_add_C_mul_X]
    have hphase :
        (∑ J ∈ s.powersetCard k, ∏ i ∈ J, Complex.I * (w i : ℂ)) =
          Complex.I ^ k * ((∑ J ∈ s.powersetCard k, ∏ i ∈ J, w i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        (Finset.mem_powersetCard.mp hJ).2, Complex.ofReal_prod]
    rw [hphase, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hsum0]
  rw [← heq]
  exact norm_coeff_affine_product_ge s w k c hk

/-- Specialized to the cotangent coefficients of the root-of-unity witness. -/
theorem cotangent_affine_coeff_lower {d k : ℕ} (hk : k ≤ d)
    (c g : ℝ) (hg : 0 ≤ g) (hAvail : 0 ≤ cotTailAvailable k d) :
    ((g / 2) * cotTailAvailable k d) ^ k ≤
      (k ! : ℝ) * ‖(∏ i ∈ Finset.range d,
        (1 + C ((c : ℂ) + Complex.I * ((g / 2 * cotWeight d i : ℝ) : ℂ)) * X)).coeff k‖ := by
  have hsubset : Finset.Ico k d ⊆ Finset.range d :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hform :
      (∑ i ∈ Finset.Ico k d, g / 2 * cotWeight d i) -
          ((k - 1 : ℕ) : ℝ) * (g / 2 * cotTailMax k d) =
        g / 2 * cotTailAvailable k d := by
    rw [← Finset.mul_sum]
    unfold cotTailAvailable cotTail
    ring
  rw [← hform]
  apply pow_le_factorial_norm_coeff_of_tail (Finset.range d) (Finset.Ico k d) _
    k c (g / 2 * cotTailMax k d) (by simpa using hk) hsubset
  · intro i hi
    exact mul_nonneg (by positivity) (cotWeight_bounds (Finset.mem_range.mp hi)).1
  · unfold cotTailMax
    positivity
  · intro i hi
    exact mul_le_mul_of_nonneg_left (cotWeight_le_cotTailMax hi).2 (by positivity)
  · rw [hform]
    exact mul_nonneg (by positivity) hAvail

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.pow_le_factorial_norm_coeff_of_tail
#print axioms FHKL.MarkovV09.cotangent_affine_coeff_lower

