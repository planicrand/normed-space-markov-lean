import FHKLModalRadius
import FHKLProportionalFinite
import Mathlib.Tactic.Linarith

open Polynomial Finset

noncomputable section
namespace FHKL.MarkovV091.Proportional

/-- Positive coefficients up to the degree, and ordinary log-concavity of coefficients. -/
def PositiveLogConcave (p : ℝ[X]) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ (∀ j ≤ d, 0 < p.coeff j) ∧
    ∀ j, p.coeff j * p.coeff (j+2) ≤ (p.coeff (j+1))^2

theorem coeff_nonneg_of_certificate {p : ℝ[X]} {d : ℕ} (h : PositiveLogConcave p d)
    (j : ℕ) : 0 ≤ p.coeff j := by
  by_cases hj : j ≤ d
  · exact (h.2.1 j hj).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (lt_of_not_ge hj))]

private theorem coeff_mul_affine_zero (t : ℝ) (p : ℝ[X]) :
    ((1 + C t*X)*p).coeff 0 = p.coeff 0 := by
  rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

private theorem coeff_mul_affine_succ (t : ℝ) (p : ℝ[X]) (j : ℕ) :
    ((1 + C t*X)*p).coeff (j+1) = p.coeff (j+1) + t*p.coeff j := by
  rw [add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

private theorem cross_of_logConcave {p : ℝ[X]} {d : ℕ} (h : PositiveLogConcave p d)
    (j : ℕ) : p.coeff j * p.coeff (j+3) ≤ p.coeff (j+1) * p.coeff (j+2) := by
  by_cases hd : j+3 ≤ d
  · have hp₁ := h.2.1 (j+1) (by omega)
    have hp₂ := h.2.1 (j+2) (by omega)
    have he := mul_le_mul (h.2.2 j) (h.2.2 (j+1))
      (mul_nonneg (coeff_nonneg_of_certificate h _) (coeff_nonneg_of_certificate h _))
      (sq_nonneg (p.coeff (j+1)))
    apply (mul_le_mul_iff_right₀ (mul_pos hp₁ hp₂)).mp
    calc
      _ = (p.coeff j*p.coeff (j+2)) * (p.coeff (j+1)*p.coeff (j+3)) := by ring
      _ ≤ (p.coeff (j+1))^2 * (p.coeff (j+2))^2 := he
      _ = _ := by ring
  · rw [coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (lt_of_not_ge hd)), mul_zero]
    exact mul_nonneg (coeff_nonneg_of_certificate h _) (coeff_nonneg_of_certificate h _)

theorem positiveLogConcave_mul_affine {p : ℝ[X]} {d : ℕ} (h : PositiveLogConcave p d)
    {t : ℝ} (ht : 0 < t) : PositiveLogConcave ((1+C t*X)*p) (d+1) := by
  refine ⟨?_,?_,?_⟩
  · apply (Polynomial.natDegree_mul_le).trans
    have h₁ : (1+C t*X).natDegree ≤ 1 := by
      exact Polynomial.natDegree_add_le_of_degree_le (by simp)
        (by simpa using Polynomial.natDegree_C_mul_le t X)
    have hd := h.1
    omega
  · intro j hj
    cases j with
    | zero => rw [coeff_mul_affine_zero]; exact h.2.1 0 (Nat.zero_le _)
    | succ j =>
      rw [coeff_mul_affine_succ]
      exact add_pos_of_nonneg_of_pos (coeff_nonneg_of_certificate h _) (mul_pos ht (h.2.1 _ (by omega)))
  · intro j
    cases j with
    | zero =>
      simp only [coeff_mul_affine_zero, coeff_mul_affine_succ]
      have h₀ := h.2.2 0
      have h₁ := mul_nonneg ht.le (mul_nonneg (coeff_nonneg_of_certificate h 0)
        (coeff_nonneg_of_certificate h 1))
      have h₂ := mul_nonneg (sq_nonneg t) (sq_nonneg (p.coeff 0))
      nlinarith only [h₀,h₁,h₂]
    | succ j =>
      simp only [coeff_mul_affine_succ]
      have h₀ := h.2.2 (j+1)
      have h₁ := mul_nonneg ht.le (sub_nonneg.mpr (cross_of_logConcave h j))
      have h₂ := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (h.2.2 j))
      nlinarith only [h₀,h₁,h₂]

theorem positiveLogConcave_prod_affine {ι : Type*} (s : Finset ι) (t : ι → ℝ)
    (ht : ∀ i ∈ s, 0 < t i) :
    PositiveLogConcave (∏ i ∈ s, (1+C (t i)*X)) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.card_empty] using
      (show PositiveLogConcave (1 : ℝ[X]) 0 from by
        refine ⟨by simp, ?_, ?_⟩
        · intro j hj
          have he : j = 0 := by omega
          simp [he]
        · intro j
          simp [coeff_one])
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact positiveLogConcave_mul_affine
      (ih (fun j hj => ht j (Finset.mem_insert_of_mem hj))) (ht i (Finset.mem_insert_self _ _))

/-- The actual cotangent elementary symmetric coefficients admit a modal radius. -/
theorem exists_cotangent_modal_radius {d k : ℕ} (hk : k ≤ d) :
    ∃ r : ℝ, 0 < r ∧
      (∑ j ∈ Finset.range (d+1),
        (∑ T ∈ (Finset.range d).powersetCard j, ∏ i ∈ T, FHKL.MarkovV09.cotWeight d i)*r^j) ≤
      (d+1:ℝ) * ((∑ T ∈ (Finset.range d).powersetCard k, ∏ i ∈ T,
        FHKL.MarkovV09.cotWeight d i)*r^k) := by
  let q : ℝ[X] := ∏ i ∈ Finset.range d, (1+C (FHKL.MarkovV09.cotWeight d i)*X)
  have h : PositiveLogConcave q d := by
    simpa only [q,Finset.card_range] using positiveLogConcave_prod_affine (Finset.range d)
      (FHKL.MarkovV09.cotWeight d) (fun _ hj => cotWeight_pos (Finset.mem_range.mp hj))
  obtain ⟨r,hr,hm⟩ := exists_modal_radius_sum_bound (fun j => q.coeff j) hk
    h.2.1 (fun j _ => h.2.2 j)
  refine ⟨r,hr,?_⟩
  simpa only [q,FHKL.MarkovV09.coeff_prod_one_add_C_mul_X] using hm

end FHKL.MarkovV091.Proportional

#print axioms FHKL.MarkovV091.Proportional.positiveLogConcave_prod_affine
#print axioms FHKL.MarkovV091.Proportional.exists_cotangent_modal_radius
