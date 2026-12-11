import FHKL
import Mathlib.RingTheory.Polynomial.Basic

/-! The full projective equivalence on the space of polynomials of degree at most d. -/

open Polynomial Set
noncomputable section
namespace FHKL.MarkovV091

private theorem fwd_degree (d : ℕ) (p : ℝ[X]) : (FHKL.forward d p 1).natDegree ≤ d := by
  unfold FHKL.forward
  apply FHKL.projective_degree
  · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
  · exact (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (by simp))

private theorem rev_degree (d : ℕ) (p : ℝ[X]) : (FHKL.reverse d p).natDegree ≤ d := by
  unfold FHKL.reverse
  apply FHKL.projective_degree
  · exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

private theorem eq_of_eval_off_singleton (a : ℝ) (p q : ℝ[X])
    (h : ∀ x : ℝ, x ≠ a → p.eval x = q.eval x) : p = q := by
  let S : Set ℝ := {x | p.eval x = q.eval x}
  have hs : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  have hsub : ({a} : Set ℝ)ᶜ ⊆ S := fun x hx => h x (by simpa using hx)
  have hc := closure_minimal hsub hs
  rw [(dense_compl_singleton a).closure_eq] at hc
  exact Polynomial.funext (fun x => hc (Set.mem_univ x))

private theorem fwd_eval {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {x : ℝ} (hx : x + 1 ≠ 0) :
    (FHKL.forward d p 1).eval x = ((x+1)/2)^d * p.eval ((x-1)/(x+1)) := by
  have h : (C (1/2 : ℝ) * (X+1)).eval x ≠ 0 := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact mul_ne_zero (by norm_num) hx
  unfold FHKL.forward
  rw [FHKL.projective_eval d p _ _ x hp h]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [show (1/2 : ℝ) * (x-1) / ((1/2) * (x+1)) = (x-1)/(x+1) by field_simp]
  ring

private theorem rev_eval {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {x : ℝ} (hx : 1-x ≠ 0) :
    (FHKL.reverse d p).eval x = (1-x)^d * p.eval ((1+x)/(1-x)) := by
  unfold FHKL.reverse
  rw [FHKL.projective_eval d p _ _ x hp (by simpa using hx)]
  simp

theorem projective_reverse_forward (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    FHKL.reverse d (FHKL.forward d p 1) = p := by
  apply eq_of_eval_off_singleton 1
  intro x hx
  have hx' : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  let y := (1+x)/(1-x)
  have hy : y + 1 = 2/(1-x) := by dsimp [y]; field_simp; ring
  have hy0 : y + 1 ≠ 0 := by rw [hy]; exact div_ne_zero (by norm_num) hx'
  have ha : (y-1)/(y+1) = x := by rw [hy]; dsimp [y]; field_simp; ring
  rw [rev_eval (fwd_degree d p) hx']
  change (1-x)^d * (FHKL.forward d p 1).eval y = _
  rw [fwd_eval hp hy0, ha, hy, show (2/(1-x)/2 : ℝ) = 1/(1-x) by field_simp,
    ← mul_assoc, ← mul_pow, mul_one_div_cancel hx', one_pow, one_mul]

theorem projective_forward_reverse (d : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    FHKL.forward d (FHKL.reverse d p) 1 = p := by
  apply eq_of_eval_off_singleton (-1)
  intro x hx
  have hx' : x+1 ≠ 0 := by intro he; apply hx; linarith
  let y := (x-1)/(x+1)
  have hy : 1-y = 2/(x+1) := by dsimp [y]; field_simp; ring
  have hy0 : 1-y ≠ 0 := by rw [hy]; exact div_ne_zero (by norm_num) hx'
  have ha : (1+y)/(1-y) = x := by rw [hy]; dsimp [y]; field_simp; ring
  rw [fwd_eval (rev_degree d p) hx']
  change ((x+1)/2)^d * (FHKL.reverse d p).eval y = _
  rw [rev_eval hp hy0, ha, hy, ← mul_assoc, ← mul_pow,
    div_mul_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0), div_self hx', one_pow, one_mul]

/-- The underlying linear isomorphism is defined on the whole degree-bounded
space, not just on its two norm balls. -/
def projectiveLinearEquiv (d : ℕ) : Polynomial.degreeLE ℝ (d : WithBot ℕ) ≃ₗ[ℝ]
    Polynomial.degreeLE ℝ (d : WithBot ℕ) where
  toFun p := ⟨FHKL.forward d p.val 1, Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_of_natDegree_le (fwd_degree d p.val))⟩
  invFun p := ⟨FHKL.reverse d p.val, Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_le_of_natDegree_le (rev_degree d p.val))⟩
  left_inv p := Subtype.ext (projective_reverse_forward d p.val
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)))
  right_inv p := Subtype.ext (projective_forward_reverse d p.val
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)))
  map_add' p q := by
    apply Subtype.ext
    change FHKL.forward d (p.val + q.val) 1 = _
    simp [FHKL.forward, FHKL.projective, Polynomial.coeff_add, Polynomial.C_add,
      add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    apply Subtype.ext
    change FHKL.forward d (c • p.val) 1 = c • FHKL.forward d p.val 1
    simp [FHKL.forward, FHKL.projective,
      Polynomial.C_mul, Polynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

theorem paper_projective_formula (d : ℕ) (p : ℝ[X]) :
    FHKL.forward d p 1 = C ((2:ℝ)⁻¹^d) *
      ∑ j ∈ Finset.range (d+1), C (p.coeff j) * (X-1)^j * (X+1)^(d-j) := by
  unfold FHKL.forward FHKL.projective
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [one_div, mul_pow, ← Polynomial.C_pow]
  rw [show (2:ℝ)⁻¹^d = (2:ℝ)⁻¹^j * (2:ℝ)⁻¹^(d-j) by rw [← pow_add, Nat.add_sub_of_le hj'],
    Polynomial.C_mul]
  ring

/-- Both weighted classes and the exact value and derivative at the basepoint. -/
theorem paper_projective_lemma (d : ℕ) (p : Polynomial.degreeLE ℝ (d : WithBot ℕ)) :
    (FHKL.HarrisAdmissible d p.val ↔ FHKL.FHKLAdmissible d (projectiveLinearEquiv d p).val) ∧
      ((projectiveLinearEquiv d p).val).eval 1 = p.val.eval 0 ∧
      ((projectiveLinearEquiv d p).val).derivative.eval 1 =
        ((d:ℝ)*p.val.eval 0 + p.val.derivative.eval 0)/2 := by
  have hp := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.property)
  change (FHKL.HarrisAdmissible d p.val ↔ FHKL.FHKLAdmissible d (FHKL.forward d p.val 1)) ∧
    (FHKL.forward d p.val 1).eval 1 = p.val.eval 0 ∧ _
  refine ⟨⟨fun h => FHKL.forward_admissible d p.val 1 h (by norm_num), ?_⟩, ?_, ?_⟩
  · intro h
    simpa only [projective_reverse_forward d p.val hp] using
      FHKL.reverse_admissible d (FHKL.forward d p.val 1) h
  · rw [fwd_eval hp (by norm_num)]
    norm_num
  · simpa using FHKL.forward_derivative d p.val 1 hp

end FHKL.MarkovV091
