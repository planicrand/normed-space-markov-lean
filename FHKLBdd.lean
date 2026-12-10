import FHKL
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Polynomial.Basic

open Polynomial Finset
namespace FHKL

/-- Finite-degree boundedness of the literal supremum, without RSUpper.  Interpolate
at the distinct integer nodes 0 through d and bound the derivative term by term. -/
theorem KValues_bdd_direct (d : ℕ) : BddAbove (KValues d) := by
  let s := Finset.range (d+1)
  let v : ℕ → ℝ := fun i => (i : ℝ)
  let b : ℕ → ℝ[X] := fun i => Lagrange.basis s v i
  refine ⟨∑ i ∈ s, (max 1 |v i|)^d * |(b i).derivative.eval 1|, ?_⟩
  rintro z ⟨P, hP, rfl⟩
  have hv : Set.InjOn v s := (show Function.Injective v from by
    intro i j h
    change (i : ℝ) = (j : ℝ) at h
    exact_mod_cast h).injOn
  have hd : P.degree < (s.card : WithBot ℕ) := by
    have hdegree := P.degree_le_natDegree
    simp only [s, Finset.card_range]
    exact hdegree.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le hP.1))
  have heq : P = ∑ i ∈ s, Polynomial.C (P.eval (v i)) * b i :=
    Lagrange.eq_interpolate hv hd
  have hder : P.derivative.eval 1 =
      ∑ i ∈ s, P.eval (v i) * (b i).derivative.eval 1 := by
    conv_lhs => rw [heq]
    simp [Polynomial.derivative_mul, Polynomial.eval_finset_sum]
  rw [hder]
  calc
    _ ≤ ∑ i ∈ s, |P.eval (v i) * (b i).derivative.eval 1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hP.2 _) (abs_nonneg _)

end FHKL

open Filter
namespace FHKL
theorem fhklAdmissible_of_paper (d : ℕ) (P : ℝ[X]) (hP : PaperAdmissible d P) :
    FHKLAdmissible d P := by
  constructor
  · by_contra! hd
    let Q : ℝ[X] := X^d
    have hQ : Q ≠ 0 := by simp [Q]
    have hdeg : Q.degree < P.degree := by
      have hP0 : P ≠ 0 := by
        intro he
        simp [he] at hd
      rw [show Q.degree = (d : WithBot ℕ) by simp [Q], Polynomial.degree_eq_natDegree hP0]
      exact_mod_cast hd
    have ht := Polynomial.abs_div_tendsto_atTop_of_degree_gt P Q hdeg hQ
    have hlarge : ∀ᶠ x : ℝ in atTop, 2 ≤ |P.eval x / Q.eval x| :=
      (tendsto_atTop.1 ht) 2
    obtain ⟨x, hx, hxlarge⟩ := ((eventually_ge_atTop (1:ℝ)).and hlarge).exists
    have hx0 : (0:ℝ) ≤ x := by linarith
    have hxpow : (1:ℝ) ≤ x^d :=
      by simpa using (pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) hx d)
    have h1 : |P.eval x| ≤ x^d := by
      simpa [abs_of_nonneg hx0, max_eq_right hxpow] using hP x
    have hxpowpos : 0 < x^d := by linarith
    have h2 : |P.eval x / Q.eval x| ≤ 1 := by
      simp only [Q, eval_pow, eval_X, abs_div, abs_of_nonneg hxpowpos.le]
      exact (div_le_iff₀ hxpowpos).2 (by simpa using h1)
    linarith
  · intro x
    rcases le_total |x| 1 with h | h
    · have hp : |x|^d ≤ (1:ℝ)^d := pow_le_pow_left₀ (abs_nonneg _) h _
      simpa [max_eq_left h, max_eq_left (by simpa using hp : |x| ^ d ≤ 1)] using hP x
    · have hp : (1:ℝ)^d ≤ |x|^d := pow_le_pow_left₀ (by norm_num) h _
      simpa [max_eq_right h, max_eq_right (by simpa using hp : 1 ≤ |x| ^ d)] using hP x

theorem paperAdmissible_iff_fhklAdmissible (d : ℕ) (P : ℝ[X]) :
    PaperAdmissible d P ↔ FHKLAdmissible d P :=
  ⟨fhklAdmissible_of_paper d P, paper_admissible d P⟩

end FHKL
