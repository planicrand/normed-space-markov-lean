import FHKLCompletion
import FHKLDirect

open Polynomial FHKL FHKL.RootWitness
namespace FHKL.MarkovV091

/-- All assertions for the explicit normalized root witness, including the
special finite even-degree lower bound and the second term. -/
theorem paper_explicit_witness :
    (∀ d : ℕ, 1 ≤ d → FHKLAdmissible d (P d) ∧ (P d).eval 1 = 0 ∧
      (P d).derivative.eval 1 =
        (∑ j ∈ Finset.Icc 1 d, Real.cot (Real.pi * (j:ℝ) / (2*(d:ℝ)+1)))/2) ∧
    (∀ m : ℕ, 1 ≤ m → (m:ℝ)/Real.pi * Real.log ((m:ℝ)+1) ≤
      (P (2*m)).derivative.eval 1) ∧
    RootSecondTerm ∧
    (∀ (C : ℝ) (d₀ : ℕ), ∃ (d : ℕ) (p : ℝ[X]), d₀ ≤ d ∧
      FHKLAdmissible d p ∧ C*(d:ℝ) < |p.derivative.eval 1|) := by
  refine ⟨?_,?_,Completion.paper_witness_second_term,?_⟩
  · intro d hd
    refine ⟨⟨P_degree d,P_eval_bound d⟩,?_,?_⟩
    · simp only [P, imPoly_eval, Complex.ofReal_one, Q_eval]
      have hn : halfProd d 1 ≠ 0 := by
        intro h
        have hq := Q_normSq d 1
        rw [Complex.ofReal_one, Q_eval, h, div_zero, map_zero] at hq
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hq
        rw [div_self (by positivity : ((2*d+1 : ℕ):ℝ) ≠ 0)] at hq
        norm_num at hq
      rw [div_self hn, Complex.one_im]
    · simp only [P_derivative, Real.cot_eq_cos_div_sin, Finset.sum_div]
  · intro m hm
    rw [P_derivative]
    exact cotSum_even_lower m
  · intro C d₀
    obtain ⟨d,hd,hlt⟩ := cotSum_unbounded C d₀
    refine ⟨d,P d,hd,⟨P_degree d,P_eval_bound d⟩,?_⟩
    rw [← P_derivative] at hlt
    exact hlt.trans_le (le_abs_self _)

end FHKL.MarkovV091
