import FHKLGeneralWeighted
import FHKLRootWitness
import Mathlib.Tactic.Ring

open Polynomial
open scoped ComplexConjugate

noncomputable section

namespace FHKL.MarkovV091.Weighted

/-- Finite degree-budget step in the degree-deficit proposition. -/
theorem jet_degree_budget_mono (Q : ℝ → ℝ) (hQ : ∀ t, 0 ≤ Q t)
    {n d k : ℕ} {θ : ℝ} (hn : n ≤ d) (hθ : (n:ℝ) ≤ (d:ℝ)*θ) (x : ℝ) :
    jet Q x n k ≤ jet (fun t => θ * Q t) x d k := by
  apply csSup_le_csSup (jet_bddAbove _ _ _ _) (derivativeValues_nonempty _ _ _ _)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨p,⟨hp.1.trans hn, ?_⟩,rfl⟩
  intro t
  apply (hp.2 t).trans
  apply Real.exp_le_exp.mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hθ (hQ t)

private theorem polyDeriv_imPoly (k : ℕ) (p : ℂ[X]) :
    FHKL.polyDeriv k (FHKL.RootWitness.imPoly p) =
      FHKL.RootWitness.imPoly ((derivative^[k]) p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [FHKL.polyDeriv_succ, Function.iterate_succ_apply', ih, FHKL.RootWitness.imPoly_derivative]

/-- The exact finite real-polynomial witness step: for any complex jet attaining a
given modulus, a single phase and coefficient projection realizes that modulus. -/
theorem complex_ordinary_jet_le_real_weighted_jet (Q : ℝ → ℝ) (x : ℝ) (d k : ℕ)
    (p : ℂ[X]) (hdeg : p.natDegree ≤ d)
    (hp : ∀ t : ℝ, ‖p.eval (t : ℂ)‖ ≤ Real.exp ((d : ℝ) * Q t)) :
    ‖((derivative^[k]) p).eval (x:ℂ)‖ ≤ jet Q x d k := by
  let z := ((derivative^[k]) p).eval (x:ℂ)
  by_cases hz : z = 0
  · have hmem : 0 ∈ FHKL.derivativeValues (admissible Q) x d k := by
      refine ⟨0, ⟨by simp, ?_⟩, ?_⟩
      · intro t
        simpa using Real.exp_nonneg ((d:ℝ)*Q t)
      · induction k with
        | zero => simp
        | succ k ih =>
          have hzero : FHKL.polyDeriv k (0 : ℝ[X]) = 0 := by
            clear ih
            induction k with
            | zero => rfl
            | succ m _ => simp
          simp [hzero]
    change ‖z‖ ≤ jet Q x d k
    rw [hz, norm_zero]
    exact le_csSup (jet_bddAbove Q x d k) hmem
  let a : ℂ := Complex.I * (conj z / (‖z‖ : ℂ))
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have ha : ‖a‖ = 1 := by
    simp [a, hn]
  have haz : a * z = Complex.I * (‖z‖ : ℂ) := by
    rw [show a*z = Complex.I * ((z * conj z) / (‖z‖ : ℂ)) by unfold a; ring,
      Complex.mul_conj']
    have hc : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    rw [pow_two, mul_div_cancel_right₀ _ hc]
  let q := FHKL.RootWitness.imPoly (C a * p)
  have hq : admissible Q d q := by
    refine ⟨(FHKL.RootWitness.imPoly_degree _).trans
      ((Polynomial.natDegree_C_mul_le a p).trans hdeg), ?_⟩
    intro t
    change |(FHKL.RootWitness.imPoly (C a * p)).eval t| ≤ _
    rw [FHKL.RootWitness.imPoly_eval, Polynomial.eval_mul, Polynomial.eval_C]
    exact (Complex.abs_im_le_norm _).trans (by simpa [norm_mul, ha] using hp t)
  apply le_csSup (jet_bddAbove Q x d k)
  refine ⟨q, hq, ?_⟩
  symm
  change |(FHKL.polyDeriv k (FHKL.RootWitness.imPoly (C a * p))).eval x| = ‖z‖
  rw [polyDeriv_imPoly, FHKL.RootWitness.imPoly_eval, iterate_derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]
  change |(a*z).im| = ‖z‖
  simp [haz, abs_of_nonneg (norm_nonneg z)]

end FHKL.MarkovV091.Weighted

#print axioms FHKL.MarkovV091.Weighted.jet_degree_budget_mono
#print axioms FHKL.MarkovV091.Weighted.complex_ordinary_jet_le_real_weighted_jet
