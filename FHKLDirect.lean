import FHKL
import FHKLRootWitness
import FHKLCotRoot
import FHKLBdd

/-!
# Unconditional refutation of the FHKL eventual linear bound

This replaces the hypothesis-bearing refutation of v0.1 with a direct,
kernel-checked proof based on the normalized upper-half product over the
(2d+1)-st roots of unity. The v0.1 transport proofs remain available in FHKL.
-/

namespace FHKL

/-- The explicit roots-of-unity polynomial obeys the original growth bound. -/
theorem rootWitness_paperAdmissible (d : ℕ) : PaperAdmissible d (RootWitness.P d) :=
  paper_admissible d _ ⟨RootWitness.P_degree d, RootWitness.P_eval_bound d⟩

/-- For every proposed slope and every starting degree there is a counterexample. -/
theorem paper_counterexample_unconditional (C : ℝ) (D : ℕ) :
    ∃ d : ℕ, D ≤ d ∧ ∃ P : Polynomial ℝ,
      PaperAdmissible d P ∧ C * (d : ℝ) < |P.derivative.eval 1| := by
  obtain ⟨d, hd, h⟩ := cotSum_unbounded C D
  refine ⟨d, hd, RootWitness.P d, rootWitness_paperAdmissible d, ?_⟩
  rw [← RootWitness.P_derivative d] at h
  exact lt_of_lt_of_le h (le_abs_self _)

/-- The exact original growth-only assertion of v0.1, now with no hypotheses. -/
theorem not_paper_eventual_linear :
    ¬ ∃ C : ℝ, ∃ D : ℕ,
      ∀ d : ℕ, D ≤ d → ∀ P : Polynomial ℝ,
        PaperAdmissible d P → |P.derivative.eval 1| ≤ C * (d : ℝ) := by
  rintro ⟨C, D, h⟩
  obtain ⟨d, hd, P, hp, hlt⟩ := paper_counterexample_unconditional C D
  exact (not_lt_of_ge (h d hd P hp)) hlt

/-- The forbidden eventual bound stated as a named proposition. -/
def PaperEventuallyLinear : Prop :=
  ∃ C : ℝ, ∃ D : ℕ,
    ∀ d : ℕ, D ≤ d → ∀ P : Polynomial ℝ,
      PaperAdmissible d P → |P.derivative.eval 1| ≤ C * (d : ℝ)

theorem not_PaperEventuallyLinear : ¬ PaperEventuallyLinear := not_paper_eventual_linear

/-- The supremum version also needs neither external Révész–Sarantopoulos input. -/
theorem not_K_eventual_linear_unconditional :
    ¬ ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → K d ≤ C * (d : ℝ) := by
  rintro ⟨C, D, h⟩
  obtain ⟨d, hd, hcot⟩ := cotSum_unbounded C D
  rw [← RootWitness.P_derivative d] at hcot
  have hw : FHKLAdmissible d (RootWitness.P d) :=
    ⟨RootWitness.P_degree d, RootWitness.P_eval_bound d⟩
  have hK : |(RootWitness.P d).derivative.eval 1| ≤ K d :=
    le_csSup (KValues_bdd_direct d) ⟨RootWitness.P d, hw, rfl⟩
  exact (not_lt_of_ge ((le_abs_self _).trans (hK.trans (h d hd)))) hcot

end FHKL
