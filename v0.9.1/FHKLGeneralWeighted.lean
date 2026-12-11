import FHKLHigher
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Polynomial

noncomputable section

namespace FHKL.MarkovV091.Weighted

/-- The real admissible polynomial class of Section 7, with weight exp(d Q). -/
def admissible (Q : ℝ → ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ d ∧ ∀ t : ℝ, |p.eval t| ≤ Real.exp ((d : ℝ)*Q t)

def jet (Q : ℝ → ℝ) (x : ℝ) (d k : ℕ) : ℝ :=
  sSup (FHKL.derivativeValues (admissible Q) x d k)

theorem jet_bddAbove (Q : ℝ → ℝ) (x : ℝ) (d k : ℕ) :
    BddAbove (FHKL.derivativeValues (admissible Q) x d k) :=
  FHKL.derivativeValues_bdd _ _ _ _ (fun t => Real.exp ((d:ℝ)*Q t)) (fun _ h => h)

theorem derivativeValues_nonempty (Q : ℝ → ℝ) (x : ℝ) (d k : ℕ) :
    (FHKL.derivativeValues (admissible Q) x d k).Nonempty := by
  apply FHKL.derivativeValues_nonempty
  exact ⟨by simp, by intro t; simpa using (Real.exp_nonneg ((d:ℝ)*Q t))⟩

theorem jet_mono {P Q : ℝ → ℝ} (h : P ≤ Q) (x : ℝ) (d k : ℕ) :
    jet P x d k ≤ jet Q x d k := by
  apply csSup_le_csSup (jet_bddAbove Q x d k) (derivativeValues_nonempty P x d k)
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨p,⟨hp.1,?_⟩,rfl⟩
  intro t
  exact (hp.2 t).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (h t) (Nat.cast_nonneg d)))

/-- The monotonicity lemma of the manuscript with identical normalization,
including boundedness proved from finite-degree interpolation. -/
theorem normalized_jet_mono {P Q : ℝ → ℝ} (h : P ≤ Q) (x : ℝ)
    (hx : P x = Q x) (d k : ℕ) :
    Real.exp (-(d:ℝ)*P x) * jet P x d k ≤ Real.exp (-(d:ℝ)*Q x) * jet Q x d k := by
  rw [hx]
  exact mul_le_mul_of_nonneg_left (jet_mono h x d k) (Real.exp_nonneg _)

theorem jet_log_max_one (d k : ℕ) :
    jet (fun t => Real.log (max 1 |t|)) 1 d k = FHKL.KOrder d k := by
  have h : admissible (fun t => Real.log (max 1 |t|)) = FHKL.FHKLAdmissible := by
    funext e p
    unfold admissible FHKL.FHKLAdmissible
    simp only [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  rw [jet, h, FHKL.KOrder]

theorem jet_log_one_add (d k : ℕ) :
    jet (fun t => Real.log (1 + |t|)) 0 d k = FHKL.MOrder d k := by
  have h : admissible (fun t => Real.log (1 + |t|)) = FHKL.HarrisAdmissible := by
    funext e p
    unfold admissible FHKL.HarrisAdmissible
    have hh (t : ℝ) : Real.exp (Real.log (1 + |t|)) = 1 + |t| := Real.exp_log (by positivity)
    simp only [Real.exp_nat_mul, hh]
  rw [jet, h, FHKL.MOrder]

end FHKL.MarkovV091.Weighted

#print axioms FHKL.MarkovV091.Weighted.normalized_jet_mono
#print axioms FHKL.MarkovV091.Weighted.jet_log_max_one
#print axioms FHKL.MarkovV091.Weighted.jet_log_one_add
