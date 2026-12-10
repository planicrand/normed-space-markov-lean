import FHKLWalshLower
import FHKLWalshVertex
import FHKLDirect

/-! Exact sharp dimension-free pointwise sensitivity on the real homogeneous Walsh cube. -/
open Polynomial Finset Filter
open scoped BigOperators Topology
namespace FHKL

noncomputable section

/-- All pointwise sensitivities of homogeneous forms of Boolean-cube norm at most one,
over all finite dimensions. The cube bound on the real cube is equivalent to the bound
on its vertices. -/
def WalshSensitivityValues (d : ℕ) : Set ℝ :=
  {y | ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι),
    letI := ft
    letI := de
    ∃ (a : Finset ι → ℝ) (x : ι → ℝ),
      walshHomogeneous d a ∧ walshBounded a ∧ walshVertex x ∧
        y = ∑ i, |walshPartial a x i|}

/-- The sharp pointwise Walsh sensitivity constant. -/
def S (d : ℕ) : ℝ := sSup (WalshSensitivityValues d)

private theorem WalshSensitivityValues_nonempty (d : ℕ) :
    (WalshSensitivityValues d).Nonempty := by
  refine ⟨0, Fin 0, inferInstance, inferInstance, fun _ => 0, fun _ => 1, ?_⟩
  simp [walshHomogeneous, walshBounded, walshEval, walshVertex]

private theorem hValues_nonempty_walsh (d : ℕ) : (HValues d).Nonempty := by
  refine ⟨0, 0, ⟨by simp, ?_⟩, by simp⟩
  intro t
  simp only [Polynomial.eval_zero, abs_zero]
  positivity

private theorem walshValues_subset_hValues (d : ℕ) :
    WalshSensitivityValues d ⊆ HValues d := by
  rintro r ⟨ι, ft, de, a, x, hh, hb, hx, rfl⟩
  letI := ft
  letI := de
  obtain ⟨p, hp, he⟩ := walshUpper hh hb (x := x) (fun i => (hx i).le)
  refine ⟨p, hp, ?_⟩
  rw [he, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]

private theorem walshValues_bdd (d : ℕ) : BddAbove (WalshSensitivityValues d) :=
  (HValues_bdd_direct d).mono (walshValues_subset_hValues d)

theorem S_le_M (d : ℕ) : S d ≤ M d := by
  apply csSup_le (WalshSensitivityValues_nonempty d)
  intro r hr
  exact le_csSup (HValues_bdd_direct d) (walshValues_subset_hValues d hr)

/-- Every admissible Harris derivative can be approached from below by sensitivities
of real homogeneous Walsh polynomials. -/
theorem harris_derivative_le_S (d : ℕ) (h : ℝ[X]) (hh : HarrisAdmissible d h) :
    |h.derivative.eval 0| ≤ S d := by
  let P := witness d h
  let r : ℕ → ℝ := fun N =>
    (WalshSampling.frac d N / WalshLift.scale d N P) * |h.derivative.eval 0|
  have hr : Tendsto r atTop (𝓝 |h.derivative.eval 0|) := by
    have hlim := (WalshSampling.frac_tendsto_one d).div
      (WalshLift.scale_tendsto_one d P) (one_ne_zero)
    simpa [r] using hlim.mul (tendsto_const_nhds (x := |h.derivative.eval 0|))
  apply le_of_tendsto hr
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  let a := WalshLift.lift d N P
  have hw := witness_admissible d h hh
  have hm : (∑ i : Bool × Fin N, |walshPartial a (fun _ => 1) i|) ∈
      WalshSensitivityValues d := by
    exact ⟨Bool × Fin N, inferInstance, inferInstance, a, fun _ => 1,
      WalshLift.lift_homogeneous d N P, WalshLift.lift_bounded hN hw,
      fun _ => abs_one, rfl⟩
  exact (WalshLift.lift_abs_slope_le d N h hh).trans (le_csSup (walshValues_bdd d) hm)

theorem M_le_S (d : ℕ) : M d ≤ S d := by
  apply csSup_le (hValues_nonempty_walsh d)
  rintro r ⟨h, hh, rfl⟩
  exact harris_derivative_le_S d h hh

/-- The exact, unconditional pointwise optimal-constant identity, including d=0. -/
theorem homogeneous_walsh_sensitivity_eq (d : ℕ) : S d = M d :=
  le_antisymm (S_le_M d) (M_le_S d)

/-- The one-variable projective slopes in the paper, in the growth-only convention. -/
def ProjectiveSlopeValues (d : ℕ) : Set ℝ :=
  {z | ∃ P : ℝ[X], PaperAdmissible d P ∧
    z = |2 * P.derivative.eval 1 - (d : ℝ) * P.eval 1|}

theorem projectiveSlopeValues_eq_hValues (d : ℕ) :
    ProjectiveSlopeValues d = HValues d := by
  ext z
  constructor
  · rintro ⟨P, hP, rfl⟩
    have hp := fhklAdmissible_of_paper d P hP
    exact ⟨reverse d P, reverse_admissible d P hp, by rw [reverse_derivative d P hp.1]⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨witness d h, paper_admissible d _ (witness_admissible d h hh), ?_⟩
    rw [WalshLift.witness_eval_one_zero d h hh, witness_derivative d h hh.1]
    congr 1
    ring

theorem homogeneous_walsh_sensitivity_eq_projective (d : ℕ) :
    S d = sSup (ProjectiveSlopeValues d) := by
  rw [projectiveSlopeValues_eq_hValues]
  exact homogeneous_walsh_sensitivity_eq d

/-- No dimension-free eventual linear upper bound for the sharp pointwise constant. -/
theorem not_S_eventual_linear :
    ¬ ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → S d ≤ C * (d : ℝ) := by
  rintro ⟨C, D, hlinear⟩
  obtain ⟨d, hDd, P, hP, hlt⟩ :=
    paper_counterexample_unconditional ((C + 1)/2) D
  obtain ⟨h, hh, hrel⟩ := upper_transfer d P (fhklAdmissible_of_paper d P hP)
  have hp := harris_derivative_le_S d h hh
  have hCd := hlinear d hDd
  nlinarith


end
end FHKL
