import FHKLWeightedTransfer
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Polynomial Set
open scoped Topology

noncomputable section
namespace FHKL.MarkovV091.Weighted

theorem iteratedDeriv_eval_complex (k : ℕ) (p : ℂ[X]) :
    iteratedDeriv k (fun z : ℂ => p.eval z) =
      fun z : ℂ => ((derivative^[k]) p).eval z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext z
    exact ((derivative^[k]) p).deriv

theorem locally_uniform_iteratedDeriv {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn g f atTop univ)
    (hg : ∀ d, ContDiff ℂ ⊤ (g d)) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun d => iteratedDeriv k (g d))
      (iteratedDeriv k f) atTop univ := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    have hh : ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv k (g n)) univ :=
      Eventually.of_forall fun n =>
        ((hg n).differentiable_iteratedDeriv k (by simp)).differentiableOn
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hh isOpen_univ

def degreeLog (d : ℕ) : ℝ := (d : ℝ) * Real.log d

def scaledComplexWitness (Q : ℝ → ℝ) (x : ℝ) (Ω : ℕ → ℂ[X]) (d : ℕ) (z : ℂ) : ℂ :=
  (Real.exp (-(d : ℝ) * Q x) : ℂ) * (Ω d).eval ((x : ℂ) + (degreeLog d)⁻¹ * z)

theorem scaledComplexWitness_jet_norm (Q : ℝ → ℝ) (x : ℝ) (Ω : ℕ → ℂ[X])
    {d : ℕ} (dk : 2 ≤ d) (k : ℕ) :
    ‖iteratedDeriv k (scaledComplexWitness Q x Ω d) 0‖ =
      (Real.exp (-(d:ℝ)*Q x) * ((degreeLog d)⁻¹)^k) *
        ‖((derivative^[k]) (Ω d)).eval (x:ℂ)‖ := by
  have htwo : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast dk
  have hL : 0 < degreeLog d :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hEval : ContDiff ℂ k (fun z : ℂ => (Ω d).eval z) :=
    (AnalyticOnNhd.eval_polynomial (Ω d)).contDiff
  have hbase : ContDiff ℂ k (fun z : ℂ => (Ω d).eval (z + (x:ℂ))) :=
    hEval.comp (by fun_prop)
  have hscaled : ContDiff ℂ k
      (fun z : ℂ => (Ω d).eval ((x:ℂ) + ((degreeLog d)⁻¹ : ℝ) * z)) :=
    hEval.comp (by fun_prop)
  unfold scaledComplexWitness
  rw [iteratedDeriv_const_mul hscaled.contDiffAt]
  have he : (fun z : ℂ => (Ω d).eval ((x : ℂ) + ((degreeLog d)⁻¹ : ℝ) * z)) =
      fun z : ℂ => (fun v : ℂ => (Ω d).eval (v+(x:ℂ))) (((degreeLog d)⁻¹ : ℝ)*z) := by
    funext z
    rw [add_comm]
  rw [he, iteratedDeriv_comp_const_mul hbase]
  simp only [mul_zero]
  rw [iteratedDeriv_comp_add_const k (fun z : ℂ => (Ω d).eval z) (x:ℂ),
    iteratedDeriv_eval_complex]
  simp [norm_pow, abs_of_pos hL, Complex.norm_exp, mul_assoc]

/-- Complete witness transfer, stated as an eventual lower bound for each strict
subtarget, the pointwise characterization of the lower-limit inequality. -/
theorem eventual_lower_of_scaled_complex_witness
    (Q : ℝ → ℝ) (x : ℝ) (Ω : ℕ → ℂ[X]) (c : ℂ) (k : ℕ)
    (hΩ : ∀ d, (Ω d).natDegree ≤ d ∧
      ∀ t : ℝ, ‖(Ω d).eval (t:ℂ)‖ ≤ Real.exp ((d:ℝ)*Q t))
    (h : TendstoLocallyUniformlyOn (scaledComplexWitness Q x Ω)
      (fun z => Complex.exp (c*z)) atTop univ)
    {b : ℝ} (hb : b < ‖c‖^k) :
    ∀ᶠ d : ℕ in atTop,
      b ≤ (Real.exp (-(d:ℝ)*Q x) * ((degreeLog d)⁻¹)^k) * jet Q x d k := by
  have hd (d : ℕ) : ContDiff ℂ ⊤ (scaledComplexWitness Q x Ω d) := by
    unfold scaledComplexWitness
    have hv : ContDiff ℂ ⊤ (fun z : ℂ => (Ω d).eval z) :=
      (AnalyticOnNhd.eval_polynomial (Ω d)).contDiff
    exact contDiff_const.mul (hv.comp (by fun_prop))
  have ht := ((locally_uniform_iteratedDeriv h hd k).tendsto_at (mem_univ (0:ℂ))).norm
  have htarget : ‖iteratedDeriv k (fun z : ℂ => Complex.exp (c*z)) 0‖ = ‖c‖^k := by
    simp [iteratedDeriv_cexp_const_mul, norm_pow]
  rw [htarget] at ht
  have hem : ∀ᶠ d in atTop, b < ‖iteratedDeriv k (scaledComplexWitness Q x Ω d) 0‖ :=
    ht.eventually (lt_mem_nhds hb)
  filter_upwards [hem, eventually_ge_atTop (2:ℕ)] with d he hdeg
  rw [scaledComplexWitness_jet_norm Q x Ω hdeg] at he
  exact he.le.trans (mul_le_mul_of_nonneg_left
    (complex_ordinary_jet_le_real_weighted_jet Q x d k (Ω d) (hΩ d).1 (hΩ d).2)
    (by
      have htwo : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg
      have hL : 0 ≤ degreeLog d :=
        (mul_pos (by linarith) (Real.log_pos (by linarith))).le
      positivity))

/-- The corner-phase specialization of the witness-transfer lemma. -/
theorem corner_witness_transfer (Q : ℝ → ℝ) (x : ℝ) (Ω : ℕ → ℂ[X])
    (κ σ : ℝ) (hκ : 0 < κ) (hσ : |σ| = 1) (k : ℕ)
    (hΩ : ∀ d, (Ω d).natDegree ≤ d ∧
      ∀ t : ℝ, ‖(Ω d).eval (t:ℂ)‖ ≤ Real.exp ((d:ℝ)*Q t))
    (h : TendstoLocallyUniformlyOn (scaledComplexWitness Q x Ω)
      (fun z => Complex.exp ((((σ*κ/Real.pi : ℝ) : ℂ)*Complex.I)*z)) atTop univ)
    {b : ℝ} (hb : b < (κ/Real.pi)^k) :
    ∀ᶠ d : ℕ in atTop,
      b ≤ (Real.exp (-(d:ℝ)*Q x) * ((degreeLog d)⁻¹)^k) * jet Q x d k := by
  apply eventual_lower_of_scaled_complex_witness Q x Ω _ k hΩ h
  simpa [abs_div, abs_mul, hσ, abs_of_pos hκ, abs_of_pos Real.pi_pos] using hb

end FHKL.MarkovV091.Weighted

#print axioms FHKL.MarkovV091.Weighted.eventual_lower_of_scaled_complex_witness

#print axioms FHKL.MarkovV091.Weighted.corner_witness_transfer
