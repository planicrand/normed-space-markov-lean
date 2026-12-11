import FHKLStieltjesMoments
import Mathlib.Analysis.SpecialFunctions.Bernstein

open Polynomial MeasureTheory Filter Set
open scoped Topology unitInterval
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Compact coordinate used by the Hausdorff moment argument. -/
def compactResolvent (x₀ : ℝ) (h₀ : 0 < x₀) (t : ℝ) : I :=
  ⟨x₀ * resolvent x₀ t, by
    have hp := resolvent_pos h₀ t
    refine ⟨mul_nonneg h₀.le hp.le,?_⟩
    unfold resolvent
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith [sq_nonneg t]⟩

theorem continuous_compactResolvent {x₀ : ℝ} (h₀ : 0 < x₀) :
    Continuous (compactResolvent x₀ h₀) := by
  apply Continuous.subtype_mk
  exact continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).inv₀
    (fun _ => by positivity))

private theorem continuousEval_integrable {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M) {x₀ : ℝ} (h₀ : 0 < x₀) (g : C(I,ℝ)) :
    Integrable (fun t : ℝ => (h t * g (compactResolvent x₀ h₀ t)) * resolvent x₀ t) := by
  have hR : Continuous (resolvent x₀) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by positivity)
  apply ((resolvent_integrable h₀).const_mul (M*‖g‖)).mono'
    (((hh.mul (g.continuous.comp (continuous_compactResolvent h₀))).mul hR).aestronglyMeasurable)
  filter_upwards with t
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (resolvent_pos h₀ t)]
  apply mul_le_mul_of_nonneg_right _ (resolvent_pos h₀ t).le
  apply mul_le_mul (hM t) _ (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
  simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm (compactResolvent x₀ h₀ t)

theorem polynomial_moment_zero {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M) {x₀ : ℝ} (h₀ : 0 < x₀)
    (hZ : ∀ n : ℕ, ∫ t : ℝ, (h t * resolvent x₀ t ^ n) * resolvent x₀ t = 0)
    (p : ℝ[X]) :
    ∫ t : ℝ, (h t * p.eval (compactResolvent x₀ h₀ t : ℝ)) * resolvent x₀ t = 0 := by
  let A := fun p : ℝ[X] => fun t : ℝ =>
    (h t * p.eval (compactResolvent x₀ h₀ t : ℝ)) * resolvent x₀ t
  have hI (p : ℝ[X]) : Integrable (A p) :=
    continuousEval_integrable hh hM h₀ (p.toContinuousMapOn I)
  change (∫ t : ℝ, A p t) = 0
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : A (p+q) = fun t => A p t + A q t := by
      funext t
      simp only [A, Polynomial.eval_add]
      ring
    rw [he, integral_add (hI p) (hI q), hp, hq, add_zero]
  | monomial n a =>
    have he : A (monomial n a) = fun t : ℝ => (a*x₀^n) *
      ((h t * resolvent x₀ t ^ n) * resolvent x₀ t) := by
      funext t
      simp only [A, Polynomial.eval_monomial, compactResolvent, mul_pow]
      ring
    rw [he, integral_const_mul, hZ, mul_zero]

private theorem bernstein_eval_polynomial (n : ℕ) (g : C(I,ℝ)) :
    ∃ p : ℝ[X], ∀ z : I, (bernsteinApproximation n g) z = p.eval (z:ℝ) := by
  refine ⟨∑ k : Fin (n+1),
    C (g (bernstein.z k)) * bernsteinPolynomial ℝ n k,?_⟩
  intro z
  simp only [bernsteinApproximation.apply, smul_eq_mul, Polynomial.eval_finset_sum,
    Polynomial.eval_mul, Polynomial.eval_C]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

theorem continuous_moment_zero {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M) {x₀ : ℝ} (h₀ : 0 < x₀)
    (hZ : ∀ n : ℕ, ∫ t : ℝ, (h t * resolvent x₀ t ^ n) * resolvent x₀ t = 0)
    (g : C(I,ℝ)) :
    ∫ t : ℝ, (h t * g (compactResolvent x₀ h₀ t)) * resolvent x₀ t = 0 := by
  let gₙ (n : ℕ) := bernsteinApproximation n g
  let F (f : C(I,ℝ)) (t : ℝ) := (h t * f (compactResolvent x₀ h₀ t)) * resolvent x₀ t
  have hT : Tendsto gₙ atTop (𝓝 g) := bernsteinApproximation_uniform g
  have hC := hT.norm.eventually_lt_const (show ‖g‖ < ‖g‖+1 by linarith)
  have hA : Tendsto (fun n : ℕ => ∫ t : ℝ, F (gₙ n) t) atTop (𝓝 (∫ t : ℝ, F g t)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun t : ℝ => (M*(‖g‖+1)) * resolvent x₀ t)
    · exact Eventually.of_forall fun n =>
        (continuousEval_integrable hh hM h₀ (gₙ n)).aestronglyMeasurable
    · filter_upwards [hC] with n hn
      filter_upwards with t
      simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (resolvent_pos h₀ t)]
      apply mul_le_mul_of_nonneg_right _ (resolvent_pos h₀ t).le
      refine mul_le_mul (hM t) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hM 0))
      have hb : |gₙ n (compactResolvent x₀ h₀ t)| ≤ ‖gₙ n‖ := by
        simpa only [Real.norm_eq_abs] using
        (gₙ n).norm_coe_le_norm (compactResolvent x₀ h₀ t)
      exact hb.trans hn.le
    · exact (resolvent_integrable h₀).const_mul (M*(‖g‖+1))
    · filter_upwards with t
      have he := (continuous_eval_const (x := compactResolvent x₀ h₀ t) : Continuous (fun f : C(I,ℝ) => f (compactResolvent x₀ h₀ t))).continuousAt.tendsto.comp hT
      exact (tendsto_const_nhds.mul he).mul tendsto_const_nhds
  have hzero (n : ℕ) : (∫ t : ℝ, F (gₙ n) t) = 0 := by
    obtain ⟨p,hp⟩ := bernstein_eval_polynomial n g
    simpa only [F,gₙ,hp] using polynomial_moment_zero hh hM h₀ hZ p
  exact tendsto_nhds_unique hA (by simp only [hzero]; exact tendsto_const_nhds)

/-- Vanishing of the transform on an interval forces vanishing of the
underlying continuous profile, provided the profile is continuous in the
compactified squared-coordinate variable. -/
theorem stieltjes_profile_injective {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M) {l x₀ r : ℝ}
    (hl : 0 < l) (hx₀ : x₀ ∈ Ioo l r)
    (g : C(I,ℝ)) (hg : ∀ t : ℝ, g (compactResolvent x₀ (hl.trans hx₀.1) t) = h t)
    (hzero : ∀ x ∈ Ioo l r, J h x₀ 0 x = 0) :
    ∀ t, h t = 0 := by
  have h₀ := hl.trans hx₀.1
  have hz := continuous_moment_zero hh hM h₀ (resolvent_moments_zero hh hM hl hx₀ hzero) g
  have hI := continuousEval_integrable hh hM h₀ g
  simp only [hg] at hz hI
  have hc : Continuous (fun t : ℝ => (h t*h t)*resolvent x₀ t) :=
    (hh.mul hh).mul ((continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by positivity))
  intro t
  by_contra ht
  have hp : 0 < (h t*h t)*resolvent x₀ t :=
    mul_pos (mul_self_pos.mpr ht) (resolvent_pos h₀ t)
  exact (integral_pos_of_integrable_nonneg_nonzero hc hI
    (fun s => mul_nonneg (mul_self_nonneg _) (resolvent_pos h₀ s).le) hp.ne').ne' hz

end FHKL.MarkovV091.Spectral
