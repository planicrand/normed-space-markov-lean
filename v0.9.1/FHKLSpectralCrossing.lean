import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set

namespace FHKL.MarkovV091.Spectrum

/-- Subtracting the value at a single sign transition makes the integrand nonnegative. -/
theorem crossing_centered_nonneg {H ψ : ℝ → ℝ} {c : ℝ}
    (hm : Monotone ψ) (hl : ∀ a < c, H a ≤ 0) (hr : ∀ a > c, 0 ≤ H a)
    (a : ℝ) : 0 ≤ H a * (ψ a - ψ c) := by
  rcases lt_trichotomy a c with h | rfl | h
  · exact mul_nonneg_of_nonpos_of_nonpos (hl a h) (sub_nonpos.mpr (hm h.le))
  · simp
  · exact mul_nonneg (hr a h) (sub_nonneg.mpr (hm h.le))

/-- The one-crossing comparison used in the upper curvature bound.
The kernel weight is included in H and the constant score term integrates to zero. -/
theorem integral_score_nonneg_of_crossing {μ : Measure ℝ} {H ψ : ℝ → ℝ} {c : ℝ}
    (hH : Integrable H μ) (hprod : Integrable (fun x => H x * ψ x) μ)
    (hmean : ∫ x, H x ∂μ = 0)
    (hm : Monotone ψ) (hl : ∀ a < c, H a ≤ 0) (hr : ∀ a > c, 0 ≤ H a) :
    0 ≤ ∫ x, H x * ψ x ∂μ := by
  have hcent : (∫ x, H x * (ψ x - ψ c) ∂μ) = ∫ x, H x * ψ x ∂μ := by
    simp only [mul_sub, integral_sub hprod (hH.mul_const _), integral_mul_const, hmean, zero_mul,
      sub_zero]
  rw [← hcent]
  exact integral_nonneg (crossing_centered_nonneg hm hl hr)

/-- For a strictly increasing score and a transition point of zero measure,
equality holds only for zero signed deviation (almost everywhere). -/
theorem integral_score_eq_zero_iff_of_crossing {μ : Measure ℝ} {H ψ : ℝ → ℝ} {c : ℝ}
    (hH : Integrable H μ) (hprod : Integrable (fun x => H x * ψ x) μ)
    (hmean : ∫ x, H x ∂μ = 0) (hc : μ {c} = 0)
    (hm : StrictMono ψ) (hl : ∀ a < c, H a ≤ 0) (hr : ∀ a > c, 0 ≤ H a) :
    (∫ x, H x * ψ x ∂μ) = 0 ↔ H =ᵐ[μ] 0 := by
  have hi : Integrable (fun x => H x * (ψ x - ψ c)) μ := by
    simpa only [mul_sub] using hprod.sub (hH.mul_const (ψ c))
  have hcent : (∫ x, H x * (ψ x - ψ c) ∂μ) = ∫ x, H x * ψ x ∂μ := by
    simp only [mul_sub, integral_sub hprod (hH.mul_const _), integral_mul_const, hmean, zero_mul,
      sub_zero]
  rw [← hcent, integral_eq_zero_iff_of_nonneg (crossing_centered_nonneg hm.monotone hl hr) hi]
  constructor
  · intro hz
    have hne : ∀ᵐ x ∂μ, x ≠ c := by
      rw [ae_iff]
      simpa using hc
    filter_upwards [hz, hne] with a ha hne'
    have he : H a * (ψ a - ψ c) = 0 := ha
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr (hm.injective.ne hne'))
  · intro hz
    filter_upwards [hz] with a ha
    change H a = 0 at ha
    simp [ha]

end FHKL.MarkovV091.Spectrum

#print axioms FHKL.MarkovV091.Spectrum.integral_score_nonneg_of_crossing
#print axioms FHKL.MarkovV091.Spectrum.integral_score_eq_zero_iff_of_crossing
