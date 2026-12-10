import FHKLBernsteinNodes

open Filter Finset
open scoped Topology
noncomputable section
namespace FHKL.Completion

/-- Sine saturates the unit Bernstein envelope on the real axis. -/
theorem bernstein_sine_envelope (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have htwo : ‖(2:ℂ)‖ = 2 := by
    rw [← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [htwo]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).2
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp]
  have hre : (-z*Complex.I).re = z.im := by simp [Complex.mul_re]
  have hre' : (z*Complex.I).re = -z.im := by simp [Complex.mul_re]
  rw [hre,hre']
  have h₁ := Real.exp_le_exp.mpr (le_abs_self z.im)
  have h₂ := Real.exp_le_exp.mpr (neg_le_abs z.im)
  linarith

/-- A finite residue estimate gives the sharp derivative bound by comparison
with sine. The comparison uses the same nonnegative weights for every F. -/
private theorem bernstein_unit_from_common_weights
    (nodes : ℕ → Finset ℂ) (W : ℕ → ℝ)
    (hsine : ∀ n, (∑ a ∈ nodes n, Complex.sin a / deriv Complex.cos a / a^2) = - (W n : ℂ))
    (hweights : ∀ n (F : ℂ → ℂ), (∀ z, ‖F z‖ ≤ Real.exp |z.im|) →
      ‖∑ a ∈ nodes n, F a / deriv Complex.cos a / a^2‖ ≤ W n)
    (hfinite : ∀ (F : ℂ → ℂ), Differentiable ℂ F →
      (∀ z, ‖F z‖ ≤ Real.exp |z.im|) → ∀ n : ℕ, 1 ≤ n →
        ‖deriv F 0 + ∑ a ∈ nodes n, F a / deriv Complex.cos a / a^2‖ ≤ 8 / ((n:ℝ)*Real.pi))
    (F : ℂ → ℂ) (hdF : Differentiable ℂ F)
    (hF : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) :
    ‖deriv F 0‖ ≤ 1 := by
  let err := fun n : ℕ => 8/((n:ℝ)*Real.pi)
  have hw (n : ℕ) (hn : 1 ≤ n) : W n ≤ 1+err n := by
    have h := hfinite Complex.sin Complex.differentiable_sin bernstein_sine_envelope n hn
    rw [Complex.deriv_sin,Complex.cos_zero,hsine,← sub_eq_add_neg,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    exact (by
      have hh := neg_le_abs ((1:ℝ)-W n)
      change |1-W n| ≤ err n at h
      linarith)
  have hb (n : ℕ) (hn : 1 ≤ n) : ‖deriv F 0‖ ≤ 1+2*err n := by
    let s := ∑ a ∈ nodes n, F a / deriv Complex.cos a / a^2
    calc
      _ = ‖(deriv F 0+s)-s‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖deriv F 0+s‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ err n+W n := add_le_add (hfinite F hdF hF n hn) (hweights n F hF)
      _ ≤ _ := by linarith only [hw n hn]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)*Real.pi) atTop atTop :=
    Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop
  have he : Tendsto err atTop (𝓝 0) := ht.const_div_atTop 8
  have he' : Tendsto (fun n => 1+2*err n) atTop (𝓝 (1:ℝ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul he)
  apply ge_of_tendsto he'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact hb n hn

/-- The finite-contour residue estimate implies the unit Bernstein bound. -/
theorem bernstein_unit_of_finite
    (hfinite : ∀ (F : ℂ → ℂ), Differentiable ℂ F →
      (∀ z, ‖F z‖ ≤ Real.exp |z.im|) → ∀ n : ℕ, 1 ≤ n →
        ‖deriv F 0 + ∑ a ∈ bernNodes n, F a / deriv Complex.cos a / a^2‖ ≤
          8 / ((n:ℝ)*Real.pi))
    (F : ℂ → ℂ) (hdF : Differentiable ℂ F)
    (hF : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) : ‖deriv F 0‖ ≤ 1 :=
  bernstein_unit_from_common_weights bernNodes (fun n => ∑ a ∈ bernNodes n, ‖a‖⁻¹ ^ 2)
    bernNodes_sine_sum bernNodes_norm_sum_le hfinite F hdF hF

end FHKL.Completion
