import FHKLPlanarPressure

/-! Uniform coercivity at an interior proportional order. -/

open MeasureTheory
noncomputable section
namespace FHKL.MarkovV091.Spectral

theorem sechKernel_integrable_mass :
    Integrable sechKernel ∧ (∫ v : ℝ, sechKernel v) = 1 := by
  have ⟨h, hm⟩ := FHKL.Completion.integrable_kernel_and_mass 0 (Real.exp 0) (Real.exp_pos 0)
  obtain ⟨h₁, h₂⟩ := even_poisson_eq_sech_integral (fun _ => (1:ℝ)) (by simp) 0 (by simpa using h)
  simp only [mul_one] at h₁ h₂
  rw [hm, one_div, inv_mul_cancel₀ Real.pi_ne_zero] at h₂
  exact ⟨h₁, h₂.symm⟩

/-- The normalized pressure lies above both asymptotic affine lower bounds.
The proof takes the symmetric average, so the odd linear terms cancel
before integration. -/
theorem max_zero_le_sechPressure {W : ℝ → ℝ}
    (hW : ∀ t, 1 ≤ W t) (hWt : ∀ t, |t| ≤ W t)
    (u : ℝ) (hI : Integrable (fun v : ℝ => sechKernel v * Real.log (W (Real.exp (u+v))))) :
    max 0 u ≤ sechPressure W u := by
  let f : ℝ → ℝ := fun v => sechKernel v * Real.log (W (Real.exp (u+v)))
  have hk (v : ℝ) : 0 ≤ sechKernel v :=
    div_nonneg zero_le_one (mul_pos Real.pi_pos (Real.cosh_pos _)).le
  have hl (v : ℝ) : u+v ≤ Real.log (W (Real.exp (u+v))) := by
    have hh := hWt (Real.exp (u+v))
    rw [abs_of_pos (Real.exp_pos _)] at hh
    have hn := Real.log_le_log (Real.exp_pos _) hh
    rw [Real.log_exp] at hn
    exact hn
  have hgn : 0 ≤ ∫ v : ℝ, f v := integral_nonneg (fun v =>
    mul_nonneg (hk v) (Real.log_nonneg (hW _)))
  have hfold : Integrable (fun v : ℝ => f (-v)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hI
  have hsym : (∫ v : ℝ, f (-v)) = ∫ v : ℝ, f v := integral_neg_eq_self f volume
  have hs : ∀ v : ℝ, (2*u)*sechKernel v ≤ f v + f (-v) := by
    intro v
    dsimp [f]
    have he : sechKernel (-v) = sechKernel v := by simp [sechKernel, Real.cosh_neg]
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left (hl v) (hk v)
    have h₂ := mul_le_mul_of_nonneg_left (hl (-v)) (hk v)
    linarith
  obtain ⟨hki, hkm⟩ := sechKernel_integrable_mass
  have hf : Integrable f := hI
  have hh := integral_mono (hki.const_mul (2*u)) (hf.add hfold) hs
  change (∫ v : ℝ, (2*u) * sechKernel v) ≤ ∫ v : ℝ, f v + f (-v) at hh
  rw [integral_const_mul, hkm, mul_one, integral_add hf hfold, hsym] at hh
  exact max_le hgn (by change u ≤ ∫ v : ℝ, f v; linarith)

/-- Coercivity localizes finite saddles without assuming convergence of derivatives. -/
theorem abs_saddle_le_of_uniform_pressure
    (P J : ℝ → ℝ) {δ β η u : ℝ} (hη : 0 < η) (hβ : η ≤ β)
    (hβ' : β ≤ 1-η) (hP : ∀ v, max 0 v ≤ P v)
    (hJu : P u - δ ≤ J u) (hJ0 : J 0 ≤ P 0)
    (hmin : J u - β*u ≤ J 0) :
    |u| ≤ (P 0 + δ) / η := by
  apply (le_div_iff₀ hη).mpr
  have h₁ := (le_max_left (0:ℝ) u).trans (hP u)
  have h₂ := (le_max_right (0:ℝ) u).trans (hP u)
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have hh := mul_le_mul_of_nonneg_right hβ' hu
    linarith
  · rw [abs_of_neg hu]
    have hh := mul_le_mul_of_nonneg_right hβ (neg_nonneg.mpr hu.le)
    linarith

end FHKL.MarkovV091.Spectral
