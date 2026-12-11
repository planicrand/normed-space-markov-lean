import FHKLPlanarFactor
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Polynomial Complex Real Set MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- The convolution kernel in logarithmic radius. -/
def sechKernel (v : ℝ) : ℝ := 1 / (Real.pi * Real.cosh v)

private theorem exp_poisson_kernel (u v : ℝ) :
    Real.exp (u + v) * FHKL.Completion.kernel 0 (Real.exp u) (Real.exp (u + v)) =
      1 / (2 * Real.cosh v) := by
  unfold FHKL.Completion.kernel
  rw [sub_zero, Real.cosh_eq, Real.exp_add, Real.exp_neg]
  field_simp [Real.exp_ne_zero]

/-- Conversion of the Poisson integral of an even profile to its convolution
against the hyperbolic secant kernel. Both integrals are shown well-defined. -/
theorem even_poisson_eq_sech_integral (f : ℝ → ℝ) (heven : ∀ t, f (-t) = f t)
    (u : ℝ) (hf : Integrable (fun t : ℝ =>
      FHKL.Completion.kernel 0 (Real.exp u) t * f t)) :
    Integrable (fun v : ℝ => sechKernel v * f (Real.exp (u + v))) ∧
    (1 / Real.pi) * (∫ t : ℝ, FHKL.Completion.kernel 0 (Real.exp u) t * f t) =
      ∫ v : ℝ, sechKernel v * f (Real.exp (u + v)) := by
  let g := fun t : ℝ => FHKL.Completion.kernel 0 (Real.exp u) t * f t
  have hge (t : ℝ) : g |t| = g t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht]
      simp [g, FHKL.Completion.kernel, heven]
  have hsplit : (∫ t : ℝ, g t) = 2 * ∫ t in Ioi 0, g t := by
    simpa only [hge] using (integral_comp_abs (f := g))
  let a := fun v : ℝ => Real.exp (u + v)
  have har : a '' Set.univ = Ioi 0 := by
    rw [Set.image_univ]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact Real.exp_pos _
    · intro hx
      refine ⟨Real.log x - u, ?_⟩
      change Real.exp (u + (Real.log x - u)) = x
      rw [show u + (Real.log x - u) = Real.log x by ring, Real.exp_log hx]
  have hda (v : ℝ) (hv : v ∈ (Set.univ : Set ℝ)) : HasDerivWithinAt a (a v) Set.univ v := by
    have ha : HasDerivAt a (a v) v := by
      simpa [a] using (((hasDerivAt_id v).const_add u).exp)
    exact ha.hasDerivWithinAt
  have hai : Set.InjOn a Set.univ := fun v _ w _ h =>
    add_left_cancel (Real.exp_injective h)
  have hj (v : ℝ) : |a v| • g (a v) =
      (Real.pi / 2) * (sechKernel v * f (a v)) := by
    change |Real.exp (u + v)| * (FHKL.Completion.kernel 0 (Real.exp u)
      (Real.exp (u + v)) * f (Real.exp (u + v))) = _
    rw [abs_of_pos (Real.exp_pos _), ← mul_assoc, exp_poisson_kernel]
    unfold sechKernel
    field_simp [Real.pi_ne_zero, (Real.cosh_pos v).ne']
    rfl
  have h1 : Integrable (fun v : ℝ => (Real.pi / 2) * (sechKernel v * f (a v))) := by
    have hh := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      hda hai g)
    rw [har] at hh
    simpa only [hj, IntegrableOn, Measure.restrict_univ] using hh.mp hf.integrableOn
  have hi : Integrable (fun v : ℝ => sechKernel v * f (a v)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ (div_ne_zero Real.pi_ne_zero two_ne_zero), one_mul]
      using h1.const_mul (Real.pi / 2)⁻¹
  refine ⟨hi, ?_⟩
  have hv := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hda hai g
  rw [har] at hv
  simp only [hj, Measure.restrict_univ, integral_const_mul] at hv
  change (1 / Real.pi) * (∫ t : ℝ, g t) = ∫ v : ℝ, sechKernel v * f (a v)
  rw [hsplit, hv]
  field_simp [Real.pi_ne_zero]

/-- Logarithmic-coordinate pressure of an even positive boundary weight. -/
def sechPressure (W : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v : ℝ, sechKernel v * Real.log (W (Real.exp (u+v)))

/-- Uniform pressure approximation on the whole logarithmic-radius axis. -/
theorem spectral_factor_sech_pressure {q : ℂ[X]} {W : ℝ → ℝ}
    {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 1 ≤ B)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hW : Continuous W) (hWpos : ∀ t, 0 < W t) (hWe : ∀ t, W (-t) = W t)
    (hb : ∀ t : ℝ, B⁻¹ * W t ^ n ≤ ‖q.eval (t : ℂ)‖ ∧ ‖q.eval (t : ℂ)‖ ≤ W t ^ n)
    (u : ℝ) :
    Integrable (fun v : ℝ => sechKernel v * Real.log (W (Real.exp (u+v)))) ∧
    0 ≤ sechPressure W u - Real.log ‖q.eval ((Real.exp u : ℂ) * I)‖ / (n : ℝ) ∧
    sechPressure W u - Real.log ‖q.eval ((Real.exp u : ℂ) * I)‖ / (n : ℝ) ≤
      Real.log B / (n : ℝ) := by
  obtain ⟨hI, hs⟩ := FHKL.Completion.spectral_factor_poisson_pressure hn hB hq hW hWpos hb
    0 (Real.exp u) (Real.exp_pos u)
  obtain ⟨hJ, he⟩ := even_poisson_eq_sech_integral (fun t => Real.log (W t))
    (fun t => congrArg Real.log (hWe t)) u hI
  change (1 / Real.pi) * (∫ t : ℝ, FHKL.Completion.kernel 0 (Real.exp u) t *
    Real.log (W t)) = sechPressure W u at he
  rw [he] at hs
  exact ⟨hJ, by simpa [FHKL.Completion.upperPoint] using hs⟩

/-- Rotation (z\mapsto iz) converts the reflected-conjugate factor into a real
polynomial with every zero in the open left half-plane and positive constant term. -/
theorem rotated_spectral_factor_real {q : ℂ[X]}
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (h0 : 0 < (q.eval 0).re)
    (hs : ∀ z : ℂ, q.eval (-conj z) = conj (q.eval z)) :
    ∃ A : ℝ[X], A.natDegree = q.natDegree ∧ 0 < A.coeff 0 ∧
      (∀ z : ℂ, (A.map Complex.ofRealHom).eval z = q.eval (I * z)) ∧
      (∀ z : ℂ, 0 ≤ z.re → (A.map Complex.ofRealHom).eval z ≠ 0) := by
  let R := q.comp (C I * X)
  have hR (z : ℂ) : R.eval z = q.eval (I * z) := by simp [R, Polynomial.eval_comp]
  have hconj (z : ℂ) : R.eval (conj z) = conj (R.eval z) := by
    rw [hR, hR, ← hs]
    simp
  have hm : R.map conj = R := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_map]
    have hh := Polynomial.hom_eval₂ (p := R) (f := RingHom.id ℂ)
      (g := starRingEnd ℂ) (conj z)
    rw [RingHom.comp_id, Polynomial.eval₂_id, Complex.conj_conj, ← hconj,
      Complex.conj_conj] at hh
    exact hh.symm
  have hmem : R ∈ (Polynomial.mapRingHom Complex.ofRealHom).range := by
    apply (Polynomial.mem_map_range Complex.ofRealHom).2
    intro j
    have hj : conj (R.coeff j) = R.coeff j := by
      rw [← Polynomial.coeff_map (f := starRingEnd ℂ), hm]
    exact ⟨(R.coeff j).re, (Complex.conj_eq_iff_re).mp hj⟩
  obtain ⟨A, hA⟩ := hmem
  change A.map Complex.ofRealHom = R at hA
  have hdeg : R.natDegree = q.natDegree := by
    simp [R, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ I_ne_zero]
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [← hdeg, ← hA, Polynomial.natDegree_map_eq_of_injective
      (f := Complex.ofRealHom) Complex.ofReal_injective]
  · have hh := congrArg (fun p : ℂ[X] => p.eval 0) hA
    change (A.map Complex.ofRealHom).eval 0 = R.eval 0 at hh
    rw [hR, mul_zero, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at hh
    have hr := congrArg Complex.re hh
    change A.coeff 0 = (q.eval 0).re at hr
    exact hr ▸ h0
  · intro z
    rw [hA, hR]
  · intro z hz
    rw [hA, hR]
    exact hq _ (by simpa [Complex.mul_im] using hz)

end FHKL.MarkovV091.Spectral
