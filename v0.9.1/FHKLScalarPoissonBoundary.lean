import FHKLGeneralPoissonExact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Complex Polynomial MeasureTheory Set Filter
open scoped ComplexConjugate Topology
noncomputable section
namespace FHKL.MarkovV091
open FHKL.Completion

theorem weightLog_continuous : Continuous weightLog := by
  unfold weightLog
  exact (continuous_const.max continuous_id.abs).log
    (fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne')

/-- Unit-height rescaling, valid for the boundary and both half-planes. -/
theorem scalarPoisson_rescale (z : ℂ) :
    poisson z = (1/Real.pi) *
      ∫ t : ℝ, kernel 0 1 t * weightLog (z.re + |z.im| *t) := by
  by_cases hz : z.im = 0
  · rw [poisson,if_pos hz,hz,abs_zero]
    simp only [zero_mul,add_zero,integral_mul_const,
      (integrable_kernel_and_mass 0 1 zero_lt_one).2,one_div,← mul_assoc,
      inv_mul_cancel₀ Real.pi_ne_zero,one_mul]
  · let y := |z.im|
    let x := z.re
    have hy : 0 < y := abs_pos.mpr hz
    let f := fun t : ℝ => kernel x y t * weightLog t
    let g := fun t : ℝ => x+y*t
    have hD (t : ℝ) (_ : t ∈ (univ : Set ℝ)) : HasDerivWithinAt g y univ t := by
      simpa [g] using (((hasDerivAt_id t).const_mul y).const_add x).hasDerivWithinAt (s := univ)
    have hInj : InjOn g univ := by
      intro a ha b hb h
      exact (mul_left_cancel₀ hy.ne' (add_left_cancel h))
    have hImage : g '' univ = (univ : Set ℝ) := by
      apply Set.eq_univ_iff_forall.mpr
      intro t
      refine ⟨(t-x)/y,mem_univ _,?_⟩
      change x+y*((t-x)/y) = t
      field_simp
      ring
    have hh := integral_image_eq_integral_abs_deriv_smul (MeasurableSet.univ : MeasurableSet (univ : Set ℝ)) hD hInj f
    have hPoint (t : ℝ) : |y| • f (g t) = kernel 0 1 t * weightLog (x+y*t) := by
      simp only [abs_of_pos hy,smul_eq_mul,f,g]
      have hs : y * kernel x y (x+y*t) = kernel 0 1 t := by
        unfold kernel
        rw [add_sub_cancel_left,sub_zero,one_pow]
        field_simp
      rw [← mul_assoc,hs]
    rw [hImage] at hh
    simp only [Measure.restrict_univ,hPoint] at hh
    unfold poisson
    rw [if_neg hz]
    change (1/Real.pi) * (∫ t : ℝ, y*weightLog t/((t-x)^2+z.im^2)) = _
    have hK (t : ℝ) : y*weightLog t/((t-x)^2+z.im^2) = f t := by
      simp only [f,kernel,y,sq_abs]
      ring
    simp only [hK,hh]
    rfl

theorem scalarPoisson_boundary_continuous (a : ℝ) :
    ContinuousAt poisson (a:ℂ) := by
  let K := kernel 0 1
  let F := fun (z : ℂ) (t : ℝ) => K t * weightLog (z.re+|z.im| *t)
  let M := |a|+2
  have hM : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg a]
  have hK (t : ℝ) : 0 ≤ K t := by unfold K kernel; positivity
  have hI : Integrable (fun t : ℝ => Real.log M*K t+K t*weightLog t) :=
    ((integrable_kernel_and_mass 0 1 zero_lt_one).1.const_mul _).add
      (integrable_kernel_weightLog 0 1 zero_lt_one)
  have hbound : ∀ᶠ z : ℂ in 𝓝 (a:ℂ), ∀ᵐ t : ℝ,
      ‖F z t‖ ≤ Real.log M*K t+K t*weightLog t := by
    have hTr : Tendsto (fun z : ℂ => |z.re|) (𝓝 (a:ℂ)) (𝓝 |a|) := by
      simpa only [Complex.ofReal_re] using (Complex.continuous_re.abs.continuousAt (x := (a:ℂ))).tendsto
    have hTi : Tendsto (fun z : ℂ => |z.im|) (𝓝 (a:ℂ)) (𝓝 0) := by
      simpa only [Complex.ofReal_im,abs_zero] using (Complex.continuous_im.abs.continuousAt (x := (a:ℂ))).tendsto
    have hre := hTr.eventually (gt_mem_nhds (show |a| < |a|+1 by linarith))
    have him := hTi.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))
    filter_upwards [hre,him] with z hRe hIm
    filter_upwards with t
    have hh : |z.re+|z.im| *t| ≤ |a|+1+|t| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_abs]
      linarith [mul_le_mul_of_nonneg_right hIm.le (abs_nonneg t)]
    have hW : max 1 |z.re+|z.im| *t| ≤ M*max 1 |t| := by
      have h1 : 1 ≤ max 1 |t| := le_max_left _ _
      have h2 : |t| ≤ max 1 |t| := le_max_right _ _
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ |a|+1 by positivity)
      refine max_le ?_ (hh.trans ?_)
      · exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hM) : M ≤ _).trans' hM
      · dsimp [M]
        nlinarith only [h2,h3]
    have hlog := Real.log_le_log
      (zero_lt_one.trans_le (le_max_left 1 |z.re+|z.im| *t|)) hW
    rw [Real.log_mul (zero_lt_one.trans_le hM).ne'
      (zero_lt_one.trans_le (le_max_left 1 |t|)).ne'] at hlog
    change ‖K t * weightLog (z.re+|z.im| *t)‖ ≤ _
    have hWn : 0 ≤ weightLog (z.re+|z.im| *t) := Real.log_nonneg (le_max_left _ _)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hK t) hWn)]
    exact (mul_le_mul_of_nonneg_left hlog (hK t)).trans_eq (by unfold weightLog; ring)
  have hCont (t : ℝ) : Continuous (fun z : ℂ => F z t) := by
    exact continuous_const.mul (weightLog_continuous.comp
      (Complex.continuous_re.add (Complex.continuous_im.abs.mul continuous_const)))
  have hKC : Continuous K := by
    unfold K kernel
    exact continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      (fun t => by positivity)
  have hMeas (z : ℂ) : AEStronglyMeasurable (F z) volume := by
    exact (hKC.mul
      (weightLog_continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  have hT : Tendsto (fun z : ℂ => ∫ t : ℝ, F z t) (𝓝 (a:ℂ)) (𝓝 (∫ t : ℝ, F (a:ℂ) t)) :=
    tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hMeas)
      hbound hI (Eventually.of_forall fun t => (hCont t).continuousAt.tendsto)
  have he : poisson = (fun z : ℂ => (1/Real.pi) * ∫ t : ℝ, F z t) :=
    funext scalarPoisson_rescale
  rw [ContinuousAt,he]
  exact hT.const_mul (1/Real.pi)

/-- Scalar Poisson majorization, including the actual boundary limit. -/
theorem paper_scalar_poisson_majorant :
    (∀ x y : ℝ, 0 < y → Integrable (fun t : ℝ => kernel x y t * weightLog t)) ∧
    (∀ d : ℕ, ∀ p : ℝ[X], FHKL.FHKLAdmissible d p → ∀ z : ℂ,
      ‖(FHKL.complexify p).eval z‖ ≤ Real.exp ((d:ℝ)*poisson z)) ∧
    (∀ z : ℂ, poisson (conj z) = poisson z) ∧
    (∀ a : ℝ, poisson (a:ℂ) = weightLog a ∧ ContinuousAt poisson (a:ℂ)) := by
  refine ⟨integrable_kernel_weightLog,poisson_majorant,?_,?_⟩
  · intro z
    simp only [scalarPoisson_rescale,Complex.conj_re,Complex.conj_im,abs_neg]
  · intro a
    exact ⟨by simp [poisson],scalarPoisson_boundary_continuous a⟩

end FHKL.MarkovV091
