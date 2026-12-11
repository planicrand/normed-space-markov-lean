import FHKLPlanarPressure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

def resolvent (x t : ℝ) : ℝ := (x+t^2)⁻¹

theorem resolvent_pos {x : ℝ} (hx : 0 < x) (t : ℝ) : 0 < resolvent x t := by
  unfold resolvent
  positivity

theorem resolvent_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (t : ℝ) :
    resolvent y t ≤ resolvent x t := by
  unfold resolvent
  exact (inv_le_inv₀ (show 0 < y+t^2 by nlinarith [sq_nonneg t]) (by positivity)).mpr (by linarith)

theorem resolvent_integrable {x : ℝ} (hx : 0 < x) : Integrable (resolvent x) := by
  let y := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.2 hx
  have hs : y^2 = x := Real.sq_sqrt hx.le
  have hk := (FHKL.Completion.integrable_kernel_and_mass 0 y hy).1.const_mul y⁻¹
  convert hk using 1
  funext t
  unfold FHKL.Completion.kernel resolvent
  rw [sub_zero,hs,div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hy.ne',one_mul,add_comm]

def J (h : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, (h t * resolvent x₀ t ^ n) * resolvent x t

private theorem resolvent_x_bound {x : ℝ} (hx : 0 < x) (t : ℝ) :
    resolvent x t ≤ x⁻¹ := by
  unfold resolvent
  exact (inv_le_inv₀ (by positivity) hx).mpr (le_add_of_nonneg_right (sq_nonneg _))

theorem J_integrand_integrable {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M)
    {x₀ x : ℝ} (h₀ : 0 < x₀) (hx : 0 < x) (n : ℕ) :
    Integrable (fun t : ℝ => (h t * resolvent x₀ t ^ n) * resolvent x t) := by
  have hM₀ := (abs_nonneg (h 0)).trans (hM 0)
  have hc {a : ℝ} (ha : 0 < a) : Continuous (resolvent a) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t => by positivity)
  apply ((resolvent_integrable hx).const_mul (M*(x₀⁻¹)^n)).mono'
    (((hh.mul ((hc h₀).pow n)).mul (hc hx)).aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (resolvent_pos h₀ t),
    abs_of_pos (resolvent_pos hx t)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hM t) (pow_le_pow_left₀ (resolvent_pos h₀ t).le (resolvent_x_bound h₀ t) n)
      (pow_nonneg (resolvent_pos h₀ t).le n) hM₀) (resolvent_pos hx t).le

theorem J_sub_identity {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M)
    {x₀ x : ℝ} (h₀ : 0 < x₀) (hx : 0 < x) (n : ℕ) :
    J h x₀ n x - J h x₀ n x₀ = -(x-x₀) * J h x₀ (n+1) x := by
  unfold J
  rw [← integral_sub (J_integrand_integrable hh hM h₀ hx n)
    (J_integrand_integrable hh hM h₀ h₀ n), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have h₁ : x+t^2 ≠ 0 := by positivity
  have h₂ : x₀+t^2 ≠ 0 := by positivity
  rw [pow_succ]
  unfold resolvent
  field_simp
  ring

theorem J_continuousAt {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M)
    {x₀ x : ℝ} (h₀ : 0 < x₀) (hx : 0 < x) (n : ℕ) :
    ContinuousAt (J h x₀ n) x := by
  have hM₀ := (abs_nonneg (h 0)).trans (hM 0)
  have hmem : ∀ᶠ y in 𝓝 x, x/2 < y := eventually_gt_nhds (by linarith)
  have hx₂ : 0 < x/2 := by positivity
  change Tendsto _ (𝓝 x) (𝓝 _)
  apply tendsto_integral_filter_of_dominated_convergence
    (bound := fun t : ℝ => (M*(x₀⁻¹)^n)*resolvent (x/2) t)
  · filter_upwards [hmem] with y hy
    exact (J_integrand_integrable hh hM h₀ (hx₂.trans hy) n).aestronglyMeasurable
  · filter_upwards [hmem] with y hy
    have hy' := hx₂.trans hy
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (resolvent_pos h₀ t),
      abs_of_pos (resolvent_pos hy' t)]
    exact mul_le_mul
      (mul_le_mul (hM t) (pow_le_pow_left₀ (resolvent_pos h₀ t).le
        (resolvent_x_bound h₀ t) n) (pow_nonneg (resolvent_pos h₀ t).le n) hM₀)
      (resolvent_anti hx₂ hy.le t) (resolvent_pos hy' t).le (mul_nonneg hM₀ (pow_nonneg (inv_nonneg.mpr h₀.le) n))
  · exact (resolvent_integrable hx₂).const_mul (M*(x₀⁻¹)^n)
  · filter_upwards with t
    exact (continuousAt_const.mul ((continuous_id.continuousAt.add continuousAt_const).inv₀
      (show x+t^2 ≠ 0 by positivity))).tendsto

/-- Vanishing of a Stieltjes transform on a genuine interval forces all
weighted compact-variable moments to vanish. The proof iterates an exact
resolvent identity, so no analyticity or high derivative calculation is needed. -/
theorem resolvent_moments_zero {h : ℝ → ℝ} (hh : Continuous h)
    {M : ℝ} (hM : ∀ t, |h t| ≤ M)
    {l x₀ r : ℝ} (hl : 0 < l) (hx₀ : x₀ ∈ Ioo l r)
    (hzero : ∀ x ∈ Ioo l r, J h x₀ 0 x = 0) (n : ℕ) :
    ∫ t : ℝ, (h t * resolvent x₀ t ^ n) * resolvent x₀ t = 0 := by
  have h₀ : 0 < x₀ := hl.trans hx₀.1
  have hZ (n : ℕ) (x : ℝ) (hx : x ∈ Ioo l r) : J h x₀ n x = 0 := by
    induction n generalizing x with
    | zero => exact hzero x hx
    | succ n ih =>
      have hpunct (x : ℝ) (hx : x ∈ Ioo l r) (hne : x ≠ x₀) : J h x₀ (n+1) x = 0 := by
        have hid := J_sub_identity hh hM h₀ (hl.trans hx.1) n
        rw [ih x hx, ih x₀ hx₀, sub_zero] at hid
        exact (mul_eq_zero.mp hid.symm).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hne))
      by_cases h : x = x₀
      · subst x
        have hh' : (J h x₀ (n+1)) =ᶠ[𝓝[≠] x₀] (fun _ => 0) := by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx₀),
            self_mem_nhdsWithin] with t ht ht'
          exact hpunct t ht ht'
        exact tendsto_nhds_unique ((J_continuousAt hh hM h₀ h₀ (n+1)).tendsto.mono_left
          nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hh'.symm)
      · exact hpunct x hx h
  exact hZ n x₀ hx₀

end FHKL.MarkovV091.Spectral
