import FHKLPlanarCoercive
import FHKLPlanarProfile
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

def profileSlope (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Ioi x) x

theorem profileSlope_monotone {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) :
    Monotone (profileSlope f) := by
  intro u v huv
  exact hf.monotoneOn_rightDeriv (by simp) (by simp) huv

theorem profileSlope_secant {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {u v : ℝ} (huv : u < v) :
    profileSlope f u ≤ slope f u v ∧ slope f u v ≤ profileSlope f v :=
  ⟨hf.rightDeriv_le_slope_of_mem_interior (by simp) (by simp) huv,
   (hf.slope_le_leftDeriv_of_mem_interior (by simp) (by simp) huv).trans
    (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))⟩

theorem profileSlope_bounds {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hsec : ∀ {u v}, u ≤ v → 0 ≤ f v-f u ∧ f v-f u ≤ v-u) (u : ℝ) :
    0 ≤ profileSlope f u ∧ profileSlope f u ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have hs := (profileSlope_secant hf (show u-1 < u by linarith)).2
    rw [slope_def_field] at hs
    exact (div_nonneg (hsec (show u-1 ≤ u by linarith)).1 (by linarith)).trans hs
  · have hs := (profileSlope_secant hf (show u < u+1 by linarith)).1
    rw [slope_def_field] at hs
    exact hs.trans ((div_le_one (by linarith)).mpr (hsec (show u ≤ u+1 by linarith)).2)

theorem profileSlope_nonconstant {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto (fun u => f u-u) atTop (𝓝 0)) :
    ∃ x y, profileSlope f x < profileSlope f y := by
  by_contra! hn
  have hc (x : ℝ) : profileSlope f x = profileSlope f 0 :=
    le_antisymm (hn 0 x) (hn x 0)
  have he (x : ℝ) : f x = f 0 + profileSlope f 0 * x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hs := profileSlope_secant hf hx
      rw [hc x, slope_def_field] at hs
      have h := (eq_div_iff (sub_ne_zero.mpr hx.ne')).mp (le_antisymm hs.1 hs.2)
      linarith
    · ring
    · have hs := profileSlope_secant hf hx
      rw [hc x, slope_def_field] at hs
      have h := (div_eq_iff (sub_ne_zero.mpr hx.ne')).mp (le_antisymm hs.2 hs.1)
      linarith
  have hzero : profileSlope f 0 = 0 := by
    have hh : Tendsto (fun u => f u / u) atBot (𝓝 0) :=
      hbot.div_atBot tendsto_id
    have hj := (tendsto_const_nhds (x := f 0)).div_atBot
      (tendsto_id : Tendsto id atBot (atBot : Filter ℝ))
    have hk := hj.add (tendsto_const_nhds (x := profileSlope f 0))
    rw [zero_add] at hk
    apply tendsto_nhds_unique ?_ hh
    apply hk.congr'
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    simp only [id_eq]
    rw [he x, add_div, mul_div_cancel_right₀ _ hx.ne]
  have hsub : Tendsto (fun u => (f u-u) / u) atTop (𝓝 0) :=
    htop.div_atTop tendsto_id
  have hj := (tendsto_const_nhds (x := f 0)).div_atTop
    (tendsto_id : Tendsto id atTop (atTop : Filter ℝ))
  have hk := hj.sub (tendsto_const_nhds (x := (1:ℝ)))
  rw [zero_sub] at hk
  have ht : Tendsto (fun u => (f u-u) / u) atTop (𝓝 (-1)) := by
    apply hk.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [id_eq]
    rw [he x, hzero, zero_mul, add_zero, sub_div, div_self hx.ne']
  linarith [tendsto_nhds_unique ht hsub]

private theorem exists_strict_shift {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∃ x y, p x < p y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x : ℝ, p x < p (x+δ) := by
  by_contra! h
  have he (x : ℝ) : p (x+δ) = p x :=
    le_antisymm (h x) (hp (by linarith))
  obtain ⟨x,y,hxy⟩ := hn
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/δ)
  have hny : y ≤ x+n*δ := by linarith [(div_lt_iff₀ hδ).mp hn]
  have hN (n : ℕ) : p (x + n*δ) = p x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, show x+((n:ℝ)+1)*δ = (x+n*δ)+δ by ring, he, ih]
  exact hxy.not_ge ((hp hny).trans_eq (hN n))

private theorem kernel_pos (v : ℝ) : 0 < sechKernel v :=
  one_div_pos.mpr (mul_pos Real.pi_pos (Real.cosh_pos _))

theorem sechProfile_hasDerivAt {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hl : LipschitzWith 1 f) (hm : Monotone f) (u : ℝ)
    (hI : Integrable (fun v : ℝ => sechKernel v * f (u+v))) :
    Integrable (fun v : ℝ => sechKernel v * profileSlope f (u+v)) ∧
    HasDerivAt (fun u : ℝ => ∫ v : ℝ, sechKernel v * f (u+v))
      (∫ v : ℝ, sechKernel v * profileSlope f (u+v)) u := by
  have hk : Continuous sechKernel := by
    unfold sechKernel
    exact continuous_const.div (continuous_const.mul Real.continuous_cosh)
      (fun v => (mul_pos Real.pi_pos (Real.cosh_pos v)).ne')
  have hae : ∀ᵐ v : ℝ, DifferentiableAt ℝ f (u+v) :=
     (measurePreserving_add_left volume u).quasiMeasurePreserving.ae hm.ae_differentiableAt
  have hpm : Measurable (profileSlope f) := (profileSlope_monotone hf).measurable
  refine hasDerivAt_integral_of_dominated_loc_of_lip (bound := sechKernel)
    (F := fun u v : ℝ => sechKernel v * f (u+v)) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun u => (hk.mul (hl.continuous.comp
      (continuous_const.add continuous_id))).aestronglyMeasurable) hI
    (hk.measurable.mul (hpm.comp (continuous_const.add continuous_id).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun v => ?_) sechKernel_integrable_mass.1 ?_
  · apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, Real.coe_nnabs, ← mul_sub, abs_mul, abs_of_pos (kernel_pos v)]
    have h := hl.dist_le_mul (a+v) (b+v)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub] at h
    exact mul_le_mul_of_nonneg_left h (kernel_pos v).le
  · filter_upwards [hae] with v hv
    have he : deriv f (u+v) = profileSlope f (u+v) :=
      (hv.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).symm
    rw [← he]
    exact ((hv.hasDerivAt.comp u ((hasDerivAt_id u).add_const v)).const_mul _).congr_deriv (by simp)

theorem sechProfileSlope_strictMono {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hI : ∀ u : ℝ, Integrable (fun v : ℝ => sechKernel v * profileSlope f (u+v)))
    (hn : ∃ x y, profileSlope f x < profileSlope f y) :
    StrictMono (fun u : ℝ => ∫ v : ℝ, sechKernel v * profileSlope f (u+v)) := by
  intro u w huw
  let p := profileSlope f
  have hp : Monotone p := profileSlope_monotone hf
  let δ := (w-u)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨x,hx⟩ := exists_strict_shift hp hn hδ
  let g := fun v : ℝ => sechKernel v * p (w+v) - sechKernel v * p (u+v)
  have hg : Integrable g := (hI w).sub (hI u)
  have hgn (v : ℝ) : 0 ≤ g v := sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (hp (by linarith)) (kernel_pos v).le)
  have hsub : Ioo (x-u-δ) (x-u) ⊆ Function.support g := by
    intro v hv
    have hl : u+v ≤ x := by linarith [hv.2]
    have hr : x+δ ≤ w+v := by dsimp [δ] at *; linarith [hv.1]
    have hh := (hp hl).trans_lt (hx.trans_le (hp hr))
    exact (sub_pos.mpr (mul_lt_mul_of_pos_left hh (kernel_pos v))).ne'
  have hvol : 0 < volume (Ioo (x-u-δ) (x-u)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hpos := (integral_pos_iff_support_of_nonneg hgn hg).mpr
    (hvol.trans_le (measure_mono hsub))
  change 0 < ∫ v : ℝ, sechKernel v * p (w+v) - sechKernel v * p (u+v) at hpos
  rw [integral_sub (hI w) (hI u)] at hpos
  exact sub_pos.mp hpos

end FHKL.MarkovV091.Spectral
