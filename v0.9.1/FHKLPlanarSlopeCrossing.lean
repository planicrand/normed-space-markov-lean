import FHKLPlanarCurvature
import FHKLSpectralCrossing

open Module Set Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineNormWeight (x y : E) (t : ℝ) : ℝ := ‖x+t • y‖

theorem affineNormWeight_convex (x y : E) : ConvexOn ℝ univ (affineNormWeight x y) := by
  refine ⟨convex_univ,?_⟩
  intro u hu v hv a b ha hb hab
  change ‖x+(a*u+b*v) • y‖ ≤ a*‖x+u • y‖+b*‖x+v • y‖
  have he : a • (x+u • y) + b • (x+v • y) = x+(a*u+b*v) • y := by
    simp only [smul_add,smul_smul,add_smul]
    calc
      _ = (a • x+b • x)+((a*u) • y+(b*v) • y) := by abel
      _ = _ := by rw [← add_smul,hab,one_smul]
  rw [← he]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb])

theorem affineNormWeight_lipschitz_bound {x y : E} (hy : ‖y‖ = 1) (a b : ℝ) :
    |affineNormWeight x y a - affineNormWeight x y b| ≤ |a-b| := by
  exact (abs_norm_sub_norm_le _ _).trans_eq (by
    rw [show x+a • y - (x+b • y) = (a-b) • y by rw [sub_smul]; abel,
      norm_smul,hy,mul_one,Real.norm_eq_abs])

theorem affineNormWeight_slope_le_one {x y : E} (hy : ‖y‖ = 1) (t : ℝ) :
    profileSlope (affineNormWeight x y) t ≤ 1 := by
  have hs := (profileSlope_secant (affineNormWeight_convex x y) (show t < t+1 by linarith)).1
  rw [slope_def_field] at hs
  have hp := (abs_le.mp (affineNormWeight_lipschitz_bound (x := x) hy (t+1) t)).2
  rw [add_sub_cancel_left,abs_one] at hp
  exact hs.trans (by rwa [add_sub_cancel_left,div_one])

theorem affineNormWeight_slope_nonneg {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ∀ t : ℝ, ‖x+(-t) • y‖ = ‖x+t • y‖)
    {t : ℝ} (ht : 0 < t) : 0 ≤ profileSlope (affineNormWeight x y) t := by
  have hs := (profileSlope_secant (affineNormWeight_convex x y) ht).2
  rw [slope_def_field] at hs
  have h₁ := (le_max_left 1 |t|).trans (signInvariant_normalized_planar_bounds hx hy he t).1
  change 1 ≤ affineNormWeight x y t at h₁
  have h₀ : affineNormWeight x y 0 = 1 := by simp [affineNormWeight,hx]
  rw [h₀,sub_zero] at hs
  exact (div_nonneg (sub_nonneg.mpr h₁) ht.le).trans hs

/-- Positive-axis tangent intercept is antitone. This is the geometric
input for the one-sign-change comparison with the diamond. -/
theorem affineNormWeight_intercept_antitone (x y : E) :
    AntitoneOn (fun t => affineNormWeight x y t - t*profileSlope (affineNormWeight x y) t)
      (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hab
  · rfl
  · have hcv := affineNormWeight_convex x y
    have hs := (profileSlope_secant hcv hab).2
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hab)] at hs
    have hmono := profileSlope_monotone hcv hab.le
    have h := mul_le_mul_of_nonneg_left hmono (show 0 ≤ a from ha)
    linarith only [hs,h]

theorem affineNormWeight_intercept_nonneg {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ∀ t : ℝ, ‖x+(-t) • y‖ = ‖x+t • y‖)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ affineNormWeight x y t - t*profileSlope (affineNormWeight x y) t := by
  have h₁ := (le_max_right 1 |t|).trans (signInvariant_normalized_planar_bounds hx hy he t).1
  rw [abs_of_nonneg ht] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (affineNormWeight_slope_le_one (x := x) hy t) ht
  exact sub_nonneg.mpr (h₂.trans_eq (mul_one _)|>.trans h₁)

/-- Chain rule at a nonsmooth point, using the actual right derivatives. -/
theorem logProfile_right_slope {x y : E}
    (hW : ∀ t : ℝ, 0 < ‖x+t • y‖) (u : ℝ) :
    profileSlope (logProfile x y) u =
      Real.exp u * profileSlope (affineNormWeight x y) (Real.exp u) /
        affineNormWeight x y (Real.exp u) := by
  have hconv := affineNormWeight_convex x y
  have hD : DifferentiableWithinAt ℝ (affineNormWeight x y) (Ioi (Real.exp u)) (Real.exp u) :=
    hconv.differentiableWithinAt_Ioi_of_mem_interior (by simp)
  have hm : MapsTo Real.exp (Ioi u) (Ioi (Real.exp u)) :=
    fun _ ht => Real.exp_lt_exp.mpr ht
  have hh := hD.hasDerivWithinAt.comp u (Real.hasDerivAt_exp u).hasDerivWithinAt hm
  have hlog := hh.log (show affineNormWeight x y (Real.exp u) ≠ 0 from (hW _).ne')
  have h := hlog.derivWithin (uniqueDiffWithinAt_Ioi _)
  unfold profileSlope at *
  exact h.trans (by simp [Function.comp_apply,mul_comm])

def logistic (u : ℝ) : ℝ := Real.exp u/(1+Real.exp u)

/-- Positive deviations from any translate of the logistic slope never
return to the negative side. The proof avoids division by a zero intercept. -/
theorem logProfile_one_crossing {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : ∀ t : ℝ, ‖x+(-t) • y‖ = ‖x+t • y‖)
    (b : ℝ) {u v : ℝ} (huv : u ≤ v)
    (h : logistic (u-b) ≤ profileSlope (logProfile x y) u) :
    logistic (v-b) ≤ profileSlope (logProfile x y) v := by
  have hpos (t : ℝ) : 0 < ‖x+t • y‖ :=
    zero_lt_one.trans_le ((le_max_left _ _).trans (signInvariant_normalized_planar_bounds hx hy he t).1)
  let W := affineNormWeight x y
  let q := profileSlope W
  let R := fun t : ℝ => W t-t*q t
  let c := Real.exp (-b)
  have hc : 0 < c := Real.exp_pos _
  have heq (v : ℝ) : logistic (v-b) ≤ profileSlope (logProfile x y) v ↔
      c*R (Real.exp v) ≤ q (Real.exp v) := by
    unfold logistic
    rw [logProfile_right_slope hpos,show Real.exp (v-b) = Real.exp v*c by
      dsimp [c]; rw [sub_eq_add_neg,Real.exp_add]]
    have hWp : 0 < W (Real.exp v) := hpos _
    change Real.exp v*c/(1+Real.exp v*c) ≤ Real.exp v*q (Real.exp v)/W (Real.exp v) ↔ _
    rw [div_le_div_iff₀ (by positivity) hWp]
    have hE : 0 < Real.exp v := Real.exp_pos _
    rw [show Real.exp v*c*W (Real.exp v) = Real.exp v*(c*W (Real.exp v)) by ring,
      show Real.exp v*q (Real.exp v)*(1+Real.exp v*c) =
        Real.exp v*(q (Real.exp v)*(1+Real.exp v*c)) by ring,
      mul_le_mul_iff_right₀ hE]
    dsimp [R]
    constructor <;> intro h <;> linarith only [h]
  apply (heq v).mpr
  have hExp := Real.exp_le_exp.mpr huv
  have hR : R (Real.exp v) ≤ R (Real.exp u) :=
    affineNormWeight_intercept_antitone x y (Real.exp_pos _).le (Real.exp_pos _).le hExp
  have hq : q (Real.exp u) ≤ q (Real.exp v) :=
    profileSlope_monotone (affineNormWeight_convex x y) hExp
  exact (mul_le_mul_of_nonneg_left hR hc.le).trans (((heq u).mp h).trans hq)

end FHKL.MarkovV091.Spectral
