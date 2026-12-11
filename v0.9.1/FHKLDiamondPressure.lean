import FHKLSechScore
import Mathlib.LinearAlgebra.Basis.Fin

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

private def diamondEquiv : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toFun z := (z.1+z.2,z.1-z.2)
  invFun z := ((z.1+z.2)/2,(z.1-z.2)/2)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c z := by ext <;> simp <;> ring

/-- In a diagonal basis the standard max plane is the diamond plane. -/
def diamondBasis : Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Basis.finTwoProd ℝ).map diamondEquiv

@[simp] theorem diamondBasis_zero : diamondBasis 0 = (1,1) := by
  simp [diamondBasis,diamondEquiv]

@[simp] theorem diamondBasis_one : diamondBasis 1 = (1,-1) := by
  simp [diamondBasis,diamondEquiv]

theorem diamondBasis_norm_zero : ‖diamondBasis 0‖ = 1 := by
  simp [Prod.norm_def]

theorem diamondBasis_norm_one : ‖diamondBasis 1‖ = 1 := by
  simp [Prod.norm_def]

theorem diamondBasis_weight (t : ℝ) : planarWeight diamondBasis t = 1+|t| := by
  change ‖diamondBasis 0+t • diamondBasis 1‖ = _
  rw [diamondBasis_zero,diamondBasis_one]
  change max |1+t*1| |1+t*(-1)| = _
  simp only [mul_one,mul_neg, ← sub_eq_add_neg]
  rcases le_total 0 t with ht | ht
  · have hb : |1-t| ≤ 1+t := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ 1+t),max_eq_left hb,abs_of_nonneg ht]
  · have hb : |1+t| ≤ 1-t := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ 1-t),max_eq_right hb,abs_of_nonpos ht]
    ring

theorem diamondBasis_even (t : ℝ) :
    planarWeight diamondBasis (-t) = planarWeight diamondBasis t := by
  rw [diamondBasis_weight,diamondBasis_weight,abs_neg]

def diamondPressure : ℝ → ℝ := sechPressure (planarWeight diamondBasis)

theorem logistic_mem_Ioo (u : ℝ) : logistic u ∈ Ioo 0 1 := by
  unfold logistic
  refine ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem log_diamond_hasDerivAt (b u : ℝ) :
    HasDerivAt (fun v : ℝ => Real.log (1+Real.exp (v-b))) (logistic (u-b)) u := by
  have h := (Real.hasDerivAt_exp (u-b)).comp u ((hasDerivAt_id u).sub_const b)
  simpa only [logistic,mul_one,Function.comp_apply,id_eq] using
    (h.const_add (1:ℝ)).log (show 1+Real.exp (u-b) ≠ 0 by positivity)

theorem logistic_continuous : Continuous logistic := by
  unfold logistic
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
    (fun _ => by positivity)

theorem diamond_profileSlope (u : ℝ) :
    profileSlope (logProfile (diamondBasis 0) (diamondBasis 1)) u = logistic u := by
  have he : logProfile (diamondBasis 0) (diamondBasis 1) =
      fun v : ℝ => Real.log (1+Real.exp (v-0)) := by
    funext v
    change Real.log (planarWeight diamondBasis (Real.exp v)) = _
    rw [diamondBasis_weight,abs_of_pos (Real.exp_pos _),sub_zero]
  rw [he,profileSlope]
  simpa only [sub_zero] using
    ((log_diamond_hasDerivAt 0 u).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi u))

theorem diamond_slope_shifted (b u : ℝ) :
    deriv diamondPressure (u-b) = ∫ a : ℝ, sechKernel (u-a)*logistic (a-b) := by
  have hp (t : ℝ) : 0 < planarWeight diamondBasis t := by rw [diamondBasis_weight]; positivity
  have hm : Monotone (logProfile (diamondBasis 0) (diamondBasis 1)) :=
    fun _ _ h => sub_nonneg.mp (logProfile_secant_bounds hp diamondBasis_even h).1
  have h := sechProfile_hasDerivAt (logProfile_convex hp diamondBasis_even)
    (logProfile_lipschitz hp diamondBasis_even) hm (u-b)
    (planar_sechWeight_integrable diamondBasis diamondBasis_even (u-b))
  have hD : deriv diamondPressure (u-b) =
      ∫ v : ℝ, sechKernel v*profileSlope (logProfile (diamondBasis 0) (diamondBasis 1)) (u-b+v) :=
    h.2.deriv
  rw [hD, ← shiftedKernel_eq_original]
  rw [← integral_add_left_eq_self (fun a : ℝ => sechKernel (u-a)*logistic (a-b)) b (μ := volume)]
  apply integral_congr_ae
  filter_upwards with v
  rw [diamond_profileSlope]
  rw [show u-b-v = u-(b+v) by ring, show b+v-b=v by ring]

theorem diamond_sech_gradient_exists (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ u, deriv diamondPressure u = a := by
  obtain ⟨u,hu,_⟩ := (planar_sechPressure_unique_saddle diamondBasis diamondBasis_norm_zero
    diamondBasis_norm_one diamondBasis_even ha.1 ha.2).1
  exact ⟨u,hu⟩

end FHKL.MarkovV091.Spectral
