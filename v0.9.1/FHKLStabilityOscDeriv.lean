import FHKLStabilityOscillation
import Mathlib.Analysis.Calculus.ParametricIntegral

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2600000
namespace FHKL.MarkovV091.Spectral

def modulatedWindow (x : ℝ) := sincWindow x*Real.cos (5*x)

private def carrier (v : BoxFour) := 5+freq₄ v
private theorem carrier_abs (v : BoxFour) : |carrier v| ≤ 9 := by
  unfold carrier
  linarith only [abs_add_le (5:ℝ) (freq₄ v),freq₄_bound v,show |(5:ℝ)|=5 by norm_num]

def modulatedWindowD (x : ℝ) : ℝ :=
  (∫ v, -carrier v*Real.sin (carrier v*x) ∂boxFour)/16
def modulatedWindowD2 (x : ℝ) : ℝ :=
  (∫ v, -(carrier v)^2*Real.cos (carrier v*x) ∂boxFour)/16

theorem modulatedWindow_hasDerivAt (x : ℝ) :
    HasDerivAt modulatedWindow (modulatedWindowD x) x := by
  have hc (u : ℝ) : Continuous (fun v => Real.cos (carrier v*u)) :=
    Real.continuous_cos.comp ((continuous_const.add freq₄_cont).mul continuous_const)
  have hd (u : ℝ) : Continuous (fun v => -carrier v*Real.sin (carrier v*u)) :=
    (continuous_const.add freq₄_cont).neg.mul
      (Real.continuous_sin.comp ((continuous_const.add freq₄_cont).mul continuous_const))
  have hi : Integrable (fun v => Real.cos (carrier v*x)) boxFour :=
    Integrable.of_bound (hc x).aestronglyMeasurable 1
      (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have ht : ∀ᵐ v ∂boxFour, ∀ u ∈ Metric.ball x 1,
      ‖-carrier v*Real.sin (carrier v*u)‖ ≤ (9:ℝ) := by
    apply Eventually.of_forall
    intro v u _
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (carrier_abs _)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=boxFour)
    (F:=fun u v => Real.cos (carrier v*u))
    (F':=fun u v => -carrier v*Real.sin (carrier v*u)) (bound:=fun _ => 9)
    zero_lt_one (Eventually.of_forall fun u => (hc u).aestronglyMeasurable)
    hi (hd x).aestronglyMeasurable ht (integrable_const _) ?_).2
  · have hq := hh.div_const 16
    apply hq.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro u
    simpa only [modulatedWindow,carrier,one_mul,mul_one] using (modulatedSincWindow_frequency 1 u)
  · apply Eventually.of_forall
    intro v u _
    have h := (Real.hasDerivAt_cos (carrier v*u)).comp u
      ((hasDerivAt_id u).const_mul (carrier v))
    simpa only [Function.comp_def,id_eq,mul_one,neg_mul,mul_comm (Real.sin (carrier v*u))] using h

theorem modulatedWindowD_hasDerivAt (x : ℝ) :
    HasDerivAt modulatedWindowD (modulatedWindowD2 x) x := by
  have hd (u : ℝ) : Continuous (fun v => -carrier v*Real.sin (carrier v*u)) :=
    (continuous_const.add freq₄_cont).neg.mul
      (Real.continuous_sin.comp ((continuous_const.add freq₄_cont).mul continuous_const))
  have hc (u : ℝ) : Continuous (fun v => -(carrier v)^2*Real.cos (carrier v*u)) :=
    ((continuous_const.add freq₄_cont).pow 2).neg.mul
      (Real.continuous_cos.comp ((continuous_const.add freq₄_cont).mul continuous_const))
  have hi : Integrable (fun v => -carrier v*Real.sin (carrier v*x)) boxFour := by
    apply Integrable.of_bound (hd x).aestronglyMeasurable 9
    apply Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (carrier_abs _)
  have ht : ∀ᵐ v ∂boxFour, ∀ u ∈ Metric.ball x 1,
      ‖-(carrier v)^2*Real.cos (carrier v*u)‖ ≤ (81:ℝ) := by
    apply Eventually.of_forall
    intro v u _
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (carrier v)),← sq_abs]
    refine (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    exact (pow_le_pow_left₀ (abs_nonneg _) (carrier_abs v) 2).trans_eq (by norm_num)
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=boxFour)
    (F:=fun u v => -carrier v*Real.sin (carrier v*u))
    (F':=fun u v => -(carrier v)^2*Real.cos (carrier v*u)) (bound:=fun _ => 81)
    zero_lt_one (Eventually.of_forall fun u => (hd u).aestronglyMeasurable)
    hi (hc x).aestronglyMeasurable ht (integrable_const _) ?_).2
  · exact hh.div_const 16
  · apply Eventually.of_forall
    intro v u _
    have h := (((Real.hasDerivAt_sin (carrier v*u)).comp u
      ((hasDerivAt_id u).const_mul (carrier v))).const_mul (-carrier v))
    convert h using 1
    simp only [mul_one]
    ring

theorem modulatedWindowD2_continuous : Continuous modulatedWindowD2 := by
  -- continuity follows from dominated convergence on the compact frequency box
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold modulatedWindowD2
  apply ContinuousAt.div_const
  change Tendsto _ _ _
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 81)
  · apply Eventually.of_forall
    intro u
    exact (((continuous_const.add freq₄_cont).pow 2).neg.mul
      (Real.continuous_cos.comp ((continuous_const.add freq₄_cont).mul continuous_const))).aestronglyMeasurable
  · apply Eventually.of_forall
    intro _u
    apply Eventually.of_forall
    intro v
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (carrier v)),← sq_abs]
    refine (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    exact (pow_le_pow_left₀ (abs_nonneg _) (carrier_abs v) 2).trans_eq (by norm_num)
  · exact integrable_const _
  · apply Eventually.of_forall
    intro v
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousAt

def stabilityOscillationD (l u : ℝ) :=
  l⁻¹*((l*modulatedWindowD (l*u))*Real.exp (-u^2) +
    modulatedWindow (l*u)*(-2*u*Real.exp (-u^2)))

def stabilityOscillationD2 (l u : ℝ) :=
  l⁻¹*((l^2*modulatedWindowD2 (l*u))*Real.exp (-u^2) +
    2*(l*modulatedWindowD (l*u))*(-2*u*Real.exp (-u^2)) +
    modulatedWindow (l*u)*((4*u^2-2)*Real.exp (-u^2)))

theorem stabilityOscillation_explicit_derivatives (l : ℝ) :
    (∀ u, HasDerivAt (stabilityOscillation l) (stabilityOscillationD l u) u) ∧
    (∀ u, HasDerivAt (stabilityOscillationD l) (stabilityOscillationD2 l u) u) ∧
    Continuous (stabilityOscillationD2 l) := by
  let G (u : ℝ) := Real.exp (-u^2)
  let G₁ (u : ℝ) := -2*u*G u
  let G₂ (u : ℝ) := (4*u^2-2)*G u
  have hG (u : ℝ) : HasDerivAt G (G₁ u) u := by
    have hh := (((hasDerivAt_id u).pow 2).neg).exp
    convert hh using 1
    simp [G₁,G]; ring
  have hG₁ (u : ℝ) : HasDerivAt G₁ (G₂ u) u := by
    have hh := (((hasDerivAt_id u).const_mul (-2:ℝ))).mul (hG u)
    convert hh using 1
    simp [G₁,G₂,G]; ring
  let H (u : ℝ) := modulatedWindow (l*u)
  let H₁ (u : ℝ) := l*modulatedWindowD (l*u)
  let H₂ (u : ℝ) := l^2*modulatedWindowD2 (l*u)
  have hH (u : ℝ) : HasDerivAt H (H₁ u) u := by
    simpa only [H,H₁,Function.comp_def,one_mul,mul_comm l] using
      (modulatedWindow_hasDerivAt (l*u)).comp u ((hasDerivAt_id u).const_mul l)
  have hH₁ (u : ℝ) : HasDerivAt H₁ (H₂ u) u := by
    have h := ((modulatedWindowD_hasDerivAt (l*u)).comp u ((hasDerivAt_id u).const_mul l)).const_mul l
    convert h using 1
    simp only [H₂,mul_one]; ring
  let g₁ (u : ℝ) := l⁻¹*(H₁ u*G u+H u*G₁ u)
  let g₂ (u : ℝ) := l⁻¹*(H₂ u*G u+2*H₁ u*G₁ u+H u*G₂ u)
  change (∀ u, HasDerivAt (stabilityOscillation l) (g₁ u) u) ∧
    (∀ u, HasDerivAt g₁ (g₂ u) u) ∧ Continuous g₂
  refine ⟨?_,?_,?_⟩
  · intro u
    have hh := ((hH u).mul (hG u)).const_mul l⁻¹
    convert hh using 1
    funext x
    unfold stabilityOscillation H modulatedWindow G
    dsimp only [Pi.mul_apply]
    rw [show (5:ℝ)*(l*x) = 5*l*x by ring]
    ring
  · intro u
    have hh := (((hH₁ u).mul (hG u)).add ((hH u).mul (hG₁ u))).const_mul l⁻¹
    convert hh using 1
    unfold g₂
    ring
  · have hC := modulatedWindowD2_continuous
    have c₁ : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH x).continuousAt
    have c₂ : Continuous H₁ := continuous_iff_continuousAt.mpr fun x => (hH₁ x).continuousAt
    have c₃ : Continuous H₂ := continuous_const.mul (hC.comp (continuous_const.mul continuous_id))
    have cg : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
    have cg₁ : Continuous G₁ := continuous_iff_continuousAt.mpr fun x => (hG₁ x).continuousAt
    have cg₂ : Continuous G₂ := by unfold G₂ G; fun_prop
    unfold g₂
    exact continuous_const.mul (((c₃.mul cg).add ((continuous_const.mul c₂).mul cg₁)).add (c₁.mul cg₂))
theorem stabilityOscillation_two_derivatives (l : ℝ) :
    ∃ g₁ g₂ : ℝ → ℝ, (∀ u, HasDerivAt (stabilityOscillation l) (g₁ u) u) ∧
      (∀ u, HasDerivAt g₁ (g₂ u) u) ∧ Continuous g₂ :=
  ⟨stabilityOscillationD l,stabilityOscillationD2 l,stabilityOscillation_explicit_derivatives l⟩

end FHKL.MarkovV091.Spectral
