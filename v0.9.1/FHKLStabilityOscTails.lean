import FHKLStabilityWindowDecay
import FHKLStabilityPrimitive
import FHKLStabilityLogistic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 3500000
namespace FHKL.MarkovV091.Spectral

private theorem weighted_gaussian (u : ℝ) :
    (1+u^2)*Real.exp (-u^2) ≤ (2*Real.exp 2)*Real.exp (-2*|u|) := by
  have ha : (1+u^2) ≤ 2*Real.exp (u^2/2) := by linarith [Real.add_one_le_exp (u^2/2)]
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith only [sq_abs u,sq_nonneg (|u|-2)]

theorem stabilityOscillation_even (l u : ℝ) :
    stabilityOscillation l (-u) = stabilityOscillation l u := by
  unfold stabilityOscillation sincWindow
  simp only [mul_neg,Real.sinc_neg,Real.cos_neg,neg_sq]

theorem stabilityOscillationD_odd (l u : ℝ) :
    stabilityOscillationD l (-u) = -stabilityOscillationD l u := by
  have hd := (stabilityOscillation_explicit_derivatives l).1
  have h := (hd (-u)).comp u ((hasDerivAt_id u).neg)
  have h' : HasDerivAt (stabilityOscillation l)
      (-(stabilityOscillationD l (-u))) u := by
    convert h using 1
    · funext t
      exact (stabilityOscillation_even l t).symm
    · ring
  have he := h'.unique (hd u)
  linarith only [he]

theorem stabilityOscillationD2_even (l u : ℝ) :
    stabilityOscillationD2 l (-u) = stabilityOscillationD2 l u := by
  have hd := (stabilityOscillation_explicit_derivatives l).2.1
  have h := (hd (-u)).comp u ((hasDerivAt_id u).neg)
  have h' : HasDerivAt (fun t => -stabilityOscillationD l t)
      (-(stabilityOscillationD2 l (-u))) u := by
    convert h using 1
    · funext t
      exact (stabilityOscillationD_odd l t).symm
    · ring
  have he := h'.unique (hd u).neg
  linarith only [he]

/-- The oscillation's curvature has a scale-invariant majorant and Gaussian tails. -/
theorem stabilityOscillation_uniform_curvature :
    ∃ B : ℝ, 0 < B ∧ ∀ l ≥ 1, ∀ u : ℝ,
      |stabilityOscillationD2 l u| ≤ B*(l/(1+(l*u)^2))*Real.exp (-2*|u|) := by
  obtain ⟨C,hC,hwin⟩ := modulatedWindow_decay
  refine ⟨12*C*Real.exp 2,by positivity,?_⟩
  intro l hl u
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let H := modulatedWindow (l*u)
  let H1 := modulatedWindowD (l*u)
  let H2 := modulatedWindowD2 (l*u)
  let M := C/(1+(l*u)^2)
  let G := Real.exp (-u^2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hH : |H| ≤ M := (hwin (l*u)).1
  have hH1 : |H1| ≤ M := (hwin (l*u)).2.1
  have hH2 : |H2| ≤ M := (hwin (l*u)).2.2
  have ht : |4*u^2-2| ≤ 4*u^2+2 := (abs_sub _ _).trans_eq (by
    rw [abs_of_nonneg (by positivity : (0:ℝ)≤4*u^2),abs_of_nonneg (by norm_num : (0:ℝ)≤2)])
  have hAbs : |stabilityOscillationD2 l u| ≤
      l⁻¹*(l^2*M*G+4*l*M*|u| *G+M*((4*u^2+2)*G)) := by
    unfold stabilityOscillationD2
    rw [abs_mul,abs_of_pos (inv_pos.mpr hl0)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hl0.le)
    change |l^2*H2*G+2*(l*H1)*(-2*u*G)+H*((4*u^2-2)*G)| ≤ _
    have h₁ : |l^2*H2*G| ≤ l^2*M*G := by
      rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg hG]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2 (sq_nonneg _)) hG
    have h₂ : |2*(l*H1)*(-2*u*G)| ≤ 4*l*M*|u| *G := by
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,
        abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg hl0.le,
        abs_of_nonpos (by norm_num : (-2:ℝ)≤0),abs_of_nonneg hG]
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH1 (show 0 ≤ (4:ℝ)*l by positivity)) (abs_nonneg u)) hG
      convert hh using 1; ring
    have h₃ : |H*((4*u^2-2)*G)| ≤ M*((4*u^2+2)*G) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hG]
      exact mul_le_mul hH (mul_le_mul_of_nonneg_right ht hG) (mul_nonneg (abs_nonneg _) hG) hM
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)
  have hh : 2*|u| ≤ 1+u^2 := by nlinarith only [sq_nonneg (|u|-1),sq_abs u]
  have h₁ : l*(4*|u|)+4*u^2+2 ≤ l^2*(5+6*u^2)-l^2 := by
    have hL : l ≤ l^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hl0.le]
    have h₀ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*l by positivity)
    have hA := mul_le_mul_of_nonneg_right hL (show 0 ≤ 2+2*u^2 by positivity)
    have hB := mul_le_mul_of_nonneg_right (show 1 ≤ l^2 by nlinarith only [hl,hL])
      (show 0 ≤ 4*u^2+2 by positivity)
    nlinarith only [h₀,hA,hB]
  have hU : l⁻¹*(l^2*M*G+4*l*M*|u| *G+M*((4*u^2+2)*G)) ≤
      (6*C)*(l/(1+(l*u)^2))*((1+u^2)*G) := by
    have he : l⁻¹*(l^2*M*G+4*l*M*|u| *G+M*((4*u^2+2)*G)) =
        (l⁻¹*M*G)*(l^2+l*(4*|u|)+4*u^2+2) := by ring
    rw [he]
    have hb : l^2+l*(4*|u|)+4*u^2+2 ≤ l^2*(6*(1+u^2)) := by
      nlinarith only [h₁,sq_nonneg l]
    refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
    unfold M
    field_simp [hl0.ne']
  refine (hAbs.trans hU).trans ?_
  have h := mul_le_mul_of_nonneg_left (weighted_gaussian u) (show 0 ≤ (6*C)*(l/(1+(l*u)^2)) by positivity)
  exact h.trans_eq (by ring)

private theorem bounded_gaussian_decay {f : ℝ → ℝ} {B : ℝ}
    (hB : ∀ t, |f t| ≤ B*Real.exp (-2*|t|)) :
    Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  have hTop : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ)<0))
  have hBot : Tendsto (fun t : ℝ => Real.exp (2*t)) atBot (𝓝 0) := by
    simpa only [Function.comp_def,mul_neg,neg_mul,neg_neg] using hTop.comp tendsto_neg_atBot_atTop
  constructor
  · apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hBot.const_mul B)
    filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
    have h := hB t
    rw [abs_of_nonpos ht,show (-2:ℝ)*(-t)=2*t by ring] at h
    exact h
  · apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hTop.const_mul B)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg ht] using hB t

theorem stabilityOscillation_endpoint_limits {l : ℝ} (hl : 1 ≤ l) :
    (Tendsto (stabilityOscillation l) atBot (𝓝 0) ∧ Tendsto (stabilityOscillation l) atTop (𝓝 0)) ∧
    (Tendsto (stabilityOscillationD l) atBot (𝓝 0) ∧ Tendsto (stabilityOscillationD l) atTop (𝓝 0)) := by
  obtain ⟨C,hC,hwin⟩ := modulatedWindow_decay
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hH (u : ℝ) : |modulatedWindow (l*u)| ≤ C :=
    ((hwin _).1).trans (div_le_self hC.le (by nlinarith only [sq_nonneg (l*u)]))
  have hH1 (u : ℝ) : |modulatedWindowD (l*u)| ≤ C :=
    ((hwin _).2.1).trans (div_le_self hC.le (by nlinarith only [sq_nonneg (l*u)]))
  have hW (u : ℝ) : Real.exp (-u^2) ≤ (1+u^2)*Real.exp (-u^2) :=
    le_mul_of_one_le_left (Real.exp_nonneg _) (by nlinarith only [sq_nonneg u])
  refine ⟨bounded_gaussian_decay (B:=l⁻¹*C*(2*Real.exp 2)) ?_,
    bounded_gaussian_decay (B:=l⁻¹*(l+1)*C*(2*Real.exp 2)) ?_⟩
  · intro u
    unfold stabilityOscillation
    rw [show (5:ℝ)*l*u = 5*(l*u) by ring]
    change |l⁻¹*modulatedWindow (l*u)*Real.exp (-u^2)| ≤ _
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hl0),abs_of_pos (Real.exp_pos _),mul_assoc]
    have h := (hW u).trans (weighted_gaussian u)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hH u) h (Real.exp_nonneg _)
      hC.le) (inv_nonneg.mpr hl0.le)).trans_eq ?_
    ring
  · intro u
    have hG : 0 ≤ Real.exp (-u^2) := Real.exp_nonneg _
    have ha : |l*modulatedWindowD (l*u)*Real.exp (-u^2)| ≤ l*C*Real.exp (-u^2) := by
      rw [abs_mul,abs_mul,abs_of_pos hl0,abs_of_nonneg hG]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hH1 u) hl0.le) hG
    have hb : |modulatedWindow (l*u)*(-2*u*Real.exp (-u^2))| ≤
        C*((1+u^2)*Real.exp (-u^2)) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hG,show |(-2:ℝ)|=2 by norm_num]
      have h₁ : 2*|u| ≤ 1+u^2 := by nlinarith only [sq_nonneg (|u|-1),sq_abs u]
      exact mul_le_mul (hH u) (mul_le_mul_of_nonneg_right h₁ hG) (by positivity) hC.le
    unfold stabilityOscillationD
    rw [abs_mul,abs_of_pos (inv_pos.mpr hl0)]
    have he : l*C*Real.exp (-u^2)+C*((1+u^2)*Real.exp (-u^2)) ≤
        (l+1)*C*((1+u^2)*Real.exp (-u^2)) := by
      have hw := mul_le_mul_of_nonneg_left (hW u) (show 0 ≤ l*C by positivity)
      linarith only [hw]
    have h := (abs_add_le _ _).trans ((add_le_add ha hb).trans
      (he.trans (mul_le_mul_of_nonneg_left (weighted_gaussian u) (by positivity))))
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl0.le)).trans_eq (by ring)

end FHKL.MarkovV091.Spectral
