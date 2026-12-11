import FHKLSechFourier

open MeasureTheory Set
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Real-space convolution with the convention of the directional pressure. -/
def stabilityConv (K h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u, K u*h (x-u)

private theorem stab_product_integrable {K h : ℝ → ℝ} (hK : Integrable K) (hm : Measurable h)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : ℝ) :
    Integrable (fun u => K u*h (x-u)) := by
  apply (hK.abs.mul_const B).mono'
  · exact (hK.aestronglyMeasurable.mul
      (hm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  · apply Filter.Eventually.of_forall
    intro u
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

theorem stabilityConv_norm_le {K h : ℝ → ℝ} (hK : Integrable K) (_hm : Measurable h)
    {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : ℝ) :
    |stabilityConv K h x| ≤ (∫ u, |K u|)*B := by
  unfold stabilityConv
  rw [← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hK.abs.mul_const B)
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

/-- Approximate identity estimate in a form independent of the chosen spectral cutoff. -/
theorem stabilityConv_approx {K h : ℝ → ℝ} (hK : Integrable K) (hm : Measurable h)
    {B L : ℝ} (hB : ∀ x, |h x| ≤ B)
    (hL : ∀ x y, |h x-h y| ≤ L*|x-y|)
    (hmass : ∫ u, K u = 1) (hmoment : Integrable (fun u => |K u| *|u|)) (x : ℝ) :
    |h x-stabilityConv K h x| ≤ L*(∫ u, |K u| *|u|) := by
  have he : h x - stabilityConv K h x = ∫ u, K u*(h x-h (x-u)) := by
    unfold stabilityConv
    simp_rw [mul_sub]
    rw [integral_sub (hK.mul_const (h x)) (stab_product_integrable hK hm hB x),
      integral_mul_const,hmass,one_mul]
  rw [he,← integral_const_mul,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hmoment.const_mul L)
  apply Filter.Eventually.of_forall
  intro u
  rw [Real.norm_eq_abs,abs_mul,mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [sub_sub_cancel] using hL x (x-u)

theorem stability_deconvolution_estimate {K T h q : ℝ → ℝ}
    (hK : Integrable K) (hT : Integrable T) (hmh : Measurable h) (hmq : Measurable q)
    {B L e : ℝ} (hB : ∀ x, |h x| ≤ B) (he : ∀ x, |q x| ≤ e)
    (hL : ∀ x y, |h x-h y| ≤ L*|x-y|)
    (hmass : ∫ u, K u = 1) (hmoment : Integrable (fun u => |K u| *|u|))
    (hidentity : ∀ x, stabilityConv K h x = stabilityConv T q x) (x : ℝ) :
    |h x| ≤ L*(∫ u, |K u| *|u|)+(∫ u, |T u|)*e := by
  have h₁ := stabilityConv_approx hK hmh hB hL hmass hmoment x
  have h₂ := stabilityConv_norm_le hT hmq he x
  rw [hidentity x] at h₁
  have h₃ := abs_add_le (h x-stabilityConv T q x) (stabilityConv T q x)
  rw [sub_add_cancel] at h₃
  exact h₃.trans (add_le_add h₁ h₂)


/-- Converting an approximation/inversion tradeoff into a logarithmic modulus.
Any polynomial in the kernel cost can be absorbed by increasing the exponent. -/
theorem stability_log_rate {h : ℝ → ℝ} {A D β e : ℝ} (hβ : 0 < β)
    (hD : 0 ≤ D) (he : 0 < e) (he₁ : e ≤ Real.exp (-2*β))
    (hbound : ∀ R ≥ 1, ∀ x, |h x| ≤ A/R+D*Real.exp (β*R)*e) :
    ∀ x, |h x| ≤ (2*β*A+2*D)/Real.log (1/e) := by
  let u := Real.log (1/e)
  have heL := Real.log_le_log he he₁
  rw [Real.log_exp] at heL
  have hu : 2*β ≤ u := by
    unfold u
    rw [one_div,Real.log_inv]
    linarith only [heL]
  have hu₀ : 0 < u := (by positivity : 0 < 2*β).trans_le hu
  let R := u/(2*β)
  have hR : 1 ≤ R := (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hu)
  have heq : e = Real.exp (-u) := by
    unfold u
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr he),one_div,inv_inv]
  have hβR : β*R = u/2 := by unfold R; field_simp [hβ.ne']
  have hb : Real.exp (β*R)*e ≤ 2/u := by
    rw [heq,hβR,← Real.exp_add,show u/2+ -u = -(u/2) by ring,Real.exp_neg]
    apply (le_div_iff₀ hu₀).mpr
    have h := Real.add_one_le_exp (u/2)
    have hg := mul_le_mul_of_nonneg_right
      (show u ≤ 2*Real.exp (u/2) by linarith only [h]) (inv_nonneg.mpr (Real.exp_nonneg (u/2)))
    rw [mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),mul_one] at hg
    simpa only [mul_comm u] using hg
  intro x
  refine (hbound R hR x).trans ?_
  have hA : A/R = (2*β*A)/u := by
    unfold R
    field_simp [hβ.ne',hu₀.ne']
  rw [hA,mul_assoc,add_div]
  apply add_le_add_left
  rw [mul_assoc]
  calc
    D*(Real.exp (β*R)*e) ≤ D*(2/u) := mul_le_mul_of_nonneg_left hb hD
    _ = (2*D)/Real.log (1/e) := by change _ = (2*D)/u; ring
end FHKL.MarkovV091.Spectral

#print axioms FHKL.MarkovV091.Spectral.stabilityConv_norm_le
#print axioms FHKL.MarkovV091.Spectral.stabilityConv_approx
#print axioms FHKL.MarkovV091.Spectral.stability_deconvolution_estimate
#print axioms FHKL.MarkovV091.Spectral.stability_log_rate
