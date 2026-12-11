import FHKLCompletionBernstein

open Filter Set Finset Metric
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2400000
namespace FHKL.Completion.Shifted

/-! The removable-pole decomposition is the one in FHKLCompletionBernstein,
now with an independent evaluation point for the Cauchy derivative. -/
private def bernPole (F : ℂ → ℂ) (a z : ℂ) : ℂ :=
  (F a / deriv Complex.cos a) / (z-a)

private def bernDesing (F : ℂ → ℂ) (A : Finset ℂ) (z : ℂ) : ℂ :=
  if z ∈ A then
    dslope (fun w => F w / dslope Complex.cos z w) z z -
      ∑ a ∈ A.erase z, bernPole F a z
  else F z / Complex.cos z - ∑ a ∈ A, bernPole F a z

private theorem bernPole_diff (F : ℂ → ℂ) {a z : ℂ} (h : z ≠ a) :
    DifferentiableAt ℂ (bernPole F a) z := by
  unfold bernPole
  exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr h)

private theorem cos_slopeAt_root {a z : ℂ} (ha : Complex.cos a = 0) (hz : z ≠ a) :
    Complex.cos z = (z-a) * dslope Complex.cos a z := by
  rw [dslope_of_ne Complex.cos hz, slope_def_field, ha, sub_zero]
  field_simp [sub_ne_zero.mpr hz]

private theorem bernDesing_diffAt (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (A : Finset ℂ) (hA : ∀ a ∈ A, Complex.cos a = 0) (z : ℂ)
    (hz : Complex.cos z = 0 → z ∈ A) :
    DifferentiableAt ℂ (bernDesing F A) z := by
  classical
  by_cases hzA : z ∈ A
  · let B : ℂ → ℂ := fun w => F w / dslope Complex.cos z w
    have hcos := hA z hzA
    have hder : deriv Complex.cos z ≠ 0 := by
      rw [Complex.deriv_cos]
      rcases Complex.cos_eq_zero_iff_sin_eq.mp hcos with he|he <;> simp [he]
    have hds : Differentiable ℂ (dslope Complex.cos z) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope (by simp)).mpr Complex.differentiable_cos.differentiableOn
    have hbz : dslope Complex.cos z z ≠ 0 := by simpa [dslope_same] using hder
    have hev : ∀ᶠ w in 𝓝 z, dslope Complex.cos z w ≠ 0 :=
      (hds z).continuousAt.eventually_ne hbz
    have hBD : DifferentiableOn ℂ B {w | dslope Complex.cos z w ≠ 0} :=
      fun w hw => ((hF w).div (hds w) hw).differentiableWithinAt
    have hB : DifferentiableAt ℂ (dslope B z) z :=
      ((Complex.differentiableOn_dslope hev).mpr hBD).differentiableAt hev
    have hnot : z ∉ A.erase z := by simp
    have hAvoid : ∀ᶠ w in 𝓝 z, w ∉ A.erase z :=
      ((A.erase z).isClosed.isOpen_compl.mem_nhds hnot : (↑(A.erase z) : Set ℂ)ᶜ ∈ 𝓝 z)
    have hDiffSum : DifferentiableAt ℂ (fun w => ∑ a ∈ A.erase z, bernPole F a w) z := by
      exact DifferentiableAt.fun_sum fun a ha => bernPole_diff F (fun e => hnot (e ▸ ha))
    refine (hB.sub hDiffSum).congr_of_eventuallyEq ?_
    filter_upwards [hAvoid, hev] with w hw hw'
    by_cases he : w=z
    · subst w
      simp [bernDesing, hzA, B]
    · have hwA : w ∉ A := fun hwA => hw (mem_erase.mpr ⟨he,hwA⟩)
      change bernDesing F A w = dslope B z w - ∑ a ∈ A.erase z, bernPole F a w
      rw [bernDesing, if_neg hwA, ← sum_erase_add A (fun a => bernPole F a w) hzA,
        dslope_of_ne B he, slope_def_field, cos_slopeAt_root hcos he]
      unfold B bernPole
      rw [dslope_same]
      field_simp [sub_ne_zero.mpr he, hw', hder]
      ring
  · have hAvoid : ∀ᶠ w in 𝓝 z, w ∉ A :=
      (A.isClosed.isOpen_compl.mem_nhds hzA : (↑A : Set ℂ)ᶜ ∈ 𝓝 z)
    have hn : Complex.cos z ≠ 0 := mt hz hzA
    have hd : DifferentiableAt ℂ (fun w => ∑ a ∈ A, bernPole F a w) z := by
      exact DifferentiableAt.fun_sum fun a ha => bernPole_diff F (fun e => hzA (e ▸ ha))
    refine (((hF z).div (Complex.differentiable_cos z) hn).sub hd).congr_of_eventuallyEq ?_
    filter_upwards [hAvoid] with w hw
    simp [bernDesing, hw]

private theorem circle_integral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (r : ℝ) (hf : ∀ a ∈ s, CircleIntegrable (f a) 0 r) :
    circleIntegral (fun z => ∑ a ∈ s, f a z) 0 r =
      ∑ a ∈ s, circleIntegral (f a) 0 r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a s ha ih =>
    have hs (a' : ι) (ha' : a' ∈ s) := hf a' (mem_insert_of_mem ha')
    simp only [sum_insert ha]
    have hint : CircleIntegrable (fun z => ∑ i ∈ s, f i z) 0 r := by
      have he : (∑ i ∈ s, f i) = (fun z => ∑ i ∈ s, f i z) := by
        funext z
        exact Finset.sum_apply z s f
      rw [← he]
      exact CircleIntegrable.sum s hs
    rw [circleIntegral.integral_add (hf a (mem_insert_self _ _)) hint, ih hs]

private theorem shiftedDesing_deriv (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (A : Finset ℂ) (hA : ∀ a ∈ A, Complex.cos a = 0) (b : ℂ) (hb : Complex.cos b ≠ 0) :
    deriv (bernDesing F A) b = deriv (fun z => F z/Complex.cos z) b +
      ∑ a ∈ A, (F a / deriv Complex.cos a) / (a-b)^2 := by
  classical
  have hne (a : ℂ) (ha : a ∈ A) : b-a ≠ 0 := by
    intro he
    exact hb (sub_eq_zero.mp he ▸ hA a ha)
  have h0 : b ∉ A := fun ha => hb (hA b ha)
  have hAvoid : ∀ᶠ w in 𝓝 b, w ∉ A :=
    (A.isClosed.isOpen_compl.mem_nhds h0 : (↑A : Set ℂ)ᶜ ∈ 𝓝 b)
  have heq : bernDesing F A =ᶠ[𝓝 b] fun w => F w / Complex.cos w - ∑ a ∈ A, bernPole F a w := by
    filter_upwards [hAvoid] with w hw
    simp [bernDesing,hw]
  have hQ : HasDerivAt (fun z => F z/Complex.cos z)
      (deriv (fun z => F z/Complex.cos z) b) b :=
    ((hF b).div (Complex.differentiable_cos b) hb).hasDerivAt
  have hP : ∀ a ∈ A, HasDerivAt (bernPole F a)
      (-(F a / deriv Complex.cos a / (a-b)^2)) b := by
    intro a ha
    have he := (hasDerivAt_const b (F a / deriv Complex.cos a)).div
      ((hasDerivAt_id b).sub_const a) (hne a ha)
    have hsq : (b-a)^2 = (a-b)^2 := by ring
    convert he using 1
    simp [neg_div,hsq]
  have hs : HasDerivAt (fun w => ∑ a ∈ A, bernPole F a w)
      (∑ a ∈ A, -(F a / deriv Complex.cos a / (a-b)^2)) b := HasDerivAt.fun_sum hP
  rw [heq.deriv_eq]
  change deriv ((fun w => F w / Complex.cos w) - fun w => ∑ a ∈ A, bernPole F a w) b = _
  rw [(hQ.sub hs).deriv, sum_neg_distrib, sub_neg_eq_add]

private theorem norm_cos_zero_small_extra {n : ℕ} {z : ℂ} (hcos : Complex.cos z = 0)
    (hz : ‖z‖ < (n:ℝ)*Real.pi + Real.pi/4) :
    ‖z‖ ≤ (n:ℝ)*Real.pi := by
  obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have he : z = (((k:ℝ)+1/2)*Real.pi : ℝ) := by
    rw [hk]
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] at hz ⊢
  have hπ := Real.pi_pos
  have hb : |(k:ℝ)+1/2| < (n:ℝ)+1/4 := by
    apply (mul_lt_mul_iff_left₀ hπ).mp
    linarith only [hz]
  have he' := abs_lt.mp hb
  apply mul_le_mul_of_nonneg_right _ hπ.le
  apply abs_le.mpr
  constructor
  · have hs : -(n:ℤ) ≤ k := by
      by_contra! hn
      have hg : (k:ℝ)+1 ≤ -(n:ℝ) := by exact_mod_cast (show k+1 ≤ -(n:ℤ) by omega)
      linarith only [hg,he'.1]
    have ht : -(n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hs
    linarith only [ht]
  · have hs : k + 1 ≤ (n:ℤ) := by
      by_contra! hn
      have hg : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast (show (n:ℤ) ≤ k by omega)
      linarith only [hg,he'.2]
    have ht : (k:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast hs
    linarith only [ht]

private theorem shifted_pole_cancel {a b : ℂ} {r : ℝ}
    (ha : a ∈ ball 0 r) (hb : b ∈ ball 0 r) (hab : a ≠ b) (c : ℂ) :
    CircleIntegrable (fun z : ℂ => ((z-b)^2)⁻¹*(c/(z-a))) 0 r ∧
    circleIntegral (fun z : ℂ => ((z-b)^2)⁻¹*(c/(z-a))) 0 r = 0 := by
  have hr : 0 < r := dist_nonneg.trans_lt ha
  have hav (z : ℂ) (hz : z ∈ sphere 0 r) : z-a ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz ha)
  have hbv (z : ℂ) (hz : z ∈ sphere 0 r) : z-b ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hb)
  have hc₁ : ContinuousOn (fun z : ℂ => ((z-b)^2)⁻¹) (sphere 0 r) :=
    ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ (fun z hz => pow_ne_zero _ (hbv z hz))
  have hc₂ : ContinuousOn (fun z : ℂ => c/(z-a)) (sphere 0 r) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) hav
  refine ⟨(hc₁.mul hc₂).circleIntegrable hr.le,?_⟩
  let A := c/(a-b)^2
  let B := c/(a-b)
  let f₁ (z : ℂ) := A*(z-a)⁻¹
  let f₂ (z : ℂ) := A*(z-b)⁻¹
  let f₃ (z : ℂ) := B*((z-b)^2)⁻¹
  have hi₁ : CircleIntegrable f₁ 0 r := (continuousOn_const.mul
    ((continuousOn_id.sub continuousOn_const).inv₀ hav)).circleIntegrable hr.le
  have hi₂ : CircleIntegrable f₂ 0 r := (continuousOn_const.mul
    ((continuousOn_id.sub continuousOn_const).inv₀ hbv)).circleIntegrable hr.le
  have hi₃ : CircleIntegrable f₃ 0 r := (continuousOn_const.mul hc₁).circleIntegrable hr.le
  have h12 : CircleIntegrable (fun z => f₁ z-f₂ z) 0 r := IntervalIntegrable.sub hi₁ hi₂
  have he := circleIntegral.integral_congr (c:=(0:ℂ)) (R:=r) hr.le
    (f:=fun z : ℂ => ((z-b)^2)⁻¹*(c/(z-a))) (g:=fun z => f₁ z-f₂ z-f₃ z)
  rw [he (fun z hz => by
      dsimp [f₁,f₂,f₃,A,B]
      field_simp [sub_ne_zero.mpr hab,hav z hz,hbv z hz]
      ring),
    circleIntegral.integral_sub h12 hi₃,circleIntegral.integral_sub hi₁ hi₂]
  have h₁ := circleIntegral.integral_sub_inv_of_mem_ball ha
  have h₂ := circleIntegral.integral_sub_inv_of_mem_ball hb
  have h₃ : circleIntegral (fun z : ℂ => ((z-b)^2)⁻¹) 0 r = 0 := by
    simpa only [zpow_neg,zpow_ofNat] using
      circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-2:ℤ) ≠ -1) 0 b r
  simp only [f₁,f₂,f₃,circleIntegral.integral_const_mul,h₁,h₂,h₃,mul_zero,sub_self]

/-- Finite interpolation of the derivative of F/cos, at an arbitrary point
well inside the original cosine contour. -/
theorem finite_shifted_residue_estimate (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (b : ℂ) (hb : Complex.cos b ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) (hbR : ‖b‖ ≤ (n:ℝ)*Real.pi/2) :
    ‖deriv (fun z => F z/Complex.cos z) b +
      ∑ a ∈ bernNodes n, F a / deriv Complex.cos a / (a-b)^2‖ ≤ 32/((n:ℝ)*Real.pi) := by
  let r := (n:ℝ)*Real.pi
  let A := bernNodes n
  let U := ball (0:ℂ) (r+Real.pi/4)
  have hr : 0 < r := mul_pos (by exact_mod_cast (show 0 < n by omega)) Real.pi_pos
  have hA (a : ℂ) (ha : a ∈ A) : Complex.cos a = 0 := bernNodes_cos ha
  have haB (a : ℂ) (ha : a ∈ A) : a ∈ ball 0 r := bernNodes_ball ha
  have hbB : b ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    exact hbR.trans_lt (by linarith only [hr])
  have hU : IsOpen U := isOpen_ball
  have hBU : closedBall (0:ℂ) r ⊆ U := by
    intro z hz
    have hz' := mem_closedBall.mp hz
    exact mem_ball.mpr (hz'.trans_lt (by linarith only [Real.pi_pos]))
  have hD : DifferentiableOn ℂ (bernDesing F A) U := by
    intro z hz
    have hnz : ‖z‖ < r+Real.pi/4 := by simpa only [U,mem_ball,dist_zero_right] using hz
    exact (bernDesing_diffAt F hF A hA z (fun hcos =>
      bernNodes_mem_of_cos_zero_closedBall hcos (by
        rw [mem_closedBall,dist_zero_right]
        exact norm_cos_zero_small_extra hcos hnz))).differentiableWithinAt
  have havo (z : ℂ) (hz : z ∈ sphere 0 r) : z-b ≠ 0 :=
    sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hbB)
  have hzNorm (z : ℂ) (hz : z ∈ sphere 0 r) : ‖z‖ = r := by
    simpa only [mem_sphere,dist_zero_right] using hz
  have hCos (z : ℂ) (hz : z ∈ sphere 0 r) :
      Real.exp |z.im| ≤ 8*‖Complex.cos z‖ :=
    exp_abs_im_le_eight_norm_cos_on_circle hn (hzNorm z hz)
  have hCosN (z : ℂ) (hz : z ∈ sphere 0 r) : Complex.cos z ≠ 0 := by
    intro he
    have hh := hCos z hz
    rw [he,norm_zero,mul_zero] at hh
    exact (not_lt_of_ge hh) (Real.exp_pos _)
  let K (z : ℂ) := ((z-b)^2)⁻¹*(F z/Complex.cos z)
  let J (z : ℂ) := ∑ a ∈ A, ((z-b)^2)⁻¹*bernPole F a z
  have hp (a : ℂ) (ha : a ∈ A) :=
    shifted_pole_cancel (haB a ha) hbB (fun he => hb (by simpa only [← he] using hA a ha))
      (F a/deriv Complex.cos a)
  have hKI : CircleIntegrable K 0 r := by
    have hK₁ : ContinuousOn (fun z : ℂ => ((z-b)^2)⁻¹) (sphere 0 r) :=
      ((continuousOn_id.sub continuousOn_const).pow 2).inv₀ (fun z hz => pow_ne_zero _ (havo z hz))
    exact (hK₁.mul (hF.continuous.continuousOn.div Complex.continuous_cos.continuousOn hCosN)).circleIntegrable hr.le
  have hJI : CircleIntegrable J 0 r := by
    change CircleIntegrable (fun z => ∑ a ∈ A, ((z-b)^2)⁻¹ * bernPole F a z) 0 r
    let j (a z : ℂ) := ((z-b)^2)⁻¹*bernPole F a z
    have he : (fun z => ∑ a ∈ A, j a z) = ∑ a ∈ A, j a := by
      funext z; exact (sum_apply z A j).symm
    change CircleIntegrable (fun z => ∑ a ∈ A, j a z) 0 r
    rw [he]
    exact CircleIntegrable.sum A (fun a ha => (hp a ha).1)
  have hJzero : circleIntegral J 0 r = 0 := by
    unfold J
    rw [circle_integral_finset_sum A (fun a z => ((z-b)^2)⁻¹*bernPole F a z) r
      (fun a ha => (hp a ha).1)]
    exact sum_eq_zero (fun a ha => (hp a ha).2)
  have hC := (Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
    hU hBU hD hbB).symm
  have hder : deriv (bernDesing F A) b =
      (2*Real.pi*Complex.I : ℂ)⁻¹*circleIntegral (fun z => K z-J z) 0 r := by
    rw [hC,smul_eq_mul]
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hnot : z ∉ A := fun he => sphere_disjoint_ball.ne_of_mem hz (haB z he) rfl
    simp only [smul_eq_mul,bernDesing,if_neg hnot,K,J,Finset.mul_sum,mul_sub]
  rw [circleIntegral.integral_sub hKI hJI,hJzero,sub_zero] at hder
  rw [← shiftedDesing_deriv F hF A hA b hb,hder]
  have hbound (z : ℂ) (hz : z ∈ sphere 0 r) : ‖K z‖ ≤ 32/r^2 := by
    have hdist : r/2 ≤ ‖z-b‖ := by
      have hh := norm_sub_norm_le z b
      rw [hzNorm z hz] at hh
      linarith only [hbR,hh]
    have hdist' : 0 < r/2 := by positivity
    have hnF : ‖F z‖ / ‖Complex.cos z‖ ≤ 8 :=
      (div_le_iff₀ (norm_pos_iff.mpr (hCosN z hz))).2 ((hEnvelope z).trans (hCos z hz))
    simp only [K,norm_mul,norm_inv,norm_pow,norm_div]
    calc
      _ ≤ ((r/2)^2)⁻¹ * 8 := mul_le_mul (inv_anti₀ (pow_pos hdist' 2)
        (pow_le_pow_left₀ hdist'.le hdist 2)) hnF
        (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by ring
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hbound
  simp only [smul_eq_mul] at h
  refine h.trans_eq ?_
  change r*(32/r^2) = 32/r
  field_simp [hr.ne']

private theorem exp_im_sin_bound (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  unfold Complex.sin
  have h₁ : ‖Complex.exp (-z*Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
    simp only [mul_zero,zero_sub,mul_one,neg_neg]
    exact Real.exp_le_exp.mpr (le_abs_self _)
  have h₂ : ‖Complex.exp (z*Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im]
    simp only [mul_zero,zero_sub,mul_one]
    exact Real.exp_le_exp.mpr (neg_le_abs _)
  rw [norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by
    have h := norm_sub_le (Complex.exp (-z*Complex.I)) (Complex.exp (z*Complex.I))
    linarith only [h,h₁,h₂])


private theorem sineQuot_deriv {b : ℂ} (hb : Complex.cos b ≠ 0) :
    deriv (fun z => Complex.sin z/Complex.cos z) b = ((Complex.cos b)^2)⁻¹ := by
  have he : HasDerivAt (fun z => Complex.sin z/Complex.cos z) _ b :=
    (Complex.hasDerivAt_sin b).div (Complex.hasDerivAt_cos b) hb
  rw [he.deriv,div_eq_mul_inv]
  rw [show Complex.cos b*Complex.cos b-Complex.sin b*(-Complex.sin b) = 1 by
    linear_combination Complex.sin_sq_add_cos_sq b]
  simp

private theorem sine_sum_abs_eq (n : ℕ) (b : ℝ) :
    ‖∑ a ∈ bernNodes n, Complex.sin a/deriv Complex.cos a/(a-(b:ℂ))^2‖ =
      ∑ a ∈ bernNodes n, (‖a-(b:ℂ)‖^2)⁻¹ := by
  have he :
      (∑ a ∈ bernNodes n, Complex.sin a/deriv Complex.cos a/(a-(b:ℂ))^2) =
      -((∑ a ∈ bernNodes n, (‖a-(b:ℂ)‖^2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro a ha
    have hsin : Complex.sin a ≠ 0 := by
      rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with h|h <;> simp [h]
    rw [Complex.deriv_cos,div_neg,div_self hsin]
    have hreal : a = (a.re:ℂ) := by apply Complex.ext <;> simp [bernNodes_im_zero ha]
    rw [hreal,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    push_cast
    ring
  rw [he,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  exact sum_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _)

private theorem shifted_quot_deriv_bound (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hE : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (b : ℝ) (hb : 0 < Real.cos b) :
    ‖deriv (fun z => F z/Complex.cos z) (b:ℂ)‖ ≤ ((Real.cos b)^2)⁻¹ := by
  have hbc : Complex.cos (b:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr hb.ne'
  have hR (n : ℕ) (hn : 1 ≤ n) (hn' : |b| ≤ (n:ℝ)*Real.pi/2) :
      ‖deriv (fun z => F z/Complex.cos z) (b:ℂ)‖ ≤
        ((Real.cos b)^2)⁻¹+64/((n:ℝ)*Real.pi) := by
    have hnorm : ‖(b:ℂ)‖ ≤ (n:ℝ)*Real.pi/2 := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using hn'
    have hf := finite_shifted_residue_estimate F hF hE _ hbc n hn hnorm
    have hs := finite_shifted_residue_estimate Complex.sin Complex.differentiable_sin
      exp_im_sin_bound _ hbc n hn hnorm
    let S (G : ℂ → ℂ) := ∑ a ∈ bernNodes n, G a/deriv Complex.cos a/(a-(b:ℂ))^2
    have hc : ‖S F‖ ≤ ‖S Complex.sin‖ := by
      rw [show S Complex.sin = _ from rfl,sine_sum_abs_eq]
      refine (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro a ha
      have hF₁ : ‖F a‖ ≤ 1 := by
        simpa [bernNodes_im_zero ha] using hE a
      have hD : ‖deriv Complex.cos a‖ = 1 := by
        rw [Complex.deriv_cos]
        rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with he|he <;> simp [he]
      simp only [norm_div,hD,div_one,norm_pow,← one_div]
      exact div_le_div_of_nonneg_right hF₁ (sq_nonneg _)
    have he : ‖deriv (fun z => Complex.sin z/Complex.cos z) (b:ℂ)‖ =
        ((Real.cos b)^2)⁻¹ := by
      rw [sineQuot_deriv hbc,norm_inv,norm_pow,← Complex.ofReal_cos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
    have hf' : ‖deriv (fun z => F z/Complex.cos z) (b:ℂ)‖ ≤
        ‖deriv (fun z => F z/Complex.cos z) (b:ℂ)+S F‖+‖S F‖ := by
      convert norm_sub_le (deriv (fun z => F z/Complex.cos z) (b:ℂ)+S F) (S F) using 1
      rw [add_sub_cancel_right]
    have hs' : ‖S Complex.sin‖ ≤ ‖deriv (fun z => Complex.sin z/Complex.cos z) (b:ℂ)+S Complex.sin‖+
        ‖deriv (fun z => Complex.sin z/Complex.cos z) (b:ℂ)‖ := by
      convert norm_sub_le (deriv (fun z => Complex.sin z/Complex.cos z) (b:ℂ)+S Complex.sin)
        (deriv (fun z => Complex.sin z/Complex.cos z) (b:ℂ)) using 1
      rw [add_sub_cancel_left]
    rw [he] at hs'
    change ‖deriv (fun z => F z/Complex.cos z) (b:ℂ)+S F‖ ≤ _ at hf
    change ‖deriv (fun z => Complex.sin z/Complex.cos z) (b:ℂ)+S Complex.sin‖ ≤ _ at hs
    rw [show (64:ℝ)/((n:ℝ)*Real.pi) = 2*(32/((n:ℝ)*Real.pi)) by ring]
    linarith only [hf,hs,hf',hs',hc]
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (max (2*|b|/Real.pi) (64/(ε*Real.pi))))
  have hn1 : 1 ≤ n := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hn))
  have hbR : |b| ≤ (n:ℝ)*Real.pi/2 := by
    have h := (div_lt_iff₀ Real.pi_pos).mp
      ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hn))
    linarith only [h]
  have hε' : 64/((n:ℝ)*Real.pi) ≤ ε := by
    have h := (div_lt_iff₀ (mul_pos he Real.pi_pos)).mp
      ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hn))
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    apply (div_le_iff₀ (mul_pos hn0 Real.pi_pos)).mpr
    nlinarith only [h]
  exact (hR n hn1 hbR).trans (add_le_add_left hε' _)

/-- Sharp norm of the first-order differential functional on the entire
Bernstein class of unit type. This is the shifted-residue form of the
Duffin–Schaeffer bound used for the smooth-point coefficient. -/
theorem unit_directional_bernstein (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hE : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) (a : ℝ) :
    ‖deriv F 0+(a:ℂ)*F 0‖ ≤ Real.sqrt (1+a^2) := by
  let b := Real.arctan a
  let c := Real.cos b
  let G (z : ℂ) := F (z-(b:ℂ))
  have hc : 0 < c := Real.cos_arctan_pos a
  have hg : Differentiable ℂ G := by unfold G; fun_prop
  have hgE (z : ℂ) : ‖G z‖ ≤ Real.exp |z.im| := by
    simpa only [G,Complex.sub_im,Complex.ofReal_im,sub_zero] using hE (z-(b:ℂ))
  have h := shifted_quot_deriv_bound G hg hgE b hc
  have hG : HasDerivAt G (deriv F 0) (b:ℂ) := by
    have hsub : HasDerivAt (fun z : ℂ => z-(b:ℂ)) 1 (b:ℂ) := (hasDerivAt_id _).sub_const _
    have hbase : HasDerivAt F (deriv F 0) ((fun z : ℂ => z-(b:ℂ)) (b:ℂ)) := by
      simpa using (hF 0).hasDerivAt
    have h := hbase.comp (b:ℂ) (h:=fun z : ℂ => z-(b:ℂ)) hsub
    simpa only [G,Function.comp_def,id_eq,sub_self,mul_one] using h
  have hcb : Complex.cos (b:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hc.ne'
  have hG0 : G (b:ℂ) = F 0 := by simp [G]
  have hs : Complex.sin (b:ℂ) = Complex.cos (b:ℂ)*(a:ℂ) := by
    rw [← Complex.ofReal_sin,← Complex.ofReal_cos,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    have hh : Real.sin b/Real.cos b = a := by rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan a
    rw [(div_eq_iff hc.ne').mp hh,mul_comm]
  have he : deriv (fun z => G z/Complex.cos z) (b:ℂ) =
      (deriv F 0+(a:ℂ)*F 0)/(c:ℂ) := by
    have hh : HasDerivAt (fun z => G z/Complex.cos z)
        ((deriv F 0*Complex.cos (b:ℂ)-G (b:ℂ)*(-Complex.sin (b:ℂ)))/(Complex.cos (b:ℂ))^2) (b:ℂ) :=
      hG.div (Complex.hasDerivAt_cos _) hcb
    rw [hh.deriv,hG0,hs,← Complex.ofReal_cos]
    change (deriv F 0*(c:ℂ)-F 0*(-((c:ℂ)*(a:ℂ))))/(c:ℂ)^2 = _
    field_simp [show (c:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr hc.ne']
    ring
  rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at h
  have h' := (div_le_iff₀ hc).mp h
  convert h' using 1
  · rw [show ((Real.cos b)^2)⁻¹*c = 1/c by change (c^2)⁻¹*c = 1/c; field_simp [hc.ne']]
    dsimp only [c,b]
    rw [Real.cos_arctan,one_div_one_div]


/-- Arbitrary nonnegative exponential type with an arbitrary real coefficient
in the first-derivative functional. -/
theorem directional_bernstein (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (a β : ℝ) (hβ : 0 ≤ β) (hE : ∀ z, ‖F z‖ ≤ Real.exp (β*|z.im|)) :
    ‖deriv F 0+(a:ℂ)*F 0‖ ≤ Real.sqrt (a^2+β^2) := by
  rcases hβ.eq_or_lt with he|hp
  · subst β
    have hzero := entire_bernstein_proved 0 F le_rfl hF hE 1
    have hd : deriv F 0 = 0 := by
      apply norm_eq_zero.mp
      exact le_antisymm (by simpa only [iteratedDeriv_one,pow_one] using hzero) (norm_nonneg _)
    have hx : ‖F 0‖ ≤ 1 := by simpa using hE 0
    rw [hd,zero_add,norm_mul,Complex.norm_real,Real.norm_eq_abs,zero_pow (by decide : (2:ℕ)≠0),
      add_zero,Real.sqrt_sq_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg a) hx
  · let B := β⁻¹
    let G (z : ℂ) := F ((B:ℂ)*z)
    have hB : 0 < B := inv_pos.mpr hp
    have hG : Differentiable ℂ G := by unfold G; fun_prop
    have hGE (z : ℂ) : ‖G z‖ ≤ Real.exp |z.im| := by
      have hz : ((B:ℂ)*z).im = B*z.im := by simp [Complex.mul_im]
      have he := hE ((B:ℂ)*z)
      rw [hz,abs_mul,abs_of_pos hB,← mul_assoc,mul_inv_cancel₀ hp.ne'] at he
      · simpa [G] using he
    have hD : HasDerivAt G (deriv F 0*(B:ℂ)) 0 := by
      have hw : HasDerivAt (fun z : ℂ => (B:ℂ)*z) (B:ℂ) 0 := by
        simpa only [mul_one] using (hasDerivAt_id (0:ℂ)).const_mul (B:ℂ)
      have hbase : HasDerivAt F (deriv F 0) ((fun z : ℂ => (B:ℂ)*z) 0) := by
        simpa only [mul_zero] using (hF 0).hasDerivAt
      exact hbase.comp 0 hw
    have H := unit_directional_bernstein G hG hGE (a/β)
    have heq : (β:ℂ)*(deriv G 0+((a/β:ℝ):ℂ)*G 0) = deriv F 0+(a:ℂ)*F 0 := by
      rw [hD.deriv,show G 0=F 0 by simp [G]]
      dsimp [B]
      push_cast
      field_simp [show (β:ℂ)≠0 from Complex.ofReal_ne_zero.mpr hp.ne']
    rw [← heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left H hp.le).trans_eq ?_
    have hsq : 1+(a/β)^2 = (a^2+β^2)/β^2 := by field_simp [hp.ne']; ring
    rw [hsq,Real.sqrt_div (by positivity),Real.sqrt_sq hp.le]
    field_simp [hp.ne']

end FHKL.Completion.Shifted
