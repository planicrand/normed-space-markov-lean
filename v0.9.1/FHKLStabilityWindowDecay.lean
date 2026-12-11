import FHKLStabilityOscDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Normed

open Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000
namespace FHKL.MarkovV091.Spectral

private def bdSin (r : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun v => Real.sin (r*v))
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)) 1
    (fun _ => Real.abs_sin_le_one _)
private def bdCos (r : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun v => Real.cos (r*v))
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)) 1
    (fun _ => Real.abs_cos_le_one _)
private def cst (c : ℝ) : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.const ℝ c
private def U : BoundedContinuousFunction ℝ ℝ := bdSin 1^4 * bdCos 5
private def U₁ : BoundedContinuousFunction ℝ ℝ := cst 4*bdSin 1^3*bdCos 1*bdCos 5-cst 5*bdSin 1^4*bdSin 5
private def U₂ : BoundedContinuousFunction ℝ ℝ := cst 12*bdSin 1^2*bdCos 1^2*bdCos 5 -
  cst 29*bdSin 1^4*bdCos 5-cst 40*bdSin 1^3*bdCos 1*bdSin 5

private theorem hU (x : ℝ) : HasDerivAt U (U₁ x) x := by
  have h := ((Real.hasDerivAt_sin x).pow 4).mul
    ((Real.hasDerivAt_cos (5*x)).comp x ((hasDerivAt_id x).const_mul (5:ℝ)))
  convert h using 1
  · funext t
    change Real.sin (1*t)^4*Real.cos (5*t) = _
    simp [Function.comp_def]
  · change 4*Real.sin (1*x)^3*Real.cos (1*x)*Real.cos (5*x)-
      5*Real.sin (1*x)^4*Real.sin (5*x) = _
    simp only [one_mul,Function.comp_apply,Pi.pow_apply]
    ring

private theorem hU₁ (x : ℝ) : HasDerivAt U₁ (U₂ x) x := by
  have hsin := Real.hasDerivAt_sin x
  have hcos := Real.hasDerivAt_cos x
  have hsin5 := (Real.hasDerivAt_sin (5*x)).comp x ((hasDerivAt_id x).const_mul (5:ℝ))
  have hcos5 := (Real.hasDerivAt_cos (5*x)).comp x ((hasDerivAt_id x).const_mul (5:ℝ))
  have h := ((((hsin.pow 3).const_mul 4).mul hcos).mul hcos5).sub
    (((hsin.pow 4).const_mul 5).mul hsin5)
  convert h using 1
  · funext t
    change 4*Real.sin (1*t)^3*Real.cos (1*t)*Real.cos (5*t)-
      5*Real.sin (1*t)^4*Real.sin (5*t) = _
    simp [Function.comp_def,Pi.mul_apply,Pi.sub_apply]
  · change 12*Real.sin (1*x)^2*Real.cos (1*x)^2*Real.cos (5*x) -
      29*Real.sin (1*x)^4*Real.cos (5*x)-40*Real.sin (1*x)^3*Real.cos (1*x)*Real.sin (5*x) = _
    simp only [one_mul,Function.comp_apply,Pi.mul_apply,Pi.pow_apply]
    ring

private theorem far_window (x : ℝ) (hx : x ≠ 0) :
    modulatedWindow x = U x/x^4 ∧
    modulatedWindowD x = U₁ x/x^4-4*U x/x^5 ∧
    modulatedWindowD2 x = U₂ x/x^4-8*U₁ x/x^5+20*U x/x^6 := by
  have h0 (t : ℝ) (ht : t ≠ 0) : modulatedWindow t = U t/t^4 := by
    unfold modulatedWindow sincWindow
    rw [Real.sinc_of_ne_zero ht,div_pow]
    change _ = (Real.sin (1*t)^4*Real.cos (5*t))/t^4
    rw [one_mul]
    ring
  have h1 (t : ℝ) (ht : t ≠ 0) : modulatedWindowD t = U₁ t/t^4-4*U t/t^5 := by
    have h := (hU t).div ((hasDerivAt_id t).pow 4) (pow_ne_zero _ ht)
    have hh : HasDerivAt (fun s : ℝ => U s/s^4) (U₁ t/t^4-4*U t/t^5) t := by
      convert h using 1
      simp only [id_eq,mul_one,Pi.pow_apply,Nat.cast_ofNat]
      field_simp [ht]
      ring
    have hEq : (fun p : ℝ => U p/p^4) =ᶠ[𝓝 t] modulatedWindow := by
      filter_upwards [isOpen_ne.mem_nhds ht] with v hv
      exact (h0 v hv).symm
    exact (modulatedWindow_hasDerivAt t).unique (hh.congr_of_eventuallyEq hEq.symm)
  have h2 : modulatedWindowD2 x = U₂ x/x^4-8*U₁ x/x^5+20*U x/x^6 := by
    have h := ((hU₁ x).div ((hasDerivAt_id x).pow 4) (pow_ne_zero _ hx)).sub
      (((hU x).const_mul 4).div ((hasDerivAt_id x).pow 5) (pow_ne_zero _ hx))
    have hh : HasDerivAt (fun s : ℝ => U₁ s/s^4-4*U s/s^5)
        (U₂ x/x^4-8*U₁ x/x^5+20*U x/x^6) x := by
      convert h using 1
      simp only [id_eq,mul_one,Pi.pow_apply,Nat.cast_ofNat]
      field_simp [hx]
      ring
    have hEq : (fun p : ℝ => U₁ p/p^4-4*U p/p^5) =ᶠ[𝓝 x] modulatedWindowD := by
      filter_upwards [isOpen_ne.mem_nhds hx] with v hv
      exact (h1 v hv).symm
    exact (modulatedWindowD_hasDerivAt x).unique (hh.congr_of_eventuallyEq hEq.symm)
  exact ⟨h0 x hx,h1 x hx,h2⟩

theorem modulatedWindow_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |modulatedWindow x| ≤ C/(1+x^2) ∧
      |modulatedWindowD x| ≤ C/(1+x^2) ∧ |modulatedWindowD2 x| ≤ C/(1+x^2) := by
  let D := 1+‖U‖+‖U₁‖+‖U₂‖
  have hD : 0 < D := by unfold D; positivity
  have hd0 (x : ℝ) : |U x| ≤ D := (U.norm_coe_le_norm x).trans (by unfold D; linarith [norm_nonneg U,norm_nonneg U₁,norm_nonneg U₂])
  have hd1 (x : ℝ) : |U₁ x| ≤ D := (U₁.norm_coe_le_norm x).trans (by unfold D; linarith [norm_nonneg U,norm_nonneg U₂])
  have hd2 (x : ℝ) : |U₂ x| ≤ D := (U₂.norm_coe_le_norm x).trans (by unfold D; linarith [norm_nonneg U,norm_nonneg U₁])
  let J (x : ℝ) := |modulatedWindow x|+|modulatedWindowD x|+|modulatedWindowD2 x|
  have hJ : Continuous J := by
    have h0 : Continuous modulatedWindow := continuous_iff_continuousAt.mpr fun t => (modulatedWindow_hasDerivAt t).continuousAt
    have h1 : Continuous modulatedWindowD := continuous_iff_continuousAt.mpr fun t => (modulatedWindowD_hasDerivAt t).continuousAt
    exact (h0.abs.add h1.abs).add modulatedWindowD2_continuous.abs
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).bddAbove_image hJ.continuousOn
  let A := max 1 B
  have hAp : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  let C := 2*A+60*D
  refine ⟨C,by unfold C; positivity,?_⟩
  intro x
  by_cases hx : |x|≤1
  · have hh : J x ≤ A := (hB ⟨x,abs_le.mp hx,rfl⟩).trans (le_max_right _ _)
    have hbD : 1+x^2 ≤ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at h
      linarith
    have ha : A ≤ C/(1+x^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold C
      linarith only [mul_le_mul_of_nonneg_left hbD hAp.le,hD]
    have h₀ := abs_nonneg (modulatedWindow x)
    have h₁ := abs_nonneg (modulatedWindowD x)
    have h₂ := abs_nonneg (modulatedWindowD2 x)
    unfold J at hh
    exact ⟨(show |modulatedWindow x| ≤ A by linarith only [hh,h₁,h₂]).trans ha,
      (show |modulatedWindowD x| ≤ A by linarith only [hh,h₀,h₂]).trans ha,
      (show |modulatedWindowD2 x| ≤ A by linarith only [hh,h₀,h₁]).trans ha⟩
  · have hq : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hq)
    obtain ⟨hu,hu1,hu2⟩ := far_window x hx0
    have hadd : 1+x^2 ≤ 2*|x|^4 := by
      have h : 1 ≤ |x|^2 := by simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hq 2
      have h' := mul_le_mul_of_nonneg_right h (sq_nonneg |x|)
      rw [← pow_add] at h'
      rw [sq_abs] at h h'
      norm_num at h'
      linarith only [h,h']
    have hpow (n : ℕ) (hn : 4 ≤ n) : |x|^4 ≤ |x|^n := pow_le_pow_right₀ hq hn
    have hq4 : 0 < |x|^4 := pow_pos (abs_pos.mpr hx0) _
    have hpiece (y k : ℝ) (hy : |y| ≤ k*D) (hk : 0 ≤ k) (n : ℕ) (hn : 4 ≤ n) :
        |y/x^n| ≤ k*(D/|x|^4) := by
      rw [abs_div,abs_pow,← mul_div_assoc]
      exact (div_le_div_of_nonneg_right hy (pow_nonneg (abs_nonneg _) _)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hk hD.le) hq4 (hpow n hn))
    have hC : 29*(D/|x|^4) ≤ C/(1+x^2) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hq4 (by positivity)).mpr
      have h₁ := mul_le_mul_of_nonneg_left hadd (show 0 ≤ 29*D by positivity)
      have h₂ := mul_nonneg hAp.le (pow_nonneg (abs_nonneg x) 4)
      unfold C
      nlinarith only [h₁,h₂,hD,abs_nonneg x]
    have h₀ : |U x/x^4| ≤ D/|x|^4 := by simpa only [one_mul] using hpiece (U x) 1 (by simpa using hd0 x) zero_le_one 4 le_rfl
    have h₁ : |U₁ x/x^4| ≤ D/|x|^4 := by simpa only [one_mul] using hpiece (U₁ x) 1 (by simpa using hd1 x) zero_le_one 4 le_rfl
    have h₂ : |U₂ x/x^4| ≤ D/|x|^4 := by simpa only [one_mul] using hpiece (U₂ x) 1 (by simpa using hd2 x) zero_le_one 4 le_rfl
    have h4 := hpiece (4*U x) 4 (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]; gcongr; exact hd0 x) (by norm_num) 5 (by norm_num)
    have h8 := hpiece (8*U₁ x) 8 (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]; gcongr; exact hd1 x) (by norm_num) 5 (by norm_num)
    have h20 := hpiece (20*U x) 20 (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<20)]; gcongr; exact hd0 x) (by norm_num) 6 (by norm_num)
    have hdiv : 0 ≤ D/|x|^4 := div_nonneg hD.le hq4.le
    rw [hu,hu1,hu2]
    refine ⟨h₀.trans ((by linarith only [hdiv] : D/|x|^4 ≤ _).trans hC),?_,?_⟩
    · have hB := abs_sub (U₁ x/x^4) (4*U x/x^5)
      exact hB.trans ((by linarith only [h₁,h4,hdiv] : _ ≤ 29*(D/|x|^4)).trans hC)
    · have hB := abs_add_le (U₂ x/x^4-8*U₁ x/x^5) (20*U x/x^6)
      have hA := abs_sub (U₂ x/x^4) (8*U₁ x/x^5)
      exact hB.trans ((by linarith only [hA,h₂,h8,h20] : _ ≤ 29*(D/|x|^4)).trans hC)

end FHKL.MarkovV091.Spectral
