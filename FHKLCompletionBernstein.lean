import FHKLAnalytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.RemovableSingularity
import FHKLBernsteinNodes
import FHKLBernsteinRational
import FHKLBernsteinComparison

/-! Reduction of the sharp Bernstein input to a first-derivative estimate
at the origin for the unit exponential envelope. -/
open Filter
open scoped Topology
noncomputable section
namespace FHKL.Completion

/-- The only sharp estimate needed: unit type, first derivative, at zero. -/
def BernsteinUnitFirst : Prop :=
  ∀ F : ℂ → ℂ, Differentiable ℂ F →
    (∀ z : ℂ, ‖F z‖ ≤ Real.exp (|z.im|)) → ‖deriv F 0‖ ≤ 1

private theorem deriv_eq_zero_of_zero_type (F : ℂ → ℂ)
    (hf : Differentiable ℂ F) (hF : ∀ z, ‖F z‖ ≤ Real.exp ((0:ℝ)*|z.im|)) (z : ℂ) :
    deriv F z = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  by_contra! h
  let R : ℝ := 2 / ‖deriv F z‖
  have hr : 0 < R := by dsimp [R]; positivity
  have hc : ‖deriv F z‖ ≤ 1 / R :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl
      (by intro w _; simpa using hF w)
  have he : 1 / R = ‖deriv F z‖ / 2 := by simp [R, div_div_eq_mul_div]
  rw [he] at hc
  linarith

private theorem sharp_deriv_envelope (h : BernsteinUnitFirst)
    {σ : ℝ} (hσ : 0 ≤ σ) {F : ℂ → ℂ} (hf : Differentiable ℂ F)
    (hF : ∀ w : ℂ, ‖F w‖ ≤ Real.exp (σ*|w.im|)) (z : ℂ) :
    ‖deriv F z‖ ≤ σ * Real.exp (σ * |z.im|) := by
  rcases hσ.eq_or_lt with hs | hs
  · subst σ
    simp [deriv_eq_zero_of_zero_type F hf hF z]
  let e : ℝ := Real.exp (σ*|z.im|)
  let a : ℝ := σ⁻¹
  have he : 0 < e := Real.exp_pos _
  have ha : 0 < a := inv_pos.mpr hs
  let G := fun w : ℂ => (e:ℂ)⁻¹ * F (z + (a:ℂ)*w)
  have hdG : Differentiable ℂ G := by dsimp [G]; fun_prop
  have hG (w : ℂ) : ‖G w‖ ≤ Real.exp |w.im| := by
    have him : (z + (a:ℂ)*w).im = z.im + a*w.im := by
      simp [Complex.add_im, Complex.mul_im]
    have hc : σ * a = 1 := mul_inv_cancel₀ hs.ne'
    have ht : σ * |(z + (a:ℂ)*w).im| ≤ σ * |z.im| + |w.im| := by
      rw [him]
      calc
        _ ≤ σ * (|z.im| + |a*w.im|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hσ
        _ = _ := by rw [abs_mul, abs_of_pos ha, mul_add, ← mul_assoc, hc, one_mul]
    have hnorm : ‖(e:ℂ)⁻¹‖ = e⁻¹ := by simp [abs_of_pos he]
    change ‖(e:ℂ)⁻¹ * F (z + (a:ℂ)*w)‖ ≤ _
    rw [norm_mul,hnorm]
    calc
      _ ≤ e⁻¹ * Real.exp (σ * |(z + (a:ℂ)*w).im|) :=
        mul_le_mul_of_nonneg_left (hF _) (inv_nonneg.mpr he.le)
      _ ≤ e⁻¹ * Real.exp (σ * |z.im| + |w.im|) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) (inv_nonneg.mpr he.le)
      _ = _ := by rw [Real.exp_add, ← mul_assoc]; exact congrArg (· * Real.exp |w.im|) (inv_mul_cancel₀ he.ne') |>.trans (one_mul _)
  have hAffine : HasDerivAt (fun w : ℂ => z + (a:ℂ)*w) (a:ℂ) 0 := by
    simpa using ((hasDerivAt_id (0:ℂ)).const_mul (a:ℂ)).const_add z
  have h' : HasDerivAt G ((e:ℂ)⁻¹ * (deriv F z * (a:ℂ))) 0 := by
    have hh := (((hf (z + (a:ℂ)*0)).hasDerivAt).comp 0 hAffine).const_mul ((e:ℂ)⁻¹)
    simpa [G,Function.comp_def] using hh
  have h₁ := h G hdG hG
  rw [h'.deriv, norm_mul, norm_mul] at h₁
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he, abs_of_pos ha] at h₁
  have hh : ‖deriv F z‖ ≤ e * σ := by
    have h₁' : (‖deriv F z‖ / σ) / e ≤ 1 := by
      simpa [a, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using h₁
    have h₂ : ‖deriv F z‖ / σ ≤ e := by simpa using (div_le_iff₀ he).mp h₁'
    exact (div_le_iff₀ hs).mp h₂
  exact hh.trans_eq (mul_comm _ _)

/-- Sharp first derivative with the unit envelope implies the exact all-order
complex estimate required in the original completion. No hypotheses on
real-valuedness or symmetry of the entire function are needed. -/
theorem entire_bernstein_of_unit_first (h : BernsteinUnitFirst) : EntireBernstein := by
  intro σ F hσ hf hF k
  have hn : ∀ k : ℕ, ∀ z : ℂ,
      ‖iteratedDeriv k F z‖ ≤ σ^k * Real.exp (σ*|z.im|) := by
    intro n
    induction n with
    | zero =>
      intro z
      simpa only [iteratedDeriv_zero, pow_zero, one_mul] using hF z
    | succ n ih =>
      intro z
      have hd : Differentiable ℂ (iteratedDeriv n F) :=
        ContDiff.differentiable_iteratedDeriv' n hf.contDiff
      by_cases hzero : σ^n = 0
      · have hz : iteratedDeriv n F = 0 := by
          funext w
          apply norm_eq_zero.mp
          have hw := ih w
          rw [hzero, zero_mul] at hw
          exact le_antisymm hw (norm_nonneg _)
        rw [iteratedDeriv_succ, hz]
        simp [hzero,pow_succ]
      · have hpow : 0 < σ^n := (pow_nonneg hσ n).lt_of_ne (Ne.symm hzero)
        let F' : ℂ → ℂ := fun w => ((σ^n : ℝ):ℂ)⁻¹ * iteratedDeriv n F w
        have hd' : Differentiable ℂ F' := by dsimp [F']; fun_prop
        have hb (w : ℂ) : ‖F' w‖ ≤ Real.exp (σ*|w.im|) := by
          change ‖((σ^n : ℝ):ℂ)⁻¹ * iteratedDeriv n F w‖ ≤ _
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpow]
          refine (mul_le_mul_of_nonneg_left (ih w) (inv_nonneg.mpr hpow.le)).trans ?_
          rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
        have h' := sharp_deriv_envelope h hσ hd' hb z
        change ‖deriv (fun w => ((σ^n : ℝ):ℂ)⁻¹ * iteratedDeriv n F w) z‖ ≤ _ at h'
        rw [deriv_const_mul_field, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpow] at h'
        rw [iteratedDeriv_succ, pow_succ, mul_assoc]
        rw [mul_comm (σ^n)]
        apply (div_le_iff₀ hpow).1
        simpa [div_eq_mul_inv,mul_comm] using h'
  simpa using hn k 0


private theorem cos_abs_re_le_norm (z : ℂ) : |Real.cos z.re| ≤ ‖Complex.cos z‖ := by
  have he : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    have hz := Complex.re_add_im z
    conv_lhs => rw [← hz, Complex.cos_add_mul_I]
    simp [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re]
  calc
    _ = |Real.cos z.re| * 1 := (mul_one _).symm
    _ ≤ |Real.cos z.re| * |Real.cosh z.im| :=
      mul_le_mul_of_nonneg_left ((Real.one_le_cosh _).trans (le_abs_self _)) (abs_nonneg _)
    _ = |(Complex.cos z).re| := by rw [he, abs_mul]
    _ ≤ _ := Complex.abs_re_le_norm _

private theorem re_gap_of_small_im {z : ℂ} {r : ℝ} (hr : 1 ≤ r)
    (hz : ‖z‖ = r) (hi : |z.im| ≤ 1) :
    0 ≤ r - |z.re| ∧ r - |z.re| ≤ 1 := by
  have h₁ := (Complex.abs_re_le_norm z).trans_eq hz
  have h₂ : r^2 - |z.re|^2 = |z.im|^2 := by
    simpa [hz] using Complex.sq_norm_sub_sq_re z
  have h₃ : |z.im|^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ |z.im| + 1 from by positivity)]
  have hh : 0 ≤ r - |z.re| := sub_nonneg.mpr h₁
  have hm := mul_nonneg hh (show 0 ≤ r+|z.re|-1 by linarith [abs_nonneg z.re])
  exact ⟨hh, by nlinarith only [h₂,h₃,hm]⟩

private theorem exp_neg_half_le {t : ℝ} (ht : 1 ≤ t) :
    2 * Real.exp (-t) ≤ Real.exp t := by
  have h : (2:ℝ) ≤ Real.exp (t+t) :=
    (show (2:ℝ) ≤ (t+t)+1 by linarith).trans (Real.add_one_le_exp _)
  calc
    _ ≤ Real.exp (t+t) * Real.exp (-t) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem norm_cos_far {z : ℂ} (hi : 1 ≤ |z.im|) :
    Real.exp (|z.im|) ≤ 8 * ‖Complex.cos z‖ := by
  have hsmall := exp_neg_half_le hi
  have hn₁ : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hn₂ : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hcos : 2 * ‖Complex.cos z‖ =
      ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ := by
    rw [← Complex.two_cos, norm_mul]
    norm_num
  have hrev : Real.exp (|z.im|) - Real.exp (- |z.im|) ≤ 2 * ‖Complex.cos z‖ := by
    rw [hcos]
    by_cases hi0 : 0 ≤ z.im
    · rw [abs_of_nonneg hi0, ← hn₂, ← hn₁, add_comm]
      simpa using norm_sub_norm_le (Complex.exp (-z * Complex.I)) (-Complex.exp (z * Complex.I))
    · rw [abs_of_neg (lt_of_not_ge hi0), neg_neg, ← hn₁, ← hn₂]
      simpa using norm_sub_norm_le (Complex.exp (z * Complex.I)) (-Complex.exp (-z * Complex.I))
  have hn := norm_nonneg (Complex.cos z)
  linarith only [hn, hsmall, hrev]

/-- On integer-multiple-of-π circles the cosine dominates the exponential
weight up to an absolute constant. This is the contour estimate in the
residue-based proof of the sharp Bernstein inequality. -/
theorem exp_abs_im_le_eight_norm_cos_on_circle {n : ℕ} (hn : 1 ≤ n)
    {z : ℂ} (hz : ‖z‖ = (n:ℝ)*Real.pi) :
    Real.exp (|z.im|) ≤ 8 * ‖Complex.cos z‖ := by
  by_cases hz' : |z.im| ≤ 1
  · have hn' : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hr : (1:ℝ) ≤ (n:ℝ)*Real.pi := by nlinarith [Real.pi_gt_three]
    let u : ℝ := (n:ℝ)*Real.pi - |z.re|
    have hu := re_gap_of_small_im hr hz hz'
    have hlow : (1:ℝ)/2 ≤ Real.cos u := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos])
        (by linarith [hu.2,Real.pi_gt_three])
    have hnorm : (1:ℝ)/2 ≤ ‖Complex.cos z‖ := by
      have hcos : |Real.cos z.re| = |Real.cos u| := by
        rw [← Real.cos_abs, show |z.re| = (n:ℝ)*Real.pi - u by dsimp [u]; ring,
          Real.cos_nat_mul_pi_sub, abs_mul, abs_pow]
        norm_num
      rw [← abs_of_nonneg (show 0 ≤ Real.cos u by linarith)] at hlow
      exact (hlow.trans_eq hcos.symm).trans (cos_abs_re_le_norm z)
    have he := (Real.exp_le_exp.mpr hz').trans_lt Real.exp_one_lt_d9
    linarith
  · exact norm_cos_far (lt_of_not_ge hz').le


open scoped BigOperators
open Finset Metric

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

private theorem bernDesing_deriv_zero (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (A : Finset ℂ) (hA : ∀ a ∈ A, Complex.cos a = 0) :
    deriv (bernDesing F A) 0 =
      deriv F 0 + ∑ a ∈ A, (F a / deriv Complex.cos a) / a^2 := by
  classical
  have hne (a : ℂ) (ha : a ∈ A) : a ≠ 0 := by
    intro he
    subst a
    simpa using hA 0 ha
  have h0 : (0:ℂ) ∉ A := fun ha => hne 0 ha rfl
  have hAvoid : ∀ᶠ w in 𝓝 (0:ℂ), w ∉ A :=
    (A.isClosed.isOpen_compl.mem_nhds h0 : (↑A : Set ℂ)ᶜ ∈ 𝓝 (0:ℂ))
  have heq : bernDesing F A =ᶠ[𝓝 (0:ℂ)]
      fun w => F w / Complex.cos w - ∑ a ∈ A, bernPole F a w := by
    filter_upwards [hAvoid] with w hw
    simp [bernDesing, hw]
  have hQ : HasDerivAt (fun w => F w / Complex.cos w) (deriv F 0) 0 := by
    simpa using ((hF 0).hasDerivAt.div (Complex.hasDerivAt_cos 0) (by simp))
  have hP : ∀ a ∈ A, HasDerivAt (bernPole F a)
      (-(F a / deriv Complex.cos a / a^2)) 0 := by
    intro a ha
    have he := (hasDerivAt_const (0:ℂ) (F a / deriv Complex.cos a)).div
      ((hasDerivAt_id (0:ℂ)).sub_const a) (by simpa using hne a ha)
    convert he using 1
    simp [neg_div]
  have hs : HasDerivAt (fun w => ∑ a ∈ A, bernPole F a w)
      (∑ a ∈ A, -(F a / deriv Complex.cos a / a^2)) 0 :=
    HasDerivAt.fun_sum hP
  rw [heq.deriv_eq]
  change deriv ((fun w => F w / Complex.cos w) - fun w => ∑ a ∈ A, bernPole F a w) 0 = _
  rw [(hQ.sub hs).deriv, sum_neg_distrib, sub_neg_eq_add]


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

private theorem bernResEstimateAux
    (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp (|z.im|))
    (n : ℕ) (hn : 1 ≤ n) (A : Finset ℂ)
    (hA : ∀ a ∈ A, Complex.cos a = 0)
    (hAin : ∀ a ∈ A, a ∈ ball 0 ((n:ℝ)*Real.pi))
    (hAcover : ∀ z ∈ closedBall 0 ((n:ℝ)*Real.pi), Complex.cos z = 0 → z ∈ A)
    (hpole : ∀ a ∈ A,
      CircleIntegrable (fun z => (z^2)⁻¹ * bernPole F a z) 0 ((n:ℝ)*Real.pi) ∧
      circleIntegral (fun z => (z^2)⁻¹ * bernPole F a z) 0 ((n:ℝ)*Real.pi) = 0) :
    ‖deriv F 0 + ∑ a ∈ A, F a / deriv Complex.cos a / a^2‖ ≤ 8 / ((n:ℝ)*Real.pi) := by
  let r : ℝ := (n:ℝ)*Real.pi
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := mul_pos hn0 Real.pi_pos
  have hReg (z : ℂ) (hz : z ∈ closedBall 0 r) : DifferentiableAt ℂ (bernDesing F A) z :=
    bernDesing_diffAt F hF A hA z (hAcover z hz)
  have hReg' : DiffContOnCl ℂ (bernDesing F A) (ball 0 r) := by
    refine ⟨fun z hz => (hReg z (ball_subset_closedBall hz)).differentiableWithinAt, ?_⟩
    have hcont : ContinuousOn (bernDesing F A) (closedBall 0 r) :=
      fun z hz => (hReg z hz).continuousAt.continuousWithinAt
    exact hcont.mono closure_ball_subset_closedBall
  let K : ℂ → ℂ := fun z => (z^2)⁻¹ * (F z / Complex.cos z)
  let J : ℂ → ℂ := fun z => ∑ a ∈ A, (z^2)⁻¹ * bernPole F a z
  have hZnorm (z : ℂ) (hz : z ∈ sphere 0 r) : ‖z‖ = r := by
    simpa [mem_sphere, dist_zero_right] using hz
  have hZ0 (z : ℂ) (hz : z ∈ sphere 0 r) : z ≠ 0 := by
    intro h
    subst z
    have h := hZnorm 0 hz
    simp only [norm_zero] at h
    exact hr.ne' h.symm
  have hCosBound (z : ℂ) (hz : z ∈ sphere 0 r) :
      Real.exp (|z.im|) ≤ 8 * ‖Complex.cos z‖ :=
    exp_abs_im_le_eight_norm_cos_on_circle hn (hZnorm z hz)
  have hCos0 (z : ℂ) (hz : z ∈ sphere 0 r) : Complex.cos z ≠ 0 := by
    intro h
    have hh := hCosBound z hz
    rw [h,norm_zero,mul_zero] at hh
    exact (not_lt_of_ge hh) (Real.exp_pos _)
  have hCauchy : deriv (bernDesing F A) 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * circleIntegral (K-J) 0 r := by
    rw [Complex.deriv_eq_smul_circleIntegral hr hReg', smul_eq_mul]
    congr 1
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hnot : z ∉ A := fun h => sphere_disjoint_ball.ne_of_mem hz (hAin z h) rfl
    simp only [bernDesing, if_neg hnot, sub_zero, zpow_neg, zpow_ofNat,
      smul_eq_mul, Pi.sub_apply, K, J, Finset.mul_sum, mul_sub]
  have hKI : CircleIntegrable K 0 r := by
    have h₁ : ContinuousOn (fun z : ℂ => (z^2)⁻¹) (sphere 0 r) :=
      ((continuous_id.pow 2).continuousOn).inv₀ fun z hz => pow_ne_zero _ (hZ0 z hz)
    have h₂ : ContinuousOn (fun z => F z / Complex.cos z) (sphere 0 r) :=
      hF.continuous.continuousOn.div Complex.continuous_cos.continuousOn hCos0
    exact (h₁.mul h₂).circleIntegrable hr.le
  have hJI : CircleIntegrable J 0 r := by
    let j : ℂ → ℂ → ℂ := fun a z => (z^2)⁻¹ * bernPole F a z
    have he : (∑ a ∈ A, j a) = J := by
      funext z
      exact Finset.sum_apply z A j
    rw [← he]
    exact CircleIntegrable.sum A (fun a ha => (hpole a ha).1)
  have hJzero : circleIntegral J 0 r = 0 := by
    unfold J
    rw [circle_integral_finset_sum A _ r (fun a ha => (hpole a ha).1)]
    exact sum_eq_zero (fun a ha => (hpole a ha).2)
  rw [show K-J = (fun z => K z-J z) by rfl,
    circleIntegral.integral_sub hKI hJI, hJzero, sub_zero] at hCauchy
  rw [← bernDesing_deriv_zero F hF A hA, hCauchy]
  have hBound (z : ℂ) (hz : z ∈ sphere 0 r) : ‖K z‖ ≤ 8 / r^2 := by
    simp only [K, norm_mul, norm_inv, norm_pow, norm_div, hZnorm z hz]
    rw [show 8 / r^2 = (r^2)⁻¹ * 8 by ring]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg r))
    exact (div_le_iff₀ (norm_pos_iff.mpr (hCos0 z hz))).2
      ((hEnvelope z).trans (hCosBound z hz))
  calc
    _ ≤ r * (8 / r^2) := by
      simpa only [smul_eq_mul] using circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        hr.le hBound
    _ = _ := by field_simp [hr.ne']; ring


/-- Finite Riesz interpolation with the explicit circle error. -/
theorem bernstein_finite_residue_estimate (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (hEnvelope : ∀ z, ‖F z‖ ≤ Real.exp (|z.im|)) (n : ℕ) (hn : 1 ≤ n) :
    ‖deriv F 0 + ∑ a ∈ bernNodes n, F a / deriv Complex.cos a / a^2‖ ≤ 8 / ((n:ℝ)*Real.pi) := by
  refine bernResEstimateAux F hF hEnvelope n hn (bernNodes n) (fun _ ha => bernNodes_cos ha)
    (fun _ ha => bernNodes_ball ha) (fun _ hz hcos => bernNodes_mem_of_cos_zero_closedBall hcos hz) ?_
  intro a ha
  exact ⟨bern_circle_integrable_pole (bernNodes_ball ha) (bernNodes_nonzero ha) _,
    bern_circle_pole_integral_zero (bernNodes_ball ha) (bernNodes_nonzero ha) _⟩

/-- Sharp Bernstein inequality, with no external mathematical assumptions. -/
theorem entire_bernstein_proved : EntireBernstein :=
  entire_bernstein_of_unit_first (bernstein_unit_of_finite bernstein_finite_residue_estimate)

end FHKL.Completion
