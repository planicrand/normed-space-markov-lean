import FHKLShiftedBernstein
import Mathlib.Analysis.Complex.Liouville

open Set Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091

/-- A real tilt can be removed before applying the sharp Bernstein functional. -/
theorem tilted_derivative_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a β : ℝ}
    (hβ : 0 ≤ β) (h : ∀ z, ‖F z‖ ≤ Real.exp (a*z.re+β*|z.im|)) (w : ℂ) :
    ‖deriv F w‖ ≤ Real.sqrt (a^2+β^2)*Real.exp (a*w.re+β*|w.im|) := by
  let b := a*w.re+β*|w.im|
  let G (z : ℂ) : ℂ := Complex.exp (-(b:ℂ)-(a:ℂ)*z)*F (w+z)
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hE (z : ℂ) : ‖G z‖ ≤ Real.exp (β*|z.im|) := by
    unfold G
    rw [norm_mul,Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_left (h (w+z)) (Real.exp_nonneg _)).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [Complex.sub_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.add_re,Complex.add_im]
    dsimp only [b]
    nlinarith only [mul_le_mul_of_nonneg_left (abs_add_le w.im z.im) hβ]
  have hD : HasDerivAt G (Complex.exp (-(b:ℂ))*deriv F w -
      (a:ℂ)*Complex.exp (-(b:ℂ))*F w) 0 := by
    have hlin := ((hasDerivAt_id (0:ℂ)).const_mul (a:ℂ)).const_sub (-(b:ℂ))
    have hx : HasDerivAt (fun z : ℂ => w+z) 1 0 := (hasDerivAt_id _).const_add _
    have hbase : HasDerivAt F (deriv F w) ((fun z : ℂ => w+z) 0) := by
      simpa only [add_zero] using (hF w).hasDerivAt
    have hh := (hlin.cexp).mul (hbase.comp 0 hx)
    convert hh using 1
    simp only [id_eq,mul_one,mul_zero,sub_zero,Function.comp_apply,add_zero]
    ring
  have heq : deriv G 0+(a:ℂ)*G 0 = Complex.exp (-(b:ℂ))*deriv F w := by
    rw [hD.deriv]
    simp only [G,mul_zero,sub_zero,add_zero]
    ring
  have H := FHKL.Completion.Shifted.directional_bernstein G hG a β hβ hE
  rw [heq,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,Real.exp_neg] at H
  exact (inv_mul_le_iff₀ (Real.exp_pos b)).mp H |>.trans_eq (mul_comm _ _)

/-- Iteration of the pointwise sharp bound, valid also when the tilt is nonzero. -/
theorem tilted_iterated_derivative_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a β : ℝ}
    (hβ : 0 ≤ β) (h : ∀ z, ‖F z‖ ≤ Real.exp (a*z.re+β*|z.im|)) (k : ℕ) (w : ℂ) :
    ‖iteratedDeriv k F w‖ ≤ (Real.sqrt (a^2+β^2))^k*Real.exp (a*w.re+β*|w.im|) := by
  let M := Real.sqrt (a^2+β^2)
  induction k generalizing F with
  | zero => simpa only [iteratedDeriv_zero,pow_zero,one_mul] using h w
  | succ k ih =>
    obtain hz|hp := (Real.sqrt_nonneg (a^2+β^2)).eq_or_lt
    · have hh : deriv F = 0 := by
        funext z
        have H := tilted_derivative_bound hF hβ h z
        rw [← hz,zero_mul] at H
        exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))
      have hzero : ∀ j : ℕ, iteratedDeriv j (0 : ℂ → ℂ) = 0 := by
        intro j
        induction j with
        | zero => rw [iteratedDeriv_zero]
        | succ j h => rw [iteratedDeriv_succ,h]; ext z; simp
      rw [iteratedDeriv_succ',hh,hzero,← hz,zero_pow (Nat.succ_ne_zero _),zero_mul]
      simp
    · let G (z : ℂ) : ℂ := ((M⁻¹:ℝ):ℂ)*deriv F z
      have hD : Differentiable ℂ (deriv F) := (hF.contDiff : ContDiff ℂ 2 F).differentiable_deriv_two
      have hG : Differentiable ℂ G := by unfold G; fun_prop
      have hE (z : ℂ) : ‖G z‖ ≤ Real.exp (a*z.re+β*|z.im|) := by
        unfold G
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
        exact (inv_mul_le_iff₀ hp).mpr (tilted_derivative_bound hF hβ h z)
      have H := ih hG hE
      have heq : iteratedDeriv k G w = ((M⁻¹:ℝ):ℂ)*iteratedDeriv k (deriv F) w := by
        exact iteratedDeriv_const_mul (hD.contDiff.contDiffAt) _ 
      rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)] at H
      rw [iteratedDeriv_succ',pow_succ]
      exact ((inv_mul_le_iff₀ hp).mp H).trans_eq (by ring)

/-- A negative vertical type forces total vanishing after the real tilt is removed. -/
theorem tilted_entire_eq_zero {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a β : ℝ}
    (hβ : β < 0) (h : ∀ z, ‖F z‖ ≤ Real.exp (a*z.re+β*|z.im|)) : F = 0 := by
  let G (z : ℂ) := Complex.exp (-(a:ℂ)*z)*F z
  have hG : Differentiable ℂ G := by unfold G; fun_prop
  have hh (z : ℂ) : ‖G z‖ ≤ Real.exp (β*|z.im|) := by
    unfold G
    rw [norm_mul,Complex.norm_exp]
    refine (mul_le_mul_of_nonneg_left (h z) (Real.exp_nonneg _)).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    simp [Complex.mul_re]
  have hb : Bornology.IsBounded (range G) := by
    apply isBounded_iff_forall_norm_le.2
    refine ⟨1,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (hh z).trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hβ.le (abs_nonneg _)))
  obtain ⟨c,hc⟩ := hG.exists_eq_const_of_bounded hb
  have hA : Tendsto (fun n : ℕ => Real.exp (β*(n:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hβ)
  have hy : ‖c‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hA
    intro n
    have h' := hh ((n:ℂ)*Complex.I)
    have hin : (((n:ℂ)*Complex.I).im) = (n:ℝ) := by simp [Complex.mul_im]
    rw [hc,hin,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at h'
    exact h'
  have hc₀ := norm_eq_zero.mp (le_antisymm hy (norm_nonneg _))
  funext w
  have hw : G w = 0 := by rw [hc]; exact hc₀
  exact (mul_eq_zero.mp hw).resolve_left (Complex.exp_ne_zero _)
end FHKL.MarkovV091
