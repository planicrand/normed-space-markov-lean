import FHKLRSRadialIntegral
import FHKLRSSmallDegrees
import FHKLRSLowerExact
import FHKLSmoothCircleWitness
import Mathlib.Analysis.Real.Pi.Bounds

open Polynomial Set Filter MeasureTheory FHKL FHKL.Completion
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2900000
namespace FHKL.MarkovV091

private theorem harris_radial_bound {z : ℂ} (hzi : 0 < z.im) :
    generalPoisson harrisLog z.re z.im ≤ rsRadialPotential ‖z‖ := by
  have hz : upperPoint z.re z.im = z := by apply Complex.ext <;> simp [upperPoint]
  have h := harris_poisson_positive_mix z.re z.im hzi
  have hi := h.1
  rw [hz] at hi
  rw [h.2,hz]
  have hu : Integrable (fun s : ℝ => (1+s^2)⁻¹*Real.log (1+‖z‖*|s|)) := rsRadial_integrable_abs (norm_nonneg z)
  have hh : (∫ s : ℝ, (1+s^2)⁻¹*Real.log ‖((|s|:ℝ):ℂ)*z+Complex.I‖) ≤
      ∫ s : ℝ, (1+s^2)⁻¹*Real.log (1+‖z‖*|s|) := by
    apply integral_mono hi hu
    intro s
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hm : 1 ≤ ‖((|s|:ℝ):ℂ)*z+Complex.I‖ := by
      have hh := Complex.abs_im_le_norm (((|s|:ℝ):ℂ)*z+Complex.I)
      have hp : 0 ≤ |s| * z.im := mul_nonneg (abs_nonneg _) hzi.le
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_im,zero_mul,add_zero,abs_of_nonneg (by linarith only [hp] : 0 ≤ |s| * z.im+1)] at hh
      linarith only [hh,hp]
    apply Real.log_le_log (zero_lt_one.trans_le hm)
    have h' := norm_add_le (((|s|:ℝ):ℂ)*z) Complex.I
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_abs,Complex.norm_I] at h'
    rwa [add_comm 1,mul_comm ‖z‖]
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq ?_
  unfold rsRadialPotential
  have he : (fun s : ℝ => (1+s^2)⁻¹*Real.log (1+‖z‖*|s|)) =
      fun s => rsRadialIntegrand ‖z‖ |s| := by
    funext s
    simp only [rsRadialIntegrand,sq_abs]
  rw [he,integral_comp_abs]
  ring

private theorem log_three_bounds : (109/100:ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 11/10 := by
  have h₁ : Real.exp (9/100:ℝ) ≤ (1-9/100)⁻¹ := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1-9/100:ℝ) by norm_num)
    have hh : (9/100:ℝ) ≤ Real.log (1-9/100)⁻¹ := by
      rw [Real.log_inv]
      linarith only [h]
    exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (by norm_num))
  have he : Real.exp (109/100:ℝ) ≤ 3 := by
    rw [show (109/100:ℝ) = 1+9/100 by norm_num,Real.exp_add]
    refine (mul_le_mul Real.exp_one_lt_d9.le h₁ (Real.exp_nonneg _) (by norm_num)).trans ?_
    norm_num
  have hf : (3:ℝ) ≤ Real.exp (11/10) := by
    have hh : (1.01:ℝ)^10 ≤ Real.exp (1/10) := by
      calc
        _ ≤ (Real.exp (1/100))^10 := pow_le_pow_left₀ (by norm_num) (by
          convert Real.add_one_le_exp (1/100:ℝ) using 1; norm_num) _
        _ = _ := by rw [← Real.exp_nat_mul]; norm_num
    rw [show (11/10:ℝ) = 1+1/10 by norm_num,Real.exp_add]
    exact (by norm_num : (3:ℝ) ≤ 2.7182818283*(1.01:ℝ)^10).trans
      (mul_le_mul Real.exp_one_gt_d9.le hh (by positivity) (Real.exp_nonneg _))
  exact ⟨by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he,
    by simpa only [Real.log_exp] using Real.log_le_log (by norm_num : (0:ℝ)<3) hf⟩

private theorem log_degree_ge_three {d : ℕ} (hd : 21 ≤ d) : (3:ℝ) ≤ Real.log d := by
  have h : Real.exp 3 ≤ (d:ℝ) := by
    rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul] 
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans
      ((by norm_num : (2.7182818286:ℝ)^3≤21).trans (by exact_mod_cast hd))
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

private theorem rsRadius_budget {d : ℕ} (hd : 21 ≤ d) :
    let r := ((d:ℝ)*Real.log d)⁻¹
    0 < r ∧ r ≤ 1 ∧ (d:ℝ)*rsRadialPotential r ≤ Real.log 3 := by
  let l := Real.log (d:ℝ)
  let r := ((d:ℝ)*l)⁻¹
  have hl : (3:ℝ) ≤ l := log_degree_ge_three hd
  have hdR : (21:ℝ) ≤ d := by exact_mod_cast hd
  have hl0 : 0 < l := by linarith only [hl]
  have hd0 : 0 < (d:ℝ) := by linarith only [hdR]
  have hProd : 0 < (d:ℝ)*l := mul_pos hd0 hl0
  have hr : 0 < r := inv_pos.mpr hProd
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith only [mul_le_mul hdR hl (by norm_num : (0:ℝ)≤3) hd0.le])
  change 0 < r ∧ r ≤ 1 ∧ (d:ℝ)*rsRadialPotential r ≤ Real.log 3
  refine ⟨hr,hr1,?_⟩
  apply (mul_le_mul_of_nonneg_left (rsRadial_le hr.le hr1) hd0.le).trans
  have hlog : 1+Real.log l ≤ (7/10:ℝ)*l := by
    have h := Real.log_le_sub_one_of_pos (show 0 < l/3 by positivity)
    rw [Real.log_div hl0.ne' (by norm_num)] at h
    linarith only [h,log_three_bounds.2,hl]
  have hπ : (2:ℝ)/Real.pi ≤ 100/157 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [Real.pi_gt_d2]
  have hc : (d:ℝ)*((2/Real.pi)*r*(1-Real.log r)+r^2/2) =
      (2/Real.pi)*(1+(1+Real.log l)/l)+1/(2*(d:ℝ)*l^2) := by
    have he : Real.log r = -(l+Real.log l) := by
      unfold r
      rw [Real.log_inv,Real.log_mul hd0.ne' hl0.ne']
    rw [he]
    unfold r
    field_simp [hd0.ne',hl0.ne',Real.pi_ne_zero]
    ring
  rw [hc]
  have hl' : 1+(1+Real.log l)/l ≤ (17/10:ℝ) := by
    have hx := (div_le_iff₀ hl0).mpr hlog
    linarith only [hx]
  have h₁ : (2/Real.pi)*(1+(1+Real.log l)/l) ≤ (100/157:ℝ)*(17/10) :=
    (mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2/Real.pi by positivity)).trans
      (mul_le_mul_of_nonneg_right hπ (show (0:ℝ) ≤ 17/10 by norm_num))
  have h₂ : 1/(2*(d:ℝ)*l^2) ≤ 1/378 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have hsv := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) hl 2
    nlinarith only [mul_le_mul hsv hdR (by norm_num : (0:ℝ)≤21) (sq_nonneg l)]
  linarith only [h₁,h₂,log_three_bounds.1]

theorem RS_upper_large (d : ℕ) (hd : 21 ≤ d) (p : ℝ[X]) (hp : HarrisAdmissible d p) :
    |p.derivative.eval 0| ≤ 3*(d:ℝ)*Real.log d := by
  let l := Real.log (d:ℝ)
  let r := ((d:ℝ)*l)⁻¹
  have hl : (3:ℝ) ≤ l := log_degree_ge_three hd
  have hl₀ : 0 < l := by linarith only [hl]
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hr : 0 < r := inv_pos.mpr (mul_pos hd₀ hl₀)
  have hrs : (d:ℝ)*rsRadialPotential r ≤ Real.log 3 := (rsRadius_budget hd).2.2
  let f (z : ℂ) := (complexify p).eval z
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hreal (t : ℝ) : ‖f (t:ℂ)‖ ≤ Real.exp ((d:ℝ)*harrisLog t) := by
    unfold f harrisLog
    rw [complexify_eval_ofReal',Complex.norm_real,Real.norm_eq_abs,← Real.log_pow,Real.exp_log (by positivity)]
    exact hp.2 t
  have hu (z : ℂ) (hz : 0 < z.im) (hn : ‖z‖ = r) : ‖f z‖ ≤ 3 := by
    have h := paper_general_poisson_majorant harrisLog_poissonH1
      ((Polynomial.natDegree_map_le).trans hp.1) hreal z hz
    exact h.trans ((Real.exp_le_exp.mpr (((mul_le_mul_of_nonneg_left (harris_radial_bound hz) hd₀.le).trans
      (hn ▸ hrs)))).trans_eq (Real.exp_log (by norm_num)))
  have hc (θ : ℝ) : ‖f (circleMap 0 r θ)‖ ≤ (3:ℝ) := by
    let z := circleMap 0 r θ
    have hn : ‖z‖ = r := by rw [norm_circleMap_zero,abs_of_pos hr]
    rcases lt_trichotomy z.im 0 with h|h|h
    · have he := hu (conj z) (by simpa using h) (by simpa only [Complex.norm_conj] using hn)
      unfold f at he ⊢
      simpa only [complexify_eval_conj,Complex.norm_conj] using he
    · have hzr : z = (z.re:ℂ) := by apply Complex.ext <;> simp [h]
      have hh := hreal z.re
      rw [← hzr] at hh
      have ht := Real.log_le_sub_one_of_pos (show 0 < 1+|z.re| by positivity)
      have hξ : harrisLog z.re ≤ r := (by unfold harrisLog; linarith only [ht] : harrisLog z.re ≤ |z.re|).trans
        ((Complex.abs_re_le_norm z).trans_eq hn)
      have hR : (d:ℝ)*r = l⁻¹ := by unfold r; field_simp [(mul_pos hd₀ hl₀).ne',hl₀.ne']
      have he : (d:ℝ)*harrisLog z.re ≤ Real.log 3 := by
        refine (mul_le_mul_of_nonneg_left hξ hd₀.le).trans ?_
        rw [hR]
        exact (inv_le_inv₀ hl₀ (by norm_num : (0:ℝ)<3)).mpr hl |>.trans
          ((by norm_num : (3:ℝ)⁻¹ ≤ 109/100).trans log_three_bounds.1)
      exact hh.trans ((Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by norm_num)))
    · exact hu z h hn
  have h := norm_iteratedDeriv_le_circle_average hr hf (G:=fun _ => (3:ℝ)) continuous_const hc 1
  simp only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have he : deriv f 0 = ((p.derivative.eval 0:ℝ):ℂ) := by
    unfold f
    rw [((complexify p).hasDerivAt (0:ℂ)).deriv]
    change (complexify p).derivative.eval ((0:ℝ):ℂ) = _
    rw [show (complexify p).derivative = complexify p.derivative by unfold complexify; rw [Polynomial.derivative_map]]
    exact complexify_eval_ofReal' p.derivative 0
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  refine h.trans_eq ?_
  unfold r l
  field_simp [Real.pi_ne_zero,(mul_pos hd₀ hl₀).ne']

theorem RS_upper_unconditional : RSUpper := by
  intro d hd p hp
  by_cases h : 21 ≤ d
  · exact RS_upper_large d h p hp
  · exact (le_csSup (MOrder_bdd d 1) ⟨p,hp,rfl⟩).trans (RS_upper_through_twenty d hd (by omega))

theorem paper_Kd_finite_refutation :
    (∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
      (c/2)*(d:ℝ)*Real.log d ≤ K d ∧ K d ≤ (3*(d:ℝ)*Real.log d+(d:ℝ))/2) ∧
    Tendsto (fun d : ℕ => K d/(d:ℝ)) atTop atTop ∧
    Tendsto (fun d : ℕ => K d/M d) atTop (𝓝 (1/2:ℝ)) := by
  obtain ⟨c,hc,hc'⟩ := K_dlogd_bounds RS_lower_unconditional RS_upper_unconditional
  refine ⟨⟨2*c,by positivity,fun d hd => ?_⟩,K_div_degree_tendsto_atTop,K_div_M_tendsto⟩
  simpa only [mul_comm (2:ℝ) c,mul_div_cancel_right₀ c (by norm_num : (2:ℝ) ≠ 0)] using hc' d hd


/-- The finite inequalities also give the explicit two-sided Θ comparison. -/
theorem paper_Kd_theta :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ d : ℕ, 2 ≤ d →
      c*scale d ≤ K d ∧ K d ≤ C*scale d := by
  obtain ⟨c,hc,hc'⟩ := paper_Kd_finite_refutation.1
  refine ⟨c/2,3,by positivity,by norm_num,?_⟩
  intro d hd
  obtain ⟨hl,hu⟩ := hc' d hd
  have h₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hlog : (2/3:ℝ) ≤ Real.log (d:ℝ) :=
    ((by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le).trans
      (Real.log_le_log (by norm_num) h₂)
  unfold scale
  refine ⟨by simpa only [mul_assoc] using hl,hu.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) d)
  linarith only [h,Nat.cast_nonneg (α:=ℝ) d]

end FHKL.MarkovV091
