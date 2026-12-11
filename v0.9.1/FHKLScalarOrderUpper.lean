import FHKLCircleGaussian
import FHKLStirlingUpper
import FHKLUniformDini

open Filter Set Polynomial FHKL
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
namespace FHKL.MarkovV091

theorem scalar_scaled_jet_norm {d : ℕ} (hd : 2 ≤ d) (p : ℝ[X]) (k : ℕ) :
    ‖iteratedDeriv k (FHKL.scaled 1 d p) 0‖ = |(polyDeriv k p).eval 1|/(FHKL.scale d)^k := by
  have h := Weighted.scaledComplexWitness_jet_norm (fun _ => 0) 1 (fun _ => complexify p) hd k
  have he : Weighted.scaledComplexWitness (fun _ => 0) 1 (fun _ => complexify p) d = scaled 1 d p := by
    unfold Weighted.scaledComplexWitness scaled
    simp [Weighted.degreeLog,epsScale,FHKL.scale]
  rw [he] at h
  have he' : ((derivative^[k]) (complexify p)).eval ((1:ℝ):ℂ) = (((polyDeriv k p).eval 1 : ℝ):ℂ) := by
    unfold complexify
    rw [Polynomial.iterate_derivative_map,← NormMarkov.polyDeriv_eq_iterate]
    exact complexify_eval_ofReal' (polyDeriv k p) 1
  rw [h,he',Complex.norm_real,Real.norm_eq_abs]
  simp only [mul_zero,Real.exp_zero,one_mul,inv_pow,div_eq_mul_inv,Weighted.degreeLog,FHKL.scale,mul_comm]

theorem upper_order_jet {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hkr : (k:ℝ) ≤ FHKL.scale d/(8*Real.pi)) {p : ℝ[X]} (hp : FHKLAdmissible d p) :
    |(FHKL.polyDeriv k p).eval 1| ≤ (FHKL.scale d/Real.pi)^k*
      ((k.factorial:ℝ)*Real.exp (k:ℝ)/(k:ℝ)^k)*(Real.sqrt Real.pi/(2*Real.sqrt (k:ℝ)))*
      Real.exp ((k:ℝ)*logLogRatio d+8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/Real.log (d:ℝ)) := by
  let r := Real.pi*(k:ℝ)
  let a := (k:ℝ)*(1+logLogRatio d)
  let E := 8*(1+r*Real.log r)/Real.log (d:ℝ)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkP : 0 < (k:ℝ) := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : 1 ≤ r := by
    have h := mul_le_mul_of_nonneg_left hkR Real.pi_pos.le
    dsimp [r]
    linarith [Real.pi_gt_three]
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdP : 0 < (d:ℝ) := by linarith
  have hdlog : (1:ℝ) ≤ Real.log (d:ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hLam : 0 ≤ logLogRatio d := div_nonneg (Real.log_nonneg hdlog) (by linarith)
  have ha : (k:ℝ) ≤ a := by dsimp [a]; nlinarith [mul_nonneg hkP.le hLam]
  have haP : 0 < a := hkP.trans_le ha
  have hR : r ≤ FHKL.scale d/8 := by
    have h := (le_div_iff₀ (show 0 < 8*Real.pi by positivity)).mp hkr
    dsimp [r]
    nlinarith only [h]
  let G (t : ℝ) := Real.exp E * Real.exp (a*|Real.sin t|)
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hdiff : Differentiable ℂ (scaled 1 d p) := by unfold scaled; fun_prop
  have hF (t : ℝ) : ‖scaled 1 d p (circleMap 0 r t)‖ ≤ G t := by
    have hn : ‖circleMap 0 r t‖ ≤ r := by rw [norm_circleMap_zero,abs_of_pos hr]
    have h := paper_scalar_Fbound hd hp hr1 hR (circleMap 0 r t) hn
    have him : (circleMap 0 r t).im = r*Real.sin t := by
      simp [circleMap,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
    rw [him,abs_mul,abs_of_pos hr] at h
    refine h.trans_eq ?_
    unfold G a E
    rw [← Real.exp_add]
    congr 1
    unfold r
    field_simp [Real.pi_ne_zero]
    ring
  have hb := norm_iteratedDeriv_le_circle_average hr hdiff hGc hF k
  rw [scalar_scaled_jet_norm (show 2 ≤ d by omega)] at hb
  have hn : 0 < (FHKL.scale d)^k := pow_pos (FHKL.scale_pos (show 2 ≤ d by omega)) _
  have hb' := (div_le_iff₀ hn).mp hb
  have hav := exp_abs_sin_average_le haP
  have hG : (∫ t in (0:ℝ)..(2*Real.pi), G t)/(2*Real.pi*r^k) ≤
      Real.exp E*(Real.exp a*Real.sqrt Real.pi/(2*Real.sqrt a))/r^k := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    have hc := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hav (Real.exp_nonneg E)) (show 0 ≤ r^k from pow_nonneg hr.le _)
    exact (le_of_eq (by ring)).trans hc
  have hsq := Real.sqrt_le_sqrt ha
  have hS := div_le_div_of_nonneg_left (show 0 ≤ Real.exp a*Real.sqrt Real.pi by positivity)
    (mul_pos (by norm_num) (Real.sqrt_pos.2 hkP))
    (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2))
  have hG' := hG.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hS (Real.exp_nonneg _)) (by positivity : 0 ≤ r^k))
  refine hb'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG'
    (Nat.cast_nonneg _)) hn.le).trans_eq ?_)
  have he : Real.exp a = Real.exp (k:ℝ)*Real.exp ((k:ℝ)*logLogRatio d) := by
    rw [← Real.exp_add]
    congr 1
    unfold a
    ring
  rw [he]
  unfold E r
  rw [Real.exp_add,mul_pow,div_pow]
  ring

theorem KOrder_uniform_upper (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hkr : (k:ℝ) ≤ FHKL.scale d/(8*Real.pi)) :
    FHKL.KOrder d k ≤ (FHKL.scale d/Real.pi)^k*
      ((k.factorial:ℝ)*Real.exp (k:ℝ)/(k:ℝ)^k)*(Real.sqrt Real.pi/(2*Real.sqrt (k:ℝ)))*
      Real.exp ((k:ℝ)*logLogRatio d+8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/Real.log (d:ℝ)) := by
  unfold FHKL.KOrder
  apply csSup_le (FHKL.derivativeValues_nonempty _ _ _ _ (FHKL.zero_fhkl d))
  rintro _ ⟨p,hp,rfl⟩
  exact upper_order_jet hd hk hkr hp

/-- The exact uniform upper bound and its two explicit Stirling controls. -/
theorem paper_scalar_order_uniform (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hkr : (k:ℝ) ≤ FHKL.scale d/(8*Real.pi)) :
    FHKL.KOrder d k ≤ (FHKL.scale d/Real.pi)^k*
      ((k.factorial:ℝ)*Real.exp (k:ℝ)/(k:ℝ)^k)*(Real.sqrt Real.pi/(2*Real.sqrt (k:ℝ)))*
      Real.exp ((k:ℝ)*logLogRatio d+8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/Real.log (d:ℝ)) ∧
    ((k.factorial:ℝ)*Real.exp (k:ℝ)/(k:ℝ)^k)*(Real.sqrt Real.pi/(2*Real.sqrt (k:ℝ))) ≤
      Real.pi/Real.sqrt 2*Real.exp (1/(12*(k:ℝ))) ∧
    Real.pi/Real.sqrt 2*Real.exp (1/(12*(k:ℝ))) ≤ 243/100 := by
  have hk₀ : 0 < k := by omega
  refine ⟨KOrder_uniform_upper d k hd hk hkr,?_,robbins_prefactor_le hk₀⟩
  refine (mul_le_mul_of_nonneg_right (factorial_robbins_upper hk₀) (by positivity)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hSq2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hSqπ := Real.sq_sqrt Real.pi_pos.le
  have hkP : 0 < (k:ℝ) := by exact_mod_cast hk₀
  field_simp [(Real.sqrt_pos.2 hkP).ne',(Real.sqrt_pos.2 (by norm_num : 0 < (2:ℝ))).ne']
  rw [hSq2,hSqπ]

end FHKL.MarkovV091
