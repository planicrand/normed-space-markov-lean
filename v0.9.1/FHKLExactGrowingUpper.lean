import FHKLFineCircleAverage
import FHKLScalarOrderUpper
import FHKLHarrisOrderUpper

open Filter Set Polynomial FHKL
open scoped Topology
noncomputable section
set_option maxHeartbeats 2400000
namespace FHKL.MarkovV091

theorem upper_order_jet_laplace {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hkr : (k:ℝ) ≤ FHKL.scale d/(8*Real.pi)) {p : ℝ[X]} (hp : FHKLAdmissible d p) :
    |(FHKL.polyDeriv k p).eval 1| ≤ (FHKL.scale d/Real.pi)^k*
      circleLaplacePrefactor k*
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
  have hav := circle_average_le_exact_laplace ha
  have hG : (∫ t in (0:ℝ)..(2*Real.pi), G t)/(2*Real.pi*r^k) ≤
      Real.exp E*(Real.exp a*circleLaplaceWeight (k:ℝ))/r^k := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    have hc := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hav (Real.exp_nonneg E)) (show 0 ≤ r^k from pow_nonneg hr.le _)
    exact (le_of_eq (by ring)).trans hc
  refine hb'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG
    (Nat.cast_nonneg _)) hn.le).trans_eq ?_)
  have he : Real.exp a = Real.exp (k:ℝ)*Real.exp ((k:ℝ)*logLogRatio d) := by
    rw [← Real.exp_add]
    congr 1
    unfold a
    ring
  rw [he]
  unfold E r circleLaplacePrefactor
  rw [Real.exp_add,mul_pow,div_pow]
  ring

theorem KOrder_uniform_upper_laplace (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hkr : (k:ℝ) ≤ FHKL.scale d/(8*Real.pi)) :
    FHKL.KOrder d k ≤ (FHKL.scale d/Real.pi)^k*
      circleLaplacePrefactor k*
      Real.exp ((k:ℝ)*logLogRatio d+8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/Real.log (d:ℝ)) := by
  unfold FHKL.KOrder
  apply csSup_le (FHKL.derivativeValues_nonempty _ _ _ _ (FHKL.zero_fhkl d))
  rintro _ ⟨p,hp,rfl⟩
  exact upper_order_jet_laplace hd hk hkr hp

theorem MOrder_uniform_upper_laplace (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k)
    (hkr : (k:ℝ) ≤ scale d/(16*Real.pi)) :
    MOrder d k ≤ (2*scale d/Real.pi)^k*
      circleLaplacePrefactor k*
      Real.exp ((k:ℝ)*logLogRatio d+Real.pi*(k:ℝ)/(2*Real.log (d:ℝ))+
        4*Real.pi*(k:ℝ)^2/scale d+
        8*(1+2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/Real.log (d:ℝ)) := by
  unfold MOrder
  apply csSup_le (derivativeValues_nonempty _ _ _ _ (zero_harris d))
  rintro _ ⟨h,hh,rfl⟩
  let p := forward d h 1
  let l := Real.log (d:ℝ)
  let L := scale d
  let e := epsScale d
  let r := Real.pi*(k:ℝ)/2
  let R := 2*Real.pi*(k:ℝ)
  let lam := logLogRatio d
  let a := (k:ℝ)*(1+lam)*(1+4*(e*r))
  let E := 8*(1+R*Real.log R)/l
  have hp : FHKLAdmissible d p := forward_admissible d h 1 hh (by norm_num)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkP : 0 < (k:ℝ) := by linarith only [hkR]
  have hr : 0 < r := by dsimp [r]; positivity
  have hR1 : 1 ≤ R := by dsimp [R]; nlinarith [Real.pi_gt_three]
  have hLp : 0 < L := scale_pos (show 2 ≤ d by omega)
  have he : 0 ≤ e := inv_nonneg.mpr hLp.le
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hl : 1 ≤ l := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by linarith only [hdR]))
  have hlp : 0 < l := by linarith only [hl]
  have hLam : 0 ≤ lam := div_nonneg (Real.log_nonneg hl) hlp.le
  have hLam' : lam ≤ 1 := by
    change Real.log l / l ≤ 1
    exact (div_le_iff₀ hlp).2 (by linarith [Real.log_le_sub_one_of_pos hlp])
  have hR : R ≤ L/8 := by
    have hb := (le_div_iff₀ (show 0 < 16*Real.pi by positivity)).mp hkr
    dsimp [R,L]
    nlinarith only [hb]
  have hsmall : e*r ≤ 1/32 := by
    change L⁻¹ * r ≤ _
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ hLp).2
    dsimp [r,R] at *
    linarith only [hR]
  have ht : 0 ≤ e*r := mul_nonneg he hr.le
  have hRt : 2*r/(1-e*r) ≤ R := by
    apply (div_le_iff₀ (by linarith only [hsmall] : 0 < 1-e*r)).2
    have h1 : 1/2 ≤ 1-e*r := by linarith only [hsmall]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ R by linarith only [hR1])
    dsimp [R,r] at h2 ⊢
    linarith only [h2]
  have ha : (k:ℝ) ≤ a := by
    unfold a
    have h1 : (1:ℝ) ≤ (1+lam)*(1+4*(e*r)) := by nlinarith [mul_nonneg hLam ht]
    simpa only [mul_one, mul_assoc] using mul_le_mul_of_nonneg_left h1 hkP.le
  have hdE : (d:ℝ)*e*r = Real.pi*(k:ℝ)/(2*l) := by
    unfold e epsScale scale r l
    have hp' : (d:ℝ) ≠ 0 := by positivity
    field_simp [hp',show Real.log (d:ℝ) ≠ 0 from hlp.ne']
  let D := (d:ℝ)*e*r + E
  let G (t : ℝ) := Real.exp D * Real.exp (a*|Real.sin t|)
  have hGc : Continuous G := by dsimp [G]; fun_prop
  have hdiff : Differentiable ℂ (harrisScaled d h) := by unfold harrisScaled; fun_prop
  have hF (t : ℝ) : ‖harrisScaled d h (circleMap 0 r t)‖ ≤ G t := by
    let w := circleMap 0 r t
    let z := (2:ℂ)*w/(1-(e:ℂ)*w)
    have hn : ‖w‖ = r := by dsimp only [w]; rw [norm_circleMap_zero,abs_of_pos hr]
    have him : w.im = r*Real.sin t := by simp [w,circleMap,Complex.mul_im,Complex.exp_ofReal_mul_I_im]
    obtain ⟨hv,hvpow,hzn,hzim⟩ := cayley_circle_geometry e w d he (by rwa [hn])
    rw [hn] at hvpow hzn hzim
    rw [him,abs_mul,abs_of_pos hr] at hzim
    have hbase := paper_scalar_Fbound hd hp hR1 hR z (hzn.trans hRt)
    have hzI : |z.im|/Real.pi*(1+lam) ≤ a*|Real.sin t| := by
      have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzim Real.pi_pos.le)
        (show 0 ≤ 1+lam by linarith only [hLam])
      refine hh.trans_eq ?_
      dsimp [a,r]
      field_simp [Real.pi_ne_zero]
    change ‖harrisScaled d h w‖ ≤ G t
    rw [harris_scaled_cayley d h hh w hv,norm_mul, norm_pow]
    refine (mul_le_mul hvpow (hbase.trans (Real.exp_le_exp.mpr (add_le_add_right hzI E)))
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    unfold G D
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hc := norm_iteratedDeriv_le_circle_average hr hdiff hGc hF k
  rw [harris_scaled_jet_norm (show 2 ≤ d by omega)] at hc
  have hLk : 0 < L^k := pow_pos hLp _
  have hc' := (div_le_iff₀ hLk).mp hc
  have hav := circle_average_le_exact_laplace ha
  have hG : (∫ t in (0:ℝ)..(2*Real.pi), G t)/(2*Real.pi*r^k) ≤
      Real.exp D*(Real.exp a*circleLaplaceWeight (k:ℝ))/r^k := by
    unfold G
    rw [intervalIntegral.integral_const_mul]
    have hc := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hav (Real.exp_nonneg D)) (show 0 ≤ r^k from pow_nonneg hr.le _)
    exact (le_of_eq (by ring)).trans hc
  have ha' : a ≤ (k:ℝ)+(k:ℝ)*lam+4*Real.pi*(k:ℝ)^2/L := by
    have hb : (k:ℝ)*(1+lam) * (4*(e*r)) ≤ (k:ℝ)*2*(4*(e*r)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith only [hLam']) hkP.le
    have hform : (k:ℝ)*2*(4*(e*r)) = 4*Real.pi*(k:ℝ)^2/L := by
      unfold r e epsScale
      change _ = _ / scale d
      ring
    rw [hform] at hb
    unfold a
    linarith only [hb]
  have haExp := Real.exp_le_exp.mpr ha'
  have hw : 0 ≤ circleLaplaceWeight (k:ℝ) := by
    unfold circleLaplaceWeight
    apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
    exact fun _ _ => Real.exp_nonneg _
  refine hc'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG
    (Nat.cast_nonneg _)) hLk.le).trans ?_)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haExp hw)
      (Real.exp_nonneg _)) (by positivity)) (by positivity)) hLk.le).trans_eq ?_
  unfold D circleLaplacePrefactor
  rw [hdE, Real.exp_add _ (E:ℝ), Real.exp_add ((k:ℝ)+(k:ℝ)*lam), Real.exp_add (k:ℝ)]
  simp only [r, div_pow, mul_pow, E, R, l, L, lam, Real.exp_add]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end FHKL.MarkovV091
