import FHKLSymmetricRelative
import FHKLWitnessFiniteExact
import FHKLHigher
import Mathlib.Analysis.Real.Pi.Bounds

open Polynomial Finset FHKL
open scoped Nat BigOperators
noncomputable section
set_option maxHeartbeats 1600000
namespace FHKL.MarkovV091

def exactPhase (p : ℂ) (k : ℕ) : ℂ :=
  Complex.exp (-((k : ℂ)*(p.arg : ℂ))*Complex.I)

def rotatedWitness (d k : ℕ) : ℝ[X] :=
  RootWitness.imPoly (C (Complex.I * exactPhase (witnessPowerSum d 1) k) * RootWitness.Q d)

theorem exactPhase_norm (p : ℂ) (k : ℕ) : ‖exactPhase p k‖ = 1 := by
  unfold exactPhase
  rw [show -((k : ℂ)*(p.arg : ℂ))*Complex.I = ((-((k:ℝ)*p.arg) : ℝ) : ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem exactPhase_cancel (p : ℂ) (k : ℕ) :
    exactPhase p k * p^k = ((‖p‖ : ℝ) : ℂ)^k := by
  let z : ℂ := Complex.ofReal (Complex.arg p) * Complex.I
  have he : exactPhase p k = Complex.exp (-z)^k := by
    rw [← Complex.exp_nat_mul]
    apply congrArg Complex.exp
    change -((k : ℂ) * Complex.ofReal (Complex.arg p)) * Complex.I =
      (k:ℂ) * -(Complex.ofReal (Complex.arg p) * Complex.I)
    ring
  have h : (‖p‖ : ℂ) * Complex.exp z = p := Complex.norm_mul_exp_arg_mul_I p
  have hc : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  calc
    _ = Complex.exp (-z)^k * ((‖p‖ : ℂ) * Complex.exp z)^k :=
      congrArg₂ (· * ·) he (congrArg (·^k) h.symm)
    _ = ((‖p‖ : ℂ) * (Complex.exp (-z) * Complex.exp z))^k := by rw [← mul_pow]; congr 1; ac_rfl
    _ = _ := by rw [hc, mul_one]

theorem rotatedWitness_admissible (d k : ℕ) : FHKLAdmissible d (rotatedWitness d k) := by
  constructor
  · unfold rotatedWitness
    apply (RootWitness.imPoly_degree _).trans
    apply Polynomial.natDegree_mul_le.trans
    simpa only [Polynomial.natDegree_C,zero_add] using RootWitness.Q_degree d
  · intro x
    have h : ‖(RootWitness.Q d).eval (x : ℂ)‖ ^ 2 ≤ ((max 1 |x|)^d)^2 := by
      rw [← Complex.normSq_eq_norm_sq, RootWitness.Q_normSq, ← pow_mul, mul_comm d 2]
      refine (div_le_iff₀ (by positivity)).2 ?_
      calc
        _ ≤ ∑ _j ∈ Finset.range (2*d+1), (max 1 |x|)^(2*d) := by
          apply Finset.sum_le_sum
          intro j hj
          calc
            x^j ≤ |x^j| := le_abs_self _
            _ = |x|^j := abs_pow _ _
            _ ≤ (max 1 |x|)^j := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
            _ ≤ (max 1 |x|)^(2*d) :=
              pow_le_pow_right₀ (le_max_left _ _) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        _ = _ := by simp [mul_comm]
    rw [rotatedWitness, RootWitness.imPoly_eval, Polynomial.eval_mul, Polynomial.eval_C]
    refine (Complex.abs_im_le_norm _).trans ?_
    simpa [norm_mul, exactPhase_norm] using le_of_sq_le_sq h (by positivity)

private theorem factor_taylor (d j : ℕ) (hj : j ∈ Icc 1 d) :
    Polynomial.taylor (1 : ℂ) (RootWitness.factor d j) = 1 + C (witnessCoeff d j) * X := by
  have hn : 1 - RootWitness.zeta d ^ j ≠ 0 := by
    apply sub_ne_zero.mpr
    apply Ne.symm
    exact (RootWitness.zeta_primitive d).pow_ne_one_of_pos_of_lt
      (by have := (mem_Icc.mp hj).1; omega) (by have := (mem_Icc.mp hj).2; omega)
  rw [RootWitness.factor, Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, witnessCoeff]
  rw [show (X + C 1 - C (RootWitness.zeta d ^ j) : ℂ[X]) =
      C (1-RootWitness.zeta d ^ j) + X by rw [map_sub, map_one]; ring]
  rw [mul_add, ← map_mul, inv_mul_cancel₀ hn, map_one]

theorem witness_taylor_coeff (d k : ℕ) :
    (Polynomial.taylor (1 : ℂ) (RootWitness.Q d)).coeff k =
      ∑ t ∈ (Icc 1 d).powersetCard k, ∏ i ∈ t, witnessCoeff d i := by
  rw [RootWitness.Q]
  have h : (∏ j ∈ range d, RootWitness.factor d (j+1)) = ∏ j ∈ Icc 1 d, RootWitness.factor d j := by
    apply Finset.prod_bij (fun j _ => j+1)
    · intro j hj
      have hj' := mem_range.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      omega
    · intro j hj
      have hh := mem_Icc.mp hj
      exact ⟨j-1, mem_range.mpr (by omega), by omega⟩
    · intros
      rfl
  rw [h]
  have ht : Polynomial.taylor (1 : ℂ) (∏ j ∈ Icc 1 d, RootWitness.factor d j) =
      ∏ j ∈ Icc 1 d, Polynomial.taylor (1 : ℂ) (RootWitness.factor d j) := by
    simp only [Polynomial.taylor_apply, Polynomial.prod_comp]
  rw [ht]
  calc
    _ = (∏ j ∈ Icc 1 d, (1 + C (witnessCoeff d j) * X)).coeff k := by
      congr 1
      exact prod_congr rfl (factor_taylor d)
    _ = _ := FHKL.MarkovV09.coeff_prod_one_add_C_mul_X _ _ _

theorem rotatedWitness_jet (d k : ℕ) :
    (polyDeriv k (rotatedWitness d k)).eval 1 =
      (exactPhase (witnessPowerSum d 1) k *
        ((k.factorial : ℂ)*(∑ t ∈ (Icc 1 d).powersetCard k, ∏ i ∈ t, witnessCoeff d i))).re := by
  have hiter (q : ℂ[X]) (n : ℕ) :
      (Polynomial.derivative^[n]) (RootWitness.imPoly q) =
        RootWitness.imPoly ((Polynomial.derivative^[n]) q) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, RootWitness.imPoly_derivative]
  have hp (q : ℝ[X]) (n : ℕ) : polyDeriv n q = (Polynomial.derivative^[n]) q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [polyDeriv_succ, Function.iterate_succ_apply', ih]
  rw [rotatedWitness, hp, hiter, RootWitness.imPoly_eval]
  let q := C (Complex.I * exactPhase (witnessPowerSum d 1) k) * RootWitness.Q d
  change (((Polynomial.derivative^[k]) q).eval ((1:ℝ):ℂ)).im = _
  rw [Complex.ofReal_one]
  have hfac (p : ℂ[X]) :
      ((Polynomial.derivative^[k]) p).eval 1 =
        (k.factorial : ℂ)*(Polynomial.taylor 1 p).coeff k := by
    rw [Polynomial.taylor_coeff, ← congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℂ) k) p]
    simp [nsmul_eq_mul]
  rw [hfac, show Polynomial.taylor 1 q =
    C (Complex.I * exactPhase (witnessPowerSum d 1) k) * Polynomial.taylor 1 (RootWitness.Q d) by
      simp [q, Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.C_comp],
    Polynomial.coeff_C_mul, witness_taylor_coeff]
  rw [show ∀ a b c : ℂ, a * (Complex.I*b*c) = Complex.I*(b*(a*c)) by intros; ring]
  simp

private theorem exp_at_small_order (y : ℝ) (h0 : 0 ≤ y) (h31 : y ≤ 31/100) :
    Real.exp y ≤ 1 + (119/100)*y := by
  have h := Real.exp_bound' (n:=3) h0 (by linarith) (by decide)
  norm_num [Finset.sum_range_succ] at h
  have hs := mul_le_mul_of_nonneg_left h31 h0
  have hc := mul_le_mul_of_nonneg_left hs h0
  nlinarith

private theorem phase_relative_lower (p z : ℂ) (k : ℕ) (t : ℝ)
    (he : ‖z-p^k‖ ≤ ‖p‖^k*(Real.exp t-1)) :
    ‖p‖^k*(2-Real.exp t) ≤ (exactPhase p k * z).re := by
  have hn : ‖exactPhase p k*(z-p^k)‖ = ‖z-p^k‖ := by
    rw [norm_mul, exactPhase_norm, one_mul]
  have ht : |(exactPhase p k*(z-p^k)).re| ≤ ‖z-p^k‖ :=
    (Complex.abs_re_le_norm _).trans_eq hn
  have hneg : -(exactPhase p k*(z-p^k)).re ≤ ‖p‖^k*(Real.exp t-1) :=
    (neg_le_abs _).trans (ht.trans he)
  have hcancel : (exactPhase p k * p^k).re = ‖p‖^k := by
    rw [exactPhase_cancel, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [mul_sub, Complex.sub_re, hcancel] at hneg
  linarith only [hneg]

/-- Finite lower bound at the endpoint, including the phase-corrected witness and both
literal numerical brackets from the manuscript. -/
theorem paper_scalar_order_lower (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (hkr : (k : ℝ) ≤ Real.log (d : ℝ) / 4) :
    let p := witnessPowerSum d 1
    let y := Real.pi^2 * (k:ℝ)^2 / (2 * Real.log (d:ℝ)^2)
    let v := (polyDeriv k (rotatedWitness d k)).eval 1
    FHKLAdmissible d (rotatedWitness d k) ∧
    v ≤ KOrder d k ∧
    ‖p‖^k * (2 - Real.exp ((k:ℝ)^2 * witnessSqSum d / ‖p‖^2)) ≤ v ∧
    (scale d / Real.pi)^k * (2 - Real.exp y) ≤
      ‖p‖^k * (2 - Real.exp ((k:ℝ)^2 * witnessSqSum d / ‖p‖^2)) ∧
    (scale d / Real.pi)^k * (1 - 7*(k:ℝ)^2 / Real.log (d:ℝ)^2) ≤
      (scale d / Real.pi)^k * (2 - Real.exp y) ∧
    (0.63 : ℝ) ≤ 2 - Real.exp y ∧
    (0.5625 : ℝ) ≤ 1 - 7*(k:ℝ)^2 / Real.log (d:ℝ)^2 := by
  dsimp only
  let p := witnessPowerSum d 1
  let l := Real.log (d:ℝ)
  let a := scale d / Real.pi
  let r := (k:ℝ)/l
  let y := Real.pi^2 * (k:ℝ)^2 / (2*l^2)
  let t := (k:ℝ)^2 * witnessSqSum d / ‖p‖^2
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hl : 0 < l := Real.log_pos hd'
  have ha : 0 < a := by dsimp [a, scale]; positivity
  obtain ⟨_,him,hp1,_,_,hs2,hs3⟩ := paper_explicit_witness_data d hd
  have hp : a ≤ ‖p‖ := hp1.trans him
  have hp' : 0 < ‖p‖ := ha.trans_le hp
  have hps : (∑ i ∈ Icc 1 d, witnessCoeff d i) = p := by simp [p,witnessPowerSum]
  have hq : (k:ℝ)*(5*(d:ℝ)/8) ≤ ‖p‖/2 := by
    have hg : (k:ℝ)*(5*(d:ℝ)/8) ≤ (l/4)*(5*(d:ℝ)/8) :=
      mul_le_mul_of_nonneg_right hkr (by positivity)
    have hpi := Real.pi_lt_d4
    have hd0 : (0:ℝ) < d := by positivity
    have he : (l/4)*(5*(d:ℝ)/8) ≤ a/2 := by
      unfold a scale
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      apply (le_div_iff₀ Real.pi_pos).mpr
      nlinarith [mul_nonneg (show 0 ≤ 16-5*Real.pi by linarith) (mul_nonneg hd0.le hl.le)]
    exact hg.trans (he.trans (div_le_div_of_nonneg_right hp (by norm_num)))
  obtain ⟨_,_,_,hb1,hb2,_,_⟩ := paper_explicit_witness_data d hd
  have hb' (i : ℕ) (hi : i ∈ Icc 1 d) : ‖witnessCoeff d i‖ ≤ 5*(d:ℝ)/8 := by
    have hi' : ‖witnessCoeff d i‖ ≤ witnessMax d := by
      unfold witnessMax
      have hh : ‖witnessCoeff d i‖ ∈ insert (0:ℝ) ((Icc 1 d).image (fun j => ‖witnessCoeff d j‖)) :=
        mem_insert_of_mem (mem_image_of_mem _ hi)
      exact Finset.le_sup' id hh
    exact hi'.trans (hb1.trans hb2)
  have e := FHKL.MarkovV09.paper_elementary_symmetric_relative (Icc 1 d) (witnessCoeff d) k
    (5*(d:ℝ)/8) (by rw [hps]; exact norm_pos_iff.mp hp') hk hb' (by rwa [hps])
  rw [hps] at e
  let z := (k.factorial : ℂ)*(∑ s ∈ (Icc 1 d).powersetCard k, ∏ i ∈ s, witnessCoeff d i)
  have he : ‖z-p^k‖ ≤ ‖p‖^k*(Real.exp t-1) := e
  have hv : ‖p‖^k*(2-Real.exp t) ≤ (polyDeriv k (rotatedWitness d k)).eval 1 := by
    rw [rotatedWitness_jet]
    change _ ≤ (exactPhase p k * z).re
    exact phase_relative_lower p z k t he
  have hSq : 0 ≤ witnessSqSum d := by
    unfold witnessSqSum
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have ht0 : 0 ≤ t :=
    div_nonneg (mul_nonneg (sq_nonneg (k:ℝ)) hSq) (sq_nonneg ‖p‖)
  have hty : t ≤ y := by
    dsimp only [t,y]
    calc
      _ ≤ ((k:ℝ)^2*((d:ℝ)^2/2)) / (scale d / Real.pi)^2 := by
        exact div_le_div₀ (mul_nonneg (sq_nonneg (k:ℝ))
          (div_nonneg (sq_nonneg (d:ℝ)) (by norm_num)))
          (mul_le_mul_of_nonneg_left (hs2.trans hs3) (sq_nonneg (k:ℝ)))
          (pow_pos ha 2) (pow_le_pow_left₀ ha.le hp 2)
      _ = _ := by
        unfold scale
        have hd0 : (0:ℝ) < d := by positivity
        dsimp [l]
        field_simp [show (d:ℝ) ≠ 0 from hd0.ne', hl.ne', Real.pi_ne_zero]
  have hr : 0 ≤ r := div_nonneg (Nat.cast_nonneg k) hl.le
  have hr' : r ≤ 1/4 := by dsimp [r]; exact (div_le_iff₀ hl).2 (by linarith only [hkr])
  have hr2 := pow_le_pow_left₀ hr hr' 2
  have hy : y = (Real.pi^2/2)*r^2 := by dsimp [y,r]; rw [div_pow]; ring
  have hpi : Real.pi^2 ≤ 248/25 := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos, mul_nonneg (show 0 ≤ (3.1416:ℝ)-Real.pi by exact sub_nonneg.mpr Real.pi_lt_d4.le)
      (show 0 ≤ (3.1416:ℝ)+Real.pi by positivity)]
  have hy31 : y ≤ 31/100 := by
    rw [hy]
    have hh := mul_le_mul (show Real.pi^2/2 ≤ 124/25 by linarith) hr2 (by positivity)
      (by norm_num : (0:ℝ) ≤ 124/25)
    linarith
  have hexp := exp_at_small_order y (ht0.trans hty) hy31
  have h63 : (0.63:ℝ) ≤ 2-Real.exp y := by linarith
  have hbr : 1-7*r^2 ≤ 2-Real.exp y := by
    rw [hy] at hexp ⊢
    have hle := mul_le_mul_of_nonneg_right hpi (sq_nonneg r)
    nlinarith only [hexp, hle, sq_nonneg r]
  have hbr2 : (0.5625:ℝ) ≤ 1 - 7*r^2 := by linarith
  have hBr : 1-7*(k:ℝ)^2/l^2 = 1-7*r^2 := by dsimp [r]; rw [div_pow]; ring
  have hAd := rotatedWitness_admissible d k
  change FHKLAdmissible d (rotatedWitness d k) ∧ _ ∧ ‖p‖^k*(2-Real.exp t) ≤ _ ∧
    a^k*(2-Real.exp y) ≤ ‖p‖^k*(2-Real.exp t) ∧
    a^k*(1-7*(k:ℝ)^2/l^2) ≤ a^k*(2-Real.exp y) ∧ _ ∧ _
  refine ⟨hAd, ?_, hv, ?_, ?_, h63, ?_⟩
  · exact (le_abs_self _).trans (le_csSup (KOrder_bdd d k) ⟨_,hAd,rfl⟩)
  · exact mul_le_mul (pow_le_pow_left₀ ha.le hp k)
      (sub_le_sub_left (Real.exp_le_exp.mpr hty) 2) (by linarith only [h63]) (pow_nonneg (norm_nonneg p) k)
  · rw [hBr]; exact mul_le_mul_of_nonneg_left hbr (pow_nonneg ha.le k)
  · rwa [hBr]

end FHKL.MarkovV091
