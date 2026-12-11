import FHKLScalarOrderLower
import FHKLHarrisOrderUpper
import FHKLWeightedCollisions
import FHKLCompletionPhase
import FHKLCompletionRootLimit

open Polynomial Finset Set FHKL
open scoped Nat BigOperators
noncomputable section
set_option maxHeartbeats 1100000
namespace FHKL.MarkovV091

def witnessChi (d j : ℕ) : ℝ := Real.cot (RootWitness.angle d j)

def harrisWitness (d k : ℕ) : ℝ[X] := reverse d (phaseWitness d k)

def harrisRootProduct (d : ℕ) : ℂ[X] :=
  ∏ j ∈ Finset.Icc 1 d, (1 + C (Complex.I * (witnessChi d j:ℂ)) * X)

private theorem Q_eval_shift (d : ℕ) (z : ℂ) :
    (RootWitness.Q d).eval (1+z) = ∏ j ∈ Finset.Icc 1 d, (1+witnessCoeff d j*z) := by
  have hp : Polynomial.taylor 1 (RootWitness.Q d) =
      ∏ j ∈ Finset.Icc 1 d, (1 + C (witnessCoeff d j) * X) := by
    ext k
    rw [witness_taylor_coeff, FHKL.MarkovV09.coeff_prod_one_add_C_mul_X]
  have hh := congrArg (Polynomial.eval z) hp
  rw [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, add_comm z 1, Polynomial.eval_prod] at hh
  exact hh.trans (prod_congr rfl fun j _ => by simp)

private theorem root_coeff_complex {d j : ℕ} (hj : j ∈ Finset.Icc 1 d) :
    2 * witnessCoeff d j = 1 + Complex.I*(witnessChi d j : ℂ) := by
  obtain ⟨hre,him,_⟩ := witnessCoeff_data hj
  apply Complex.ext
  · simp [Complex.mul_re,hre]
  · have hr2 : (2:ℂ).re = 2 := by norm_num
    have hi2 : (2:ℂ).im = 0 := by norm_num
    simp only [Complex.mul_im,hr2,hi2,zero_mul,add_zero,
      Complex.add_im,Complex.one_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,one_mul,zero_add]
    rw [him]
    unfold witnessChi
    ring

theorem harrisWitness_admissible (d k : ℕ) : HarrisAdmissible d (harrisWitness d k) :=
  reverse_admissible d _
    ((Completion.phase_witness_limit_proved Completion.root_local_limit_proved k).1 d)

theorem harrisWitness_product (d k : ℕ) :
    harrisWitness d k =
      RootWitness.imPoly (C (Complex.I*(Complex.I⁻¹)^k)*harrisRootProduct d) := by
  let P := phaseWitness d k
  let Q := RootWitness.imPoly (C (Complex.I*(Complex.I⁻¹)^k)*harrisRootProduct d)
  have hp := (Completion.phase_witness_limit_proved Completion.root_local_limit_proved k).1 d
  have hclosed : IsClosed {t : ℝ | (harrisWitness d k).eval t = Q.eval t} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  apply Polynomial.funext
  intro t
  have hsub : ({1}:Set ℝ)ᶜ ⊆ {t : ℝ | (harrisWitness d k).eval t = Q.eval t} := by
    intro x hx
    have hx' : 1-x ≠ 0 := sub_ne_zero.mpr (by simpa using Ne.symm (show x ≠ 1 from hx))
    have hV : (1-X : ℝ[X]).eval x ≠ 0 := by simpa using hx'
    change (reverse d P).eval x = Q.eval x
    rw [reverse, projective_eval d P _ _ x hp.1 hV]
    simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X]
    unfold P phaseWitness Q
    rw [RootWitness.imPoly_eval, RootWitness.imPoly_eval]
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one]
    let z : ℂ := (x:ℂ)
    have hv : (1-z:ℂ) ≠ 0 := by dsimp [z]; exact_mod_cast hx'
    rw [show (1+z)/(1-z) = 1+2*z/(1-z) by field_simp [hv]; ring, Q_eval_shift]
    have hprod : (1-z)^d*(∏ j ∈ Finset.Icc 1 d, (1+witnessCoeff d j*(2*z/(1-z)))) =
        (harrisRootProduct d).eval z := by
      unfold harrisRootProduct
      simp only [Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_one,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      have hs : (1-z)^d = ∏ _j ∈ Finset.Icc 1 d, (1-z) := by simp [Nat.card_Icc]
      rw [hs, ← prod_mul_distrib]
      apply prod_congr rfl
      intro j hj
      have h := root_coeff_complex hj
      field_simp [hv]
      linear_combination z*h
    have hreal (q : ℂ) : ((1-x)^d:ℝ)*q.im = (((1-z)^d:ℂ)*q).im := by
      rw [show (1-z)^d = (((1-x)^d:ℝ):ℂ) by push_cast; rfl]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    rw [hreal, mul_left_comm, hprod]
  have hc := closure_minimal hsub hclosed
  rw [(dense_compl_singleton (1:ℝ)).closure_eq] at hc
  exact hc (mem_univ t)

theorem harrisWitness_jet (d k : ℕ) :
    (polyDeriv k (harrisWitness d k)).eval 0 = (k.factorial:ℝ)*
      ∑ t ∈ (Finset.Icc 1 d).powersetCard k, ∏ j ∈ t, witnessChi d j := by
  rw [harrisWitness_product]
  let q := C (Complex.I*(Complex.I⁻¹)^k)*harrisRootProduct d
  change (polyDeriv k (RootWitness.imPoly q)).eval 0 = _
  have hiter (p : ℂ[X]) (n : ℕ) :
      (Polynomial.derivative^[n]) (RootWitness.imPoly p) =
        RootWitness.imPoly ((Polynomial.derivative^[n]) p) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,RootWitness.imPoly_derivative]
  rw [NormMarkov.polyDeriv_eq_iterate, hiter, RootWitness.imPoly_eval, Complex.ofReal_zero]
  have hfac (p : ℂ[X]) :
      ((Polynomial.derivative^[k]) p).eval 0 = (k.factorial:ℂ)*p.coeff k := by
    have h0 := congrFun (Polynomial.factorial_smul_hasseDeriv (R:=ℂ) k) p
    conv_rhs => rw [← Polynomial.taylor_zero p, Polynomial.taylor_coeff]
    rw [← h0]
    simp [nsmul_eq_mul]
  rw [hfac, show q.coeff k = (Complex.I*(Complex.I⁻¹)^k)*(harrisRootProduct d).coeff k by
    simp only [q,Polynomial.coeff_C_mul], harrisRootProduct, FHKL.MarkovV09.coeff_prod_one_add_C_mul_X]
  have hsum :
      (∑ t ∈ (Finset.Icc 1 d).powersetCard k, ∏ j ∈ t, Complex.I * (witnessChi d j:ℂ)) =
        Complex.I^k * ((∑ t ∈ (Finset.Icc 1 d).powersetCard k, ∏ j ∈ t, witnessChi d j : ℝ):ℂ) := by
    rw [Complex.ofReal_sum, mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp ht).2, Complex.ofReal_prod]
  rw [hsum, show ∀ a b : ℂ, a*(Complex.I*(Complex.I⁻¹)^k*(Complex.I^k*b)) =
      Complex.I*(a*((Complex.I⁻¹)^k*Complex.I^k)*b) by intros; ring,
      ← mul_pow, inv_mul_cancel₀ Complex.I_ne_zero, one_pow, mul_one]
  change (Complex.I * (((k.factorial:ℝ):ℂ) *
    ((∑ t ∈ (Finset.Icc 1 d).powersetCard k, ∏ j ∈ t, witnessChi d j : ℝ):ℂ))).im = _
  rw [← Complex.ofReal_mul]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]


private theorem chi_nonneg {d j : ℕ} (hj : j ∈ Finset.Icc 1 d) : 0 ≤ witnessChi d j := by
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have hjd : (j:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hj).2
  have hθ : 0 < RootWitness.angle d j := by unfold RootWitness.angle; positivity
  have hθ' : RootWitness.angle d j ≤ Real.pi/2 := by
    unfold RootWitness.angle
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hjd Real.pi_pos.le, Real.pi_pos]
  unfold witnessChi
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hθ'⟩)
    (Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])).le

theorem witnessChi_sum (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, witnessChi d j = 2*(witnessPowerSum d 1).im := by
  unfold witnessPowerSum
  change _ = 2 * Complex.imAddGroupHom (∑ j ∈ Finset.Icc 1 d, witnessCoeff d j^1)
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  change _ = 2*(witnessCoeff d j^1).im
  rw [pow_one,(witnessCoeff_data hj).2.1]
  unfold witnessChi
  ring

theorem witnessChi_sq_sum_bound (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, (witnessChi d j)^2 ≤ (2*(d:ℝ)+1)^2/6 := by
  have hrel : (∑ j ∈ Finset.Icc 1 d, (witnessChi d j)^2) = 4*(witnessSqSum d-(d:ℝ)/4) := by
    unfold witnessSqSum
    have hpoint (j : ℕ) (hj : j ∈ Finset.Icc 1 d) :
        ‖witnessCoeff d j‖^2 = (1+(witnessChi d j)^2)/4 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,(witnessCoeff_data hj).1,
        (witnessCoeff_data hj).2.1]
      unfold witnessChi
      ring
    rw [sum_congr rfl hpoint, ← sum_div, sum_add_distrib, sum_const,Nat.card_Icc]
    simp
    ring
  rw [hrel]
  linarith only [witnessSqSum_bound d]

/-- The literal lower half of the finite Harris theorem. -/
theorem MOrder_uniform_lower (d k : ℕ) (hd : 2 ≤ d) (_hk : 1 ≤ k) :
    (polyDeriv k (harrisWitness d k)).eval 0 ≤ MOrder d k ∧
    (polyDeriv k (harrisWitness d k)).eval 0 =
      (k.factorial:ℝ)*∑ t ∈ (Finset.Icc 1 d).powersetCard k, ∏ j ∈ t, witnessChi d j ∧
    (2*scale d/Real.pi)^k*(1-1.3*(k:ℝ)^2/Real.log (d:ℝ)^2) ≤
      (polyDeriv k (harrisWitness d k)).eval 0 := by
  have hj := harrisWitness_jet d k
  refine ⟨(le_abs_self _).trans (le_csSup (MOrder_bdd d k) ⟨_,harrisWitness_admissible d k,rfl⟩),
    hj,?_⟩
  let Q := ∑ j ∈ Finset.Icc 1 d, witnessChi d j
  let T := ∑ j ∈ Finset.Icc 1 d, (witnessChi d j)^2
  let A := 2*scale d/Real.pi
  let l := Real.log (d:ℝ)
  let b := (1.3:ℝ)*(k:ℝ)^2/l^2
  have hl : 0 < l := Real.log_pos (by exact_mod_cast (show 1<d by omega))
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 < A := by unfold A; exact div_pos (mul_pos (by norm_num) (scale_pos hd)) Real.pi_pos
  have hAQ : A ≤ Q := by
    dsimp only [Q]
    rw [witnessChi_sum]
    have hh := mul_le_mul_of_nonneg_left ((paper_explicit_witness_data d hd).2.2.1)
      (by norm_num : (0:ℝ) ≤ 2)
    convert hh using 1; unfold A; ring
  have hQ := hA.trans_le hAQ
  have hT : 0 ≤ T := sum_nonneg fun _ _ => sq_nonneg _
  have hcollision := FHKL.MarkovV09.weighted_collision_lower (Finset.Icc 1 d) (witnessChi d) k
    (fun _ h => chi_nonneg h) hQ
  change Q^k*(1-(k:ℝ)*((k:ℝ)-1)/2*T/Q^2) ≤ _ at hcollision
  have hratio : (k:ℝ)*((k:ℝ)-1)/2*T/Q^2 ≤ b := by
    have hT' := witnessChi_sq_sum_bound d
    have hDT : T ≤ (5*(d:ℝ)/2)^2/6 := by
      exact hT'.trans (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [hdR]) 2) (by norm_num))
    have hh' : (k:ℝ)*((k:ℝ)-1)/2 ≤ (k:ℝ)^2/2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    have hnum := (mul_le_mul_of_nonneg_right hh' hT).trans
      (mul_le_mul_of_nonneg_left hDT (div_nonneg (sq_nonneg (k:ℝ)) (by norm_num)))
    have hrat := div_le_div₀ (by positivity) hnum (pow_pos hA 2) (pow_le_pow_left₀ hA.le hAQ 2)
    have heq : ((k:ℝ)^2/2 * ((5*(d:ℝ)/2)^2/6))/A^2 =
        (25*Real.pi^2/192)*(k:ℝ)^2/l^2 := by
      dsimp [A, scale, l]
      have hd0 : (0:ℝ) < d := by linarith only [hdR]
      field_simp [hd0.ne',hl.ne',Real.pi_ne_zero]; ring
    rw [heq] at hrat
    have hpi : Real.pi^2 ≤ (3.1416:ℝ)^2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le _
    refine hrat.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg (k:ℝ))) (sq_nonneg l))
    linarith only [hpi]
  change A^k*(1-b) ≤ _
  by_cases hb : 0 ≤ 1-b
  · rw [hj]
    exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA.le hAQ k) hb).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hratio 1) (pow_nonneg hQ.le k))).trans hcollision
  · rw [hj]
    apply (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hA.le k) (le_of_not_ge hb)).trans
    exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun t ht =>
      prod_nonneg fun j hj => chi_nonneg ((mem_powersetCard.mp ht).1 hj))

end FHKL.MarkovV091
