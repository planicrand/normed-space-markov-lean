import FHKLAnalytic

open Polynomial Filter
open scoped Topology ComplexConjugate BigOperators
noncomputable section
namespace FHKL.Completion

private theorem eval_conj_poly (q : ℂ[X]) (z : ℂ) :
    (q.map (starRingEnd ℂ)).eval z = conj (q.eval (conj z)) := by
  rw [Polynomial.eval_map]
  simpa only [Complex.conj_conj] using (Polynomial.eval₂_at_apply (p := q) (starRingEnd ℂ) (conj z))

private theorem eval_complexify_im (q : ℂ[X]) (z : ℂ) :
    (complexify (RootWitness.imPoly q)).eval z =
    (q.eval z - conj (q.eval (conj z))) / (2 * Complex.I) := by
  have h : complexify (RootWitness.imPoly q) =
      (q - q.map (starRingEnd ℂ)) * C ((2 * Complex.I)⁻¹) := by
    ext n
    simp only [complexify, coeff_map, RootWitness.imPoly_coeff, coeff_mul_C, coeff_sub]
    change (((q.coeff n).im : ℝ) : ℂ) =
      (q.coeff n - conj (q.coeff n)) * (2 * Complex.I)⁻¹
    rw [Complex.im_eq_sub_conj, div_eq_mul_inv]
  rw [h, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    eval_conj_poly, div_eq_mul_inv]

private theorem phase_admissible (d k : ℕ) : FHKLAdmissible d (phaseWitness d k) := by
  constructor
  · unfold phaseWitness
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
    rw [phaseWitness, RootWitness.imPoly_eval, Polynomial.eval_mul, Polynomial.eval_C]
    refine (Complex.abs_im_le_norm _).trans ?_
    simpa [norm_mul, norm_pow] using le_of_sq_le_sq h (by positivity)

private theorem scaled_phase_formula (d k : ℕ) (w : ℂ) :
    scaled 1 d (phaseWitness d k) w =
      (Complex.I * (Complex.I⁻¹)^k * (RootWitness.Q d).eval (1 + (epsScale d : ℂ)*w) -
       conj (Complex.I * (Complex.I⁻¹)^k *
        (RootWitness.Q d).eval (1 + (epsScale d : ℂ)*conj w))) / (2*Complex.I) := by
  simp [scaled, phaseWitness, eval_complexify_im, Polynomial.eval_mul, Polynomial.eval_C]

private theorem exp_i_phase (k : ℕ) :
    (Complex.I⁻¹)^k = Complex.exp (-((k:ℂ) * Real.pi / 2) * Complex.I) := by
  rw [show -((k:ℂ) * Real.pi / 2) * Complex.I =
      (k:ℂ) * (-(Real.pi:ℂ)/2 * Complex.I) by ring, Complex.exp_nat_mul,
    Complex.exp_neg_pi_div_two_mul_I, Complex.inv_I]

private theorem phase_limit_formula (k : ℕ) (w : ℂ) :
    phaseLimit (1/Real.pi) k w =
      (Complex.I * (Complex.I⁻¹)^k * Complex.exp (Complex.I*w/(Real.pi:ℂ)) -
       conj (Complex.I * (Complex.I⁻¹)^k *
         Complex.exp (Complex.I*(conj w)/(Real.pi:ℂ)))) / (2*Complex.I) := by
  let z : ℂ := ((1 / Real.pi : ℝ) : ℂ) * w - (k:ℂ) * Real.pi / 2
  have hx (w' : ℂ) :
      Complex.I * (Complex.I⁻¹)^k * Complex.exp (Complex.I*w'/(Real.pi:ℂ)) =
        Complex.I * Complex.exp ((((1 / Real.pi : ℝ) : ℂ) * w' -
          (k:ℂ) * Real.pi / 2) * Complex.I) := by
    rw [exp_i_phase, mul_assoc, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have hconj :
    conj (Complex.I * (Complex.I⁻¹)^k * Complex.exp (Complex.I*conj w/(Real.pi:ℂ))) =
      -Complex.I * Complex.exp (-z*Complex.I) := by
    rw [hx, map_mul, ← Complex.exp_conj]
    simp [z, map_ofNat]
    congr 2
    ring
  rw [hx, hconj]
  change Complex.cos z = _
  have hi : (2 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply (eq_div_iff hi).2
  calc
    _ = Complex.I * (2 * Complex.cos z) := by ring
    _ = _ := by rw [Complex.two_cos]; ring

theorem phase_witness_limit_proved : PhaseWitnessLimit := by
  intro h k
  refine ⟨fun d => phase_admissible d k, ?_⟩
  intro R hR ε hε
  obtain ⟨N,hN⟩ := h R hR ε hε
  refine ⟨N,?_⟩
  intro d hd w hw
  have h₁ := hN d hd w hw
  have hc : ‖conj w‖ ≤ R := by simpa using hw
  have h₂ := hN d hd (conj w) hc
  change ‖scaled 1 d (phaseWitness d k) w - phaseLimit (1/Real.pi) k w‖ < ε
  rw [scaled_phase_formula, phase_limit_formula, ← sub_div]
  let c : ℂ := Complex.I * (Complex.I⁻¹)^k
  let X := (RootWitness.Q d).eval (1+(epsScale d:ℂ)*w) - Complex.exp (Complex.I*w/(Real.pi:ℂ))
  let Y := (RootWitness.Q d).eval (1+(epsScale d:ℂ)*conj w) -
    Complex.exp (Complex.I*conj w/(Real.pi:ℂ))
  have he :
      (c * (RootWitness.Q d).eval (1+(epsScale d:ℂ)*w) -
       conj (c * (RootWitness.Q d).eval (1+(epsScale d:ℂ)*conj w))) -
      (c * Complex.exp (Complex.I*w/(Real.pi:ℂ)) -
       conj (c * Complex.exp (Complex.I*conj w/(Real.pi:ℂ)))) = c * X - conj (c * Y) := by
    dsimp [X,Y]
    rw [mul_sub, mul_sub, map_sub]
    ring
  rw [he,norm_div]
  have hden : ‖(2:ℂ)*Complex.I‖ = 2 := by norm_num [norm_mul]
  rw [hden]
  have hcn : ‖c‖ = 1 := by simp [c,norm_pow]
  apply (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
  calc
    _ ≤ ‖c*X‖ + ‖conj (c*Y)‖ := norm_sub_le _ _
    _ = ‖X‖ + ‖Y‖ := by simp [hcn]
    _ < _ := by dsimp [X,Y]; linarith only [h₁,h₂]

end FHKL.Completion
