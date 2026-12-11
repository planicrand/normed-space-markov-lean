import FHKLPlanarStable
import FHKLNormUpper
import FHKLPlanarTilt
import FHKLWeightedLimits
import MarkovSublinearSaddle

/-! Finite upper and lower bounds for the actual real directional jets. -/

open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Spectral
open FHKL.MarkovV091.Weighted

/-- The exact coefficient extremum, i.e. the ordinary directional jet divided by k!. -/
def directionalCoefficient (W : ℝ → ℝ) (d k : ℕ) : ℝ :=
  jet (Real.log ∘ W) 0 d k / (k.factorial : ℝ)

private theorem eval_iterate_zero {R : Type*} [CommSemiring R] (p : R[X]) (k : ℕ) :
    ((Polynomial.derivative^[k]) p).eval 0 = (k.factorial : R) * p.coeff k := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self]
  exact nsmul_eq_mul _ _

private theorem complexify_eval_coe (p : ℝ[X]) (t : ℝ) :
    (FHKL.complexify p).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  change (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) t) = _
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rfl

/-- Cauchy's bound using the absolute spectral factor on the real line
and the nonnegative rotated coefficients on the circle. -/
theorem directionalCoefficient_le_factor
    {W : ℝ → ℝ} (hW : ∀ t, 0 < W t)
    {d k : ℕ} {q : ℂ[X]} {A : ℝ[X]} {B r : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) (hd : q.natDegree = d)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hbound : ∀ t : ℝ, B⁻¹ * W t ^ d ≤ ‖q.eval (t : ℂ)‖)
    (hcircle : ∀ z : ℂ, ‖q.eval z‖ ≤ A.eval ‖z‖) :
    directionalCoefficient W d k ≤ B * A.eval r / r^k := by
  have hBp : 0 < B := zero_lt_one.trans_le hB
  unfold directionalCoefficient jet
  rw [div_le_iff₀ (by positivity)]
  apply csSup_le (FHKL.MarkovV091.Weighted.derivativeValues_nonempty (Real.log ∘ W) 0 d k)
  rintro v ⟨p, hp, rfl⟩
  let P := FHKL.complexify p
  have hP : P.natDegree ≤ d := Polynomial.natDegree_map_le.trans hp.1
  have hqd : q.coeff d ≠ 0 := by
    rw [← hd, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => hq 0 (by simp) (by simp [h]))
  have heval (z : ℂ) (hz : 0 ≤ z.im) : ‖P.eval z‖ ≤ B * A.eval ‖z‖ := by
    have hQ := FHKL.Completion.polynomial_quotient_upper_half_plane (C := B) hP hd.le hqd hq ?_ hz
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hq z hz))] at hQ
      exact hQ.trans (mul_le_mul_of_nonneg_left (hcircle z) hBp.le)
    · intro t
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hq (t : ℂ) (by simp)))]
      have ht := hp.2 t
      change |p.eval t| ≤ Real.exp ((d : ℝ) * Real.log (W t)) at ht
      rw [Real.exp_nat_mul, Real.exp_log (hW t)] at ht
      rw [show P.eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) from complexify_eval_coe p t,
        Complex.norm_real, Real.norm_eq_abs]
      have hb := (mul_le_mul_iff_right₀ hBp).mpr (hbound t)
      rw [← mul_assoc, mul_inv_cancel₀ hBp.ne', one_mul] at hb
      exact ht.trans hb
  have hM (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) r) : ‖P.eval z‖ ≤ B * A.eval r := by
    have hnorm : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    rw [← hnorm]
    by_cases h : 0 ≤ z.im
    · exact heval z h
    · have hconj : 0 ≤ (conj z).im := by simp; linarith
      simpa only [P, FHKL.Completion.complexify_eval_conj, Complex.norm_conj] using heval (conj z) hconj
  have hc := FHKL.MarkovV09.norm_iteratedDeriv_le_circle hr P.differentiable hM k
  rw [FHKL.MarkovV091.Weighted.iteratedDeriv_eval_complex] at hc
  have hlink : ‖((Polynomial.derivative^[k]) P).eval 0‖ =
      |(FHKL.polyDeriv k p).eval 0| := by
    dsimp only [P, FHKL.complexify]
    rw [Polynomial.iterate_derivative_map, FHKL.NormMarkov.polyDeriv_eq_iterate]
    change ‖(FHKL.complexify ((Polynomial.derivative^[k]) p)).eval ((0 : ℝ) : ℂ)‖ = _
    rw [complexify_eval_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hlink] at hc
  exact hc.trans_eq (mul_comm _ _)

/-- The spare degree can move a coefficient of a complex factor to the exact
target order, and a unit phase followed by real extraction preserves its size. -/
theorem coefficient_le_directionalCoefficient_of_degree_budget
    {W : ℝ → ℝ} (hW : ∀ t, 1 ≤ W t) (hWt : ∀ t, |t| ≤ W t)
    {q : ℂ[X]} {n d j k : ℕ} (hn : q.natDegree ≤ n) (hj : j ≤ k)
    (hbudget : n + (k - j) ≤ d) (hq : ∀ t : ℝ, ‖q.eval (t : ℂ)‖ ≤ W t ^ n) :
    ‖q.coeff j‖ ≤ directionalCoefficient W d k := by
  let p := q * X^(k-j)
  have hp : p.natDegree ≤ d := by
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hn (by simp))).trans hbudget
  have hpb (t : ℝ) : ‖p.eval (t : ℂ)‖ ≤ Real.exp ((d : ℝ) * (Real.log ∘ W) t) := by
    change _ ≤ Real.exp ((d : ℝ) * Real.log (W t))
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le (hW t))]
    rw [show p.eval (t : ℂ) = q.eval (t : ℂ) * (t : ℂ)^(k-j) by simp [p],
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ W t ^ n * W t ^ (k-j) :=
        mul_le_mul (hq t) (pow_le_pow_left₀ (abs_nonneg _) (hWt t) _)
          (by positivity) (pow_nonneg (zero_le_one.trans (hW t)) _)
      _ = W t ^ (n + (k-j)) := (pow_add _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (hW t) hbudget
  have h := complex_ordinary_jet_le_real_weighted_jet (Real.log ∘ W) 0 d k p hp hpb
  have hck : p.coeff k = q.coeff j := by
    have he : j + (k-j) = k := Nat.add_sub_of_le hj
    rw [← he]
    change (q * X^(k-j)).coeff (j + (k-j)) = _
    exact Polynomial.coeff_mul_X_pow q (k-j) j
  rw [show ((0 : ℝ) : ℂ) = 0 from Complex.ofReal_zero, eval_iterate_zero, hck,
    norm_mul, Complex.norm_natCast, mul_comm] at h
  exact (le_div_iff₀ (by positivity)).mpr h

/-- Rotation of a factor preserves the magnitudes of its coefficients. -/
theorem rotated_coeff_eq {q : ℂ[X]} {A : ℝ[X]}
    (he : ∀ z : ℂ, (A.map Complex.ofRealHom).eval z = q.eval (I*z))
    (j : ℕ) : |A.coeff j| = ‖q.coeff j‖ := by
  have hh : A.map Complex.ofRealHom = q.comp (C I * X) := by
    apply Polynomial.funext
    intro z
    simpa [Polynomial.eval_comp] using he z
  have hc := congrArg (fun p : ℂ[X] => p.coeff j) hh
  change (A.map Complex.ofRealHom).coeff j = (q.comp (C I * X)).coeff j at hc
  rw [Polynomial.coeff_map, Polynomial.comp_C_mul_X_coeff] at hc
  change (A.coeff j : ℂ) = q.coeff j * I^j at hc
  simpa [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow] using congrArg norm hc

/-- For the true extremum of the degree-d directional jet, a degree-n stable
factor supplies the lower bound at a radius whose tilted mean is centered
in the available degree budget. -/
theorem directionalCoefficient_ge_window
    {W : ℝ → ℝ} (hW : ∀ t, 1 ≤ W t) (hWt : ∀ t, |t| ≤ W t)
    {q : ℂ[X]} {A : ℝ[X]} {n m k : ℕ} (hdq : q.natDegree = n) (hdA : A.natDegree = n)
    (hA0 : 0 < A.eval 0)
    (hre : ∀ z : ℂ, (A.map Complex.ofRealHom).eval z = q.eval (I*z))
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hqb : ∀ t : ℝ, ‖q.eval (t : ℂ)‖ ≤ W t ^ n)
    (hm : 0 < m) (hmk : m ≤ k) (hk : k ≤ n)
    (hwidth : 32 * (n:ℝ) ≤ (m:ℝ)^2) :
    ∃ (r : ℝ) (j : ℕ), 0 < r ∧ k-m ≤ j ∧ j ≤ k ∧
      tiltedMean A r = (k:ℝ) - (m:ℝ)/2 ∧
      A.eval r / (2 * ((m:ℝ)+1)) ≤ directionalCoefficient W (n+m) k * r^j := by
  have hAz (z : ℂ) (hz : 0 ≤ z.re) : (A.map Complex.ofRealHom).eval z ≠ 0 := by
    rw [hre]
    exact hq _ (by simpa [Complex.mul_im] using hz)
  have hAp := real_stable_coefficients_positive hA0 hAz
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmkR : (m : ℝ) ≤ k := by exact_mod_cast hmk
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk
  obtain ⟨r, hr, hmean⟩ := exists_positive_radius_tiltedMean hAp
    (show 0 < (k:ℝ) - (m:ℝ)/2 by linarith)
    (show (k:ℝ) - (m:ℝ)/2 < A.natDegree by rw [hdA]; linarith)
  have hv := stable_tiltedVariance_le hA0 hAz hr.le
  rw [hdA] at hv
  obtain ⟨j, hjm, hj, hjmass⟩ := tilted_exists_in_degree_window hAp hr hm hmk
    (hdA.symm ▸ hk) hmean (hv.trans (by linarith))
  have hb := coefficient_le_directionalCoefficient_of_degree_budget hW hWt hdq.le hj
    (show n + (k-j) ≤ n+m by omega) hqb
  have ha : 0 < A.coeff j := hAp j (by rw [hdA]; exact hj.trans hk)
  rw [← rotated_coeff_eq hre j, abs_of_pos ha] at hb
  exact ⟨r, j, hr, hjm, hj, hmean, hjmass.trans
    (mul_le_mul_of_nonneg_right hb (pow_nonneg hr.le _))⟩

/-- The directional upper bound of the spectrum theorem, with explicit finite
degree loss and the actual logarithmic Poisson pressure for a plane norm. -/
theorem planar_directionalCoefficient_upper
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (x y : E) (hy : y ≠ 0)
    (hxy : ∀ t : ℝ, x + t • y ≠ 0)
    (hWsym : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    {d : ℕ} (hd : 2 ≤ d) (k : ℕ) (u : ℝ) :
    directionalCoefficient (fun t : ℝ => ‖x + t • y‖) d k ≤
      20 * (d:ℝ) * Real.exp ((d:ℝ) * sechPressure (fun t : ℝ => ‖x + t • y‖) u - (k:ℝ)*u) := by
  let W : ℝ → ℝ := fun t => ‖x + t • y‖
  have hW : ∀ t, 0 < W t := fun t => norm_pos_iff.mpr (hxy t)
  have hWc : Continuous W := by dsimp [W]; fun_prop
  obtain ⟨q, B, hqd, hB, hB', hqz, hqb, hqS, _⟩ :=
    uniform_planar_spectral_factor hdim x y hy hxy d hd
  obtain ⟨h0, hs⟩ := hqS hWsym
  obtain ⟨A, hAd, hAc, hAe, hAr⟩ := rotated_spectral_factor_positive hqz h0.1 hs
  let r := Real.exp u
  have hr : 0 < r := Real.exp_pos u
  have hdir := directionalCoefficient_le_factor (A := A) (k := k) hW hB hr hqd hqz
    (fun t => (hqb t).1) hAr
  have hA : 0 < A.eval r := eval_pos_of_coefficients hAc hr.le
  have hrq : ‖q.eval ((r:ℂ)*I)‖ = A.eval r := by
    rw [mul_comm, ← hAe, Polynomial.eval_map]
    change ‖A.eval₂ Complex.ofRealHom (Complex.ofRealHom r)‖ = A.eval r
    rw [Polynomial.eval₂_at_apply]
    change ‖((A.eval r : ℝ) : ℂ)‖ = A.eval r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  have hn : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have ⟨_, hp, _⟩ := spectral_factor_sech_pressure (by omega : 0 < d) hB hqz hWc hW
    hWsym hqb u
  change 0 ≤ sechPressure W u - Real.log ‖q.eval ((r:ℂ)*I)‖ / (d:ℝ) at hp
  rw [hrq, sub_nonneg, div_le_iff₀ hn] at hp
  have hAupper : A.eval r ≤ Real.exp ((d:ℝ) * sechPressure W u) :=
    (Real.log_le_iff_le_exp hA).mp (hp.trans_eq (mul_comm _ _))
  calc
    _ ≤ B * A.eval r / r^k := hdir
    _ ≤ (20 * (d:ℝ)) * Real.exp ((d:ℝ) * sechPressure W u) / r^k := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul hB' hAupper hA.le (by positivity)
    _ = _ := by
      rw [show r ^ k = Real.exp ((k:ℝ)*u) by exact (Real.exp_nat_mul u k).symm,
        mul_div_assoc, ← Real.exp_sub]

end FHKL.MarkovV091.Spectral
