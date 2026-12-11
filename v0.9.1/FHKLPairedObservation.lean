import FHKLPairedHomogeneous
import FHKLPairedInverse

open Module Polynomial Complex Filter Set
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Paired
open FHKL.MarkovV091.Spectral

private theorem sum_even_odd {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n+1), f i =
      (∑ j ∈ Finset.range (n+1), f (2*j)) + ∑ j ∈ Finset.range n, f (2*j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,
      Finset.sum_range_succ (f := f) (n := (2*n+1)+1),
      Finset.sum_range_succ (f := f) (n := 2*n+1), ih,
      Finset.sum_range_succ (f := fun j => f (2*j)) (n := n+1),
      Finset.sum_range_succ (f := fun j => f (2*j+1)) (n := n)]
    rw [show 2*(n+1) = (2*n+1)+1 by omega]
    abel

private theorem eval_le_two_even {A : ℝ[X]} {d : ℕ} {r : ℝ}
    (hAd : A.natDegree ≤ 2*d) (hneg : 0 ≤ A.eval (-r)) :
    A.eval r ≤ 2 * ∑ j ∈ Finset.range (d+1), A.coeff (2*j)*r^(2*j) := by
  have hp := A.eval_eq_sum_range' (Nat.lt_succ_of_le hAd) r
  have hn := A.eval_eq_sum_range' (Nat.lt_succ_of_le hAd) (-r)
  rw [sum_even_odd] at hp hn
  have he (j : ℕ) : (-r)^(2*j) = r^(2*j) := by rw [pow_mul,pow_mul,neg_sq]
  have ho (j : ℕ) : (-r)^(2*j+1) = -(r^(2*j+1)) := by
    rw [pow_succ,pow_succ,he,mul_neg]
  simp only [he,ho,mul_neg,Finset.sum_neg_distrib] at hn
  linarith

def maximumPaired {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (e : Basis (Fin 2) ℝ E) (s : ℝ) (d : ℕ) (r : ℝ) : ℝ :=
  (Finset.range (d+1)).sup' Finset.nonempty_range_add_one
    (fun j => pairedHomogeneous e s d j * r^(2*j))

/-- The paper's actual finite paired table, before taking the logarithm. -/
theorem paired_finite_factor_sandwich
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Basis (Fin 2) ℝ E) (s : ℝ) {d : ℕ} {r : ℝ} (hr : 0 < r)
    {q : ℂ[X]} {B : ℝ} (hB : 1 ≤ B) (hdq : q.natDegree = d)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hb : ∀ t : ℝ,
      B⁻¹ * ‖e 0+(s+t) • e 1‖^d ≤ ‖q.eval (t:ℂ)‖ ∧
      ‖q.eval (t:ℂ)‖ ≤ ‖e 0+(s+t) • e 1‖^d) :
    ‖q.eval (I*(r:ℂ))‖^2 / (4*((d:ℝ)+1)) ≤ maximumPaired e s d r ∧
      maximumPaired e s d r ≤ B^2 * ‖q.eval (I*(r:ℂ))‖^2 := by
  let W := fun t : ℝ => ‖e 0+(s+t) • e 1‖
  have hW (t : ℝ) : 0 < W t := norm_pos_iff.mpr (planar_slice_ne_zero e (s+t))
  obtain ⟨A,hAd,hA,hval,hcircle,hnorm⟩ := paired_rotated_factor hq
  have hs (j : ℕ) := pairedScalar_sandwich hW hB hr hdq hq hb hA hval hcircle (j := j)
  have hupper (j : ℕ) : pairedHomogeneous e s d j * r^(2*j) ≤ B^2 * A.eval r := by
    rw [pairedHomogeneous_eq_scalar]
    exact (le_div_iff₀ (pow_pos hr _)).mp (hs j).2
  have hlower (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      A.coeff (2*j)*r^(2*j) ≤ 2*maximumPaired e s d r := by
    have hM : pairedHomogeneous e s d j * r^(2*j) ≤ maximumPaired e s d r := by
      unfold maximumPaired
      exact Finset.le_sup' (fun j => pairedHomogeneous e s d j * r^(2*j)) hj
    have h := mul_le_mul_of_nonneg_right (hs j).1 (pow_nonneg hr.le (2*j))
    rw [← pairedHomogeneous_eq_scalar] at h
    calc
      _ ≤ 2 * (pairedHomogeneous e s d j * r^(2*j)) := h.trans_eq (mul_assoc _ _ _)
      _ ≤ _ := by linarith
  have hsum := Finset.sum_le_sum hlower
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
  have hneg : 0 ≤ A.eval (-r) := by rw [hnorm]; positivity
  have hAl := eval_le_two_even (hAd.trans_le (by rw [hdq])) hneg
  have hAu : maximumPaired e s d r ≤ B^2*A.eval r := Finset.sup'_le _ _ (fun j _ => hupper j)
  rw [← hnorm r]
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,hAu⟩
  linarith

/-- Uniform logarithmic estimate with explicit numerical constant. -/
theorem paired_finite_observation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Basis (Fin 2) ℝ E) (s : ℝ) {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    |Real.log (maximumPaired e s d r)/(2*(d:ℝ)) - pairedPressure e s r| ≤
      6*Real.log ((d:ℝ)+1)/(d:ℝ) := by
  obtain ⟨q,B,hdq,hB,hB',hq,hb,_,_⟩ := uniform_coordinate_planar_spectral_factor e s d hd
  have hdp : 0 < d := by omega
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hdp
  have hd₂ : (2:ℝ) ≤ d := by exact_mod_cast hd
  let Q := ‖q.eval (I*(r:ℂ))‖
  let M := maximumPaired e s d r
  have hQ : 0 < Q := norm_pos_iff.mpr (hq _ (by simp [Complex.mul_im,hr.le]))
  obtain ⟨hlo,hhi⟩ := paired_finite_factor_sandwich e s hr hB hdq hq hb
  have hM : 0 < M := (show 0 < Q^2/(4*((d:ℝ)+1)) by positivity).trans_le hlo
  have hlo' := Real.log_le_log (show 0 < Q^2/(4*((d:ℝ)+1)) by positivity) hlo
  have hhi' := Real.log_le_log hM hhi
  have hBp : 0 < B := zero_lt_one.trans_le hB
  rw [Real.log_div (pow_ne_zero _ hQ.ne') (by positivity),Real.log_pow] at hlo'
  rw [Real.log_mul (pow_ne_zero _ hBp.ne') (pow_ne_zero _ hQ.ne'),Real.log_pow,Real.log_pow] at hhi'
  obtain ⟨_,hp₀,hp₁⟩ := FHKL.Completion.spectral_factor_poisson_pressure hdp hB hq
    (show Continuous (fun t : ℝ => planarWeight e (s+t)) by fun_prop)
    (fun t => norm_pos_iff.mpr (planar_slice_ne_zero e (s+t))) hb 0 r hr
  have hu : FHKL.Completion.upperPoint 0 r = I*(r:ℂ) := by
    simp [FHKL.Completion.upperPoint,mul_comm]
  rw [hu] at hp₀ hp₁
  change 0 ≤ pairedPressure e s r - Real.log Q/(d:ℝ) at hp₀
  change pairedPressure e s r - Real.log Q/(d:ℝ) ≤ _ at hp₁
  have hBb : Real.log B ≤ 4*Real.log ((d:ℝ)+1) := by
    have h27 : 27 ≤ ((d:ℝ)+1)^3 := by
      have h3 : (3:ℝ) ≤ (d:ℝ)+1 := by linarith
      calc
        (27:ℝ) = (3:ℝ)^3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h3 3
    have hbin : B ≤ ((d:ℝ)+1)^4 := hB'.trans (by
      have hh := mul_le_mul_of_nonneg_right h27 (show 0 ≤ (d:ℝ)+1 by linarith)
      nlinarith only [hh,hd₂])
    simpa [Real.log_pow] using Real.log_le_log hBp hbin
  have h4b : Real.log (4*((d:ℝ)+1)) ≤ 3*Real.log ((d:ℝ)+1) := by
    have hh : 4*((d:ℝ)+1) ≤ ((d:ℝ)+1)^3 := by
      have hsq : (4:ℝ) ≤ ((d:ℝ)+1)^2 := by nlinarith [sq_nonneg ((d:ℝ)-2)]
      have h := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (d:ℝ)+1 by linarith)
      simpa only [pow_succ] using h
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hh
  have hlD := (div_le_div_iff_of_pos_right (show (0:ℝ) < 2*(d:ℝ) by positivity)).mpr hlo'
  have hhD := (div_le_div_iff_of_pos_right (show (0:ℝ) < 2*(d:ℝ) by positivity)).mpr hhi'
  have hBbD := (div_le_div_iff_of_pos_right hdR).mpr hBb
  have h4bD := (div_le_div_iff_of_pos_right (show (0:ℝ) < 2*(d:ℝ) by positivity)).mpr h4b
  have hnon := div_nonneg (Real.log_nonneg (show (1:ℝ) ≤ (d:ℝ)+1 by linarith)) hdR.le
  have hn (v : ℝ) : (2*v)/(2*(d:ℝ)) = v/(d:ℝ) := by ring
  norm_num only [Nat.cast_ofNat] at hlD hhD
  rw [sub_div,hn] at hlD
  rw [add_div,hn,hn] at hhD
  change Real.log Q/(d:ℝ)-Real.log (4*((d:ℝ)+1))/(2*(d:ℝ)) ≤
    Real.log M/(2*(d:ℝ)) at hlD
  rw [mul_div_assoc] at hBbD
  change |Real.log M/(2*(d:ℝ)) - pairedPressure e s r| ≤ _
  rw [mul_div_assoc]
  apply abs_le.mpr
  constructor
  · rw [show 3*Real.log ((d:ℝ)+1)/(2*(d:ℝ)) =
      (3/2)*(Real.log ((d:ℝ)+1)/(d:ℝ)) by ring] at h4bD
    linarith only [hlD,h4bD,hp₁,hBbD,hnon]
  · linarith only [hhD,hp₀,hBbD,hnon]

/-- Literal supremum version of the finite error inequality. -/
theorem paired_finite_observation_sup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Basis (Fin 2) ℝ E) (s : ℝ) {d : ℕ} (hd : 2 ≤ d) :
    sSup ((fun r : ℝ =>
      |Real.log (maximumPaired e s d r)/(2*(d:ℝ)) - pairedPressure e s r|) '' Ioi 0) ≤
      6*Real.log ((d:ℝ)+1)/(d:ℝ) := by
  apply csSup_le ((show (Ioi (0:ℝ)).Nonempty from nonempty_Ioi).image _)
  rintro v ⟨r,hr,rfl⟩
  exact paired_finite_observation e s hd hr

private theorem paired_error_tendsto :
    Tendsto (fun d : ℕ => 6*Real.log ((d:ℝ)+1)/(d:ℝ)) atTop (𝓝 0) := by
  have hD : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hE := tendsto_atTop_add_const_right _ 1 hD
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hInv := tendsto_inv_atTop_zero.comp hD
  have hR := (tendsto_const_nhds (x := (1:ℝ))).add hInv
  rw [add_zero] at hR
  have h := ((hlog.comp hE).mul hR).const_mul (6:ℝ)
  rw [zero_mul,mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  change 6 * (Real.log ((d:ℝ)+1)/((d:ℝ)+1) * (1+(d:ℝ)⁻¹)) = _
  field_simp [hp.ne']

theorem paired_observation_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Basis (Fin 2) ℝ E) (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun d : ℕ => Real.log (maximumPaired e s d r)/(2*(d:ℝ))) atTop
      (𝓝 (pairedPressure e s r)) := by

  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
    simpa only [Real.norm_eq_abs,abs_abs] using paired_finite_observation e s hd hr) paired_error_tendsto

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Both claims of the manuscript's paired observation theorem: the
uniform relative-scale error and exact reconstruction from the two tables. -/
theorem paper_two_center
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F) :
    (∀ (s : ℝ) (d : ℕ), 2 ≤ d → ∀ r : ℝ, 0 < r →
      |Real.log (maximumPaired e s d r)/(2*(d:ℝ)) - pairedPressure e s r| ≤
        6*Real.log ((d:ℝ)+1)/(d:ℝ)) ∧
    ((∀ d j : ℕ, 2 ≤ d → j ≤ d →
      pairedHomogeneous e 0 d j = pairedHomogeneous f 0 d j) →
    (∀ d j : ℕ, 2 ≤ d → j ≤ d →
      pairedHomogeneous e 1 d j = pairedHomogeneous f 1 d j) →
      ∀ a b : ℝ, ‖a • e 0 + b • e 1‖ = ‖a • f 0 + b • f 1‖) := by
  refine ⟨fun s d hd r hr => paired_finite_observation e s hd hr,?_⟩
  intro h₀ h₁
  have heq (s : ℝ) (h : ∀ d j : ℕ, 2 ≤ d → j ≤ d →
      pairedHomogeneous e s d j = pairedHomogeneous f s d j) (r : ℝ) (hr : 0 < r) :
      pairedPressure e s r = pairedPressure f s r := by
    have hf := paired_observation_tendsto f s hr
    have hg : Tendsto (fun d : ℕ => Real.log (maximumPaired e s d r)/(2*(d:ℝ))) atTop
        (𝓝 (pairedPressure f s r)) := by
      apply hf.congr'
      filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
      have he' : maximumPaired e s d r = maximumPaired f s d r := by
        unfold maximumPaired
        apply Finset.sup'_congr Finset.nonempty_range_add_one rfl
        intro j hj
        rw [h d j hd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      rw [he']
    exact tendsto_nhds_unique (paired_observation_tendsto e s hr) hg
  apply paired_two_center_recovery e f (l₀ := 1) (r₀ := 2) (l₁ := 1) (r₁ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · intro r hr
    exact heq 0 h₀ r (zero_lt_one.trans hr.1)
  · intro r hr
    exact heq 1 h₁ r (zero_lt_one.trans hr.1)

end FHKL.MarkovV091.Paired
