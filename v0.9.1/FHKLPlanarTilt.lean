import FHKLPlanarStable

/-! Finite coefficient distributions, moments, and the tilted window estimate. -/

open Polynomial Finset Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

private def euler (p : ℝ[X]) : ℝ[X] := X * p.derivative

private theorem euler_coeff (p : ℝ[X]) (j : ℕ) :
    (euler p).coeff j = (j : ℝ) * p.coeff j := by
  cases j with
  | zero => simp [euler]
  | succ j => rw [euler, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm, Nat.cast_succ]

private theorem euler_degree (p : ℝ[X]) : (euler p).natDegree ≤ p.natDegree := by
  by_contra! h
  have hd := Polynomial.coeff_eq_zero_of_natDegree_lt h
  have hz : euler p = 0 := by
    apply Polynomial.leadingCoeff_eq_zero.mp
    rw [← Polynomial.coeff_natDegree, euler_coeff, hd, mul_zero]
  simp [hz] at h

private theorem euler_eval (p : ℝ[X]) (r : ℝ) :
    (euler p).eval r = r * p.derivative.eval r := by simp [euler, Polynomial.eval_mul]

private theorem euler_euler_eval (p : ℝ[X]) (r : ℝ) :
    (euler (euler p)).eval r =
      r^2 * p.derivative.derivative.eval r + r * p.derivative.eval r := by
  rw [euler_eval, euler, Polynomial.derivative_mul]
  simp [Polynomial.eval_mul]
  ring

/-- Unnormalized mass of the coefficient at a given radius. -/
def tiltedMass (p : ℝ[X]) (r : ℝ) (j : ℕ) : ℝ := p.coeff j * r^j

private theorem coeff_nonneg {p : ℝ[X]} (h : StrictlyPositiveCoefficients p) (j : ℕ) :
    0 ≤ p.coeff j := by
  by_cases hj : j ≤ p.natDegree
  · exact (h j hj).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hj)]

private theorem mass_nonneg {p : ℝ[X]} (h : StrictlyPositiveCoefficients p) {r : ℝ}
    (hr : 0 ≤ r) (j : ℕ) : 0 ≤ tiltedMass p r j :=
  mul_nonneg (coeff_nonneg h j) (pow_nonneg hr _)

theorem eval_pos_of_coefficients {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p) {r : ℝ}
    (hr : 0 ≤ r) : 0 < p.eval r := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_pos' (fun j _ => mass_nonneg hp hr j)
    ⟨0, by simp, by simpa using hp 0 (Nat.zero_le _)⟩

theorem tilted_sum_mass (p : ℝ[X]) (r : ℝ) :
    ∑ j ∈ Finset.range (p.natDegree + 1), tiltedMass p r j = p.eval r :=
  (Polynomial.eval_eq_sum_range r).symm

theorem tilted_sum_first (p : ℝ[X]) (r : ℝ) :
    ∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ) * tiltedMass p r j =
      r * p.derivative.eval r := by
  rw [← euler_eval, Polynomial.eval_eq_sum_range' ((euler_degree p).trans_lt (Nat.lt_succ_self _))]
  simp only [euler_coeff, tiltedMass, mul_assoc]

theorem tilted_sum_second (p : ℝ[X]) (r : ℝ) :
    ∑ j ∈ Finset.range (p.natDegree + 1), (j : ℝ)^2 * tiltedMass p r j =
      r^2 * p.derivative.derivative.eval r + r * p.derivative.eval r := by
  rw [← euler_euler_eval, Polynomial.eval_eq_sum_range'
    (((euler_degree (euler p)).trans (euler_degree p)).trans_lt (Nat.lt_succ_self _))]
  simp only [euler_coeff, tiltedMass, pow_two, mul_assoc]

theorem tilted_sum_centered (p : ℝ[X]) (r : ℝ) (h : p.eval r ≠ 0) :
    ∑ j ∈ Finset.range (p.natDegree + 1), ((j : ℝ) - tiltedMean p r)^2 * tiltedMass p r j =
      p.eval r * tiltedVariance p r := by
  let m := tiltedMean p r
  have he : (fun j : ℕ => ((j : ℝ) - m)^2 * tiltedMass p r j) =
      fun j : ℕ => (j : ℝ)^2 * tiltedMass p r j -
        (2*m)*((j : ℝ)*tiltedMass p r j) + m^2 * tiltedMass p r j := by
    funext j
    ring
  change (∑ j ∈ Finset.range (p.natDegree + 1), ((j : ℝ) - m)^2 * tiltedMass p r j) = _
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    tilted_sum_second, tilted_sum_first, tilted_sum_mass]
  dsimp only [m, tiltedMean, tiltedVariance]
  field_simp
  ring

theorem tiltedVariance_nonneg {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p) {r : ℝ}
    (hr : 0 ≤ r) : 0 ≤ tiltedVariance p r := by
  have h := eval_pos_of_coefficients hp hr
  have hn := Finset.sum_nonneg
    (s := Finset.range (p.natDegree + 1)) (fun j _ =>
      mul_nonneg (sq_nonneg ((j:ℝ)-tiltedMean p r)) (mass_nonneg hp hr j))
  rw [tilted_sum_centered p r h.ne'] at hn
  exact nonneg_of_mul_nonneg_right hn h

theorem tiltedVariance_le_degree_sq {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p) {r : ℝ}
    (hr : 0 ≤ r) : tiltedVariance p r ≤ (p.natDegree : ℝ)^2 := by
  have h := eval_pos_of_coefficients hp hr
  have he : (∑ j ∈ Finset.range (p.natDegree + 1), (j:ℝ)^2 * tiltedMass p r j) ≤
      (p.natDegree : ℝ)^2 * p.eval r := by
    rw [← tilted_sum_mass p r, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) _) (mass_nonneg hp hr j)
  rw [tilted_sum_second] at he
  unfold tiltedVariance
  exact (sub_le_self _ (sq_nonneg _)).trans <| (div_le_iff₀ h).mpr (by simpa [mul_comm] using he)

private theorem tiltedVariance_const (a r : ℝ) : tiltedVariance (C a) r = 0 := by
  simp [tiltedVariance, tiltedMean]

private theorem product_positive_variance_le (s : Multiset ℝ[X]) {r : ℝ} (hr : 0 ≤ r)
    (hs : ∀ p ∈ s, StrictlyPositiveCoefficients p ∧ 1 ≤ p.natDegree ∧ p.natDegree ≤ 2) :
    0 < s.prod.eval r ∧ tiltedVariance s.prod r ≤ 4 * (s.prod.natDegree : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp [tiltedVariance, tiltedMean]
  | cons p s ih =>
    obtain ⟨hp, hd0, hd2⟩ := hs p (Multiset.mem_cons_self _ _)
    obtain ⟨hyp, hvar⟩ := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    have hp' := eval_pos_of_coefficients hp hr
    have hp0 : p ≠ 0 := fun h => hp'.ne' (by rw [h, Polynomial.eval_zero])
    have hs0 : s.prod ≠ 0 := fun h => hyp.ne' (by rw [h, Polynomial.eval_zero])
    rw [Multiset.prod_cons, Polynomial.natDegree_mul hp0 hs0,
      tiltedVariance_mul hp'.ne' hyp.ne', Polynomial.eval_mul]
    refine ⟨mul_pos hp' hyp, ?_⟩
    have ht := tiltedVariance_le_degree_sq hp hr
    have hpd : 1 ≤ (p.natDegree : ℝ) := by exact_mod_cast hd0
    have hpd' : (p.natDegree : ℝ) ≤ 2 := by exact_mod_cast hd2
    push_cast
    nlinarith only [ht, hpd, hpd', hvar, mul_nonneg
      (show 0 ≤ (p.natDegree : ℝ) by positivity) (show 0 ≤ 2 - (p.natDegree : ℝ) by linarith)]

/-- A positive stable polynomial has tilted coefficient variance at most
four times its degree, uniformly over all radii. -/
theorem stable_tiltedVariance_le {p : ℝ[X]} (h0 : 0 < p.eval 0)
    (hp : ∀ z : ℂ, 0 ≤ z.re → (p.map Complex.ofRealHom).eval z ≠ 0)
    {r : ℝ} (hr : 0 ≤ r) : tiltedVariance p r ≤ 4 * (p.natDegree : ℝ) := by
  obtain ⟨a, b, ha, hb, hpos, hfac⟩ := real_stable_factorization h0 hp
  let s := a.map stableLinearFactor + b.map stableQuadraticFactor
  have hs : ∀ q ∈ s, StrictlyPositiveCoefficients q ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ 2 := by
    intro q hq
    rcases Multiset.mem_add.mp hq with h | h
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨hd, h⟩ := positive_stableLinearFactor (ha z hz).2
      exact ⟨h, hd.ge, hd.le.trans (by norm_num)⟩
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp h
      obtain ⟨hd, h⟩ := positive_stableQuadraticFactor (hb z hz).2
      exact ⟨h, (by norm_num : (1 : ℕ) ≤ 2).trans hd.ge, hd.le⟩
  have he : p = C p.leadingCoeff * s.prod := by simpa [s, Multiset.prod_add] using hfac
  have ⟨heval, hv⟩ := product_positive_variance_le s hr hs
  have hlead : (C p.leadingCoeff).eval r ≠ 0 := by simpa using hpos.ne'
  conv_lhs => rw [he, tiltedVariance_mul hlead heval.ne', tiltedVariance_const, zero_add]
  conv_rhs => rw [he, Polynomial.natDegree_C_mul hpos.ne']
  exact hv

/-- One coefficient in a prescribed mean-centered window carries mass at
least `p(r) / (2 * width)`, provided the window captures half the mass.
The hypothesis uses an explicit lower bound on the distance from the
mean at every index outside the selected set. -/
theorem tilted_exists_large_weight {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (T : Finset ℕ) (hT : T ⊆ Finset.range (p.natDegree + 1))
    (hout : ∀ j ∈ Finset.range (p.natDegree + 1), j ∉ T → ρ ≤ |(j:ℝ) - tiltedMean p r|)
    (hvar : tiltedVariance p r ≤ ρ^2 / 2) :
    ∃ j ∈ T, p.eval r / (2 * (T.card : ℝ)) ≤ tiltedMass p r j := by
  classical
  let S := Finset.range (p.natDegree + 1)
  have hp0 := eval_pos_of_coefficients hp hr.le
  have houtsum : ρ^2 * (∑ j ∈ S \ T, tiltedMass p r j) ≤ p.eval r * tiltedVariance p r := by
    rw [← tilted_sum_centered p r hp0.ne', Finset.mul_sum]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := T))
      (fun j _ _ => mul_nonneg (sq_nonneg _) (mass_nonneg hp hr.le j)))
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_sdiff.mp hj
    apply mul_le_mul_of_nonneg_right _ (mass_nonneg hp hr.le j)
    exact (pow_le_pow_left₀ hρ.le (hout j hj'.1 hj'.2) 2).trans_eq (sq_abs _)
  have hout' : (∑ j ∈ S \ T, tiltedMass p r j) ≤ p.eval r / 2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hρ)).mp
    calc
      _ ≤ p.eval r * tiltedVariance p r := houtsum
      _ ≤ p.eval r * (ρ ^ 2 / 2) := mul_le_mul_of_nonneg_left hvar hp0.le
      _ = _ := by ring
  have hin : p.eval r / 2 ≤ ∑ j ∈ T, tiltedMass p r j := by
    have he := Finset.sum_sdiff hT (f := tiltedMass p r)
    rw [tilted_sum_mass] at he
    change (∑ j ∈ S \ T, tiltedMass p r j) + (∑ j ∈ T, tiltedMass p r j) =
      p.eval r at he
    linarith
  have ht : T.Nonempty := by
    by_contra! h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hin
    linarith
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image T (tiltedMass p r) ht
  refine ⟨j, hj, ?_⟩
  have hc : 0 < (T.card : ℝ) := by exact_mod_cast ht.card_pos
  have hle : (∑ i ∈ T, tiltedMass p r i) ≤ (T.card : ℝ) * tiltedMass p r j := by
    calc
      _ ≤ ∑ i ∈ T, tiltedMass p r j := Finset.sum_le_sum hmax
      _ = _ := by simp
  rw [div_le_iff₀ (by positivity)]
  linarith [hin.trans hle]

theorem tiltedMean_tendsto_degree {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p)
    (hd : 0 < p.natDegree) :
    Tendsto (tiltedMean p) atTop (𝓝 (p.natDegree : ℝ)) := by
  have hpc := hp p.natDegree le_rfl
  have hn : (p.natDegree : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hep : (euler p).coeff p.natDegree ≠ 0 := by
    rw [euler_coeff]
    exact mul_ne_zero hn hpc.ne'
  have hnd : (euler p).natDegree = p.natDegree :=
    le_antisymm (euler_degree p) (Polynomial.le_natDegree_of_ne_zero hep)
  have hdeg : (euler p).degree = p.degree := by
    rw [Polynomial.degree_eq_natDegree (fun h => hep (by simp [h])),
      Polynomial.degree_eq_natDegree (fun h => hpc.ne' (by simp [h])), hnd]
  have h := Polynomial.div_tendsto_leadingCoeff_div_of_degree_eq (euler p) p hdeg
  rw [← Polynomial.coeff_natDegree, hnd, euler_coeff, Polynomial.coeff_natDegree,
    mul_div_cancel_right₀ _ (by simpa only [Polynomial.coeff_natDegree] using hpc.ne')] at h
  simpa [euler_eval, tiltedMean] using h

/-- A positive-coefficient polynomial can be tilted to any interior target mean. -/
theorem exists_positive_radius_tiltedMean {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p)
    {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < (p.natDegree : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ tiltedMean p r = μ := by
  have hnd : 0 < p.natDegree := by exact_mod_cast hμ.trans hμ'
  have ht := tiltedMean_tendsto_degree hp hnd
  obtain ⟨b, hb, hb'⟩ := ((eventually_ge_atTop (1:ℝ)).and (ht.eventually (lt_mem_nhds hμ'))).exists
  have he : tiltedMean p 0 = 0 := by simp [tiltedMean]
  have hc : ContinuousOn (tiltedMean p) (Set.Icc 0 b) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun x hx => (eval_pos_of_coefficients hp hx.1).ne'
  have hm : μ ∈ Set.Icc (tiltedMean p 0) (tiltedMean p b) := ⟨by rw [he]; exact hμ.le, hb'.le⟩
  obtain ⟨r, hr, hrr⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ b) hc hm
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, hrr⟩
  rintro rfl
  rw [he] at hrr
  exact hμ.ne' hrr.symm

/-- Chebyshev on the actual coefficient window at distance m/2 from the target
mean, with the explicit loss 2(m+1). -/
theorem tilted_exists_in_degree_window {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p)
    {r : ℝ} (hr : 0 < r) {m k : ℕ} (hm : 0 < m) (hmk : m ≤ k) (hk : k ≤ p.natDegree)
    (hmean : tiltedMean p r = (k:ℝ) - (m:ℝ) / 2)
    (hvar : tiltedVariance p r ≤ (m:ℝ)^2 / 8) :
    ∃ j : ℕ, k - m ≤ j ∧ j ≤ k ∧
      p.eval r / (2 * ((m:ℝ) + 1)) ≤ tiltedMass p r j := by
  let T := Finset.Icc (k-m) k
  have hT : T ⊆ Finset.range (p.natDegree + 1) := by
    intro j hj
    exact Finset.mem_range.mpr ((Finset.mem_Icc.mp hj).2.trans_lt (Nat.lt_succ_of_le hk))
  have hout : ∀ j ∈ Finset.range (p.natDegree + 1), j ∉ T →
      (m:ℝ)/2 ≤ |(j:ℝ) - tiltedMean p r| := by
    intro j _ hj
    have hcases : j < k-m ∨ k < j := by
      by_contra! h
      exact hj (Finset.mem_Icc.mpr h)
    rw [hmean, le_abs]
    rcases hcases with h | h
    · right
      have hh : (j:ℝ) < ((k-m : ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub hmk] at hh
      linarith
    · left
      have hh : (k:ℝ) < (j:ℝ) := by exact_mod_cast h
      linarith
  have hmR : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨j, hj, hjmass⟩ := tilted_exists_large_weight hp hr (show 0 < (m:ℝ)/2 by positivity)
    T hT hout (hvar.trans_eq (by ring))
  have hcard : T.card = m + 1 := by
    simp [T, Nat.card_Icc]
    omega
  rw [hcard, Nat.cast_add, Nat.cast_one] at hjmass
  exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hjmass⟩

/-- At the tilted mean, the linear term supports the log-pressure globally.
This avoids any convergence of derivatives in localization of the saddles. -/
theorem log_eval_exp_sub_tiltedMean_le {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p)
    (u v : ℝ) :
    Real.log (p.eval (Real.exp u)) - tiltedMean p (Real.exp u) * u ≤
      Real.log (p.eval (Real.exp v)) - tiltedMean p (Real.exp u) * v := by
  let r := Real.exp u
  let μ := tiltedMean p r
  let S := Finset.range (p.natDegree+1)
  have hr : 0 < r := Real.exp_pos u
  have heval := eval_pos_of_coefficients hp hr.le
  let f : ℕ → ℝ := fun j => ((j : ℝ) - μ)*(v-u)
  have hmean : (∑ j ∈ S, tiltedMass p r j * (1 + f j)) = p.eval r := by
    have he : (fun j : ℕ => tiltedMass p r j * (1+f j)) =
        fun j => tiltedMass p r j +
          (v-u) * ((j:ℝ)*tiltedMass p r j) - ((v-u)*μ)*tiltedMass p r j := by
      funext j
      dsimp [f]
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp [S]
    rw [tilted_sum_first, tilted_sum_mass]
    dsimp [μ, tiltedMean]
    field_simp [heval.ne']
    ring
  have hexp : (∑ j ∈ S, tiltedMass p r j * Real.exp (f j)) =
      Real.exp (-μ*(v-u)) * p.eval (Real.exp v) := by
    rw [Polynomial.eval_eq_sum_range (p := p) (Real.exp v), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [tiltedMass, r, f]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    calc
      _ = p.coeff j * Real.exp ((j:ℝ)*u + ((j:ℝ)-μ)*(v-u)) := by rw [Real.exp_add, mul_assoc]
      _ = _ := by
        rw [show (j:ℝ)*u + ((j:ℝ)-μ)*(v-u) = -μ*(v-u) + (j:ℝ)*v by ring, Real.exp_add]
        ring
  have hh : p.eval r ≤ Real.exp (-μ*(v-u)) * p.eval (Real.exp v) := by
    rw [← hmean, ← hexp]
    exact Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (show 1 + f j ≤ Real.exp (f j) by simpa [add_comm] using Real.add_one_le_exp (f j)) (mass_nonneg hp hr.le j))
  have hlog := Real.log_le_log heval hh
  rw [Real.log_mul (Real.exp_ne_zero _) (eval_pos_of_coefficients hp (Real.exp_pos v).le).ne',
    Real.log_exp] at hlog
  linarith

end FHKL.MarkovV091.Spectral
