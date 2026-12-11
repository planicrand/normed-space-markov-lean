import FHKLPlanarPressure
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

/-! Polynomial coefficients of the stable rotation, by pairing its nonreal roots. -/

open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Spectral

def stableLinearFactor (z : ℂ) : ℝ[X] := X + C (-z.re)

def stableQuadraticFactor (z : ℂ) : ℝ[X] :=
  X ^ 2 + C (-2 * z.re) * X + C (Complex.normSq z)

private theorem L_map {z : ℂ} (hz : z.im = 0) :
    (stableLinearFactor z).map Complex.ofRealHom = X - C z := by
  have he : (z.re : ℂ) = z := Complex.ext rfl (by simpa using hz.symm)
  simp [stableLinearFactor, sub_eq_add_neg, he]

private theorem Q_map (z : ℂ) :
    (stableQuadraticFactor z).map Complex.ofRealHom = (X - C z) * (X - C (conj z)) := by
  have hsum : (2 * z.re : ℝ) = z.re + z.re := two_mul _
  have he : ((2 * z.re : ℝ) : ℂ) = z + conj z := by
    apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, hsum]
  simp only [stableQuadraticFactor, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  change X ^ 2 + C (((-2 * z.re : ℝ)) : ℂ) * X + C (Complex.normSq z : ℂ) = _
  rw [neg_mul, Complex.ofReal_neg, he, ← Complex.mul_conj, Polynomial.C_neg,
    Polynomial.C_add, Polynomial.C_mul]
  ring

/-- A real polynomial, positive at zero and nowhere vanishing on the closed
right half-plane, is a positive scalar times real linear and quadratic
factors with strictly positive coefficients. Multiplicities are retained. -/
theorem real_stable_factorization {A : ℝ[X]} (hA0 : 0 < A.eval 0)
    (hA : ∀ z : ℂ, 0 ≤ z.re → (A.map Complex.ofRealHom).eval z ≠ 0) :
    ∃ (r s : Multiset ℂ), (∀ z ∈ r, z.im = 0 ∧ z.re < 0) ∧
      (∀ z ∈ s, z.im < 0 ∧ z.re < 0) ∧ 0 < A.leadingCoeff ∧
      A = C A.leadingCoeff * ((r.map stableLinearFactor).prod * (s.map stableQuadraticFactor).prod) := by
  classical
  let P := A.map Complex.ofRealHom
  have hp0 : P ≠ 0 := fun h => hA 0 (by simp) (by simp [P, h])
  have hc : P.map conj = P := by
    ext j
    simp [P, Polynomial.coeff_map]
  have hrc : P.roots.map conj = P.roots := by
    rw [← Polynomial.roots_map conj (IsAlgClosed.splits P), hc]
  let r := P.roots.filter (fun z : ℂ => z.im = 0)
  let s := P.roots.filter (fun z : ℂ => z.im < 0)
  have hp : P.roots.filter (fun z : ℂ => 0 < z.im) = s.map conj := by
    conv_lhs => rw [← hrc, Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro z _
    simp
  have hspl : P.roots = r + (s + s.map conj) := by
    rw [← hp]
    have h₁ : P.roots.filter (fun z : ℂ => z.im ≠ 0) =
        s + P.roots.filter (fun z : ℂ => 0 < z.im) := by
      have h₂ := Multiset.filter_add_not (fun z : ℂ => z.im < 0)
        (P.roots.filter (fun z : ℂ => z.im ≠ 0))
      rw [← h₂]
      simp only [Multiset.filter_filter, s]
      congr 1
      · apply Multiset.filter_congr
        intro z _
        exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
      · apply Multiset.filter_congr
        intro z _
        exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.1) h.2.symm,
          fun h => ⟨not_lt_of_ge h.le, h.ne'⟩⟩
    rw [← h₁, Multiset.filter_add_not]
  have hleft (z : ℂ) (hz : z ∈ P.roots) : z.re < 0 := by
    by_contra! hh
    exact hA z hh ((Polynomial.mem_roots hp0).mp hz)
  have hr (z : ℂ) (hz : z ∈ r) : z.im = 0 ∧ z.re < 0 :=
    let hh := Multiset.mem_filter.mp hz
    ⟨hh.2, hleft z hh.1⟩
  have hs (z : ℂ) (hz : z ∈ s) : z.im < 0 ∧ z.re < 0 :=
    let hh := Multiset.mem_filter.mp hz
    ⟨hh.2, hleft z hh.1⟩
  have hlead : P.leadingCoeff = (A.leadingCoeff : ℂ) := by
    dsimp only [P, Polynomial.leadingCoeff]
    rw [Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective, Polynomial.coeff_map]
    rfl
  have heq : A = C A.leadingCoeff * ((r.map stableLinearFactor).prod * (s.map stableQuadraticFactor).prod) := by
    apply Polynomial.map_injective (f := Complex.ofRealHom) Complex.ofReal_injective
    have he := Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits P)
    rw [hspl, hlead, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      Multiset.map_map, ← Multiset.prod_map_mul] at he
    change P = _ 
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C]
    rw [show ((r.map stableLinearFactor).prod).map Complex.ofRealHom =
      (r.map fun z => X - C z).prod from by
        change Polynomial.mapRingHom Complex.ofRealHom (r.map stableLinearFactor).prod = _
        rw [map_multiset_prod, Multiset.map_map]
        congr 1
        exact Multiset.map_congr rfl (fun z hz => L_map (hr z hz).1)]
    rw [show ((s.map stableQuadraticFactor).prod).map Complex.ofRealHom =
      (s.map fun z => (X - C z) * (X - C (conj z))).prod from by
        change Polynomial.mapRingHom Complex.ofRealHom (s.map stableQuadraticFactor).prod = _
        rw [map_multiset_prod, Multiset.map_map]
        congr 1
        exact Multiset.map_congr rfl (fun z _ => Q_map z)]
    exact he
  have hpos : 0 < A.leadingCoeff := by
    have h := hA0
    rw [heq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod,
      Multiset.map_map, Multiset.map_map] at h
    apply pos_of_mul_pos_left h
    apply mul_nonneg <;> apply Multiset.prod_nonneg <;>
      intro a ha <;> obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp ha
    · simpa [stableLinearFactor] using (hr z hz).2.le
    · simp [stableQuadraticFactor, Complex.normSq_nonneg]
  exact ⟨r, s, hr, hs, hpos, heq⟩

/-- All coefficients through the degree, with no gaps, are positive. -/
def StrictlyPositiveCoefficients (p : ℝ[X]) : Prop :=
  ∀ j ≤ p.natDegree, 0 < p.coeff j

theorem positive_stableLinearFactor {z : ℂ} (hz : z.re < 0) :
    (stableLinearFactor z).natDegree = 1 ∧ StrictlyPositiveCoefficients (stableLinearFactor z) := by
  have hd : (stableLinearFactor z).natDegree = 1 := Polynomial.natDegree_X_add_C _
  refine ⟨hd, ?_⟩
  intro j hj
  rw [hd] at hj
  interval_cases j
  · simpa [stableLinearFactor] using neg_pos.mpr hz
  · simp [stableLinearFactor]

theorem positive_stableQuadraticFactor {z : ℂ} (hz : z.re < 0) :
    (stableQuadraticFactor z).natDegree = 2 ∧ StrictlyPositiveCoefficients (stableQuadraticFactor z) := by
  have hd : (stableQuadraticFactor z).natDegree = 2 := by
    apply le_antisymm
    · rw [stableQuadraticFactor]
      have h₂ : ((X : ℝ[X]) ^ 2).natDegree ≤ 2 := by simp
      have h₁ : (C (-2 * z.re) * X).natDegree ≤ 2 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have h₀ : (C (Complex.normSq z)).natDegree ≤ 2 := by simp
      simpa using Polynomial.natDegree_add_le_of_le
        (Polynomial.natDegree_add_le_of_le h₂ h₁) h₀
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [stableQuadraticFactor]
  refine ⟨hd, ?_⟩
  intro j hj
  rw [hd] at hj
  interval_cases j
  · have hz0 : z ≠ 0 := by intro h; simp [h] at hz
    simpa [stableQuadraticFactor, Polynomial.coeff_X_pow] using Complex.normSq_pos.mpr hz0
  · have h : 0 < -2 * z.re := by linarith
    simpa [stableQuadraticFactor, Polynomial.coeff_X_pow] using h
  · simp [stableQuadraticFactor]

private theorem StrictlyPositiveCoefficients.nonneg {p : ℝ[X]} (hp : StrictlyPositiveCoefficients p)
    (k : ℕ) : 0 ≤ p.coeff k := by
  by_cases h : k ≤ p.natDegree
  · exact (hp k h).le
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]

private theorem StrictlyPositiveCoefficients.mul {p q : ℝ[X]}
    (hp : StrictlyPositiveCoefficients p) (hq : StrictlyPositiveCoefficients q) :
    StrictlyPositiveCoefficients (p * q) := by
  intro k hk
  have hk' := hk.trans (Polynomial.natDegree_mul_le (p := p) (q := q))
  let j := min k p.natDegree
  let l := k - j
  have hjp : j ≤ p.natDegree := min_le_right _ _
  have hjk : j ≤ k := min_le_left _ _
  have hlq : l ≤ q.natDegree := by
    dsimp [l, j]
    omega
  have hmem : (j,l) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    dsimp [l]
    omega
  rw [Polynomial.coeff_mul]
  exact Finset.sum_pos' (fun ij _ => mul_nonneg (hp.nonneg ij.1) (hq.nonneg ij.2))
    ⟨(j,l), hmem, mul_pos (hp _ hjp) (hq _ hlq)⟩

private theorem positive_multiset_prod (s : Multiset ℝ[X])
    (hs : ∀ p ∈ s, StrictlyPositiveCoefficients p) :
    StrictlyPositiveCoefficients s.prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero]
    intro j hj
    have he : j = 0 := by simpa using hj
    simp [he]
  | cons p s ih =>
    rw [Multiset.prod_cons]
    exact (hs p (Multiset.mem_cons_self _ _)).mul
      (ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq)))

/-- In particular every coefficient of the stable real rotation is strictly
positive up to and including its degree. -/
theorem real_stable_coefficients_positive {A : ℝ[X]} (hA0 : 0 < A.eval 0)
    (hA : ∀ z : ℂ, 0 ≤ z.re → (A.map Complex.ofRealHom).eval z ≠ 0) :
    StrictlyPositiveCoefficients A := by
  obtain ⟨r, s, hr, hs, hpos, heq⟩ := real_stable_factorization hA0 hA
  have hL : StrictlyPositiveCoefficients (r.map stableLinearFactor).prod := by
    apply positive_multiset_prod
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hp
    exact (positive_stableLinearFactor (hr z hz).2).2
  have hQ : StrictlyPositiveCoefficients (s.map stableQuadraticFactor).prod := by
    apply positive_multiset_prod
    intro p hp
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hp
    exact (positive_stableQuadraticFactor (hs z hz).2).2
  have hc : StrictlyPositiveCoefficients (C A.leadingCoeff) := by
    intro j hj
    have he : j = 0 := by simpa using hj
    simpa [he] using hpos
  rw [heq]
  exact hc.mul (hL.mul hQ)

/-- A nonnegative-coefficient real polynomial attains its complex circle
maximum at the positive real radius. -/
theorem nonneg_coeff_polynomial_circle {A : ℝ[X]} (hA : StrictlyPositiveCoefficients A)
    (z : ℂ) : ‖(A.map Complex.ofRealHom).eval z‖ ≤ A.eval ‖z‖ := by
  let B := A.map Complex.ofRealHom
  have hd : B.natDegree = A.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective A
  change ‖B.eval z‖ ≤ A.eval ‖z‖
  rw [Polynomial.eval_eq_sum_range' (p := B) (Nat.lt_succ_of_le hd.le),
    Polynomial.eval_eq_sum_range' (p := A) (Nat.lt_succ_self _)]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  dsimp only [B]
  rw [Polynomial.coeff_map]
  change ‖(A.coeff j : ℂ) * z ^ j‖ ≤ A.coeff j * ‖z‖ ^ j
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hA.nonneg j)]

/-- The rotated real polynomial gives the circle bound for the planar factor. -/
theorem rotated_spectral_factor_positive {q : ℂ[X]}
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (h0 : 0 < (q.eval 0).re)
    (hs : ∀ z : ℂ, q.eval (-conj z) = conj (q.eval z)) :
    ∃ A : ℝ[X], A.natDegree = q.natDegree ∧ StrictlyPositiveCoefficients A ∧
      (∀ z : ℂ, (A.map Complex.ofRealHom).eval z = q.eval (I * z)) ∧
      (∀ z : ℂ, ‖q.eval z‖ ≤ A.eval ‖z‖) := by
  obtain ⟨A, hd, hA0, he, hz⟩ := rotated_spectral_factor_real hq h0 hs
  rw [Polynomial.coeff_zero_eq_eval_zero] at hA0
  have hpos := real_stable_coefficients_positive hA0 hz
  refine ⟨A, hd, hpos, he, ?_⟩
  intro z
  have hh := nonneg_coeff_polynomial_circle hpos (-I*z)
  rw [he, norm_mul] at hh
  simpa [mul_neg, ← mul_assoc, Complex.I_mul_I] using hh


/-- Mean of the coefficient distribution tilted by the positive radius. -/
def tiltedMean (p : ℝ[X]) (r : ℝ) : ℝ :=
  r * p.derivative.eval r / p.eval r

/-- Variance of the coefficient distribution, in its algebraic form. -/
def tiltedVariance (p : ℝ[X]) (r : ℝ) : ℝ :=
  (r^2 * p.derivative.derivative.eval r + r * p.derivative.eval r) / p.eval r -
    (tiltedMean p r)^2

theorem tiltedMean_mul {p q : ℝ[X]} {r : ℝ} (hp : p.eval r ≠ 0) (hq : q.eval r ≠ 0) :
    tiltedMean (p * q) r = tiltedMean p r + tiltedMean q r := by
  simp only [tiltedMean, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul]
  field_simp

theorem tiltedVariance_mul {p q : ℝ[X]} {r : ℝ} (hp : p.eval r ≠ 0) (hq : q.eval r ≠ 0) :
    tiltedVariance (p * q) r = tiltedVariance p r + tiltedVariance q r := by
  simp only [tiltedVariance, tiltedMean, Polynomial.derivative_mul, Polynomial.derivative_add,
    Polynomial.eval_add, Polynomial.eval_mul]
  field_simp
  field_simp; ring

end FHKL.MarkovV091.Spectral
