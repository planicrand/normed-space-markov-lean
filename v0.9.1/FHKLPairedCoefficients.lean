import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Polynomial
open scoped BigOperators

noncomputable section

namespace FHKL.MarkovV091.Paired

/-- Reflection of the argument: p(t) ↦ p(−t). -/
def reflect {R : Type*} [CommRing R] : Polynomial R →+* Polynomial R :=
  Polynomial.compRingHom (-X)

theorem reflect_reflect {R : Type*} [CommRing R] (p : Polynomial R) :
    reflect (reflect p) = p := by
  change (p.comp (-X)).comp (-X) = p
  rw [comp_assoc]
  simp only [neg_comp, X_comp, neg_neg, comp_X]

theorem coeff_reflect {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (reflect p).coeff n = (-1 : R)^n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial j a =>
    change ((monomial j a).comp (-X)).coeff n = _
    rw [monomial_comp, neg_pow, ← mul_assoc, show (-1 : R[X]) = C (-1 : R) by simp, ← C_pow, ← C_mul, C_mul_X_pow_eq_monomial]
    · by_cases h : j = n <;> simp [coeff_monomial, h, mul_comm]

theorem coeff_reflect_even {R : Type*} [CommRing R] (p : Polynomial R) (n : ℕ) :
    (reflect p).coeff (2*n) = p.coeff (2*n) := by
  rw [coeff_reflect, pow_mul]
  simp

/-- The cross term is odd, hence every even coefficient vanishes. -/
theorem even_cross_coeff_zero (p b : Polynomial ℂ) (j : ℕ) :
    (b * reflect p - p * reflect b).coeff (2*j) = 0 := by
  have h : reflect (b * reflect p - p * reflect b) =
      -(b * reflect p - p * reflect b) := by
    simp [reflect_reflect]
    ring
  have h' := congrArg (fun q : Polynomial ℂ => q.coeff (2*j)) h
  change (reflect (b * reflect p - p * reflect b)).coeff (2*j) =
      (-(b * reflect p - p * reflect b)).coeff (2*j) at h'
  rw [coeff_reflect_even, coeff_neg] at h'
  let z := (b * reflect p - p * reflect b).coeff (2*j)
  have hz : (2 : ℂ) * z = 0 := by
    rw [two_mul, show z + z = 0 from eq_neg_iff_add_eq_zero.mp h']
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

/-- Even coefficients of (p+ib)(z)(p−ib)(−z) split as two real-pair coefficients. -/
theorem even_coeff_paired_split (p b : Polynomial ℂ) (j : ℕ) :
    ((p + C Complex.I * b) * (reflect p - C Complex.I * reflect b)).coeff (2*j) =
      (p * reflect p).coeff (2*j) + (b * reflect b).coeff (2*j) := by
  have hi : C Complex.I * C Complex.I = (-1 : Polynomial ℂ) := by
    rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  have he : (p + C Complex.I * b) * (reflect p - C Complex.I * reflect b) =
      p * reflect p + b * reflect b + C Complex.I * (b * reflect p - p * reflect b) := by
    calc
      _ = p * reflect p - (C Complex.I * C Complex.I) * (b * reflect b) +
           C Complex.I * (b * reflect p - p * reflect b) := by ring
      _ = _ := by rw [hi]; ring
  rw [he, coeff_add, coeff_add, coeff_C_mul, even_cross_coeff_zero, mul_zero, add_zero]

/-- The finite even-subtotal bound from the paired-jet proof. This is the
coefficient comparison once a nonnegative rotated expansion and two real witnesses
are given; it does not assume a spectral factor exists. -/
theorem paired_even_mass_bound {ι : Type*} (s : Finset ι)
    (even odd : ι → ℝ) (M : ℝ)
    (hminus : 0 ≤ ∑ i ∈ s, (even i - odd i))
    (hwitness : ∀ i ∈ s, even i ≤ 2 * M) :
    (∑ i ∈ s, (even i + odd i)) ≤ 4 * (s.card : ℝ) * M := by
  rw [Finset.sum_sub_distrib] at hminus
  rw [Finset.sum_add_distrib]
  have h := Finset.sum_le_sum hwitness
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

end FHKL.MarkovV091.Paired

#print axioms FHKL.MarkovV091.Paired.even_coeff_paired_split
#print axioms FHKL.MarkovV091.Paired.paired_even_mass_bound
