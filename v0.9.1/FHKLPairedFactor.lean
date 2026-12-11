import FHKLPlanarStable
import FHKLPairedCoefficients

open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Paired
open FHKL.MarkovV091.Spectral

/-- The reflected-conjugate product that supplies the paired-jet bound. -/
def reflectConjProduct (q : ℂ[X]) : ℂ[X] := q * reflect (q.map (starRingEnd ℂ))

theorem reflect_eval {R : Type*} [CommRing R] (p : R[X]) (z : R) :
    (reflect p).eval z = p.eval (-z) := by
  change (p.comp (-X)).eval z = _
  simp [eval_comp]

theorem reflectConjProduct_eval (q : ℂ[X]) (z : ℂ) :
    (reflectConjProduct q).eval z = q.eval z * conj (q.eval (-conj z)) := by
  rw [reflectConjProduct,eval_mul,reflect_eval]
  congr 1
  have h := Polynomial.hom_eval₂ q (RingHom.id ℂ) (starRingEnd ℂ) (-conj z)
  rw [Polynomial.eval_map]
  rw [RingHom.comp_id, eval₂_id] at h
  change conj (q.eval (-conj z)) = q.eval₂ (starRingEnd ℂ) (conj (-conj z)) at h
  rw [map_neg, conj_conj] at h
  exact h.symm
  --

theorem reflectConjProduct_symmetric (q : ℂ[X]) (z : ℂ) :
    (reflectConjProduct q).eval (-conj z) = conj ((reflectConjProduct q).eval z) := by
  simp only [reflectConjProduct_eval, map_mul, map_neg, conj_conj, neg_neg]
  ring

theorem reflectConjProduct_zeroFree {q : ℂ[X]}
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) :
    ∀ z : ℂ, 0 ≤ z.im → (reflectConjProduct q).eval z ≠ 0 := by
  intro z hz
  rw [reflectConjProduct_eval]
  exact mul_ne_zero (hq z hz) ((_root_.map_ne_zero (starRingEnd ℂ)).mpr
    (hq (-conj z) (by simpa using hz)))

theorem reflectConjProduct_natDegree {q : ℂ[X]} (hq : q ≠ 0) :
    (reflectConjProduct q).natDegree = 2*q.natDegree := by
  have hnr : reflect (q.map (starRingEnd ℂ)) ≠ 0 := by
    intro h
    have h' := congrArg reflect h
    rw [reflect_reflect,map_zero] at h'
    exact hq ((Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective).mp h')
  rw [reflectConjProduct,natDegree_mul hq hnr]
  change _ + ((q.map (starRingEnd ℂ)).comp (-X)).natDegree = _
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one,
    natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  omega

theorem reflectConjProduct_eval_re (q : ℂ[X]) {z : ℂ} (hz : z.re = 0) :
    (reflectConjProduct q).eval z = (‖q.eval z‖^2:ℝ) := by
  have he : -conj z = z := by apply Complex.ext <;> simp [hz]
  rw [reflectConjProduct_eval, he]
  exact Complex.mul_conj _ ▸ by rw [Complex.normSq_eq_norm_sq]

/-- An actual positive coefficient rotation of the paired factor. -/
theorem paired_rotated_factor {q : ℂ[X]}
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) :
    ∃ A : ℝ[X], A.natDegree = 2*q.natDegree ∧ StrictlyPositiveCoefficients A ∧
      (∀ z : ℂ, (A.map Complex.ofRealHom).eval z =
        (reflectConjProduct q).eval (I*z)) ∧
      (∀ z : ℂ, ‖(reflectConjProduct q).eval z‖ ≤ A.eval ‖z‖) ∧
      (∀ r : ℝ, A.eval r = ‖q.eval (I*(r:ℂ))‖^2) := by
  let Q := reflectConjProduct q
  have hq0 : q.eval 0 ≠ 0 := hq 0 (by simp)
  have hq' : q ≠ 0 := by intro h; simp [h] at hq0
  have h0 : 0 < (Q.eval 0).re := by
    rw [show Q.eval 0 = (‖q.eval 0‖^2:ℝ) from reflectConjProduct_eval_re q (by simp)]
    simpa only [ofReal_re] using pow_pos (norm_pos_iff.mpr hq0) 2
  obtain ⟨A,hA,hpc,hval,hcircle⟩ := rotated_spectral_factor_positive
    (reflectConjProduct_zeroFree hq) h0 (reflectConjProduct_symmetric q)
  refine ⟨A,hA.trans (reflectConjProduct_natDegree hq'),hpc,hval,hcircle,fun r => ?_⟩
  have hh := hval (r:ℂ)
  rw [Polynomial.eval_map] at hh
  change A.eval₂ Complex.ofRealHom (Complex.ofRealHom r) = _ at hh
  rw [Polynomial.eval₂_at_apply] at hh
  change ((A.eval r : ℝ):ℂ) = _ at hh
  rw [reflectConjProduct_eval_re q (by simp [Complex.mul_re])] at hh
  exact Complex.ofReal_injective hh

end FHKL.MarkovV091.Paired
