import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Algebraic half-plane factorization for the planar spectral argument. -/

open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Spectral

private def rootProduct (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun w => X - C w).prod

private theorem rootProduct_eval (s : Multiset ℂ) (z : ℂ) :
    (rootProduct s).eval z = (s.map fun w => z - w).prod := by
  simp [rootProduct, Polynomial.eval_multiset_prod, Multiset.map_map]

private theorem rootProduct_eval_ne_zero (s : Multiset ℂ) (z : ℂ) (hz : z ∉ s) :
    (rootProduct s).eval z ≠ 0 := by
  rw [rootProduct_eval]
  apply Multiset.prod_ne_zero
  intro hb
  obtain ⟨w, hw, he⟩ := Multiset.mem_map.mp hb
  exact hz ((sub_eq_zero.mp he).symm ▸ hw)

private theorem rootProduct_eval_conj (s : Multiset ℂ) (t : ℝ) :
    (rootProduct (s.map conj)).eval (t : ℂ) = conj ((rootProduct s).eval (t : ℂ)) := by
  rw [rootProduct_eval, rootProduct_eval, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro w _
  simp

private theorem roots_split_at_real (H : ℝ[X]) (hH : ∀ t : ℝ, 0 < H.eval t) :
    ∃ s : Multiset ℂ, (∀ z ∈ s, z.im < 0) ∧
      (H.map Complex.ofRealHom).roots = s + s.map conj := by
  classical
  let P := H.map Complex.ofRealHom
  have hp : P.map conj = P := by
    ext k
    simp [P, Polynomial.coeff_map]
  have hroots : P.roots.map conj = P.roots := by
    rw [← Polynomial.roots_map conj (IsAlgClosed.splits P), hp]
  have hH0 : H ≠ 0 := by
    intro he
    simpa [he] using hH 0
  have hp0 : P ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofReal_injective).2 hH0
  have hreal : ∀ z ∈ P.roots, z.im ≠ 0 := by
    intro z hz he
    have hzre : (z.re : ℂ) = z := Complex.ext rfl (by simpa using he.symm)
    have hz0 := (Polynomial.mem_roots hp0).mp hz
    rw [Polynomial.IsRoot.def, ← hzre, Polynomial.eval_map] at hz0
    change H.eval₂ Complex.ofRealHom (Complex.ofRealHom z.re) = 0 at hz0
    rw [Polynomial.eval₂_at_apply] at hz0
    exact (ne_of_gt (hH z.re)) (Complex.ofReal_injective (by simpa using hz0))
  let s := P.roots.filter (fun z => z.im < 0)
  refine ⟨s, fun z hz => (Multiset.mem_filter.mp hz).2, ?_⟩
  have hpos : P.roots.filter (fun z => ¬z.im < 0) = s.map conj := by
    calc
      _ = P.roots.filter (fun z => 0 < z.im) := by
        apply Multiset.filter_congr
        intro z hz
        have := hreal z hz
        exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm this),
          fun h => not_lt_of_ge h.le⟩
      _ = (P.roots.map conj).filter (fun z => 0 < z.im) := by rw [hroots]
      _ = s.map conj := by
        rw [Multiset.filter_map]
        congr 1
        apply Multiset.filter_congr
        intro z _
        simp
  rw [← hpos, Multiset.filter_add_not]

/-- A strictly positive real polynomial of degree (2n) has a degree-(n)
spectral factor with no zeros on the closed upper half-plane. -/
theorem exists_upperHalfPlane_spectral_factor (H : ℝ[X]) (n : ℕ)
    (hdeg : H.natDegree = 2 * n) (hH : ∀ t : ℝ, 0 < H.eval t) :
    ∃ q : ℂ[X], q.natDegree = n ∧
      (∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) ∧
      (∀ t : ℝ, ‖q.eval (t : ℂ)‖ ^ 2 = H.eval t) := by
  classical
  let P := H.map Complex.ofRealHom
  obtain ⟨s, hsl, hpe⟩ := roots_split_at_real H hH
  change P.roots = s + s.map conj at hpe
  have hPdeg : P.natDegree = 2 * n :=
    (Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective H).trans hdeg
  have hs : s.card = n := by
    have h := (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits P)).symm
    rw [Polynomial.map_id, hpe, Multiset.card_add, Multiset.card_map, hPdeg] at h
    omega
  have hroot : ∀ z : ℂ, 0 ≤ z.im → (rootProduct s).eval z ≠ 0 :=
    fun z hz => rootProduct_eval_ne_zero s z (fun hm => (not_lt_of_ge hz) (hsl z hm))
  have hP (t : ℝ) :
      H.eval t = H.leadingCoeff * ‖(rootProduct s).eval (t : ℂ)‖ ^ 2 := by
    have hp := Polynomial.eq_prod_roots_of_splits_id (IsAlgClosed.splits P)
    rw [hpe, Multiset.map_add, Multiset.prod_add] at hp
    change P = C P.leadingCoeff * (rootProduct s * rootProduct (s.map conj)) at hp
    have he := congrArg (fun p : ℂ[X] => p.eval (t : ℂ)) hp
    change P.eval (t : ℂ) = (C P.leadingCoeff * (rootProduct s * rootProduct (s.map conj))).eval (t : ℂ) at he
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, rootProduct_eval_conj,
      Complex.mul_conj'] at he
    have hl : P.leadingCoeff = (H.leadingCoeff : ℂ) :=
      by
        dsimp only [P, Polynomial.leadingCoeff]
        rw [Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective, Polynomial.coeff_map]
        rfl
    rw [hl, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at he
    apply Complex.ofReal_injective
    change (H.map Complex.ofRealHom).eval (Complex.ofRealHom t) = _ at he
    rwa [Polynomial.eval_map, Polynomial.eval₂_at_apply] at he
  have hlpos : 0 < H.leadingCoeff := by
    have hp := hH 0
    rw [hP] at hp
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  let c := Real.sqrt H.leadingCoeff
  have hc : 0 < c := Real.sqrt_pos.2 hlpos
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  refine ⟨C (c : ℂ) * rootProduct s, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_C_mul hc0]
    exact (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s).trans hs
  · intro z hz
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact mul_ne_zero hc0 (hroot z hz)
  · intro t
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hc, mul_pow, Real.sq_sqrt hlpos.le, ← hP]

/-- Finite affine approximation to a positive weight yields an actual half-plane
factor. This packages the averaging step before constructing the dual-plane net. -/
theorem exists_spectral_factor_of_affine_family
    {ι : Type*} [Fintype ι] [Nonempty ι] (a b : ι → ℝ)
    (W : ℝ → ℝ) (η : ℝ) (n : ℕ) (hη : 0 < η)
    (hW : ∀ t, 0 < W t) (hu : ∀ i t, |a i + b i * t| ≤ W t)
    (hl : ∀ t, ∃ i, η * W t ≤ |a i + b i * t|) (hb : ∃ i, b i ≠ 0) :
    ∃ q : ℂ[X], q.natDegree = n ∧
      (∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) ∧
      (∀ t : ℝ, ‖q.eval (t : ℂ)‖ ^ 2 =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i, |a i + b i * t| ^ (2 * n)) ∧
      ∀ t : ℝ, (η ^ n / Real.sqrt (Fintype.card ι : ℝ)) * W t ^ n ≤ ‖q.eval (t : ℂ)‖ ∧
        ‖q.eval (t : ℂ)‖ ≤ W t ^ n := by
  classical
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  let A : ι → ℝ[X] := fun i => C (a i) + C (b i) * X
  have hA (i : ι) : (A i).natDegree ≤ 1 := by
    have h₁ : (C (a i)).natDegree ≤ 1 := by simp
    have h₂ : (C (b i) * X).natDegree ≤ 1 := by
      simpa using Polynomial.natDegree_C_mul_le (b i) (X : ℝ[X])
    simpa [A] using Polynomial.natDegree_add_le_of_le h₁ h₂
  have hAc (i : ι) : (A i).coeff 1 = b i := by simp [A]
  let H : ℝ[X] := C m⁻¹ * ∑ i, A i ^ (2 * n)
  have hHtop : H.coeff (2 * n) = m⁻¹ * ∑ i, (b i) ^ (2 * n) := by
    simp only [H, Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_one, hAc] using
      (Polynomial.coeff_pow_of_natDegree_le (p := A i) (m := 2 * n) (hA i))
  have hev : Even (2 * n) := even_two.mul_right n
  have hHdeg : H.natDegree = 2 * n := by
    apply le_antisymm
    · apply (Polynomial.natDegree_C_mul_le _ _).trans
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => by
        simpa using Polynomial.natDegree_pow_le_of_le (2 * n) (hA i)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hHtop]
      obtain ⟨i, hi⟩ := hb
      exact (mul_pos (inv_pos.mpr hm) (Finset.sum_pos' (fun j _ => hev.pow_nonneg _)
        ⟨i, Finset.mem_univ _, (hev.pow_pos (show b i ≠ 0 from hi))⟩)).ne'
  have hHev (t : ℝ) : H.eval t = m⁻¹ * ∑ i, |a i + b i * t| ^ (2 * n) := by
    simp only [H, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finset_sum,
      Polynomial.eval_pow, A, Polynomial.eval_add, Polynomial.eval_X]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← abs_pow, abs_of_nonneg (hev.pow_nonneg _)]
  have hlow (t : ℝ) : m⁻¹ * (η * W t) ^ (2 * n) ≤ H.eval t := by
    rw [hHev]
    obtain ⟨i, hi⟩ := hl t
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hm.le)
    exact (pow_le_pow_left₀ (mul_nonneg hη.le (hW t).le) hi _).trans
      (Finset.single_le_sum (f := fun j => |a j + b j * t| ^ (2 * n))
        (fun j _ => pow_nonneg (abs_nonneg _) _) (Finset.mem_univ i))
  have hhigh (t : ℝ) : H.eval t ≤ W t ^ (2 * n) := by
    rw [hHev]
    calc
      _ ≤ m⁻¹ * ∑ _i : ι, W t ^ (2 * n) := by
        gcongr with i _
        exact hu i t
      _ = _ := by
        simp [m, ne_of_gt hm]
  obtain ⟨q, hqdeg, hqroot, hqnorm⟩ := exists_upperHalfPlane_spectral_factor H n hHdeg
    (fun t => (mul_pos (inv_pos.mpr hm) (pow_pos (mul_pos hη (hW t)) _)).trans_le (hlow t))
  refine ⟨q, hqdeg, hqroot, fun t => (hqnorm t).trans (hHev t), fun t => ⟨?_, ?_⟩⟩
  · have hh := hlow t
    rw [← hqnorm, mul_comm 2 n, pow_mul, mul_pow] at hh
    have he : (((η ^ n / Real.sqrt m) * W t ^ n) ^ 2) =
        m⁻¹ * ((η ^ n) * (W t ^ n)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hm.le, mul_pow]
      ring
    change (η ^ n / Real.sqrt m) * W t ^ n ≤ _
    exact le_of_sq_le_sq (he.symm ▸ hh) (norm_nonneg _)
  · have hh := hhigh t
    rw [← hqnorm, mul_comm 2 n, pow_mul] at hh
    exact le_of_sq_le_sq hh (pow_nonneg (hW t).le _)

end FHKL.MarkovV091.Spectral
