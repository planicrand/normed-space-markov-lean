import FHKLWalshUpper

/-! Cube-vertex equivalence for the sup norm and partials. -/

open Finset
open scoped BigOperators
namespace FHKL
section Walsh
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem walshProd_update_of_mem (x : ι → ℝ) (s : Finset ι) (i : ι)
    (t : ℝ) (hi : i ∈ s) :
    (∏ j ∈ s, Function.update x i t j) = t * ∏ j ∈ s.erase i, x j := by
  rw [← Finset.mul_prod_erase s (Function.update x i t) hi, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl
    (fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 t x)

omit [Fintype ι] in
private theorem walshProd_update_of_not_mem (x : ι → ℝ) (s : Finset ι) (i : ι)
    (t : ℝ) (hi : i ∉ s) :
    (∏ j ∈ s, Function.update x i t j) = ∏ j ∈ s, x j := by
  exact Finset.prod_congr rfl (fun j hj => Function.update_of_ne
    (fun hji : j = i => hi (by rw [← hji]; exact hj)) t x)

/-- The multilinear partial equals the half-difference used for the Walsh cube. -/
theorem walshPartial_eq_half_difference (a : Finset ι → ℝ) (x : ι → ℝ) (i : ι) :
    walshPartial a x i =
      (walshEval a (Function.update x i 1) - walshEval a (Function.update x i (-1))) / 2 := by
  simp only [walshPartial, walshEval, ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · rw [if_pos hi, walshProd_update_of_mem x s i 1 hi,
      walshProd_update_of_mem x s i (-1) hi]
    ring
  · rw [if_neg hi, walshProd_update_of_not_mem x s i 1 hi,
      walshProd_update_of_not_mem x s i (-1) hi, sub_self, zero_mul]

/-- On cube vertices, the absolute partial agrees with the absolute flip derivative. -/
theorem walshPartial_abs_eq_flip (a : Finset ι → ℝ) (x : ι → ℝ) (i : ι)
    (hx : walshVertex x) :
    |walshPartial a x i| =
      |(walshEval a x - walshEval a (Function.update x i (-x i))) / 2| := by
  rw [walshPartial_eq_half_difference]
  rcases le_total 0 (x i) with hp | hn
  · have hi : x i = 1 := (abs_of_nonneg hp).symm.trans (hx i)
    have hu : Function.update x i 1 = x := by rw [← hi, Function.update_eq_self]
    rw [hu, hi]
  · have hi : x i = -1 := by
      have h := (abs_of_nonpos hn).symm.trans (hx i)
      linarith
    have hu : Function.update x i (-1) = x := by rw [← hi, Function.update_eq_self]
    rw [hu, hi, neg_neg]
    calc
      _ = |-((walshEval a x - walshEval a (Function.update x i 1)) / 2)| := by
        congr 1
        ring
      _ = _ := abs_neg _

/-- Multilinear interpolation in a single coordinate. -/
theorem walshEval_update_affine (a : Finset ι → ℝ) (x : ι → ℝ) (i : ι) (t : ℝ) :
    walshEval a (Function.update x i t) =
      ((1+t)/2) * walshEval a (Function.update x i 1) +
        ((1-t)/2) * walshEval a (Function.update x i (-1)) := by
  simp only [walshEval, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · rw [walshProd_update_of_mem x s i t hi, walshProd_update_of_mem x s i 1 hi,
      walshProd_update_of_mem x s i (-1) hi]
    ring
  · rw [walshProd_update_of_not_mem x s i t hi, walshProd_update_of_not_mem x s i 1 hi,
      walshProd_update_of_not_mem x s i (-1) hi]
    ring

/-- For Walsh polynomials, the full-cube bound is exactly the vertex bound. -/
theorem walshBounded_iff_vertices (a : Finset ι → ℝ) :
    walshBounded a ↔ ∀ x : ι → ℝ, walshVertex x → |walshEval a x| ≤ 1 := by
  constructor
  · intro h x hx
    exact h x (fun i => (hx i).le)
  · intro h x hx
    have aux : ∀ (s : Finset ι) (z : ι → ℝ), (∀ i, |z i| ≤ 1) →
        (∀ i ∉ s, |z i| = 1) → |walshEval a z| ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro z _ hfix
        exact h z (fun i => hfix i (by simp))
      | @insert k s hk ih =>
        intro z hz hfix
        have hup (p : ℝ) (hp : |p| = 1) : |walshEval a (Function.update z k p)| ≤ 1 := by
          apply ih (Function.update z k p)
          · intro i
            by_cases heq : i = k
            · subst i
              rw [Function.update_self, hp]
            · rw [Function.update_of_ne heq]
              exact hz i
          · intro i hi
            by_cases heq : i = k
            · subst i
              rw [Function.update_self, hp]
            · rw [Function.update_of_ne heq]
              exact hfix i (by simp [heq, hi])
        have hz_k := abs_le.mp (hz k)
        have hplus : 0 ≤ (1 + z k) / 2 := by linarith [hz_k.1]
        have hminus : 0 ≤ (1 - z k) / 2 := by linarith [hz_k.2]
        have hp := hup 1 (by norm_num)
        have hm := hup (-1) (by norm_num)
        rw [← Function.update_eq_self k z, walshEval_update_affine]
        calc
          _ ≤ _ := abs_add_le _ _
          _ = ((1 + z k) / 2) * |walshEval a (Function.update z k 1)| +
                ((1 - z k) / 2) * |walshEval a (Function.update z k (-1))| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hplus, abs_of_nonneg hminus]
          _ ≤ 1 := by
            linarith [mul_le_mul_of_nonneg_left hp hplus, mul_le_mul_of_nonneg_left hm hminus]
    exact aux Finset.univ x hx (by simp)

end Walsh
end FHKL
