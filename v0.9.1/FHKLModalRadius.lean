import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Tactic.Ring

open Set
namespace FHKL.MarkovV091.Proportional

/-- A positive log-concave array has a modal radius at each index, including endpoints. -/
theorem exists_modal_radius_of_logConcave (a : ℕ → ℝ) {d k : ℕ}
    (hk : k ≤ d) (hp : ∀ j ≤ d, 0 < a j)
    (hLC : ∀ j, j+2 ≤ d → a j * a (j+2) ≤ a (j+1)^2) :
    ∃ r : ℝ, 0 < r ∧ ∀ j ≤ d, a j * r^j ≤ a k * r^k := by
  by_cases hd : d = 0
  · refine ⟨1,zero_lt_one, ?_⟩
    intro j hj
    have he : j = k := by omega
    rw [he]
  let q : ℕ → ℝ := fun j => a j / a (j+1)
  have hm : MonotoneOn q (Iio d) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iio
    intro j _ _ hj'
    have hh : j+2 ≤ d := by
      change j+1 < d at hj'
      omega
    change a j / a (j+1) ≤ a (j+1) / a (j+2)
    apply (div_le_div_iff₀ (hp _ (by omega)) (hp _ hh)).mpr
    simpa only [pow_two] using hLC j hh
  let r := q (k-1)
  have hr : 0 < r := by
    dsimp [r,q]
    exact div_pos (hp _ (by omega)) (hp _ (by omega))
  have hleft : MonotoneOn (fun j => a j * r^j) (Iic k) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro j _ _ hj'
    change j+1 ≤ k at hj'
    have hqr : q j ≤ r := hm (show j < d by omega)
      (show k-1 < d by omega) (by omega)
    have h₀ : a j ≤ r * a (j+1) := (div_le_iff₀ (hp _ (by omega))).mp hqr
    change a j * r^j ≤ a (j+1)*r^(j+1)
    calc
      _ ≤ (r*a (j+1))*r^j := mul_le_mul_of_nonneg_right h₀ (pow_nonneg hr.le _)
      _ = _ := by rw [pow_succ]; ring
  have hright : AntitoneOn (fun j => a j * r^j) (Icc k d) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro j _ hj hj'
    have h₁ : k ≤ j := hj.1
    have h₂ : j+1 ≤ d := hj'.2
    have hrq : r ≤ q j := hm (show k-1 < d by omega)
      (show j < d by omega) (by omega)
    have h₀ : r*a (j+1) ≤ a j := (le_div_iff₀ (hp _ h₂)).mp hrq
    change a (j+1) * r^(j+1) ≤ a j*r^j
    calc
      _ = (r*a (j+1))*r^j := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (pow_nonneg hr.le _)
  refine ⟨r,hr,?_⟩
  intro j hj
  rcases le_total j k with h | h
  · exact hleft h (le_refl k) h
  · exact hright ⟨le_rfl,hk⟩ ⟨h,hj⟩ h

theorem exists_modal_radius_sum_bound (a : ℕ → ℝ) {d k : ℕ}
    (hk : k ≤ d) (hp : ∀ j ≤ d, 0 < a j)
    (hLC : ∀ j, j+2 ≤ d → a j * a (j+2) ≤ a (j+1)^2) :
    ∃ r : ℝ, 0 < r ∧ (∑ j ∈ Finset.range (d+1), a j * r^j) ≤
      (d+1:ℝ) * (a k * r^k) := by
  obtain ⟨r,hr,hm⟩ := exists_modal_radius_of_logConcave a hk hp hLC
  refine ⟨r,hr,?_⟩
  calc
    _ ≤ ∑ _j ∈ Finset.range (d+1), a k*r^k :=
      Finset.sum_le_sum (fun j hj => hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
    _ = _ := by simp [nsmul_eq_mul]

end FHKL.MarkovV091.Proportional

#print axioms FHKL.MarkovV091.Proportional.exists_modal_radius_of_logConcave

#print axioms FHKL.MarkovV091.Proportional.exists_modal_radius_sum_bound
