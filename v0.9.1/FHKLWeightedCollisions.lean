import MarkovSublinear
import Mathlib.Tactic

open Finset
open scoped BigOperators Nat
noncomputable section
namespace FHKL.MarkovV09

private theorem pow_sub_pow_le_on_unit {u v : ℝ} (hv : 0 ≤ v) (hvu : v ≤ u) (hu : u ≤ 1)
    (k : ℕ) : u^k-v^k ≤ (k:ℝ)*(u-v) := by
  have hu0 := hv.trans hvu
  induction k with
  | zero => simp
  | succ k ih =>
    have hn : u^k-v^k ≥ 0 := sub_nonneg.mpr (pow_le_pow_left₀ hv hvu k)
    have hp : v^k ≤ 1 := by simpa using pow_le_pow_left₀ hv (hvu.trans hu) k
    have h1 := mul_le_mul_of_nonneg_right hu hn
    have h2 := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hvu)
    rw [pow_succ',pow_succ',Nat.cast_succ]
    nlinarith only [ih,h1,h2]

/-- Non-normalized collision estimate for weights of total mass at most one. -/
theorem orderedMass_collision_unit {ι : Type*} [DecidableEq ι] (w : ι → ℝ) (k : ℕ)
    (s : Finset ι) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : (∑ i ∈ s, w i) ≤ 1) :
    (∑ i ∈ s, w i)^k - orderedMass w k s ≤
      ((k:ℝ)*((k:ℝ)-1)/2) * ∑ i ∈ s, (w i)^2 := by
  induction k generalizing s with
  | zero => simp [orderedMass]
  | succ k ih =>
    let Q := ∑ i ∈ s, w i
    let T := ∑ i ∈ s, (w i)^2
    let c := (k:ℝ)*((k:ℝ)-1)/2
    have hc : 0 ≤ c := by
      by_cases hk : k=0
      · simp [c,hk]
      · have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        dsimp [c]
        exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h)) (by norm_num)
    have hT : 0 ≤ T := sum_nonneg (fun _ _ => sq_nonneg _)
    have hcT : 0 ≤ c*T := mul_nonneg hc hT
    have hs1 : Q ≤ 1 := hs
    have hpoint (i : ι) (hi : i ∈ s) :
        Q^k - orderedMass w k (s.erase i) ≤ (k:ℝ)*w i + c*T := by
      let q := ∑ j ∈ s.erase i, w j
      have hsplit : q + w i = Q := sum_erase_add s w hi
      have hq : 0 ≤ q := sum_nonneg fun j hj => hw j (mem_of_mem_erase hj)
      have hqQ : q ≤ Q := by linarith only [hsplit,hw i hi]
      have hp := pow_sub_pow_le_on_unit hq hqQ hs1 k
      have hp' : Q^k-q^k ≤ (k:ℝ)*w i := by
        have heq : Q-q = w i := by linarith only [hsplit]
        rwa [heq] at hp
      have htemp := ih (s.erase i) (fun j hj => hw j (mem_of_mem_erase hj)) (hqQ.trans hs1)
      have hts : ∑ j ∈ s.erase i, (w j)^2 ≤ T :=
        sum_le_sum_of_subset_of_nonneg (erase_subset i s) (fun j _ _ => sq_nonneg _)
      have hcc := mul_le_mul_of_nonneg_left hts hc
      change q^k - orderedMass w k (s.erase i) ≤ c * ∑ j ∈ s.erase i, (w j)^2 at htemp
      linarith only [hp', htemp, hcc]
    rw [orderedMass,pow_succ']
    change Q * Q^k - _ ≤ _ * T
    have hsum : Q*Q^k = ∑ i ∈ s, w i * Q^k := Finset.sum_mul ..
    rw [hsum, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ i ∈ s, w i*((k:ℝ)*w i+c*T) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hw i hi)
      _ = (k:ℝ)*T + (c*T)*Q := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul, show ∀ a:ℝ, a*((k:ℝ)*a) = (k:ℝ)*a^2 by intro; ring,
          ← mul_sum, T, Q]
        ring
      _ ≤ (k:ℝ)*T + (c*T) := by nlinarith only [mul_le_mul_of_nonneg_left hs1 hcT]
      _ = _ := by dsimp [c]; push_cast; ring


theorem weighted_collision_lower {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (k : ℕ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hq : 0 < ∑ i ∈ s, w i) :
    let Q := ∑ i ∈ s, w i
    Q^k * (1-((k:ℝ)*((k:ℝ)-1)/2) * (∑ i ∈ s, (w i)^2) / Q^2) ≤
      (k.factorial:ℝ)*(∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i) := by
  let Q := ∑ i ∈ s, w i
  let v (i : ι) := w i/Q
  have hQ : 0 < Q := hq
  have hv : ∑ i ∈ s, v i = 1 := by
    unfold v
    rw [← sum_div, div_self hQ.ne']
  have h := orderedMass_collision_unit v k s (fun i hi => div_nonneg (hw i hi) hQ.le) hv.le
  rw [hv, one_pow, orderedMass_eq_factorial_mul_elemSymm] at h
  have hsc : (∑ i ∈ s, (v i)^2) = (∑ i ∈ s, (w i)^2)/Q^2 := by
    simp_rw [v, div_pow, sum_div]
  have hes : (∑ t ∈ s.powersetCard k, ∏ i ∈ t, v i) =
      (∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i)/Q^k := by
    rw [sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    have he := (Finset.mem_powersetCard.mp ht).2
    simp only [v, Finset.prod_div_distrib, Finset.prod_const, he]
  rw [hsc, hes] at h
  have hh : 1-(k:ℝ)*((k:ℝ)-1)/2*((∑ i ∈ s, w i^2)/Q^2) ≤
      (k.factorial:ℝ)*((∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i)/Q^k) := by
    linarith only [h]
  simp only [← mul_div_assoc] at hh
  have hh' := (le_div_iff₀ (pow_pos hQ k)).mp hh
  change Q^k * _ ≤ _
  convert hh' using 1; ring

end FHKL.MarkovV09
