import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.CardEmbedding

open Finset Filter
open scoped BigOperators Topology

namespace FHKL.WalshSampling

noncomputable section
open Classical

def good (d N : ℕ) : Finset (Fin d → Fin N) :=
  univ.filter Function.Injective

def bad (d N : ℕ) : Finset (Fin d → Fin N) :=
  univ.filter (fun r => ¬ Function.Injective r)

def frac (d N : ℕ) : ℝ := (good d N).card / (N : ℝ)^d

theorem good_card (d N : ℕ) : (good d N).card = N.descFactorial d := by
  have h : (good d N).card = Fintype.card (Fin d ↪ Fin N) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        invFun := fun a => ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.injective⟩⟩
        left_inv := fun a => by ext; rfl
        right_inv := fun a => by ext; rfl }
  rw [h, Fintype.card_embedding_eq]
  simp

theorem cards_add (d N : ℕ) : (good d N).card + (bad d N).card = N^d := by
  rw [good, bad, filter_card_add_filter_neg_card_eq_card]
  simp

theorem frac_nonneg (d N : ℕ) : 0 ≤ frac d N := by unfold frac; positivity

theorem frac_tendsto_one (d : ℕ) : Tendsto (frac d) atTop (𝓝 1) := by
  have hform : ∀ᶠ N : ℕ in atTop, frac d N =
      ∏ j ∈ range d, (1 - (j : ℝ) / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop (max d 1)] with N hN
    have hNd : d ≤ N := le_trans (le_max_left _ _) hN
    have hN0 : (N : ℝ) ≠ 0 := by
      exact_mod_cast (show N ≠ 0 by have := le_trans (le_max_right d 1) hN; omega)
    rw [frac, good_card, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc
      _ = ∏ j ∈ range d, ((N - j : ℕ) : ℝ) / (N : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j hj
        have hjN : j ≤ N := (Finset.mem_range.mp hj).le.trans hNd
        rw [Nat.cast_sub hjN, sub_div, div_self hN0]
  have hterm (j : ℕ) :
      Tendsto (fun N : ℕ => (1 : ℝ) - (j : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have he : Tendsto (fun N : ℕ => (j : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub he
  have hp : Tendsto (fun N : ℕ => ∏ j ∈ range d, (1 - (j : ℝ) / (N : ℝ)))
      atTop (𝓝 (∏ _j ∈ range d, (1 : ℝ))) :=
    tendsto_finset_prod _ fun j _ => hterm j
  simpa using hp.congr' (hform.mono fun _ h => h.symm)

def tag {d N : ℕ} (k : ℕ) (r : Fin d → Fin N) (j : Fin d) : Bool × Fin N :=
  (decide (j.val < k), r j)

def support {d N : ℕ} (k : ℕ) (r : Fin d → Fin N) : Finset (Bool × Fin N) :=
  univ.image (tag k r)

theorem tag_injective {d N k : ℕ} {r : Fin d → Fin N} (hr : Function.Injective r) :
    Function.Injective (tag k r) := fun _ _ h => hr (congrArg Prod.snd h)

theorem support_card {d N k : ℕ} {r : Fin d → Fin N} (hr : Function.Injective r) :
    (support k r).card = d := by
  rw [support, card_image_of_injective _ (tag_injective hr)]
  simp

theorem prod_support {d N k : ℕ} {r : Fin d → Fin N} (hr : Function.Injective r)
    (z : Bool × Fin N → ℝ) : ∏ i ∈ support k r, z i = ∏ j, z (tag k r j) := by
  rw [support, Finset.prod_image]
  exact (tag_injective hr).injOn

def avg (N : ℕ) (z : Bool × Fin N → ℝ) (b : Bool) : ℝ :=
  (∑ i : Fin N, z (b, i)) / (N : ℝ)

theorem avg_abs_le_one {N : ℕ} (hN : 0 < N) {z : Bool × Fin N → ℝ}
    (hz : ∀ i, |z i| ≤ 1) (b : Bool) : |avg N z b| ≤ 1 := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [avg, abs_div, abs_of_pos hN', div_le_iff₀ hN', one_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using
    (Finset.sum_le_sum (s := (univ : Finset (Fin N))) (fun i _ => hz (b,i))))

theorem card_first {d k : ℕ} (hk : k ≤ d) :
    (univ.filter (fun j : Fin d => j.val < k)).card = k := by
  let e : Fin k ↪ Fin d := ⟨Fin.castLE hk, fun i j h => Fin.ext (congrArg (fun x : Fin d => x.val) h)⟩
  have he : univ.filter (fun j : Fin d => j.val < k) = univ.map e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Finset.mem_map, e]
    constructor
    · intro hj
      refine ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [he, card_map]
  simp

theorem prod_tag_const {d k : ℕ} (hk : k ≤ d) (u v : ℝ) :
    (∏ j : Fin d, if j.val < k then u else v) = u^k * v^(d-k) := by
  classical
  have h1 := card_first hk
  have h2 : (univ.filter (fun j : Fin d => ¬ j.val < k)).card = d-k := by
    have he := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin d)))
      (fun j => j.val < k)
    rw [h1] at he
    simp only [card_univ, Fintype.card_fin] at he
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not univ (fun j : Fin d => j.val < k)]
  have ha : ∏ j ∈ univ.filter (fun j : Fin d => j.val < k),
      (if j.val < k then u else v) = u^k := by
    calc
      _ = u^((univ.filter (fun j : Fin d => j.val < k)).card) :=
        Finset.prod_eq_pow_card (fun j hj => if_pos (Finset.mem_filter.mp hj).2)
      _ = _ := by rw [h1]
  have hb : ∏ j ∈ univ.filter (fun j : Fin d => ¬ j.val < k),
      (if j.val < k then u else v) = v^(d-k) := by
    calc
      _ = v^((univ.filter (fun j : Fin d => ¬ j.val < k)).card) :=
        Finset.prod_eq_pow_card (fun j hj => if_neg (Finset.mem_filter.mp hj).2)
      _ = _ := by rw [h2]
  rw [ha, hb]

def mon {d N : ℕ} (k : ℕ) (r : Fin d → Fin N) (z : Bool × Fin N → ℝ) : ℝ :=
  ∏ j, z (tag k r j)

theorem sum_all_mon {d N k : ℕ} (hk : k ≤ d)
    (z : Bool × Fin N → ℝ) :
    (∑ r : Fin d → Fin N, mon k r z) / (N : ℝ)^d =
      (avg N z true)^k * (avg N z false)^(d-k) := by
  have hu : (∑ r : Fin d → Fin N, mon k r z) =
      ∏ j : Fin d, ∑ i : Fin N, z (decide (j.val < k), i) := by
    simpa only [mon, tag, Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : Fin d => (univ : Finset (Fin N)))
        (fun j i => z (decide (j.val < k), i))).symm
  have hprod : (∏ _j : Fin d, (N : ℝ)) = (N : ℝ)^d := by simp
  rw [hu, ← hprod, ← Finset.prod_div_distrib]
  have hf (j : Fin d) :
      (∑ i : Fin N, z (decide (j.val < k), i)) / (N : ℝ) =
      if j.val < k then avg N z true else avg N z false := by
    by_cases hj : j.val < k <;> simp [hj, avg]
  simp_rw [hf]
  exact prod_tag_const hk _ _

def badFrac (d N : ℕ) : ℝ := (bad d N).card / (N : ℝ)^d

theorem badFrac_nonneg (d N : ℕ) : 0 ≤ badFrac d N := by unfold badFrac; positivity

theorem frac_add_badFrac (d N : ℕ) (hN : 0 < N) :
    frac d N + badFrac d N = 1 := by
  unfold frac badFrac
  rw [← add_div, ← Nat.cast_add, cards_add, Nat.cast_pow]
  exact div_self (by positivity)

theorem badFrac_tendsto_zero (d : ℕ) : Tendsto (badFrac d) atTop (𝓝 0) := by
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub (frac_tendsto_one d)
  have he : ∀ᶠ n in atTop, (1 : ℝ) - frac d n = badFrac d n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    linarith [frac_add_badFrac d n hn]
  simpa only [sub_self] using hh.congr' he

theorem sum_good_add_bad {d N : ℕ} (f : (Fin d → Fin N) → ℝ) :
    (∑ r ∈ good d N, f r) + (∑ r ∈ bad d N, f r) = ∑ r, f r := by
  unfold good bad
  exact Finset.sum_filter_add_sum_filter_not univ _ f

theorem abs_mon_le_one {d N k : ℕ} (r : Fin d → Fin N) (z : Bool × Fin N → ℝ)
    (hz : ∀ i, |z i| ≤ 1) : |mon k r z| ≤ 1 := by
  rw [mon, Finset.abs_prod]
  exact Finset.prod_le_one (fun j _ => abs_nonneg _) (fun j _ => hz (tag k r j))

theorem abs_bad_avg_le {d N k : ℕ} (hN : 0 < N) (z : Bool × Fin N → ℝ)
    (hz : ∀ i, |z i| ≤ 1) :
    |(∑ r ∈ bad d N, mon k r z) / (N : ℝ)^d| ≤ badFrac d N := by
  have hn : 0 < (N : ℝ)^d := by positivity
  rw [badFrac, abs_div, abs_of_pos hn]
  gcongr
  calc
    _ ≤ ∑ r ∈ bad d N, |mon k r z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ bad d N, (1 : ℝ) := Finset.sum_le_sum fun r _ => abs_mon_le_one r z hz
    _ = _ := by simp

end
end FHKL.WalshSampling
