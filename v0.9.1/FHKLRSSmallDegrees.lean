import FHKLRSInterpolation
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset FHKL
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 12000000
namespace FHKL.MarkovV091

/-- Rational interpolation nodes. Floating-point optimization is not a dependency:
the resulting finite certificate is checked with exact rational arithmetic. -/
def rsSample : ℕ → List ℚ
  | 2 => [1]
  | 3 => [41/90, 1000]
  | 4 => [11/41, 261/70]
  | 5 => [10/53, 86/51, 1000]
  | 6 => [14/99, 1, 373/53]
  | 7 => [11/97, 67/95, 193/61, 1000]
  | 8 => [7/75, 39/73, 73/39, 332/31]
  | 9 => [5/63, 41/96, 94/71, 383/80, 1000]
  | 10 => [5/73, 6/17, 1, 17/6, 1169/80]
  | 11 => [5/83, 29/97, 4/5, 2, 405/62, 1000]
  | 12 => [4/75, 15/58, 33/50, 50/33, 58/15, 468/25]
  | 13 => [4/83, 22/97, 32/57, 109/90, 161/59, 728/87, 1000]
  | 14 => [1/23, 20/99, 46/95, 1, 126/61, 353/71, 1053/46]
  | 15 => [3/76, 17/94, 26/61, 28/33, 81/49, 7/2, 914/89, 1000]
  | 16 => [3/82, 10/61, 17/45, 11/15, 131/96, 45/17, 470/77, 2673/98]
  | 17 => [3/89, 13/87, 18/53, 56/87, 59/51, 91/43, 391/91, 613/50, 1000]
  | 18 => [3/95, 7/51, 4/13, 55/96, 1, 96/55, 224/69, 233/32, 2387/75]
  | 19 => [1/34, 8/63, 9/32, 18/35, 65/74, 123/83, 164/63, 36/7, 243/17, 1000]
  | 20 => [2/73, 2/17, 17/66, 20/43, 71/91, 91/71, 144/67, 66/17, 314/37, 1426/39]
  | _ => []

def rsThreshold (d : ℕ) : ℕ :=
  if d = 3 then 9 else 2*d*(if d < 4 then 1 else if d < 8 then 2 else if d < 16 then 3 else 4)

def rsNodes (d : ℕ) (i : Fin (rsSample d).length) : ℚ := (rsSample d).get i

private theorem rs_pos_small (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 20) : 0 < (rsSample d).length := by
  interval_cases d <;> decide +kernel

private theorem rs_deg_small (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 20) : d ≤ 2*(rsSample d).length := by
  interval_cases d <;> decide +kernel

private theorem rs_nodes_pos (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 20) : ∀ i, 0 < rsNodes d i := by
  interval_cases d <;> decide +kernel

private theorem rs_nodes_inj (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 20) :
    ∀ i j, rsNodes d i = rsNodes d j → i = j := by
  interval_cases d <;> decide +kernel

private theorem rs_exact_cost (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 20) :
    rsInterpolationCost d (rsNodes d) ≤ (rsThreshold d : ℚ) := by
  interval_cases d <;> decide +kernel

theorem rsInterpolationCost_ratCast {m : ℕ} (d : ℕ) (t : Fin m → ℚ) :
    rsInterpolationCost d (fun i => (t i:ℝ)) = ((rsInterpolationCost d t : ℚ) : ℝ) := by
  unfold rsInterpolationCost
  push_cast
  rfl

private theorem two_thirds_le_log_two : (2/3:ℝ) ≤ Real.log 2 :=
  (by norm_num : (2/3:ℝ) ≤ 0.6931471803).trans Real.log_two_gt_d9.le

private theorem rs_threshold_le (d : ℕ) (hd : 2 ≤ d) (_hD : d ≤ 20) :
    (rsThreshold d:ℝ) ≤ 3*(d:ℝ)*Real.log d := by
  have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hlog (k : ℕ) (hk : 2^k ≤ d) : (k:ℝ)*(2/3) ≤ Real.log d := by
    refine (mul_le_mul_of_nonneg_left two_thirds_le_log_two (Nat.cast_nonneg k)).trans ?_
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hk)
  rcases eq_or_ne d 3 with rfl|hd3
  · have h : (1:ℝ) ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by norm_num))
    norm_num [rsThreshold]
    linarith only [h]
  · rw [rsThreshold,if_neg hd3]
    have hk (k : ℕ) (hk' : 2^k ≤ d) :
        ((2*d*k:ℕ):ℝ) ≤ 3*(d:ℝ)*Real.log d := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_left (hlog k hk') hd0]
    by_cases h4 : d < 4
    · simpa only [if_pos h4] using hk 1 (by omega)
    · by_cases h8 : d < 8
      · simpa only [if_neg h4,if_pos h8] using hk 2 (by omega)
      · by_cases h16 : d < 16
        · simpa only [if_neg h4,if_neg h8,if_pos h16] using hk 3 (by omega)
        · simpa only [if_neg h4,if_neg h8,if_neg h16] using hk 4 (by omega)

/-- A Lean-checked replacement for the small-degree numeric table in the proof of
the Révész–Sarantopoulos upper bound. -/
theorem RS_upper_through_twenty (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 20) :
    M d ≤ 3*(d:ℝ)*Real.log d := by
  refine (M_le_rsInterpolationCost (rs_pos_small d hd hD) (rs_deg_small d hd hD)
    (fun i => (rsNodes d i:ℝ)) (fun i => Rat.cast_pos.mpr (rs_nodes_pos d hd hD i))
    (fun i j h => rs_nodes_inj d hd hD i j (Rat.cast_injective h))).trans ?_
  rw [rsInterpolationCost_ratCast]
  exact (show ((rsInterpolationCost d (rsNodes d):ℚ):ℝ) ≤ (rsThreshold d:ℝ) by
    exact_mod_cast rs_exact_cost d hd hD).trans (rs_threshold_le d hd hD)

end FHKL.MarkovV091
