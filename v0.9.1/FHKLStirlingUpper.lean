import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000
namespace FHKL.MarkovV091

theorem stirling_diff_robbins (m : ℕ) :
    log (Stirling.stirlingSeq (m+1))-log (Stirling.stirlingSeq (m+2)) ≤
      1/(12*((m+1:ℕ):ℝ))-1/(12*((m+2:ℕ):ℝ)) := by
  let n : ℝ := ((m+1:ℕ):ℝ)
  let z : ℝ := (1/(2*n+1))^2
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast (show 1 ≤ m+1 by omega)
  have hz₀ : 0 ≤ z := sq_nonneg _
  have hz₁ : z < 1 := by
    have h := (div_lt_one (show 0 < 2*n+1 by linarith)).mpr (by linarith : 1 < 2*n+1)
    exact pow_lt_one₀ (by positivity) h (by decide : (2:ℕ) ≠ 0)
  have hg : HasSum (fun k : ℕ => (1/3:ℝ)*z^(k+1)) ((1/3:ℝ)*(z/(1-z))) := by
    have h := ((hasSum_geometric_of_lt_one hz₀ hz₁).mul_left z).mul_left (1/3:ℝ)
    simpa only [← pow_succ',div_eq_mul_inv] using h
  have hle (k : ℕ) : (1:ℝ)/(2*((k+1:ℕ):ℝ)+1)*z^(k+1) ≤ (1/3:ℝ)*z^(k+1) := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz₀ _)
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  have h := hasSum_le hle (Stirling.log_stirlingSeq_diff_hasSum m) hg
  refine h.trans_eq ?_
  have h' : ((m+2:ℕ):ℝ) = n+1 := by dsimp [n]; push_cast; ring
  rw [h']
  change (1/3:ℝ)*(z/(1-z)) = 1/(12*n)-1/(12*(n+1))
  dsimp [z]
  have hz : 2*n+1 ≠ 0 := by linarith
  have hn₀ : n ≠ 0 := by linarith
  have hn₁ : n+1 ≠ 0 := by linarith
  have huu : 1-(1/(2*n+1))^2=(4*n*(n+1))/(2*n+1)^2 := by
    field_simp [hz]
    ring
  rw [huu,div_div_eq_mul_div]
  field_simp [hz,hn₀,hn₁]
  ring

theorem stirlingSeq_robbins_log {k : ℕ} (hk : 0 < k) :
    log (Stirling.stirlingSeq k) ≤ log (sqrt π)+1/(12*(k:ℝ)) := by
  let f (m : ℕ) := log (Stirling.stirlingSeq (m+1))-1/(12*((m+1:ℕ):ℝ))
  have hmono : Monotone f := monotone_nat_of_le_succ fun m => by
    dsimp [f]
    linarith only [stirling_diff_robbins m]
  have hL : Tendsto f atTop (𝓝 (log (sqrt π))) := by
    have h1 : Tendsto (fun m : ℕ => log (Stirling.stirlingSeq (m+1))) atTop (𝓝 (log (sqrt π))) :=
      ((continuousAt_log (by positivity : sqrt π ≠ 0)).tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)))
    have h2 : Tendsto (fun m : ℕ => 1/(12*((m+1:ℕ):ℝ))) atTop (𝓝 0) := by
      simp only [one_div]
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop
          (by norm_num : (0:ℝ) < 12))
    simpa only [f,sub_zero] using h1.sub h2
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h : f m ≤ log (sqrt π) := ge_of_tendsto hL
    ((eventually_ge_atTop m).mono fun _ hz => hmono hz)
  dsimp [f] at h
  linarith only [h]

theorem factorial_robbins_upper {k : ℕ} (hk : 0 < k) :
    (k.factorial:ℝ)*exp (k:ℝ)/(k:ℝ)^k ≤ sqrt (2*π*(k:ℝ))*exp (1/(12*(k:ℝ))) := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  have h0 : 0 < Stirling.stirlingSeq k := by unfold Stirling.stirlingSeq; positivity
  have h := exp_le_exp.mpr (stirlingSeq_robbins_log hk)
  rw [exp_log h0,exp_add,exp_log (by positivity : 0 < sqrt π)] at h
  have hB : 0 < sqrt (2*(k:ℝ)) := sqrt_pos.2 (by positivity)
  have hh := mul_le_mul_of_nonneg_left h hB.le
  have he : sqrt (2*(k:ℝ))*Stirling.stirlingSeq k =
      (k.factorial:ℝ)*exp (k:ℝ)/(k:ℝ)^k := by
    unfold Stirling.stirlingSeq
    rw [div_pow,← exp_nat_mul]
    simp only [mul_one]
    field_simp [hB.ne',hkp.ne']
  rw [he] at hh
  convert hh using 1
  rw [← mul_assoc,← sqrt_mul (by positivity : 0 ≤ 2*(k:ℝ))]
  congr 2
  ring

theorem robbins_prefactor_le {k : ℕ} (hk : 0 < k) :
    π/sqrt 2*exp (1/(12*(k:ℝ))) ≤ 243/100 := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hE : exp (1/(12*(k:ℝ))) ≤ 12/11 := by
    have hh := exp_bound_div_one_sub_of_interval (by norm_num : 0 ≤ (1/12:ℝ))
      (by norm_num : (1/12:ℝ)<1)
    norm_num at hh
    exact (exp_le_exp.mpr (one_div_le_one_div_of_le (by norm_num) (by linarith : (12:ℝ) ≤ 12*k))).trans hh
  have hs : (1414/1000:ℝ) ≤ sqrt 2 :=
    (sq_le_sq₀ (by norm_num) (sqrt_nonneg _)).mp (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num)
  have hp : π/sqrt 2 ≤ (3.1416:ℝ)/(1414/1000) :=
    (div_le_div_of_nonneg_right pi_lt_d4.le (sqrt_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs)
  exact (mul_le_mul hp hE (exp_nonneg _) (by norm_num)).trans (by norm_num)

end FHKL.MarkovV091
