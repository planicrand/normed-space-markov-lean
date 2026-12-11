import FHKLPowerOrders

/-! Uniform consequences of the all-sequence sublinear transition. -/

open Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091

/-- Little-o on the logarithmic order implies little-o on the order itself. -/
theorem order_ratio_zero_of_log_ratio_zero {k : ℕ → ℕ}
    (hk : ∀ᶠ d in atTop, 0 < k d)
    (hl : Tendsto (fun d : ℕ => Real.log (k d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun d : ℕ => (d:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/2:ℝ))).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => by positivity))
  filter_upwards [hk, eventually_gt_atTop (1:ℕ),
    (tendsto_order.mp hl).2 (1/2) (by norm_num)] with d hkd hd hratio
  have hkR : (0:ℝ) < k d := by exact_mod_cast hkd
  have hdR : (1:ℝ) < d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := zero_lt_one.trans hdR
  have hlog := (div_lt_iff₀ (Real.log_pos hdR)).mp hratio
  rw [← Real.exp_log (div_pos hkR hp), Real.log_div hkR.ne' hp.ne',
    Real.rpow_def_of_pos hp]
  exact Real.exp_le_exp.mpr (by linarith)

theorem scalar_log_small_order_renormalize (D : ℕ → ℕ → ℝ) {k : ℕ → ℕ} {L : ℝ}
    (hk : ∀ᶠ d in atTop, 0 < k d)
    (hl : Tendsto (fun d : ℕ => Real.log (k d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0))
    (h : Tendsto (fun d => FHKL.MarkovV09.normalizedScalar D d (k d)) atTop (𝓝 L)) :
    Tendsto (fun d => (D d (k d))^((k d:ℝ)⁻¹) / ((d:ℝ)*Real.log (d:ℝ))) atTop (𝓝 L) := by
  have hz := (tendsto_const_nhds (x := (1:ℝ))).sub hl
  rw [sub_zero] at hz
  have hn := hz.mul h
  rw [one_mul] at hn
  refine hn.congr' ?_
  filter_upwards [hk, eventually_gt_atTop (1:ℕ),
    (tendsto_order.mp hl).2 (1/2) (by norm_num)] with d hkd hd hratio
  have hkR : (0:ℝ) < k d := by exact_mod_cast hkd
  have hdR : (1:ℝ) < d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := zero_lt_one.trans hdR
  have hlog := (div_lt_iff₀ (Real.log_pos hdR)).mp hratio
  have hs : 0 < Real.log (d:ℝ) - Real.log (k d:ℝ) := by linarith [Real.log_pos hdR]
  dsimp [FHKL.MarkovV09.normalizedScalar]
  rw [Real.log_div hp.ne' hkR.ne']
  field_simp [hp.ne', (Real.log_pos hdR).ne', hs.ne']

theorem scalar_log_small_order_uniform
    (D : ℕ → ℕ → ℝ) {L : ℝ}
    (hsub : ∀ {k : ℕ → ℕ}, (∀ᶠ d in atTop, 0 < k d) →
      Tendsto (fun d : ℕ => (k d:ℝ) / (d:ℝ)) atTop (𝓝 0) →
      Tendsto (fun d => FHKL.MarkovV09.normalizedScalar D d (k d)) atTop (𝓝 L))
    (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => Real.log (b d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      |(D d k)^((k:ℝ)⁻¹) / ((d:ℝ)*Real.log (d:ℝ)) - L| < ε := by
  classical
  intro ε hε
  by_contra hno
  let Bad : ℕ → ℕ → Prop := fun d k => 1 ≤ k ∧ k ≤ b d ∧
    ε ≤ |(D d k)^((k:ℝ)⁻¹) / ((d:ℝ)*Real.log (d:ℝ)) - L|
  let s : ℕ → ℕ := fun d => if h : ∃ k, Bad d k then h.choose else 1
  have hs (d : ℕ) : 1 ≤ s d := by
    by_cases h : ∃ k, Bad d k
    · simpa [s, h] using h.choose_spec.1
    · simp [s, h]
  have hslog : Tendsto (fun d : ℕ => Real.log (s d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with d hd
      have hdR : (1:ℝ) < d := by exact_mod_cast hd
      have hsR : (1:ℝ) ≤ s d := by exact_mod_cast hs d
      exact div_nonneg (Real.log_nonneg hsR) (Real.log_pos hdR).le
    · filter_upwards [eventually_gt_atTop (1:ℕ)] with d hd
      have hdR : (1:ℝ) < d := by exact_mod_cast hd
      apply div_le_div_of_nonneg_right _ (Real.log_pos hdR).le
      by_cases h : ∃ k, Bad d k
      · have hsb : s d ≤ b d := by simpa [s, h] using h.choose_spec.2.1
        exact Real.log_le_log (by exact_mod_cast (show 0 < s d from hs d)) (by exact_mod_cast hsb)
      · have hb0 : 0 ≤ Real.log (b d : ℝ) := by
          cases h : b d with
          | zero => simp
          | succ j => exact Real.log_nonneg (by exact_mod_cast (Nat.succ_pos j))
        simpa [s, h] using hb0
  have hs0 : ∀ᶠ d in atTop, 0 < s d := Eventually.of_forall hs
  have ht := scalar_log_small_order_renormalize D hs0 hslog
    (hsub hs0 (order_ratio_zero_of_log_ratio_zero hs0 hslog))
  apply hno
  have he := Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [he] with d hgood k hk hb
  by_contra! hn
  have hh : ∃ k, Bad d k := ⟨k, hk, hb, hn⟩
  have hbad : Bad d (s d) := by simpa [s, hh] using hh.choose_spec
  rw [Real.dist_eq] at hgood
  exact (not_le_of_gt hgood) hbad.2.2

/-- Uniform kth-root asymptotics through every subpolynomial cutoff,
in particular the upper kth-root corollary of the paper. -/
theorem KOrder_root_uniform_subpolynomial (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => Real.log (b d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      |(FHKL.KOrder d k)^((k:ℝ)⁻¹) / ((d:ℝ)*Real.log (d:ℝ)) - 1 / Real.pi| < ε :=
  scalar_log_small_order_uniform FHKL.KOrder FHKL.MarkovV09.KOrder_sublinear_tendsto b hb

theorem MOrder_root_uniform_subpolynomial (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => Real.log (b d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      |(FHKL.MOrder d k)^((k:ℝ)⁻¹) / ((d:ℝ)*Real.log (d:ℝ)) - 2 / Real.pi| < ε :=
  scalar_log_small_order_uniform FHKL.MOrder Harris.MOrder_sublinear_tendsto b hb

def paperLogCutoff (d : ℕ) : ℕ := ⌊Real.log (d:ℝ) / 4⌋₊

theorem paperLogCutoff_log_ratio :
    Tendsto (fun d : ℕ => Real.log (paperLogCutoff d : ℝ) / Real.log (d : ℝ))
      atTop (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [hlog.eventually (eventually_ge_atTop (4:ℝ))] with d hd
    change 4 ≤ Real.log (d:ℝ) at hd
    have hbr : (1:ℝ) ≤ paperLogCutoff d := by
      exact_mod_cast (show 1 ≤ paperLogCutoff d from Nat.le_floor (by linarith))
    exact div_nonneg (Real.log_nonneg hbr) (by linarith)
  · filter_upwards [hlog.eventually (eventually_ge_atTop (4:ℝ))] with d hd
    change 4 ≤ Real.log (d:ℝ) at hd
    apply div_le_div_of_nonneg_right _ (by linarith)
    change Real.log (paperLogCutoff d : ℝ) ≤ Real.log (Real.log (d:ℝ))
    have hbr : (1:ℝ) ≤ paperLogCutoff d := by
      exact_mod_cast (show 1 ≤ paperLogCutoff d from Nat.le_floor (by linarith))
    have hf : (paperLogCutoff d : ℝ) ≤ Real.log (d:ℝ) / 4 := Nat.floor_le (by linarith)
    exact Real.log_le_log (zero_lt_one.trans_le hbr) (by linarith)

/-- Upper corollary under the paper's precise normalization, stated as the
uniform eventual bound (1+o(1)). -/
theorem paper_KOrder_root_upper (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => Real.log (b d : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      (FHKL.KOrder d k)^((k:ℝ)⁻¹) / (((d:ℝ)*Real.log (d:ℝ))/Real.pi) ≤ 1 + ε := by
  intro ε hε
  have hε' : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  filter_upwards [KOrder_root_uniform_subpolynomial b hb (ε/Real.pi) hε'] with d h k hk hk'
  have hnorm := (abs_lt.mp (h k hk hk')).2
  rw [div_div_eq_mul_div, ← div_mul_eq_mul_div, mul_comm _ Real.pi]
  have hh := mul_lt_mul_of_pos_left hnorm Real.pi_pos
  rw [mul_sub, show Real.pi * (1 / Real.pi) = 1 by field_simp,
    show Real.pi * (ε / Real.pi) = ε by field_simp] at hh
  linarith

/-- Lower corollary for all orders (1le kle(log d)/4), under the
paper's exact normalization, with the uniform bound (1-o(1)). -/
theorem paper_KOrder_root_lower :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (k:ℝ) ≤ Real.log (d:ℝ)/4 →
      1 - ε ≤ (FHKL.KOrder d k)^((k:ℝ)⁻¹) / (((d:ℝ)*Real.log (d:ℝ))/Real.pi) := by
  intro ε hε
  have hε' : 0 < ε / Real.pi := div_pos hε Real.pi_pos
  filter_upwards [KOrder_root_uniform_subpolynomial paperLogCutoff paperLogCutoff_log_ratio
    (ε/Real.pi) hε'] with d h k hk hk'
  have hmk : k ≤ paperLogCutoff d := Nat.le_floor hk'
  have hnorm := (abs_lt.mp (h k hk hmk)).1
  rw [div_div_eq_mul_div, ← div_mul_eq_mul_div, mul_comm _ Real.pi]
  have hb := mul_lt_mul_of_pos_left hnorm Real.pi_pos
  have h₁ : Real.pi * (-(ε / Real.pi)) = -ε := by field_simp
  have h₂ : Real.pi * (1 / Real.pi) = 1 := by field_simp
  rw [mul_sub, h₁, h₂] at hb
  linarith

end FHKL.MarkovV091
