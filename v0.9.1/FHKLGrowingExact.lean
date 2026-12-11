import FHKLExactGrowingUpper
import FHKLUniformRoots
import FHKLScalarOrderLower
import FHKLHarrisOrderLower
import Mathlib.Topology.Order.LiminfLimsup

open Filter Set FHKL
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace FHKL.MarkovV091

def KUnrooted (d k : ℕ) : ℝ := KOrder d k / (scale d/Real.pi)^k
def MUnrooted (d k : ℕ) : ℝ := MOrder d k / (2*scale d/Real.pi)^k

def KOrderError (d k : ℕ) : ℝ :=
  (k:ℝ)*logLogRatio d+8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/Real.log (d:ℝ)

def MOrderError (d k : ℕ) : ℝ :=
  (k:ℝ)*logLogRatio d+Real.pi*(k:ℝ)/(2*Real.log (d:ℝ))+
    4*Real.pi*(k:ℝ)^2/scale d+8*(1+2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/Real.log (d:ℝ)

private theorem natLog_tendsto : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem inverse_natLog_tendsto :
    Tendsto (fun n : ℕ => (Real.log (n:ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp natLog_tendsto

private theorem natLog_ratio_tendsto :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)

private theorem cutoff_ratio_tendsto (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => (b d:ℝ)*logLogRatio d) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (b d:ℝ)/Real.log (d:ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards [natLog_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with d hd
    exact div_nonneg (Nat.cast_nonneg _) hd.le
  · filter_upwards [natLog_tendsto.eventually (eventually_ge_atTop (Real.exp 1))] with d hd
    have hl : 1 ≤ Real.log (Real.log (d:ℝ)) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos _) hd
    have hp : 0 < Real.log (d:ℝ) := (Real.exp_pos _).trans_le hd
    unfold logLogRatio
    rw [← mul_div_assoc]
    have hmul : (b d:ℝ) ≤ (b d:ℝ)*Real.log (Real.log (d:ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (b d))
      simpa only [mul_one] using h
    exact div_le_div_of_nonneg_right hmul hp.le

private theorem cutoff_eventual_small (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => (b d:ℝ)*logLogRatio d) atTop (𝓝 0)) :
    ∀ᶠ d : ℕ in atTop, (b d:ℝ) ≤ Real.log (d:ℝ)/4 := by
  have h := (tendsto_order.mp (cutoff_ratio_tendsto b hb)).2 (1/4) (by norm_num)
  filter_upwards [h,natLog_tendsto.eventually (eventually_gt_atTop (0:ℝ))] with d h₁ hd
  apply le_of_lt
  apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr
  have hh := (div_lt_iff₀ hd).mp h₁
  linarith only [hh]

private theorem growing_error_vanishes (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => (b d:ℝ)*logLogRatio d) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      KOrderError d k < ε ∧ MOrderError d k < ε := by
  intro ε hε
  let C := Real.log (2*Real.pi)
  let V (d : ℕ) := (b d:ℝ)/Real.log (d:ℝ)
  let W (d : ℕ) := (b d:ℝ)*logLogRatio d
  let B (d : ℕ) := W d+(Real.pi/2)*V d+4*Real.pi*(Real.log (d:ℝ)/(d:ℝ))+
    8*((Real.log (d:ℝ))⁻¹+2*Real.pi*(C*V d+W d))
  have hV := cutoff_ratio_tendsto b hb
  have hB : Tendsto B atTop (𝓝 0) := by
    have h := ((hb.add (hV.const_mul (Real.pi/2))).add
      (natLog_ratio_tendsto.const_mul (4*Real.pi))).add
      ((inverse_natLog_tendsto.add (((hV.const_mul C).add hb).const_mul (2*Real.pi))).const_mul 8)
    simpa only [B,V,W,mul_zero,add_zero] using h
  have hh := (tendsto_order.mp hB).2 ε hε
  filter_upwards [hh,cutoff_eventual_small b hb,
    natLog_tendsto.eventually (eventually_ge_atTop 1),eventually_ge_atTop 2] with d hd hbd hl hd2 k hk hkb
  let l := Real.log (d:ℝ)
  have hlp : 0 < l := zero_lt_one.trans_le hl
  have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hkbR : (k:ℝ) ≤ b d := by exact_mod_cast hkb
  have hkl : (k:ℝ) ≤ l := hkbR.trans (by linarith only [hbd,hl])
  have hW : (k:ℝ)*logLogRatio d ≤ W d := mul_le_mul_of_nonneg_right hkbR
    (div_nonneg (Real.log_nonneg hl) hlp.le)
  have hV' : (k:ℝ)/l ≤ V d := div_le_div_of_nonneg_right hkbR hlp.le
  have hT : (k:ℝ)^2/scale d ≤ l/(d:ℝ) := by
    unfold scale
    change _ / ((d:ℝ)*l) ≤ _
    apply (div_le_div_iff₀ (mul_pos hdR hlp) hdR).mpr
    have hh := pow_le_pow_left₀ hk0 hkl 2
    nlinarith only [mul_le_mul_of_nonneg_right hh hdR.le]
  have h2 : 1 ≤ 2*Real.pi*(k:ℝ) := by nlinarith [Real.pi_gt_three]
  have h1 : 1 ≤ Real.pi*(k:ℝ) := by nlinarith [Real.pi_gt_three]
  have hLog : Real.log (2*Real.pi*(k:ℝ)) ≤ C+Real.log l := by
    rw [Real.log_mul (by positivity : (2*Real.pi:ℝ) ≠ 0) (by positivity : (k:ℝ) ≠ 0)]
    dsimp only [C]
    have hh := Real.log_le_log (show 0 < (k:ℝ) by linarith only [hkR]) hkl
    linarith only [hh]
  have hCl : 0 ≤ C+Real.log l := by
    apply add_nonneg (Real.log_nonneg _) (Real.log_nonneg hl)
    linarith [Real.pi_gt_three]
  have hI : (2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l ≤
      2*Real.pi*(C*V d+W d) := by
    rw [mul_assoc, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_div_right_comm]
    have h := mul_le_mul hV' hLog (Real.log_nonneg h2) (by unfold V; positivity)
    refine h.trans_eq ?_
    unfold V W logLogRatio
    change _ = _ + (b d:ℝ)*(Real.log l/l)
    ring
  have hI' : (Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/l ≤
      (2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l := by
    have hmul : Real.pi*(k:ℝ) ≤ 2*Real.pi*(k:ℝ) := by nlinarith [Real.pi_pos]
    apply div_le_div_of_nonneg_right _ hlp.le
    exact mul_le_mul hmul (Real.log_le_log (by positivity) hmul) (Real.log_nonneg h1) (by positivity)
  have hMp : MOrderError d k ≤ B d := by
    unfold MOrderError B
    change (k:ℝ)*logLogRatio d + Real.pi*(k:ℝ)/(2*l) +
      4*Real.pi*(k:ℝ)^2/scale d+8*(1+2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l ≤ _
    have hh1 := mul_le_mul_of_nonneg_left hV' (show 0 ≤ Real.pi/2 by positivity)
    have hh2 := mul_le_mul_of_nonneg_left hT (show 0 ≤ 4*Real.pi by positivity)
    rw [show Real.pi*(k:ℝ)/(2*l) = (Real.pi/2)*((k:ℝ)/l) by ring,
      show 4*Real.pi*(k:ℝ)^2/scale d = (4*Real.pi)*((k:ℝ)^2/scale d) by ring,
      show 8*(1+2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l =
        8*(l⁻¹+(2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l) by ring]
    change _ ≤ W d + (Real.pi/2)*V d+4*Real.pi*(l/(d:ℝ))+
      8*(l⁻¹+2*Real.pi*(C*V d+W d))
    linarith only [hW,hh1,hh2,hI]
  have hKM : KOrderError d k ≤ MOrderError d k := by
    unfold KOrderError MOrderError
    have h₁ : 0 ≤ Real.pi*(k:ℝ)/(2*l) := by positivity
    have h₂ : 0 ≤ 4*Real.pi*(k:ℝ)^2/scale d := by unfold scale; positivity
    change (k:ℝ)*logLogRatio d+8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/l ≤
      (k:ℝ)*logLogRatio d+Real.pi*(k:ℝ)/(2*l)+4*Real.pi*(k:ℝ)^2/scale d+
        8*(1+2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l
    rw [show 8*(1+Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/l =
        8*(l⁻¹+(Real.pi*(k:ℝ)*Real.log (Real.pi*(k:ℝ)))/l) by ring,
      show 8*(1+2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l =
        8*(l⁻¹+(2*Real.pi*(k:ℝ)*Real.log (2*Real.pi*(k:ℝ)))/l) by ring]
    linarith only [hI',h₁,h₂]
  exact ⟨hKM.trans_lt (hMp.trans_lt hd),hMp.trans_lt hd⟩


theorem unrooted_fixed_order (k : ℕ) :
    Tendsto (fun d => KUnrooted d k) atTop (𝓝 1) ∧
    Tendsto (fun d => MUnrooted d k) atTop (𝓝 1) := by
  obtain ⟨hK,hM⟩ := Completion.paper_main k
  constructor
  · have hh := hK.div_const ((1/Real.pi)^k)
    rw [div_self (pow_ne_zero _ (by positivity))] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro d
    dsimp only [KUnrooted]
    rw [div_div,← mul_pow, mul_one_div]
  · have hh := hM.div_const ((2/Real.pi)^k)
    rw [div_self (pow_ne_zero _ (by positivity))] at hh
    apply hh.congr'
    apply Eventually.of_forall
    intro d
    dsimp only [MUnrooted]
    rw [div_div,← mul_pow]
    congr 2
    ring

theorem unrooted_uniform_lower (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => (b d:ℝ)*logLogRatio d) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      1-ε ≤ KUnrooted d k ∧ 1-ε ≤ MUnrooted d k := by
  intro ε hε
  have hl := cutoff_ratio_tendsto b hb
  have hsmall := (tendsto_order.mp (hl.pow 2)).2 (ε/7) (by simpa using div_pos hε (by norm_num : 0<(7:ℝ)))
  filter_upwards [hsmall,cutoff_eventual_small b hb,eventually_ge_atTop 2] with d hh hbd hd k hk hkb
  let l := Real.log (d:ℝ)
  have hlp : 0 < l := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hkr : (k:ℝ) ≤ b d := by exact_mod_cast hkb
  have hsq := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg k) hlp.le)
    (div_le_div_of_nonneg_right hkr hlp.le) 2
  rw [div_pow] at hsq
  have hb7 : (k:ℝ)^2/l^2 < ε/7 := hsq.trans_lt hh
  have ha : 0 < scale d/Real.pi := div_pos (scale_pos hd) Real.pi_pos
  have haM : 0 < 2*scale d/Real.pi := div_pos (mul_pos (by norm_num) (scale_pos hd)) Real.pi_pos
  have hK := paper_scalar_order_lower d k hd hk (hkr.trans hbd)
  dsimp only at hK
  obtain ⟨_,hKV,hV,hW,hX,_,_⟩ := hK
  have hLL : (scale d/Real.pi)^k*(1-7*(k:ℝ)^2/l^2) ≤ KOrder d k :=
    hX.trans (hW.trans (hV.trans hKV))
  have hM := MOrder_uniform_lower d k hd hk
  have hML : (2*scale d/Real.pi)^k*(1-1.3*(k:ℝ)^2/l^2) ≤ MOrder d k :=
    hM.2.2.trans hM.1
  have hr : 0 ≤ (k:ℝ)^2/l^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_,?_⟩
  · unfold KUnrooted
    apply (le_div_iff₀ (pow_pos ha _)).mpr
    have hb : 1-ε ≤ 1-7*(k:ℝ)^2/l^2 := by
      rw [mul_div_assoc]
      linarith only [hb7]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg ha.le k)).trans hLL
  · unfold MUnrooted
    apply (le_div_iff₀ (pow_pos haM _)).mpr
    have hb : 1-ε ≤ 1-1.3*(k:ℝ)^2/l^2 := by
      rw [mul_div_assoc]
      linarith only [hb7,hr]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hb (pow_nonneg haM.le k)).trans hML

theorem unrooted_uniform_upper_two (b : ℕ → ℕ)
    (hb : Tendsto (fun d : ℕ => (b d:ℝ)*logLogRatio d) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → k ≤ b d →
      KUnrooted d k ≤ 2+ε ∧ MUnrooted d k ≤ 2+ε := by
  intro ε hε
  let δ := min 1 (ε/8)
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by norm_num))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ ≤ ε/8 := min_le_right _ _
  have hp := (tendsto_order.mp circleLaplacePrefactor_tendsto).2 (2+δ) (by linarith only [hδ])
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  have hfin : ∀ᶠ d : ℕ in atTop, ∀ k ∈ Finset.range N,
      KUnrooted d k ≤ 2+ε ∧ MUnrooted d k ≤ 2+ε := by
    apply (eventually_all_finset _).2
    intro k _
    obtain ⟨hK,hM⟩ := unrooted_fixed_order k
    have hh : 1 < 2+ε := by linarith only [hε]
    exact (((tendsto_order.mp hK).2 _ hh).and ((tendsto_order.mp hM).2 _ hh)).mono
      (fun _ h => ⟨h.1.le,h.2.le⟩)
  have hf := growing_error_vanishes b hb (Real.log (1+δ)) (Real.log_pos (by linarith only [hδ]))
  filter_upwards [hfin,hf,cutoff_eventual_small b hb,eventually_ge_atTop 16] with d hfin herr hbd hd k hk hkb
  by_cases hn : k < N
  · exact hfin k (Finset.mem_range.mpr hn)
  · have hdk : 3 ≤ d := by omega
    have hdR : (16:ℝ) ≤ d := by exact_mod_cast hd
    have hh : (k:ℝ) ≤ Real.log (d:ℝ)/4 := (by exact_mod_cast hkb : (k:ℝ) ≤ b d).trans hbd
    have hl : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
    have hp4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_d4]
    have hr : (k:ℝ) ≤ scale d/(16*Real.pi) := by
      apply (le_div_iff₀ (by positivity : 0 < 16*Real.pi)).mpr
      have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ 16*Real.pi by positivity)
      unfold scale
      nlinarith only [h,mul_le_mul_of_nonneg_right hp4 hl.le,
        mul_le_mul_of_nonneg_right hdR hl.le]
    have hr' : (k:ℝ) ≤ scale d/(8*Real.pi) := hr.trans
      (div_le_div_of_nonneg_left (scale_pos (by omega)).le (by positivity) (by linarith [Real.pi_pos]))
    have hkU := KOrder_uniform_upper_laplace d k hdk hk hr'
    have hmU := MOrder_uniform_upper_laplace d k hdk hk hr
    have hK : KUnrooted d k ≤ circleLaplacePrefactor k * Real.exp (KOrderError d k) := by
      apply (div_le_iff₀ (pow_pos (div_pos (scale_pos (by omega)) Real.pi_pos) k)).mpr
      unfold KOrderError; convert hkU using 1; ring
    have hM : MUnrooted d k ≤ circleLaplacePrefactor k * Real.exp (MOrderError d k) := by
      apply (div_le_iff₀ (pow_pos (div_pos (mul_pos (by norm_num) (scale_pos (by omega))) Real.pi_pos) k)).mpr
      unfold MOrderError; convert hmU using 1; ring
    have hpref := (hN k (Nat.le_of_not_gt hn)).le
    have aux (a : ℝ) (ha : a ≤ Real.log (1+δ)) :
        circleLaplacePrefactor k * Real.exp a ≤ 2+ε := by
      have he := Real.exp_le_exp.mpr ha
      rw [Real.exp_log (by linarith only [hδ] : 0 < 1+δ)] at he
      refine (mul_le_mul hpref he (Real.exp_nonneg _) (by linarith only [hδ]) ).trans ?_
      nlinarith only [hδ₂,mul_le_mul_of_nonneg_left hδ₁ hδ.le]
    exact ⟨hK.trans (aux _ (herr k hk hkb).1.le),hM.trans (aux _ (herr k hk hkb).2.le)⟩


private def orderRange (F : ℕ → ℕ → ℝ) (b : ℕ → ℕ) (d : ℕ) : Set ℝ :=
  F d '' Set.Icc 1 (b d)

private theorem orderRange_fin (F : ℕ → ℕ → ℝ) (b : ℕ → ℕ) (d : ℕ) :
    (orderRange F b d).Finite := (finite_Icc 1 (b d)).image _

private theorem extrema_limsup_liminf (F : ℕ → ℕ → ℝ) (b : ℕ → ℕ)
    (hb : ∀ᶠ d : ℕ in atTop, 1 ≤ b d)
    (hF : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ k, 1 ≤ k → k ≤ b d →
      1-ε ≤ F d k ∧ F d k ≤ 2+ε) :
    1 ≤ liminf (fun d => sInf (orderRange F b d)) atTop ∧
      limsup (fun d => sSup (orderRange F b d)) atTop ≤ 2 := by
  have hExt (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop,
      1-ε ≤ sInf (orderRange F b d) ∧ sSup (orderRange F b d) ≤ 2+ε ∧
      sInf (orderRange F b d) ≤ sSup (orderRange F b d) := by
    filter_upwards [hb,hF ε hε] with d hd h
    have he : F d 1 ∈ orderRange F b d := ⟨1,⟨le_rfl,hd⟩,rfl⟩
    have hne : (orderRange F b d).Nonempty := ⟨_,he⟩
    have hfin := orderRange_fin F b d
    refine ⟨le_csInf hne ?_,csSup_le hne ?_,
      (csInf_le hfin.bddBelow he).trans (le_csSup hfin.bddAbove he)⟩
    · rintro _ ⟨k,hk,rfl⟩
      exact (h k hk.1 hk.2).1
    · rintro _ ⟨k,hk,rfl⟩
      exact (h k hk.1 hk.2).2
  have h0 := hExt 1 zero_lt_one
  have hBL : IsBoundedUnder (· ≥ ·) atTop (fun d => sInf (orderRange F b d)) :=
    ⟨0,h0.mono fun _ h => by simpa using h.1⟩
  have hBU : IsBoundedUnder (· ≤ ·) atTop (fun d => sSup (orderRange F b d)) :=
    ⟨3,h0.mono fun _ h => by norm_num at h ⊢; exact h.2.1⟩
  have hCL : IsCoboundedUnder (· ≥ ·) atTop (fun d => sInf (orderRange F b d)) :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨3,h0.mono fun _ h => by
      norm_num at h ⊢
      exact h.2.2.trans h.2.1⟩
  have hCU : IsCoboundedUnder (· ≤ ·) atTop (fun d => sSup (orderRange F b d)) :=
    IsBoundedUnder.isCoboundedUnder_le ⟨0,h0.mono fun _ h => by
      norm_num at h ⊢
      exact h.1.trans h.2.2⟩
  refine ⟨(le_liminf_iff' hCL hBL).2 ?_,(limsup_le_iff' hCU hBU).2 ?_⟩
  · intro x hx
    exact (hExt (1-x) (sub_pos.mpr hx)).mono (fun _ h => by simpa only [sub_sub_cancel] using h.1)
  · intro x hx
    exact (hExt (x-2) (sub_pos.mpr hx)).mono (fun _ h => by simpa only [add_sub_cancel] using h.2.1)

open scoped Asymptotics

theorem growing_cutoff_normalized (b : ℕ → ℕ)
    (hb : (fun d : ℕ => (b d:ℝ)) =o[atTop]
      (fun d : ℕ => Real.log (d:ℝ)/Real.log (Real.log (d:ℝ)))) :
    Tendsto (fun d : ℕ => (b d:ℝ)*logLogRatio d) atTop (𝓝 0) := by
  apply hb.tendsto_div_nhds_zero.congr'
  exact Eventually.of_forall (fun d => by
    dsimp only [logLogRatio]
    rw [div_div_eq_mul_div,mul_div_assoc])

/-- The two raw-ratio min/max limits of the growing-order theorem. -/
theorem paper_growing_unrooted (b : ℕ → ℕ)
    (hpos : ∀ᶠ d : ℕ in atTop, 1 ≤ b d)
    (hb : (fun d : ℕ => (b d:ℝ)) =o[atTop]
      (fun d : ℕ => Real.log (d:ℝ)/Real.log (Real.log (d:ℝ)))) :
    1 ≤ liminf (fun d => sInf (orderRange KUnrooted b d)) atTop ∧
    limsup (fun d => sSup (orderRange KUnrooted b d)) atTop ≤ 2 ∧
    1 ≤ liminf (fun d => sInf (orderRange MUnrooted b d)) atTop ∧
    limsup (fun d => sSup (orderRange MUnrooted b d)) atTop ≤ 2 := by
  have hm := growing_cutoff_normalized b hb
  have hK := extrema_limsup_liminf KUnrooted b hpos (fun ε he => by
    filter_upwards [unrooted_uniform_lower b hm ε he, unrooted_uniform_upper_two b hm ε he] with d hL hU k hk hkb
    exact ⟨(hL k hk hkb).1,(hU k hk hkb).1⟩)
  have hM := extrema_limsup_liminf MUnrooted b hpos (fun ε he => by
    filter_upwards [unrooted_uniform_lower b hm ε he, unrooted_uniform_upper_two b hm ε he] with d hL hU k hk hkb
    exact ⟨(hL k hk hkb).2,(hU k hk hkb).2⟩)
  exact ⟨hK.1,hK.2,hM.1,hM.2⟩

private def halfLogCutoff (d : ℕ) : ℕ := ⌊Real.log (d:ℝ)/2⌋₊

private theorem halfLogCutoff_log_ratio :
    Tendsto (fun d : ℕ => Real.log (halfLogCutoff d : ℝ) / Real.log (d:ℝ))
      atTop (𝓝 0) := by
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natLog_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · filter_upwards [natLog_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with d hd
    have hbr : (1:ℝ) ≤ halfLogCutoff d := by
      exact_mod_cast (show 1 ≤ halfLogCutoff d from Nat.le_floor (by linarith))
    exact div_nonneg (Real.log_nonneg hbr) (by linarith)
  · filter_upwards [natLog_tendsto.eventually (eventually_ge_atTop (2:ℝ))] with d hd
    apply div_le_div_of_nonneg_right _ (by linarith)
    change Real.log (halfLogCutoff d : ℝ) ≤ Real.log (Real.log (d:ℝ))
    have hbr : (1:ℝ) ≤ halfLogCutoff d := by
      exact_mod_cast (show 1 ≤ halfLogCutoff d from Nat.le_floor (by linarith))
    have hf : (halfLogCutoff d : ℝ) ≤ Real.log (d:ℝ)/2 := Nat.floor_le (by linarith)
    exact Real.log_le_log (zero_lt_one.trans_le hbr) (by linarith)

theorem paper_growing_root (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (((k:ℝ) ≤ Real.log (d:ℝ)/4) →
        |(KOrder d k)^((k:ℝ)⁻¹)/scale d-1/Real.pi| < ε) ∧
      (((k:ℝ) ≤ Real.log (d:ℝ)/2) →
        |(MOrder d k)^((k:ℝ)⁻¹)/scale d-2/Real.pi| < ε) := by
  filter_upwards [KOrder_root_uniform_subpolynomial paperLogCutoff paperLogCutoff_log_ratio ε hε,
    MOrder_root_uniform_subpolynomial halfLogCutoff halfLogCutoff_log_ratio ε hε] with d hK hM k hk
  exact ⟨fun h => hK k hk (Nat.le_floor h),fun h => hM k hk (Nat.le_floor h)⟩


/-- The unmodified circle parameter in either upper bound is asymptotic to
the order throughout the logarithmic range. This permits the precise
Laplace prefactor with the original parameter, not merely with k. -/
theorem circle_parameter_ratios_tendsto {k : ℕ → ℕ}
    (hkr : ∀ᶠ d : ℕ in atTop, (k d:ℝ) ≤ Real.log (d:ℝ)/4)
    (hk : ∀ᶠ d : ℕ in atTop, 0 < k d) :
    Tendsto (fun d : ℕ => ((k d:ℝ)*(1+logLogRatio d))/(k d:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun d : ℕ => ((k d:ℝ)*(1+logLogRatio d)*
      (1+4*(epsScale d*(Real.pi*(k d:ℝ)/2))))/(k d:ℝ)) atTop (𝓝 1) := by
  have hL : Tendsto logLogRatio atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp natLog_tendsto
  have hLam : Tendsto (fun d => 1+logLogRatio d) atTop (𝓝 1) := by
    simpa only [add_zero] using hL.const_add (1:ℝ)
  have he : Tendsto (fun d : ℕ => epsScale d*(Real.pi*(k d:ℝ)/2)) atTop (𝓝 0) := by
    have hI : Tendsto (fun d : ℕ => (Real.pi/8)*(d:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_inv_atTop_zero : Tendsto
        (fun s : ℝ => s⁻¹) atTop (𝓝 0)).comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)).const_mul (Real.pi/8)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI
    · filter_upwards [eventually_ge_atTop 2] with d hd
      exact mul_nonneg (inv_nonneg.mpr (scale_pos hd).le) (by positivity)
    · filter_upwards [eventually_ge_atTop 2,hkr] with d hd hkr
      have hDp : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hl : 0 < Real.log (d:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
      have hs := mul_le_mul_of_nonneg_left hkr (show 0 ≤ Real.pi/2 by positivity)
      unfold epsScale scale
      rw [inv_mul_eq_div, show Real.pi/8*(d:ℝ)⁻¹ = (Real.pi/8)/(d:ℝ) by ring]
      apply (div_le_div_iff₀ (mul_pos hDp hl) hDp).mpr
      nlinarith only [mul_le_mul_of_nonneg_right hs hDp.le]
  have hE : Tendsto (fun d : ℕ => 1+4*(epsScale d*(Real.pi*(k d:ℝ)/2))) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using (he.const_mul (4:ℝ)).const_add (1:ℝ)
  refine ⟨hLam.congr' ?_,?_⟩
  · filter_upwards [hk] with d hd
    have hne : (k d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    simp only [mul_comm (k d:ℝ),mul_div_cancel_right₀ _ hne]
  · apply (by simpa only [mul_one] using hLam.mul hE :
      Tendsto (fun d => (1+logLogRatio d)*(1+4*(epsScale d*(Real.pi*(k d:ℝ)/2)))) atTop (𝓝 1)).congr'
    filter_upwards [hk] with d hd
    have hne : (k d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    rw [mul_assoc,mul_comm (k d:ℝ),mul_div_cancel_right₀ _ hne]

end FHKL.MarkovV091
