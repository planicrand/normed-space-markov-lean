import MarkovKOrderSublinear
import FHKLHarrisLift
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

noncomputable section
namespace FHKL.MarkovV091

def powerOrder (α : ℝ) (d : ℕ) : ℕ := ⌊(d : ℝ)^α⌋₊

theorem powerOrder_tendsto_atTop {α : ℝ} (ha : 0 < α) :
    Tendsto (powerOrder α) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

theorem powerOrder_pos {α : ℝ} (ha : 0 < α) :
    ∀ᶠ d in atTop, 0 < powerOrder α d :=
  (powerOrder_tendsto_atTop ha).eventually (eventually_gt_atTop 0)

theorem powerOrder_ratio_of_rpow {α : ℝ} (ha : 0 < α) :
    Tendsto (fun d : ℕ => (powerOrder α d : ℝ) / (d : ℝ)^α) atTop (𝓝 1) :=
  (tendsto_nat_floor_div_atTop (R := ℝ)).comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

theorem powerOrder_ratio {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    Tendsto (fun d : ℕ => (powerOrder α d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun d : ℕ => (d:ℝ)^(-(1-α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  have h := (powerOrder_ratio_of_rpow ha).mul hpow
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with d hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [show -(1-α) = α-1 by ring, Real.rpow_sub hd', Real.rpow_one]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hd' α)]

theorem powerOrder_logRatio {α : ℝ} (ha : 0 < α) :
    Tendsto (fun d : ℕ => Real.log ((d : ℝ) / (powerOrder α d : ℝ)) /
      Real.log (d : ℝ)) atTop (𝓝 (1-α)) := by
  have hcast : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  have hq : Tendsto (fun d : ℕ => Real.log ((powerOrder α d : ℝ)/(d:ℝ)^α))
      atTop (𝓝 0) := by
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp
      (powerOrder_ratio_of_rpow ha)
  have h := (tendsto_const_nhds (x := (1-α : ℝ))).sub (hq.div_atTop hlog)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℕ), powerOrder_pos ha] with d hd hk
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) := zero_lt_one.trans hd'
  have hkp : 0 < (powerOrder α d : ℝ) := by exact_mod_cast hk
  have hld : Real.log (d:ℝ) ≠ 0 := (Real.log_pos hd').ne'
  change 1-α - Real.log ((powerOrder α d:ℝ)/(d:ℝ)^α) / Real.log (d:ℝ) =
    Real.log ((d:ℝ)/(powerOrder α d:ℝ)) / Real.log (d:ℝ)
  rw [Real.log_div hkp.ne' (Real.rpow_pos_of_pos hdp _).ne', Real.log_rpow hdp,
    Real.log_div hdp.ne' hkp.ne']
  field_simp [hld]
  ring

/-- A sharp rate on d log(d/k) at floor(d^α) becomes (1−α) times the rate on d log d. -/
theorem powerOrder_renormalize (a : ℕ → ℝ) {L α : ℝ} (ha : 0 < α) (hb : α < 1)
    (h : Tendsto (fun d : ℕ => a d / ((d:ℝ)*Real.log ((d:ℝ)/(powerOrder α d:ℝ))))
      atTop (𝓝 L)) :
    Tendsto (fun d : ℕ => a d / ((d:ℝ)*Real.log (d:ℝ)))
      atTop (𝓝 ((1-α)*L)) := by
  have h' := (powerOrder_logRatio ha).mul h
  refine h'.congr' ?_
  have he : ∀ᶠ d : ℕ in atTop, 0 < Real.log ((d:ℝ)/(powerOrder α d:ℝ)) := by
    have hsmall := (tendsto_order.mp (powerOrder_ratio ha hb)).2 1 zero_lt_one
    filter_upwards [hsmall, powerOrder_pos ha, eventually_gt_atTop (0:ℕ)] with d hlt hp hd
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
    have hp' : 0 < (powerOrder α d : ℝ) := by exact_mod_cast hp
    exact Real.log_pos ((one_lt_div hp').2 ((div_lt_one hd').1 hlt))
  filter_upwards [he] with d hed
  field_simp [hed.ne']

theorem powerOrder_normed_tendsto (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    Tendsto (fun d : ℕ =>
      (FHKL.NormMarkov.markovConstant X d (powerOrder α d)) ^ ((powerOrder α d : ℝ)⁻¹) /
      ((d:ℝ)*Real.log (d:ℝ))) atTop
      (𝓝 ((1-α)*(2*FHKL.NormGeometry.initialSlope X / Real.pi))) :=
  powerOrder_renormalize _ ha hb
    (FHKL.MarkovV09.normed_markov_sublinear_tendsto X (powerOrder_pos ha) (powerOrder_ratio ha hb))

theorem powerOrder_MOrder_tendsto {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    Tendsto (fun d : ℕ =>
      (FHKL.MOrder d (powerOrder α d)) ^ ((powerOrder α d : ℝ)⁻¹) /
      ((d:ℝ)*Real.log (d:ℝ))) atTop (𝓝 ((1-α)*(2/Real.pi))) :=
  powerOrder_renormalize _ ha hb
    (Harris.MOrder_sublinear_tendsto (powerOrder_pos ha) (powerOrder_ratio ha hb))

theorem powerOrder_KOrder_tendsto {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    Tendsto (fun d : ℕ =>
      (FHKL.KOrder d (powerOrder α d)) ^ ((powerOrder α d : ℝ)⁻¹) /
      ((d:ℝ)*Real.log (d:ℝ))) atTop (𝓝 ((1-α)*(1/Real.pi))) :=
  powerOrder_renormalize _ ha hb
    (FHKL.MarkovV09.KOrder_sublinear_tendsto (powerOrder_pos ha) (powerOrder_ratio ha hb))

end FHKL.MarkovV091

#print axioms FHKL.MarkovV091.powerOrder_ratio
#print axioms FHKL.MarkovV091.powerOrder_logRatio
#print axioms FHKL.MarkovV091.powerOrder_renormalize

#print axioms FHKL.MarkovV091.powerOrder_normed_tendsto
#print axioms FHKL.MarkovV091.powerOrder_MOrder_tendsto

#print axioms FHKL.MarkovV091.powerOrder_KOrder_tendsto
