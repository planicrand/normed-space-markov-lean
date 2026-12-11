import FHKLProportionalComparison
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
open Set Filter Real MeasureTheory FHKL.MarkovV09

set_option maxHeartbeats 900000
open scoped Topology Interval

noncomputable section
namespace FHKL.MarkovV091.Proportional

/-- Continuum logarithmic pressure at an ordinary positive radius. -/
def cotIntegralPressure (r : ℝ) : ℝ :=
  (2/Real.pi) * ∫ θ in 0..(Real.pi/2), Real.log (1+r*Real.cot θ)

private def f (r θ : ℝ) : ℝ := Real.log (1+r*Real.cot θ)

private theorem f_integrable (r : ℝ) : IntervalIntegrable (f r) volume 0 (Real.pi/2) := by
  have hsin : MeromorphicOn Real.sin [[(0:ℝ), Real.pi/2]] :=
    analyticOnNhd_sin.meromorphicOn
  have hcos : MeromorphicOn Real.cos [[(0:ℝ), Real.pi/2]] :=
    analyticOnNhd_cos.meromorphicOn
  have hc : MeromorphicOn (fun _ : ℝ => r) [[(0:ℝ), Real.pi/2]] :=
    analyticOnNhd_const.meromorphicOn
  have h1 : MeromorphicOn (fun _ : ℝ => (1:ℝ)) [[(0:ℝ), Real.pi/2]] :=
    analyticOnNhd_const.meromorphicOn
  change IntervalIntegrable (fun θ : ℝ => Real.log (1+r*Real.cot θ)) volume 0 (Real.pi/2)
  simpa only [Real.cot_eq_cos_div_sin, Function.comp_def] using
    (h1.fun_add (hc.fun_mul (hcos.fun_div hsin))).intervalIntegrable_log

private theorem cot_nonnegative {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi/2)) :
    0 ≤ Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])).le

private theorem f_nonneg {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Ioc 0 (Real.pi/2)) :
    0 ≤ f r θ :=
  Real.log_nonneg (by linarith [mul_nonneg hr (cot_nonnegative hθ)])

private theorem f_antitone {r : ℝ} (hr : 0 ≤ r) : AntitoneOn (f r) (Ioc 0 (Real.pi/2)) := by
  intro a ha b hb hab
  have hcos := Real.antitoneOn_cos
    (show a ∈ Icc 0 Real.pi from ⟨ha.1.le, by linarith [ha.2,Real.pi_pos]⟩)
    (show b ∈ Icc 0 Real.pi from ⟨hb.1.le, by linarith [hb.2,Real.pi_pos]⟩) hab
  have hsin := Real.monotoneOn_sin
    (show a ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [ha.1,Real.pi_pos], ha.2⟩)
    (show b ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hb.1,Real.pi_pos], hb.2⟩)
    hab
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have hc : 0 ≤ Real.cos a :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1,Real.pi_pos], ha.2⟩
  have hcot : Real.cot b ≤ Real.cot a := by
    simp only [Real.cot_eq_cos_div_sin]
    exact (div_le_div_of_nonneg_right hcos (hs.le.trans hsin)).trans
      (div_le_div_of_nonneg_left hc hs hsin)
  unfold f
  exact Real.log_le_log (by linarith [mul_nonneg hr (cot_nonnegative hb)])
    (add_le_add_left (mul_le_mul_of_nonneg_left hcot hr) _)

private def mesh (d : ℕ) : ℝ := Real.pi / (2*(d:ℝ)+1)
private def endpoint (d : ℕ) : ℝ := mesh d * d

private theorem mesh_pos (d : ℕ) : 0 < mesh d := by unfold mesh; positivity
private theorem end_le (d : ℕ) : endpoint d ≤ Real.pi/2 := by
  rw [endpoint, mesh, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2*(d:ℝ)+1)]
  nlinarith [Real.pi_pos]

private theorem grid_integral_comp {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    {d : ℕ} (h1 : 1 ≤ d) (hd : s * d ≤ Real.pi/2) :
    let S := s * ∑ i ∈ Finset.range d, f r (s*((i:ℝ)+1))
    S ≤ (∫ θ in 0..(s*d), f r θ) ∧
    (∫ θ in s..(s*d), f r θ) ≤ S := by
  classical
  let a : ℕ → ℝ := fun i => s*i
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = s := by simp [a]
  have ha : Monotone a := fun _ _ h => mul_le_mul_of_nonneg_left (by exact_mod_cast h) hs.le
  have hi {i j : ℕ} (hij : i ≤ j) (hj : j ≤ d) :
      IntervalIntegrable (f r) volume (a i) (a j) := by
    apply (f_integrable r).mono_set
    rw [uIcc_of_le (ha hij), uIcc_of_le (by linarith [Real.pi_pos])]
    exact Icc_subset_Icc (by dsimp [a]; positivity) ((ha hj).trans hd)
  have hw (i : ℕ) : a (i+1) - a i = s := by simp [a, Nat.cast_add, mul_add]
  dsimp
  constructor
  · rw [← ha0, ← intervalIntegral.sum_integral_adjacent_intervals (a:=a)
      (fun i h => hi (Nat.le_succ _) h), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hx
    have hx' : i+1 ≤ d := Finset.mem_range.mp hx
    have hstep (x : ℝ) (hx : x ∈ Ioo (a i) (a (i+1))) :
        f r (a (i+1)) ≤ f r x := by
      have hrange : a (i+1) ≤ Real.pi/2 := (ha hx').trans hd
      have hapos : 0 ≤ a i := by dsimp [a]; positivity
      exact f_antitone hr ⟨hapos.trans_lt hx.1,hx.2.le.trans hrange⟩
        ⟨hapos.trans_lt (hx.1.trans hx.2),hrange⟩ hx.2.le
    have hb := intervalIntegral.integral_mono_on_of_le_Ioo (ha (Nat.le_succ i))
      (by simp : IntervalIntegrable (fun _ : ℝ => f r (a (i+1))) volume (a i) (a (i+1)))
      (hi (Nat.le_succ _) hx') hstep
    rw [intervalIntegral.integral_const, hw, smul_eq_mul] at hb
    simpa only [a, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hb
  · have heq : (∫ θ in s..(s*d), f r θ) =
        ∑ i ∈ Finset.Ico 1 d, ∫ θ in a i..a (i+1), f r θ := by
      calc
        _ = (∫ θ in a 1..a d, f r θ) := by rw [ha1]
        _ = _ := (intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=a) h1
          (fun i h => hi (Nat.le_succ i) (Nat.succ_le_of_lt h.2))).symm
    rw [heq, Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ Finset.Ico 1 d, s * f r (a i) := by
        apply Finset.sum_le_sum
        intro i h
        have h' := Finset.mem_Ico.mp h
        have hai : 0 < a i := mul_pos hs (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h'.1))
        have hrange : a (i+1) ≤ Real.pi/2 := (ha (Nat.succ_le_of_lt h'.2)).trans hd
        have hstep (x : ℝ) (hx : x ∈ Ioo (a i) (a (i+1))) :
            f r x ≤ f r (a i) :=
          f_antitone hr ⟨hai,hx.1.le.trans (hx.2.le.trans hrange)⟩
            ⟨hai.trans hx.1,hx.2.le.trans hrange⟩ hx.1.le
        simpa only [intervalIntegral.integral_const, hw, smul_eq_mul] using
          intervalIntegral.integral_mono_on_of_le_Ioo (ha (Nat.le_succ i))
            (hi (Nat.le_succ _) (Nat.succ_le_of_lt h'.2)) (by simp) hstep
      _ ≤ _ := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [a, Nat.cast_add, Nat.cast_one, add_comm (1:ℝ)]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i h
          exact Finset.mem_range.mpr ((Finset.mem_range.mp h).trans_le (Nat.sub_le _ _))
        · intro i h _
          have h' : i+1 ≤ d := Finset.mem_range.mp h
          have hb : a (i+1) ∈ Ioc 0 (Real.pi/2) :=
            ⟨by dsimp [a]; positivity, (ha h').trans hd⟩
          simpa only [a, Nat.cast_add, Nat.cast_one] using mul_nonneg hs.le (f_nonneg hr hb)


private theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => 2*(d:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
      (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop))
  exact tendsto_const_nhds.div_atTop h

private theorem endpoint_tendsto : Tendsto endpoint atTop (𝓝 (Real.pi/2)) := by
  have h := (tendsto_const_nhds (x := Real.pi/2) (f := (atTop : Filter ℕ))).sub
    (mesh_tendsto.div_const 2)
  convert h using 1
  · ext d
    unfold endpoint mesh
    field_simp
    ring
  · norm_num

private theorem meshLog_sum_tendsto (r : ℝ) (hr : 0 < r) :
    Tendsto (fun d : ℕ => mesh d * ∑ i ∈ Finset.range d, f r (mesh d*((i:ℝ)+1)))
      atTop (𝓝 (∫ θ in 0..(Real.pi/2), f r θ)) := by
  let A := fun y : ℝ => ∫ θ in 0..y, f r θ
  have hc : ContinuousOn A (Icc 0 (Real.pi/2)) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (f_integrable r)
      (left_mem_uIcc : (0:ℝ) ∈ [[(0:ℝ),Real.pi/2]])
    rwa [uIcc_of_le (by linarith [Real.pi_pos])] at h
  have he : ∀ᶠ d : ℕ in atTop, endpoint d ∈ Icc 0 (Real.pi/2) :=
    Filter.Eventually.of_forall (fun d => ⟨mul_nonneg (mesh_pos d).le (Nat.cast_nonneg _),end_le d⟩)
  have hm : ∀ᶠ d : ℕ in atTop, mesh d ∈ Icc 0 (Real.pi/2) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hb : mesh d ≤ endpoint d := by
      simpa only [mul_one, endpoint] using mul_le_mul_of_nonneg_left hd' (mesh_pos d).le
    exact ⟨(mesh_pos d).le, hb.trans (end_le d)⟩
  have he' := (hc _ ⟨by linarith [Real.pi_pos],le_rfl⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨endpoint_tendsto,he⟩)
  have hm' := (hc _ ⟨le_rfl,by linarith [Real.pi_pos]⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨mesh_tendsto,hm⟩)
  have hAe : Tendsto (fun d => A (endpoint d)) atTop (𝓝 (A (Real.pi/2))) := he'
  have hAm : Tendsto (fun d => A (mesh d)) atTop (𝓝 0) := by
    simpa [A] using hm'
  have hlo : Tendsto (fun d => A (endpoint d) - A (mesh d)) atTop (𝓝 (A (Real.pi/2))) := by
    simpa only [sub_zero] using hAe.sub hAm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hAe ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℕ),hm,he] with d h1 hm he
    have hint (y : ℝ) (hy : y ∈ Icc 0 (Real.pi/2)) :
        IntervalIntegrable (f r) volume 0 y := by
      apply (f_integrable r).mono_set
      rw [uIcc_of_le hy.1, uIcc_of_le (by linarith [Real.pi_pos])]
      exact Icc_subset_Icc le_rfl hy.2
    change (∫ θ in 0..endpoint d, f r θ) - (∫ θ in 0..mesh d, f r θ) ≤ _
    rw [intervalIntegral.integral_interval_sub_left (hint _ he) (hint _ hm)]
    exact (grid_integral_comp hr.le (mesh_pos d) h1 (end_le d)).2
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with d h1
    exact (grid_integral_comp hr.le (mesh_pos d) h1 (end_le d)).1

/-- The cotangent pressure converges to the manuscript integral, including
control of the logarithmic singularity via the interval primitive. -/
theorem cotLogPressure_pointwise_tendsto (u : ℝ) :
    Tendsto (fun d => cotLogPressure d u) atTop
      (𝓝 (cotIntegralPressure (Real.exp u))) := by
  have h := (meshLog_sum_tendsto (Real.exp u) (Real.exp_pos _)).div
    endpoint_tendsto (by linarith [Real.pi_pos] : Real.pi/2 ≠ 0)
  unfold cotIntegralPressure
  have hval : (∫ θ in (0:ℝ)..(Real.pi/2), f (Real.exp u) θ) / (Real.pi/2) =
      (2/Real.pi) * ∫ θ in (0:ℝ)..(Real.pi/2), f (Real.exp u) θ := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  unfold cotLogPressure endpoint
  have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hd)
  rw [Real.log_prod (Finset.range d) (fun i => 1+Real.exp u*cotWeight d i) (fun i hi => by
    have := cotWeight_pos (Finset.mem_range.mp hi : i < d)
    positivity)]
  have hs : (∑ i ∈ Finset.range d, f (Real.exp u) (mesh d * ((i:ℝ)+1))) =
      ∑ i ∈ Finset.range d, Real.log (1+Real.exp u*FHKL.MarkovV09.cotWeight d i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [f,mesh,FHKL.MarkovV09.cotWeight,div_mul_eq_mul_div]
  change mesh d * (∑ i ∈ Finset.range d, f (Real.exp u) (mesh d*((i:ℝ)+1))) /
    (mesh d * (d:ℝ)) = _
  rw [hs]
  field_simp [(mesh_pos d).ne',hdn]


private theorem log_affine_exp_diff_bound {c x y : ℝ} (hc : 0 ≤ c) (hxy : x ≤ y) :
    0 ≤ Real.log (1+Real.exp y*c) - Real.log (1+Real.exp x*c) ∧
    Real.log (1+Real.exp y*c) - Real.log (1+Real.exp x*c) ≤ y-x := by
  have hx : 0 < 1+Real.exp x*c := by positivity
  have hy : 0 < 1+Real.exp y*c := by positivity
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hx
      (add_le_add_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy) hc) _))
  · have he : Real.exp (y-x) ≥ 1 :=
      Real.one_le_exp (sub_nonneg.mpr hxy)
    have hp : 1+Real.exp y*c ≤ Real.exp (y-x)*(1+Real.exp x*c) := by
      rw [mul_add, mul_one, ← mul_assoc, ← Real.exp_add]
      simp only [sub_add_cancel]
      exact add_le_add_right he _
    have hh := Real.log_le_log hy hp
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_exp] at hh
    linarith

private theorem abs_log_affine_exp_diff_bound {c x y : ℝ} (hc : 0 ≤ c) :
    |Real.log (1+Real.exp x*c)-Real.log (1+Real.exp y*c)| ≤ |x-y| := by
  rcases le_total y x with h | h
  · have hh := log_affine_exp_diff_bound hc h
    rw [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2
  · rw [abs_sub_comm (Real.log (1+Real.exp x*c)), abs_sub_comm x y]
    have hh := log_affine_exp_diff_bound hc h
    rw [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2

theorem cotLogPressure_lipschitz (d : ℕ) : LipschitzWith 1 (cotLogPressure d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  by_cases hd : d = 0
  · simp [hd, cotLogPressure]
  have hd' : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  unfold cotLogPressure
  have hh (u : ℝ) : Real.log (∏ i ∈ Finset.range d, (1+Real.exp u*cotWeight d i)) =
      ∑ i ∈ Finset.range d, Real.log (1+Real.exp u*cotWeight d i) := by
    apply Real.log_prod
    intro i hi
    have := cotWeight_pos (Finset.mem_range.mp hi)
    positivity
  rw [hh x, hh y, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)⁻¹),
    ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  calc
    _ ≤ (d:ℝ)⁻¹ * ∑ _i ∈ Finset.range d, |x-y| := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum (fun i hi => abs_log_affine_exp_diff_bound
        (cotWeight_pos (Finset.mem_range.mp hi)).le)
    _ = _ := by simp [nsmul_eq_mul, hd'.ne']

/-- Local uniform convergence of the actual proportional pressure. -/
theorem cotLogPressure_tendstoUniformlyOn {S : Set ℝ} (hS : IsCompact S) :
    TendstoUniformlyOn cotLogPressure (fun u => cotIntegralPressure (Real.exp u)) atTop S := by
  have hEq : Equicontinuous cotLogPressure :=
    (LipschitzWith.uniformEquicontinuous _ _ cotLogPressure_lipschitz).equicontinuous
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have he' : Equicontinuous (fun d (u : S) => cotLogPressure d u) :=
    (equicontinuous_restrict_iff cotLogPressure).mpr
      (((equicontinuousOn_univ cotLogPressure).mpr hEq).mono (subset_univ S))
  apply UniformFun.tendsto_iff_tendstoUniformly.mp
    ((he'.tendsto_uniformFun_iff_pi atTop (fun u : S => cotIntegralPressure (Real.exp u))).mpr ?_)
  exact tendsto_pi_nhds.mpr (fun u => cotLogPressure_pointwise_tendsto u)


private def integrandSlope (u θ : ℝ) : ℝ :=
  Real.exp u * Real.cot θ / (1+Real.exp u * Real.cot θ)

/-- Logarithmic derivative of the limiting cotangent pressure. -/
def cotIntegralSlope (u : ℝ) : ℝ :=
  (2/Real.pi) * ∫ θ in 0..(Real.pi/2), integrandSlope u θ

private theorem integrandSlope_measurable (u : ℝ) : Measurable (integrandSlope u) := by
  unfold integrandSlope
  simp only [Real.cot_eq_cos_div_sin]
  fun_prop

private theorem integrandSlope_unit_bounds (u : ℝ) {θ : ℝ} (hθ : θ ∈ Ioc 0 (Real.pi/2)) :
    0 ≤ integrandSlope u θ ∧ integrandSlope u θ ≤ 1 := by
  unfold integrandSlope
  have ht := mul_nonneg (Real.exp_nonneg u) (cot_nonnegative hθ)
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith

private theorem log_weight_hasDerivAt (u θ : ℝ) (hθ : θ ∈ Ioc 0 (Real.pi/2)) :
    HasDerivAt (fun v : ℝ => f (Real.exp v) θ) (integrandSlope u θ) u := by
  have hn : 0 < 1 + Real.exp u * Real.cot θ := by have := cot_nonnegative hθ; positivity
  have hd := ((Real.hasDerivAt_exp u).mul_const (Real.cot θ)).const_add 1
  exact hd.log hn.ne'

theorem cotIntegralPressure_hasDerivAt_logarithmic (u : ℝ) :
    HasDerivAt (fun v : ℝ => cotIntegralPressure (Real.exp v)) (cotIntegralSlope u) u := by
  have hf (v : ℝ) : IntervalIntegrable (f (Real.exp v)) volume 0 (Real.pi/2) := f_integrable _
  have hu : Ι (0:ℝ) (Real.pi/2) = Ioc 0 (Real.pi/2) := uIoc_of_le (by positivity)
  have hh := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun v θ => f (Real.exp v) θ) (F' := integrandSlope) (bound := fun _ => (1:ℝ))
    (ε := 1) (by norm_num) (Eventually.of_forall (fun v => (intervalIntegrable_iff.mp (hf v)).aestronglyMeasurable)) (hf u) ((integrandSlope_measurable u).aestronglyMeasurable)
    (Eventually.of_forall (fun θ hθ v _ => by
      rw [hu] at hθ
      have h := integrandSlope_unit_bounds v hθ
      exact (abs_of_nonneg h.1).trans_le h.2))
    (by simp)
    (Eventually.of_forall (fun θ hθ v _ => by rw [hu] at hθ; exact log_weight_hasDerivAt v θ hθ))
  exact hh.2.const_mul _


private theorem slope_continuous : Continuous (fun v => cotIntegralSlope v) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  unfold cotIntegralSlope
  apply continuousAt_const.mul
  have hu : Ι (0:ℝ) (Real.pi/2) = Ioc 0 (Real.pi/2) := uIoc_of_le (by positivity)
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall (fun x => (integrandSlope_measurable x).aestronglyMeasurable)
  · exact Eventually.of_forall (fun x => Eventually.of_forall (fun θ hθ => by
      rw [hu] at hθ
      have h := integrandSlope_unit_bounds x hθ
      exact (abs_of_nonneg h.1).trans_le h.2))
  · simp
  · exact Eventually.of_forall (fun θ hθ => by
      rw [hu] at hθ
      unfold integrandSlope
      have h : ContinuousAt (fun x : ℝ => Real.exp x * Real.cot θ) v :=
        Real.continuous_exp.continuousAt.mul continuousAt_const
      exact h.div (continuousAt_const.add h)
        (ne_of_gt (by have := cot_nonnegative hθ; positivity : 0 < 1+Real.exp v*Real.cot θ)))

private theorem slope_intervalIntegrable (u : ℝ) :
    IntervalIntegrable (integrandSlope u) volume 0 (Real.pi/2) := by
  have hb : (0:ℝ) ≤ Real.pi/2 := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  apply (integrableOn_const (C := (1:ℝ)) (measure_Ioc_lt_top.ne)).mono'
  · exact (integrandSlope_measurable u).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc :
        MeasurableSet (Ioc (0:ℝ) (Real.pi/2)))] with θ hθ
    have h := integrandSlope_unit_bounds u hθ
    exact (abs_of_nonneg h.1).trans_le h.2

private theorem cot_positive {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
    0 < Real.cot θ := by
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)
    (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))

theorem cotIntegralSlope_strictMono : StrictMono cotIntegralSlope := by
  intro u v huv
  have hθ (θ : ℝ) (hθ : θ ∈ Ioc 0 (Real.pi/2)) :
      integrandSlope u θ ≤ integrandSlope v θ := by
    have hc := cot_nonnegative hθ
    unfold integrandSlope
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr huv.le) hc]
  have hs (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
      integrandSlope u θ < integrandSlope v θ := by
    have hc := cot_positive hθ
    unfold integrandSlope
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr huv) hc]
  unfold cotIntegralSlope
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply intervalIntegral.integral_lt_integral_of_ae_le_of_measure_setOf_lt_ne_zero
    (by positivity) (slope_intervalIntegrable u) (slope_intervalIntegrable v)
  · exact (ae_restrict_mem measurableSet_Ioc).mono hθ
  · have hm : 0 < (volume : Measure ℝ).restrict (Ioc 0 (Real.pi/2)) (Ioo 0 (Real.pi/2)) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self,
        Real.volume_Ioo, ENNReal.ofReal_pos]
      exact sub_pos.mpr (div_pos Real.pi_pos (by norm_num))
    exact ne_of_gt (hm.trans_le (measure_mono (fun θ h => hs θ h)))

private theorem slope_tendsto_integral_aux {l : Filter ℝ} [l.IsCountablyGenerated] {a : ℝ}
    (ht : ∀ θ ∈ Ioo (0:ℝ) (Real.pi/2), Tendsto (fun x => integrandSlope x θ) l (𝓝 a)) :
    Tendsto cotIntegralSlope l (𝓝 a) := by
  unfold cotIntegralSlope
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (l := l) (F := integrandSlope) (f := fun _ => a) (a := 0) (b := Real.pi/2) (μ := volume)
    (fun _ => (1:ℝ))
    (Eventually.of_forall (fun u => (integrandSlope_measurable u).aestronglyMeasurable))
    (Eventually.of_forall (fun u => Eventually.of_forall (fun θ hθ => by
      rw [uIoc_of_le (by positivity)] at hθ
      have h := integrandSlope_unit_bounds u hθ
      exact (abs_of_nonneg h.1).trans_le h.2)))
    (by simp) (by
      have hn : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ Real.pi/2 :=
        (ae_iff.mpr (by simp))
      filter_upwards [hn] with θ hθ h
      rw [uIoc_of_le (by positivity)] at h
      exact ht θ ⟨h.1,lt_of_le_of_ne h.2 hθ⟩)
  convert h.const_mul (2/Real.pi) using 1
  simp [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

theorem cotIntegralSlope_tendsto_atBot :
    Tendsto cotIntegralSlope atBot (𝓝 0) := by
  apply slope_tendsto_integral_aux
  intro θ _
  have h : Tendsto (fun u => Real.exp u * Real.cot θ) atBot (𝓝 0) := by
    simpa only [zero_mul] using Real.tendsto_exp_atBot.mul_const (Real.cot θ)
  have h1 : Tendsto (fun u => 1+Real.exp u*Real.cot θ) atBot (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h
  simpa only [integrandSlope, zero_div] using h.div h1 one_ne_zero

theorem cotIntegralSlope_tendsto_atTop :
    Tendsto cotIntegralSlope atTop (𝓝 1) := by
  apply slope_tendsto_integral_aux
  intro θ hθ
  have hc := cot_positive hθ
  have h : Tendsto (fun u => Real.exp u * Real.cot θ) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_mul_const hc
  have h1 : Tendsto (fun u => 1+Real.exp u*Real.cot θ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ h
  have hi : Tendsto (fun u => (1+Real.exp u*Real.cot θ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp h1
  have hh : Tendsto (fun u => 1-(1+Real.exp u*Real.cot θ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hi
  refine hh.congr fun u => ?_
  unfold integrandSlope
  field_simp [show 1+Real.exp u*Real.cot θ ≠ 0 by positivity]
  ring

theorem existsUnique_cotIntegralSlope_eq {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
    ∃! u : ℝ, cotIntegralSlope u = α := by
  obtain ⟨a, h₁⟩ := (cotIntegralSlope_tendsto_atBot.eventually_lt_const ha).exists
  obtain ⟨b, h₂⟩ := (cotIntegralSlope_tendsto_atTop.eventually_const_lt ha').exists
  have hab := cotIntegralSlope_strictMono.lt_iff_lt.mp (h₁.trans h₂)
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab.le slope_continuous.continuousOn
    (show α ∈ Icc (cotIntegralSlope a) (cotIntegralSlope b) from ⟨h₁.le,h₂.le⟩)
  exact ⟨c,hc,fun y hy => cotIntegralSlope_strictMono.injective (hy.trans hc.symm)⟩


theorem cotIntegralSlope_zero : cotIntegralSlope 0 = 1/2 := by
  let b := Real.pi/2
  let s := integrandSlope 0
  have hb : 0 < b := by dsimp [b]; positivity
  have hs (θ : ℝ) (hθ : θ ∈ Ioo 0 b) : s θ + s (b-θ) = 1 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos,show b=Real.pi/2 from rfl])
    have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1,Real.pi_pos], hθ.2⟩
    dsimp only [s, integrandSlope, b]
    rw [Real.exp_zero, one_mul, one_mul, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have hden : Real.sin θ+Real.cos θ ≠ 0 := (add_pos hsin hcos).ne'
    have hden₁ : 1+Real.cos θ/Real.sin θ ≠ 0 := by positivity
    have hden₂ : 1+Real.sin θ/Real.cos θ ≠ 0 := by positivity
    field_simp [hden, hsin.ne', hcos.ne', hden₁,hden₂]
    ring
  have hflip : (∫ θ in 0..b, s (b-θ)) = ∫ θ in 0..b, s θ := by
    rw [intervalIntegral.integral_comp_sub_left, sub_self,sub_zero]
  have hflipInt : IntervalIntegrable (fun θ => s (b-θ)) volume 0 b := by
    have h0 : IntervalIntegrable s volume (b-b) (b-0) := by
      simpa only [sub_self,sub_zero] using slope_intervalIntegrable 0
    simpa only [sub_self, sub_zero] using (h0.comp_sub_left b).symm
  have hm : (∫ θ in 0..b, (s θ+s (b-θ))) = ∫ _ in 0..b, (1:ℝ) := by
    apply intervalIntegral.integral_congr_ae
    have hn : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hn] with θ hθ hh
    rw [uIoc_of_le hb.le] at hh
    exact hs θ ⟨hh.1, lt_of_le_of_ne hh.2 hθ⟩
  rw [intervalIntegral.integral_add (slope_intervalIntegrable 0) hflipInt, hflip,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,mul_one] at hm
  change (2/Real.pi)*(∫ θ in 0..b, s θ) = 1/2
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  dsimp only [b] at hm
  field_simp [Real.pi_ne_zero]
  linarith

end FHKL.MarkovV091.Proportional
