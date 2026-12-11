import FHKLCotPressureLimit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

open Set Filter Real FHKL.MarkovV09
open scoped Topology

noncomputable section
namespace FHKL.MarkovV091.Proportional
set_option maxHeartbeats 1200000

private theorem convexOn_logAffineExp {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ univ (fun u : ℝ => Real.log (1+Real.exp u*c)) := by
  have h (u : ℝ) : HasDerivAt (fun v : ℝ => Real.log (1+Real.exp v*c))
      (Real.exp u*c/(1+Real.exp u*c)) u :=
    (((Real.hasDerivAt_exp u).mul_const c).const_add 1).log (by positivity)
  apply Monotone.convexOn_univ_of_deriv (fun u => (h u).differentiableAt)
  intro x y hxy
  rw [(h x).deriv, (h y).deriv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxy) hc]

theorem cotLogPressure_convex (d : ℕ) : ConvexOn ℝ univ (cotLogPressure d) := by
  have he (u : ℝ) : cotLogPressure d u =
      (d:ℝ)⁻¹ * ∑ i ∈ Finset.range d, Real.log (1+Real.exp u*cotWeight d i) := by
    unfold cotLogPressure
    rw [Real.log_prod (Finset.range d) _ (fun i hi => by
      have := cotWeight_pos (Finset.mem_range.mp hi)
      positivity)]
  rw [show cotLogPressure d = fun u : ℝ =>
    (d:ℝ)⁻¹ * ∑ i ∈ Finset.range d, Real.log (1+Real.exp u*cotWeight d i) from funext he]
  apply ConvexOn.smul (by positivity : 0 ≤ (d:ℝ)⁻¹)
  have h (s : Finset ℕ) (hs : s ⊆ Finset.range d) :
      ConvexOn ℝ univ (fun u : ℝ => ∑ i ∈ s, Real.log (1+Real.exp u*cotWeight d i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0:ℝ) (convex_univ : Convex ℝ univ)
    | insert i s hi ih =>
      simpa only [Finset.sum_insert hi, Pi.add_apply] using
        (convexOn_logAffineExp (cotWeight_pos (Finset.mem_range.mp (hs (Finset.mem_insert_self _ _)))).le).add
          (ih (fun j hj => hs (Finset.mem_insert_of_mem hj)))
  exact h _ subset_rfl

private def tilt (P : ℝ → ℝ) (α u : ℝ) : ℝ := P u - α*u

private theorem tilt_convex {P : ℝ → ℝ} (hP : ConvexOn ℝ univ P) (α : ℝ) :
    ConvexOn ℝ univ (tilt P α) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hP.2 hx hy ha hb hab
  simp only [tilt, smul_eq_mul] at *
  linarith only [h, show α*(a*x+b*y) = a*(α*x)+b*(α*y) by ring]

private theorem tilt_strict_min {α x : ℝ} (hx : cotIntegralSlope x = α)
    {y : ℝ} (hy : y ≠ x) :
    tilt (fun v => cotIntegralPressure (Real.exp v)) α x <
      tilt (fun v => cotIntegralPressure (Real.exp v)) α y := by
  let G := tilt (fun v => cotIntegralPressure (Real.exp v)) α
  have hderiv (u : ℝ) : HasDerivAt G (cotIntegralSlope u-α) u := by
    have ha : HasDerivAt (fun y : ℝ => α*y) α u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul α
    exact (cotIntegralPressure_hasDerivAt_logarithmic u).sub ha
  have hcont : Continuous G := continuous_iff_continuousAt.mpr (fun u => (hderiv u).continuousAt)
  rcases lt_or_gt_of_ne hy with hh | hh
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G (fun v => cotIntegralSlope v-α) hh
      hcont.continuousOn (fun t _ => hderiv t)
    have hb : cotIntegralSlope c-α < 0 := by
      rw [← hx]
      exact sub_neg.mpr (cotIntegralSlope_strictMono hc.2)
    rw [he, div_lt_iff₀ (sub_pos.mpr hh), zero_mul] at hb
    exact sub_neg.mp hb
  · obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope G (fun v => cotIntegralSlope v-α) hh
      hcont.continuousOn (fun t _ => hderiv t)
    have hb : 0 < cotIntegralSlope c-α := by
      rw [← hx]
      exact sub_pos.mpr (cotIntegralSlope_strictMono hc.1)
    rw [he, lt_div_iff₀ (sub_pos.mpr hh), zero_mul] at hb
    exact sub_pos.mp hb

private theorem convex_le_outside {G : ℝ → ℝ} (h : ConvexOn ℝ univ G)
    {x y : ℝ} (hl : G x < G (x-1)) (hr : G x < G (x+1))
    (ho : y ∉ Icc (x-1) (x+1)) :
    min (G (x-1)) (G (x+1)) ≤ G y := by
  rcases lt_or_ge y (x-1) with hy | hy
  · have hc := h.slope_mono_adjacent (x := y) (y := x-1) (z := x) (by trivial) (by trivial)
      hy (by linarith)
    have hn : (G x - G (x-1))/(x-(x-1)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl.le) (by linarith)
    have he := (div_le_iff₀ (sub_pos.mpr hy)).mp (hc.trans hn)
    exact (min_le_left _ _).trans (by linarith)
  · have hy' : x+1 < y := lt_of_not_ge (fun he => ho ⟨hy,he⟩)
    have hc := h.slope_mono_adjacent (x := x) (y := x+1) (z := y) (by trivial) (by trivial)
      (by linarith) hy'
    have hn : 0 ≤ (G (x+1)-G x)/(x+1-x) :=
      div_nonneg (sub_nonneg.mpr hr.le) (by linarith)
    have he := (le_div_iff₀ (sub_pos.mpr hy')).mp (hn.trans hc)
    exact (min_le_right _ _).trans (by linarith)

private theorem log_degree_error :
    Tendsto (fun d : ℕ => Real.log ((d:ℝ)+1) / (d:ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => (d:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h1
  have h3 : Tendsto (fun d : ℕ => ((d:ℝ)+1)/(d:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add tendsto_inverse_atTop_nhds_zero_nat
    apply (by simpa only [add_zero] using h :
      Tendsto (fun d : ℕ => 1+(d:ℝ)⁻¹) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [hn]
  have h := h2.mul h3
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  change (Real.log ((d:ℝ)+1)/((d:ℝ)+1))*(((d:ℝ)+1)/(d:ℝ)) = _
  field_simp [hn, show (d:ℝ)+1 ≠ 0 by positivity]

private theorem eventually_tilt_error {k : ℕ → ℕ} {α : ℝ}
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α))
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ y ∈ Icc (x-1) (x+1),
      |tilt (cotLogPressure d) ((k d:ℝ)/(d:ℝ)) y -
        tilt (fun v => cotIntegralPressure (Real.exp v)) α y| < ε := by
  have hA := (Metric.tendstoUniformlyOn_iff.mp
    (cotLogPressure_tendstoUniformlyOn (isCompact_Icc (a := x-1) (b := x+1)))) (ε/2) (by positivity)
  have hB := (Metric.tendsto_nhds.mp hk) (ε/(2*(|x|+1))) (by positivity)
  filter_upwards [hA,hB] with d hA hB y hy
  have hn : |y| ≤ |x|+1 := by
    exact abs_le.mpr ⟨by linarith [neg_abs_le x,hy.1],by linarith [le_abs_self x,hy.2]⟩
  have hA' : |cotLogPressure d y-cotIntegralPressure (Real.exp y)| < ε/2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hA y hy
  have hB' : |(k d:ℝ)/(d:ℝ)-α| < ε/(2*(|x|+1)) := by
    simpa only [Real.dist_eq, abs_sub_comm] using hB
  have hC : |((k d:ℝ)/(d:ℝ)-α)*y| < ε/2 := by
    rw [abs_mul]
    have hD := (lt_div_iff₀ (by positivity : 0 < 2*(|x|+1))).mp hB'
    nlinarith only [mul_le_mul_of_nonneg_left hn (abs_nonneg ((k d:ℝ)/(d:ℝ)-α)), hD]
  unfold tilt
  have he : cotLogPressure d y - ((k d:ℝ)/(d:ℝ))*y -
      (cotIntegralPressure (Real.exp y) - α*y) =
      (cotLogPressure d y-cotIntegralPressure (Real.exp y)) - (((k d:ℝ)/(d:ℝ)-α)*y) := by ring
  rw [he]
  exact (abs_sub _ _).trans_lt (by linarith)

theorem cotElementary_log_tendsto_at_saddle {k : ℕ → ℕ} {α x : ℝ}
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α))
    (hkd : ∀ᶠ d in atTop, k d ≤ d) (hx : cotIntegralSlope x = α) :
    Tendsto (fun d => Real.log (cotElementary d (k d))/(d:ℝ)) atTop
      (𝓝 (cotIntegralPressure (Real.exp x)-α*x)) := by
  let G := tilt (fun v => cotIntegralPressure (Real.exp v)) α
  let Gd := fun d : ℕ => tilt (cotLogPressure d) ((k d:ℝ)/(d:ℝ))
  have hs : ∀ y : ℝ, G x ≤ G y := by
    intro y
    by_cases h : y=x
    · simp [h]
    · exact (tilt_strict_min hx h).le
  have hmL : G x < G (x-1) := tilt_strict_min hx (by linarith)
  have hmR : G x < G (x+1) := tilt_strict_min hx (by linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := min (ε/3) (min ((G (x-1)-G x)/5) ((G (x+1)-G x)/5))
  have hη : 0 < η := by
    exact lt_min (by positivity) (lt_min (div_pos (sub_pos.mpr hmL) (by norm_num))
      (div_pos (sub_pos.mpr hmR) (by norm_num)))
  have he : 3*η ≤ ε := by
    have h := min_le_left (ε/3) (min ((G (x-1)-G x)/5) ((G (x+1)-G x)/5))
    linarith only [show η ≤ ε/3 from h]
  have hL : 5*η ≤ G (x-1)-G x := by
    dsimp [η]
    have h := (min_le_right (ε/3) (min ((G (x-1)-G x)/5) ((G (x+1)-G x)/5))).trans
      (min_le_left _ _)
    linarith
  have hR : 5*η ≤ G (x+1)-G x := by
    dsimp [η]
    have h := (min_le_right (ε/3) (min ((G (x-1)-G x)/5) ((G (x+1)-G x)/5))).trans
      (min_le_right _ _)
    linarith
  filter_upwards [eventually_tilt_error hk x hη, log_degree_error.eventually_lt_const hη,
    eventually_gt_atTop (0:ℕ), hkd] with d hd hdErr hd0 hkd
  have hxerr : |Gd d x - G x| < η := hd x (by constructor <;> linarith)
  obtain ⟨u,hu⟩ := cotLogPressure_exists_modal hd0 hkd
  have hle := cotLogPressure_minorant hd0 hkd x
  change _ ≤ Gd d x at hle
  change Gd d u ≤ _ at hu
  have hux : u ∈ Icc (x-1) (x+1) := by
    by_contra hn
    have hc : ConvexOn ℝ univ (Gd d) := tilt_convex (cotLogPressure_convex d) _
    have hl := abs_lt.mp (hd (x-1) ⟨le_rfl,by linarith⟩)
    have hr := abs_lt.mp (hd (x+1) ⟨by linarith,le_rfl⟩)
    change -η < Gd d (x-1) - G (x-1) ∧ Gd d (x-1) - G (x-1)<η at hl
    change -η < Gd d (x+1) - G (x+1) ∧ Gd d (x+1) - G (x+1)<η at hr
    have hxerr' := (abs_lt.mp hxerr).2
    have hmin := convex_le_outside hc (by linarith [hl.1]) (by linarith [hr.1]) hn
    have hh := lt_min (show G x+3*η < Gd d (x-1) by linarith [hl.1])
      (show G x+3*η < Gd d (x+1) by linarith [hr.1])
    linarith only [hh.trans_le hmin, hu, hle, hdErr, hxerr', hη]
  have hU := (abs_lt.mp (hd u hux)).1
  change -η < Gd d u - G u at hU
  rw [Real.dist_eq, abs_lt]
  change -ε < Real.log (cotElementary d (k d))/(d:ℝ) - G x ∧
    Real.log (cotElementary d (k d))/(d:ℝ) - G x < ε
  constructor
  · linarith only [hu,hU,hs u,hdErr,he,hη]
  · linarith only [hle,(abs_lt.mp hxerr).2,he,hη]


private theorem log_prefactor_div_degree_tendsto :
    Tendsto (fun d : ℕ => Real.log (Real.sqrt (4*(d:ℝ)+2)*((d:ℝ)+1))/(d:ℝ)) atTop (𝓝 0) := by
  have hupper : Tendsto (fun d : ℕ => Real.log 3 / (d:ℝ) + 2 *
      (Real.log ((d:ℝ)+1) / (d:ℝ))) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := Real.log 3)).div_atTop
      (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)).add (log_degree_error.const_mul 2)
    simpa only [mul_zero,add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · apply Eventually.of_forall
    intro d
    have h1 : 1 ≤ Real.sqrt (4*(d:ℝ)+2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 (by linarith [Nat.cast_nonneg (α := ℝ) d]))) (by positivity)
  · apply Eventually.of_forall
    intro d
    have hs : Real.sqrt (4*(d:ℝ)+2) ≤ 3*((d:ℝ)+1) := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) d, sq_nonneg (d:ℝ)]
    have hle : Real.sqrt (4*(d:ℝ)+2) * ((d:ℝ)+1) ≤ 3*((d:ℝ)+1)^2 := by
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (d:ℝ)+1)
    have hh := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity), Real.log_pow] at hh
    exact (div_le_div_of_nonneg_right hh (by positivity)).trans_eq (by ring)

theorem MOrder_coefficient_log_tendsto_at_saddle {k : ℕ → ℕ} {α x : ℝ}
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α))
    (hkd : ∀ᶠ d in atTop, k d ≤ d) (hx : cotIntegralSlope x = α) :
    Tendsto (fun d => Real.log (FHKL.MOrder d (k d) / ((k d).factorial:ℝ))/(d:ℝ))
      atTop (𝓝 (cotIntegralPressure (Real.exp x)-α*x)) := by
  have hc := cotElementary_log_tendsto_at_saddle hk hkd hx
  have hgap : Tendsto (fun d => (Real.log (FHKL.MOrder d (k d) / ((k d).factorial:ℝ)) -
      Real.log (cotElementary d (k d)))/(d:ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      log_prefactor_div_degree_tendsto ?_ ?_
    · filter_upwards [hkd,eventually_gt_atTop (0:ℕ)] with d hd hd0
      exact (MOrder_log_coefficient_gap hd0 hd).1
    · filter_upwards [hkd,eventually_gt_atTop (0:ℕ)] with d hd hd0
      exact (MOrder_log_coefficient_gap hd0 hd).2
  have h := hc.add hgap
  rw [add_zero] at h
  apply h.congr
  intro d
  change _ + (_ - _) / (d:ℝ) = _
  ring

private theorem logFactorial_normalized_tendsto :
    Tendsto (fun n : ℕ => Real.log (n.factorial:ℝ)/(n:ℝ) - Real.log (n:ℝ))
      atTop (𝓝 (-1)) := by
  have ht : Tendsto (fun n : ℕ => (Real.log (n:ℝ))/(n:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_const_nhds (x := (-1:ℝ))).add (tendsto_inverse_atTop_nhds_zero_nat.add ht)
  have hup' : Tendsto (fun n : ℕ => -1+((n:ℝ)⁻¹+Real.log (n:ℝ)/(n:ℝ))) atTop (𝓝 (-1)) :=
    by simpa only [add_zero] using hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hh := Stirling.le_log_factorial_stirling hn.ne'
    have ha := Real.log_nonneg hn1
    have hb : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have he := (le_div_iff₀ hn').mpr (show (Real.log (n:ℝ)-1)*(n:ℝ) ≤ Real.log (n.factorial:ℝ) by
      nlinarith only [hh,ha,hb])
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hh := div_le_div_of_nonneg_right (log_factorial_upper hn) hn'.le
    have he : ((n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1+Real.log (n:ℝ))/(n:ℝ) =
        Real.log (n:ℝ)+(-1+((n:ℝ)⁻¹+Real.log (n:ℝ)/(n:ℝ))) := by
      field_simp [hn'.ne']
      ring
    rw [he] at hh
    linarith

private theorem proportional_tendsto_atTop {k : ℕ → ℕ} {α : ℝ}
    (hα : 0 < α) (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α)) :
    Tendsto k atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  have hratio := hk.eventually_const_lt (show α/2 < α by linarith)
  have hlin : Tendsto (fun d : ℕ => α/2*(d:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity)
      (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  filter_upwards [hratio, (tendsto_atTop.mp hlin) (b:ℝ), eventually_gt_atTop (0:ℕ)]
    with d hd hb hd0
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hle := (lt_div_iff₀ hd').mp hd
  exact_mod_cast hb.trans hle.le

theorem MOrder_proportional_tendsto_at_saddle {k : ℕ → ℕ} {α x : ℝ}
    (hα : 0 < α) (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α))
    (hkd : ∀ᶠ d in atTop, k d ≤ d) (hx : cotIntegralSlope x = α) :
    Tendsto (fun d => FHKL.MOrder d (k d) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
      atTop (𝓝 (α / Real.exp 1 * Real.exp (cotIntegralPressure (Real.exp x)/α) / Real.exp x)) := by
  have hkt := proportional_tendsto_atTop hα hk
  have hC := (MOrder_coefficient_log_tendsto_at_saddle hk hkd hx).div hk hα.ne'
  have hF := logFactorial_normalized_tendsto.comp hkt
  have h := hk.mul (Real.continuous_exp.continuousAt.tendsto.comp (hC.add hF))
  have he : α * Real.exp ((cotIntegralPressure (Real.exp x)-α*x)/α + (-1:ℝ)) =
      α / Real.exp 1 * Real.exp (cotIntegralPressure (Real.exp x)/α) / Real.exp x := by
    have h : (cotIntegralPressure (Real.exp x)-α*x)/α + (-1:ℝ) =
        (cotIntegralPressure (Real.exp x)/α - 1) - x := by field_simp [hα.ne']; ring
    rw [h, Real.exp_sub, Real.exp_sub]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), (tendsto_atTop.mp hkt) 1, hkd] with d hd0 hk1 hkd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd0
  have hk' : (0:ℝ) < k d := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hf : (0:ℝ) < (k d).factorial := by positivity
  have hm : 0 < FHKL.MOrder d (k d) :=
    (mul_pos hf (cotElementary_pos hkd)).trans_le (MOrder_finite_two_sided hkd).1
  change ((k d:ℝ)/(d:ℝ))*Real.exp
    ((Real.log (FHKL.MOrder d (k d)/((k d).factorial:ℝ))/(d:ℝ))/((k d:ℝ)/(d:ℝ)) +
      (Real.log ((k d).factorial:ℝ)/(k d:ℝ)-Real.log (k d:ℝ))) = _
  rw [Real.log_div hm.ne' hf.ne', Real.rpow_def_of_pos hm]
  have he : ((Real.log (FHKL.MOrder d (k d))-Real.log ((k d).factorial:ℝ))/(d:ℝ)) /
      ((k d:ℝ)/(d:ℝ)) + (Real.log ((k d).factorial:ℝ)/(k d:ℝ)-Real.log (k d:ℝ)) =
      Real.log (FHKL.MOrder d (k d))*(k d:ℝ)⁻¹-Real.log (k d:ℝ) := by
    field_simp [hd'.ne',hk'.ne']
    ring
  rw [he,Real.exp_sub,Real.exp_log hk']
  field_simp [hd'.ne',hk'.ne']

theorem cotIntegralPressure_hasDerivAt_radius {r : ℝ} (hr : 0 < r) :
    HasDerivAt cotIntegralPressure (cotIntegralSlope (Real.log r) / r) r := by
  have h := (cotIntegralPressure_hasDerivAt_logarithmic (Real.log r)).comp r (Real.hasDerivAt_log hr.ne')
  rw [← div_eq_mul_inv] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  simp only [Function.comp_apply, Real.exp_log hx]

theorem existsUnique_cotIntegralRadius {α : ℝ} (hα : 0 < α) (hα' : α < 1) :
    ∃! r : ℝ, 0 < r ∧ r * deriv cotIntegralPressure r = α := by
  obtain ⟨u,hu,huniq⟩ := existsUnique_cotIntegralSlope_eq hα hα'
  refine ⟨Real.exp u, ⟨Real.exp_pos _,?_⟩, ?_⟩
  · rw [(cotIntegralPressure_hasDerivAt_radius (Real.exp_pos u)).deriv, Real.log_exp]
    rw [mul_div_cancel₀ _ (Real.exp_pos u).ne']
    exact hu
  · intro r ⟨hr,he⟩
    rw [(cotIntegralPressure_hasDerivAt_radius hr).deriv, mul_div_cancel₀ _ hr.ne'] at he
    rw [← huniq _ he, Real.exp_log hr]

/-- The full proportional Harris–Markov limit at the unique positive saddle radius,
in the same normalization as the paper. -/
theorem MOrder_proportional_tendsto {k : ℕ → ℕ} {α r : ℝ}
    (hα : 0 < α) (hα' : α < 1)
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α))
    (hr : 0 < r) (hsaddle : r * deriv cotIntegralPressure r = α) :
    Tendsto (fun d => FHKL.MOrder d (k d) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
      atTop (𝓝 (α / Real.exp 1 * Real.exp (cotIntegralPressure r/α) / r)) := by
  have hkd : ∀ᶠ d in atTop, k d ≤ d := by
    filter_upwards [hk.eventually_lt_const hα',eventually_gt_atTop (0:ℕ)] with d hh hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have h := (div_lt_iff₀ hd').mp hh
    rw [one_mul] at h
    exact_mod_cast h.le
  rw [(cotIntegralPressure_hasDerivAt_radius hr).deriv, mul_div_cancel₀ _ hr.ne'] at hsaddle
  simpa only [Real.exp_log hr] using MOrder_proportional_tendsto_at_saddle hα hk hkd hsaddle

end FHKL.MarkovV091.Proportional

namespace FHKL.MarkovV091.Proportional

theorem MOrder_half_tendsto_integral {k : ℕ → ℕ}
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 (1/2))) :
    Tendsto (fun d => FHKL.MOrder d (k d) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
      atTop (𝓝 ((1/2) / Real.exp 1 * Real.exp (2*cotIntegralPressure 1))) := by
  have h := MOrder_proportional_tendsto_at_saddle (by norm_num : (0:ℝ)<1/2) hk (by
    filter_upwards [hk.eventually_lt_const (by norm_num : (1:ℝ)/2 < 1),
      eventually_gt_atTop (0:ℕ)] with d hh hd
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hc := (div_lt_iff₀ hd').mp hh
    rw [one_mul] at hc
    exact_mod_cast hc.le) cotIntegralSlope_zero
  rw [Real.exp_zero, div_one, div_div_eq_mul_div, div_one] at h
  simpa only [mul_comm (cotIntegralPressure 1) 2] using h

end FHKL.MarkovV091.Proportional
