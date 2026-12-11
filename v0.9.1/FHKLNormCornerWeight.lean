import FHKLNormCornerSlopes
import FHKLParallelogramCriterion
import FHKLPlanarHomogeneous
import FHKLUniformWeightH1

open Filter Set Module MeasureTheory FHKL FHKL.NormGeometry
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace FHKL.MarkovV091

private theorem small_positive_eventually {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] 0, P t) :
    ∃ r > 0, ∀ t, 0 < t → t < r → P t := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨r,hr,fun t ht htr => hs ⟨?_,ht⟩⟩
  simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos ht] using htr

/-- The small remainder for one-sided derivatives can be taken monotone, even
without assuming any regularity for the difference quotient itself. -/
theorem cornerH2_of_reflected_derivatives {Q : ℝ → ℝ} {a b : ℝ}
    (hp : HasDerivWithinAt Q a (Ioi 0) 0)
    (hm : HasDerivWithinAt (fun t => Q (-t)) (-b) (Ioi 0) 0) :
    ∃ δ ω, CornerH2 Q 0 δ a b ω := by
  let A (t : ℝ) := |(Q t-Q 0)/t-a|
  let B (t : ℝ) := |(Q (-t)-Q 0)/t+b|
  let H (t : ℝ) := max (A t) (B t)
  have hA : Tendsto A (𝓝[>] 0) (𝓝 0) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).1 hp
    have h' : Tendsto (fun t => (Q t-Q 0)/t) (𝓝[>] 0) (𝓝 a) := by
      convert h using 1
      funext t
      simp [slope_def_field]
    simpa [A] using (h'.sub_const a).abs
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).1 hm
    have h' : Tendsto (fun t => (Q (-t)-Q 0)/t) (𝓝[>] 0) (𝓝 (-b)) := by
      convert h using 1
      funext t
      simp [slope_def_field]
    simpa [B] using (h'.add_const b).abs
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 0) := by simpa [H] using hA.max hB
  obtain ⟨r,hr,hr'⟩ := small_positive_eventually ((tendsto_order.mp hlim).2 1 zero_lt_one)
  let δ := min 1 (r/2)
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδr : δ < r := (min_le_right _ _).trans_lt (by linarith only [hr])
  let S (t : ℝ) : Set ℝ := insert 0 (H '' Ioc 0 t)
  let ω (t : ℝ) := sSup (S t)
  have hne (t : ℝ) : (S t).Nonempty := insert_nonempty _ _
  have hb (t : ℝ) (ht : t ≤ δ) : BddAbove (S t) := by
    refine ⟨1,?_⟩
    rintro v (rfl | ⟨u,hu,rfl⟩)
    · norm_num
    · exact (hr' u hu.1 (hu.2.trans_lt (ht.trans_lt hδr))).le
  have hzero (t : ℝ) (ht : t ≤ δ) : 0 ≤ ω t :=
    le_csSup (hb t ht) (mem_insert _ _)
  refine ⟨δ,ω,hδ,hδ₁,?_,?_,?_⟩
  · intro t ht u hu htu
    apply csSup_le (hne t)
    rintro v (rfl | ⟨w,hw,rfl⟩)
    · exact hzero u hu.2
    · exact le_csSup (hb u hu.2) (mem_insert_of_mem _ ⟨w,⟨hw.1,hw.2.trans htu⟩,rfl⟩)
  · apply tendsto_order.mpr
    constructor
    · intro u hu
      have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < δ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
      exact hsm.mono (fun t ht => hu.trans_le (hzero t ht.le))
    · intro u hu
      have ht : ∀ᶠ s : ℝ in 𝓝[>] 0, H s < u/2 :=
        (tendsto_order.mp hlim).2 _ (by linarith only [hu])
      obtain ⟨r',hr',hrb⟩ := small_positive_eventually ht
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr')] with s hs
      apply lt_of_le_of_lt (csSup_le (hne s) ?_) (by linarith only [hu] : u/2 < u)
      rintro v (rfl | ⟨w,hw,rfl⟩)
      · linarith only [hu]
      · exact (hrb w hw.1 (hw.2.trans_lt hs)).le
  · intro t ht
    rcases lt_trichotomy t 0 with hneg | h0 | hpos
    · have hn : 0 < -t := neg_pos.mpr hneg
      rw [abs_of_neg hneg] at ht ⊢
      have hB' : B (-t) ≤ ω (-t) := (le_max_right _ _).trans
        (le_csSup (hb (-t) ht) (mem_insert_of_mem _ ⟨-t,⟨hn,le_rfl⟩,rfl⟩))
      have he : centeredWeight Q 0 t - cornerLinear a b t =
          (-t)*((Q (-(-t))-Q 0)/(-t)+b) := by
        unfold centeredWeight cornerLinear
        rw [zero_add, max_eq_right hneg.le, max_eq_left hn.le, neg_neg, mul_zero, zero_sub]
        field_simp [hneg.ne]
        ring
      rw [he,abs_mul,abs_of_pos hn]
      exact mul_le_mul_of_nonneg_left hB' hn.le
    · subst t
      simp [centeredWeight,cornerLinear]
    · rw [abs_of_pos hpos] at ht ⊢
      have hA' : A t ≤ ω t := (le_max_left _ _).trans
        (le_csSup (hb t ht) (mem_insert_of_mem _ ⟨t,⟨hpos,le_rfl⟩,rfl⟩))
      have he : centeredWeight Q 0 t - cornerLinear a b t = t*((Q t-Q 0)/t-a) := by
        unfold centeredWeight cornerLinear
        rw [zero_add, max_eq_left hpos.le, max_eq_right (neg_nonpos.mpr hpos.le), mul_zero,sub_zero]
        field_simp [hpos.ne']
      rw [he,abs_mul,abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_left hA' hpos.le


open FHKL.Completion FHKL.MarkovV091.Spectral

private theorem poissonH1_of_weightLog_domination {Q : ℝ → ℝ} (hQ : Measurable Q)
    (C : ℝ) (hb : ∀ t, |Q t| ≤ C+weightLog t) : poissonH1 Q := by
  refine ⟨hQ,?_⟩
  have hi := (integrable_kernel_and_mass 0 1 zero_lt_one).1
  have hk := integrable_kernel_weightLog 0 1 zero_lt_one
  have H := (hi.const_mul C).add hk
  apply H.mono' ((continuous_abs.measurable.comp hQ).div
    (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs,Function.comp_apply,id_eq,
    abs_of_nonneg (div_nonneg (abs_nonneg (Q t)) (by positivity))]
  change |Q t|/(1+t^2) ≤ C*kernel 0 1 t + kernel 0 1 t*weightLog t
  unfold kernel
  simp only [sub_zero,one_pow,add_comm (t^2) 1]
  exact (div_le_div_of_nonneg_right (hb t) (by positivity : 0 ≤ 1+t^2)).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem planar_norm_weight_H1 (e : Basis (Fin 2) ℝ E) (c : ℝ) :
    poissonH1 (fun t => c+Real.log ‖e 0+t • e 1‖) := by
  let u : E →L[ℝ] ℝ := (e.coord 0).toContinuousLinearMap
  let M := ‖e 0‖+‖e 1‖
  let m := ‖u‖⁻¹
  have hu (t : ℝ) : u (e 0+t • e 1) = 1 := by simp [u]
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr (fun hz => by simpa [hz] using hu 0)
  have hm : 0 < m := inv_pos.mpr hup
  have hN (t : ℝ) : 0 < ‖e 0+t • e 1‖ := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hM : 0 < M := by
    unfold M
    have h := hN 0
    simp only [zero_smul,add_zero] at h
    exact add_pos_of_pos_of_nonneg h (norm_nonneg _)
  apply poissonH1_of_weightLog_domination (C:=|c+Real.log m|+|c+Real.log M|)
  · exact measurable_const.add (Real.measurable_log.comp
      ((continuous_const.add (continuous_id.smul continuous_const)).norm.measurable))
  · intro t
    have hlo : m ≤ ‖e 0+t • e 1‖ := by
      have h := u.le_opNorm (e 0+t • e 1)
      rw [hu,norm_one, mul_comm] at h
      unfold m
      rw [← one_div]
      exact (div_le_iff₀ hup).2 h
    have hhi : ‖e 0+t • e 1‖ ≤ M*max 1 |t| := by
      have h := norm_add_le (e 0) (t • e 1)
      rw [norm_smul,Real.norm_eq_abs] at h
      have hx := mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) |t|) (norm_nonneg (e 0))
      have hy := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) |t|) (norm_nonneg (e 1))
      dsimp [M]
      nlinarith only [h,hx,hy]
    have hLL := Real.log_le_log hm hlo
    have hUU := Real.log_le_log (hN t) hhi
    have hmax : 0 < max 1 |t| := zero_lt_one.trans_le (le_max_left _ _)
    rw [Real.log_mul hM.ne' hmax.ne'] at hUU
    have hWL : 0 ≤ weightLog t := Real.log_nonneg (le_max_left _ _)
    change Real.log ‖e 0+t • e 1‖ ≤ Real.log M + weightLog t at hUU
    rw [abs_le]
    constructor
    · linarith only [hLL,neg_le_abs (c+Real.log m),abs_nonneg (c+Real.log M),hWL]
    · linarith only [hUU,le_abs_self (c+Real.log M),abs_nonneg (c+Real.log m)]

/-- At a corner of a planar norm the exact asymptotic is the width of
the supporting face divided by the basepoint norm and by pi. -/
theorem paper_planar_norm_corner_centered (e : Basis (Fin 2) ℝ E) :
    ∃ f g : E →L[ℝ] ℝ, Norms f (e 0) ∧ Norms g (e 0) ∧
      (∀ u : E →L[ℝ] ℝ, Norms u (e 0) → g (e 1) ≤ u (e 1) ∧ u (e 1) ≤ f (e 1)) ∧
      HasDerivWithinAt (fun t : ℝ => ‖e 0+t • e 1‖) (f (e 1)) (Ioi 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ => ‖e 0+(-t) • e 1‖) (-g (e 1)) (Ioi 0) 0 ∧
      ∀ k : ℕ, 1 ≤ k → 0 < f (e 1)-g (e 1) →
        Tendsto (fun d : ℕ => homogeneousDirectional (e 0) (e 1) d k /
          (‖e 0‖^d*(scale d)^k)) atTop
          (𝓝 (((f (e 1)-g (e 1))/(‖e 0‖*Real.pi))^k)) := by
  obtain ⟨f,g,hf,hg,hfg,hfd,hgd⟩ := two_norm_support_slopes (e 0) (e 1)
  refine ⟨f,g,hf,hg,hfg,hfd,hgd,?_⟩
  intro k hk hgap
  let N (t : ℝ) := ‖e 0+t • e 1‖
  let Q (t : ℝ) := Real.log (N t)
  let m := ‖e 0‖
  let a := f (e 1)/m
  let b := g (e 1)/m
  have hm : 0 < m := norm_pos_iff.mpr (by simpa using planar_slice_ne_zero e 0)
  have hQ : poissonH1 Q := by simpa [Q,N] using planar_norm_weight_H1 e 0
  have hpa : HasDerivWithinAt Q a (Ioi 0) 0 := by
    simpa [Q,N,a,m] using hfd.log (by simpa only [zero_smul,add_zero] using hm.ne')
  have hmb : HasDerivWithinAt (fun t => Q (-t)) (-b) (Ioi 0) 0 := by
    simpa [Q,N,b,m,neg_div] using hgd.log (by simpa only [neg_zero,zero_smul,add_zero] using hm.ne')
  obtain ⟨δ,ω,hcorner⟩ := cornerH2_of_reflected_derivatives hpa hmb
  have hab : a-b = (f (e 1)-g (e 1))/m := by unfold a b; ring
  have hκ : 0 < a-b := by rw [hab]; exact div_pos hgap hm
  have hmin (t : ℝ) : Q 0+Real.log (max |1+b*(t-0)| |1+a*(t-0)|) ≤ Q t := by
    have hF := abs_apply_le f hf.1 (e 0+t • e 1)
    have hG := abs_apply_le g hg.1 (e 0+t • e 1)
    rw [map_add,map_smul,smul_eq_mul,hf.2] at hF
    rw [map_add,map_smul,smul_eq_mul,hg.2] at hG
    have hF' : m * |1+a*t| ≤ N t := by
      have he : m*(1+a*t) = m+t*f (e 1) := by
        unfold a
        field_simp [hm.ne']
      rw [← show |m*(1+a*t)| = m*|1+a*t| by rw [abs_mul,abs_of_pos hm],he]
      exact hF
    have hG' : m * |1+b*t| ≤ N t := by
      have he : m*(1+b*t) = m+t*g (e 1) := by
        unfold b
        field_simp [hm.ne']
      rw [← show |m*(1+b*t)| = m*|1+b*t| by rw [abs_mul,abs_of_pos hm],he]
      exact hG
    have hp : 0 < max |1+b*t| |1+a*t| := by
      by_contra! hh
      have ha : 1+a*t = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hh) (abs_nonneg _))
      have hb : 1+b*t = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hh) (abs_nonneg _))
      have hn : (a-b)*t = 0 := by nlinarith only [ha,hb]
      have ht := (mul_eq_zero.mp hn).resolve_left hκ.ne'
      simp [ht] at ha
    simp only [sub_zero,Q,N,zero_smul,add_zero]
    rw [← Real.log_mul hm.ne' hp.ne']
    exact Real.log_le_log (mul_pos hm hp) (by rw [mul_max_of_nonneg _ _ hm.le]; exact max_le hG' hF')
  have h := paper_parallelogram_criterion hQ hcorner hκ hmin k hk
  have hR : (fun d : ℕ => Weighted.jet Q 0 d k /
      (Real.exp ((d:ℝ)*Q 0)*(scale d)^k)) =
      (fun d : ℕ => homogeneousDirectional (e 0) (e 1) d k / (m^d*(scale d)^k)) := by
    funext d
    rw [homogeneousDirectional_eq_jet]
    change Weighted.jet Q 0 d k / _ = Weighted.jet Q 0 d k / _
    simp [Q,N,m,Real.exp_nat_mul,Real.exp_log hm]
  rw [hR,hab,div_div] at h
  exact h


/-- The corner lemma for a two-dimensional norm: the norming-face width
is the difference of the two slopes and gives the limiting polynomial jet. -/
theorem paper_two_dimensional_norm_corner
    (hDim : Module.finrank ℝ E = 2) (x y : E) (hx : ‖x‖ = 1)
    (hxy : LinearIndependent ℝ (![x,y] : Fin 2 → E)) :
    ∃ f g : E →L[ℝ] ℝ, Norms f x ∧ Norms g x ∧
      (∀ u : E →L[ℝ] ℝ, Norms u x → g y ≤ u y ∧ u y ≤ f y) ∧
      HasDerivWithinAt (fun t : ℝ => ‖x+t • y‖) (f y) (Ioi 0) 0 ∧
      HasDerivWithinAt (fun t : ℝ => ‖x+(-t) • y‖) (-g y) (Ioi 0) 0 ∧
      ∀ k : ℕ, 1 ≤ k → 0 < f y-g y →
        Tendsto (fun d : ℕ => homogeneousDirectional x y d k/(scale d)^k) atTop
          (𝓝 (((f y-g y)/Real.pi)^k)) := by
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ E := by simp [hDim]
  let e := basisOfLinearIndependentOfCardEqFinrank hxy hcard
  have he : ⇑e = (![x,y] : Fin 2 → E) := coe_basisOfLinearIndependentOfCardEqFinrank hxy hcard
  have he0 : e 0 = x := by simp [he]
  have he1 : e 1 = y := by simp [he]
  simpa only [he0,he1,hx,one_pow,one_mul] using paper_planar_norm_corner_centered e

end FHKL.MarkovV091
