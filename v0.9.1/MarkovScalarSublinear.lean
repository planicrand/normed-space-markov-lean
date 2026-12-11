import FHKLNormUpper
import MarkovCotangentTail
import MarkovSublinearSaddle
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Finite

open scoped Topology BigOperators
open Filter Polynomial Metric Set

noncomputable section

namespace FHKL.MarkovV09

/-- The standard sublinear normalization for any scalar family. -/
def normalizedScalar (D : ℕ → ℕ → ℝ) (d k : ℕ) : ℝ :=
  (D d k)^((k : ℝ)⁻¹) / ((d : ℝ) * Real.log ((d : ℝ) / (k : ℝ)))

def ScalarCircleEnvelope (Adm : ℕ → ℝ[X] → Prop) (x a : ℝ) : Prop :=
  ∃ C τ : ℝ, 0 ≤ C ∧ 0 < τ ∧
    ∀ {d : ℕ} {p : ℝ[X]}, Adm d p → ∀ {r : ℝ}, 0 < r → r ≤ τ →
      ∀ z ∈ sphere (0 : ℂ) r,
        ‖(FHKL.complexify (Polynomial.taylor x p)).eval z‖ ≤
          Real.exp ((d : ℝ) * (a * r * Real.log r⁻¹ + C * r))

private theorem iterated_eval_complex_aux (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => p.eval z) =
      fun z => (Polynomial.derivative^[k] p).eval z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    ext z
    exact Polynomial.deriv _

private theorem norm_complex_taylor_deriv (p : Polynomial ℝ) (x : ℝ) (k : ℕ) :
    ‖iteratedDeriv k (fun z : ℂ => (FHKL.complexify (Polynomial.taylor x p)).eval z) 0‖ =
      |(FHKL.polyDeriv k p).eval x| := by
  have hoff : (fun z : ℂ => (FHKL.complexify (Polynomial.taylor x p)).eval z) =
      (fun z : ℂ => (FHKL.complexify p).eval (z+(x:ℂ))) := by
    funext z
    simp [FHKL.complexify, Polynomial.taylor_apply, Polynomial.map_comp, Polynomial.eval_comp]
  rw [hoff,iteratedDeriv_comp_add_const k (fun z : ℂ => (FHKL.complexify p).eval z) (x : ℂ),
    iterated_eval_complex_aux,
    FHKL.NormMarkov.polyDeriv_eq_iterate]
  simp only [zero_add]
  change ‖(Polynomial.derivative^[k] (FHKL.complexify p)).eval (x : ℂ)‖ = _
  rw [FHKL.complexify, Polynomial.iterate_derivative_map, Polynomial.eval_map]
  change ‖(Polynomial.derivative^[k] p).eval₂ (algebraMap ℝ ℂ) ((algebraMap ℝ ℂ) x)‖ = _
  rw [Polynomial.eval₂_hom]
  change ‖(((Polynomial.derivative^[k] p).eval x : ℝ) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- Uniform optimized Cauchy control for all large orders of any scalar extremal problem. -/
theorem eventually_scalar_sublinear_upper_large_orders
    (Adm : ℕ → ℝ[X] → Prop) (x : ℝ) {a : ℝ} (ha : 0 < a)
    (hzero : ∀ d, Adm d 0) (henv0 : ScalarCircleEnvelope Adm x a)
    {k : ℕ → ℕ} (hkpos : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ d in atTop, K ≤ k d →
      normalizedScalar (fun d k => sSup (FHKL.derivativeValues Adm x d k)) d (k d) ≤ a + ε := by
  obtain ⟨C,τ,hC,hτ,henv⟩ := henv0
  have hnonempty (d j : ℕ) : (FHKL.derivativeValues Adm x d j).Nonempty :=
    FHKL.derivativeValues_nonempty Adm x d j (hzero d)
  have hlt : ∀ᶠ d in atTop, k d < d := by
    have h := (tendsto_order.mp hsub).2 1 zero_lt_one
    filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with d hd hd0
    have hp : 0 < (d : ℝ) := by exact_mod_cast hd0
    exact_mod_cast (div_lt_one hp).mp hd
  have hrad := sublinearRadius_tendsto (A := a) hkpos hsub
  have hsmall := (tendsto_order.mp hrad).2 τ hτ
  have ha_eps : a < a + ε := by linarith
  let Bfinal := a + ε
  have hfinal : 0 < Bfinal := ha.trans ha_eps
  let q := Real.log (Bfinal / a)
  have hq : 0 < q := Real.log_pos ((one_lt_div ha).mpr ha_eps)
  let ℒ := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
  have hL : Tendsto ℒ atTop atTop := tendsto_sublinear_log hkpos hsub
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hpart : Tendsto (fun j : ℕ => (1 + Real.log (j : ℝ)) / (j : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, one_div, zero_add, Function.comp_def] using
      tendsto_inverse_atTop_nhds_zero_nat.add (hlog.comp tendsto_natCast_atTop_atTop)
  have hAL : Tendsto (fun d => a * ℒ d) atTop atTop := hL.const_mul_atTop ha
  have hpart2 : Tendsto (fun d : ℕ => Real.log (a * ℒ d) / ℒ d) atTop (𝓝 0) := by
    have hm := (hlog.comp hAL).const_mul a
    simp only [mul_zero,Function.comp_def] at hm
    refine hm.congr fun j => ?_
    rw [← mul_div_assoc, mul_div_mul_left _ _ ha.ne']
  have hpart3 : Tendsto (fun d : ℕ => C / (a * ℒ d)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp hAL).const_mul C
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp hpart).2 (q/2) (by positivity))
  have hrest := (tendsto_order.mp (by simpa using hpart2.add hpart3 :
    Tendsto (fun d : ℕ => Real.log (a * ℒ d) / ℒ d + C / (a * ℒ d)) atTop (𝓝 0))).2
      (q/2) (by positivity)
  refine ⟨K,?_⟩
  filter_upwards [hkpos,hlt,hsmall,hrest] with d hkd hkd' hsmall' hrest' hbig
  have herror : sublinearUpperError d (k d) a C < q := by
    have hh := hK (k d) hbig
    dsimp only [sublinearUpperError,ℒ] at *
    linarith
  have hgood' : a * Real.exp (sublinearUpperError d (k d) a C) < Bfinal := by
    have hh := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr herror) ha
    dsimp [q] at hh
    rwa [Real.exp_log (div_pos hfinal ha), mul_div_cancel₀ _ ha.ne'] at hh
  let L := Real.log ((d : ℝ) / (k d : ℝ))
  let S := (d : ℝ) * L
  let E := sublinearUpperError d (k d) a C
  let r := sublinearRadius d (k d) a
  let B := a * S * Real.exp E
  have hkr : 0 < (k d : ℝ) := by exact_mod_cast hkd
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hkd.trans hkd'
  have hL : 0 < L := Real.log_pos ((one_lt_div hkr).mpr (by exact_mod_cast hkd'))
  have hS : 0 < S := mul_pos hdr hL
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : 0 < r := by unfold r sublinearRadius; positivity
  have hb : ∀ v ∈ FHKL.derivativeValues Adm x d (k d), v ≤ B^(k d) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := hv
    have he := henv hp hr hsmall'.le
    have hder := norm_iteratedDeriv_le_sublinear_saddle hkd hkd' ha
      ((Polynomial.differentiable _) :
        Differentiable ℂ (fun z : ℂ => (FHKL.complexify (Polynomial.taylor x p)).eval z)) he
    rw [norm_complex_taylor_deriv] at hder
    simpa only [B,S,L,E,mul_assoc] using hder
  have hsup : sSup (FHKL.derivativeValues Adm x d (k d)) ≤ B^(k d) :=
    csSup_le (hnonempty d (k d)) hb
  have h0 : 0 ≤ sSup (FHKL.derivativeValues Adm x d (k d)) :=
    le_csSup ⟨_,hb⟩ ⟨0,hzero d,by simp⟩
  have he := Real.rpow_le_rpow h0 hsup (inv_nonneg.mpr hkr.le)
  rw [← Real.rpow_natCast_mul hB, mul_inv_cancel₀ hkr.ne', Real.rpow_one] at he
  change (sSup (FHKL.derivativeValues Adm x d (k d))) ^ ((k d : ℝ)⁻¹) / S ≤ _
  refine (div_le_div_of_nonneg_right he hS.le).trans ?_
  have hBS : B / S = a * Real.exp E := by
    dsimp [B]
    field_simp [hS.ne']
  rw [hBS]
  exact hgood'.le


/-- Turn a two-sided affine real majorant into the general centered-circle input. -/
theorem scalar_circle_of_affine {Adm : ℕ → ℝ[X] → Prop} {x δ a b : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : b ≤ a)
    (hdeg : ∀ d p, Adm d p → p.natDegree ≤ d)
    (hW : ∀ d p, Adm d p → ∀ t, (Polynomial.taylor x p).eval t ≠ 0 →
      Real.log |(Polynomial.taylor x p).eval t| ≤ (d : ℝ) * FHKL.Completion.affineWeight δ a b t) :
    ScalarCircleEnvelope Adm x ((a - b) / Real.pi) := by
  obtain ⟨C,τ,hC,hτ,henv⟩ := FHKL.Completion.affine_polynomial_envelope hδ hδ1
    (R := 1) (by norm_num)
  refine ⟨C,min τ 1,hC,lt_min hτ (by norm_num),?_⟩
  intro d p hp r hr hrτ z hz
  have hz' : ‖z‖ = r := by simpa [mem_sphere,dist_zero_right] using hz
  let w := (r : ℂ)⁻¹ * z
  have hw : ‖w‖ ≤ 1 := by
    dsimp [w]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.le,hz',
      inv_mul_cancel₀ hr.ne']
  have hzw : (r : ℂ) * w = z := by
    dsimp [w]
    rw [← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'),one_mul]
  have hdegree : (Polynomial.taylor x p).natDegree ≤ d :=
    (Polynomial.natDegree_taylor p x).trans_le (hdeg d p hp)
  have hh := henv r hr (hrτ.trans (min_le_left _ _)) d (Polynomial.taylor x p)
    a b hdegree ha hb (hW d p hp) w hw
  rw [hzw] at hh
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  have hrl : 0 ≤ Real.log r⁻¹ :=
    Real.log_nonneg (by simpa using inv_anti₀ hr (hrτ.trans (min_le_right _ _)))
  apply mul_le_mul_of_nonneg_right _ hrl
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hr.le ((Complex.abs_im_le_norm w).trans hw))
    (div_nonneg (sub_nonneg.mpr hab) Real.pi_pos.le)

private theorem fixed_sublinear_scale_ratio {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => FHKL.scale d /
      ((d : ℝ) * Real.log ((d : ℝ) / (k : ℝ)))) atTop (𝓝 1) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlogd : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun d : ℕ => 1 - Real.log (k : ℝ) / Real.log (d : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun d : ℕ => Real.log (k : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hlogd).const_mul (Real.log (k : ℝ))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hi : Tendsto (fun d : ℕ => (1 - Real.log (k : ℝ) / Real.log (d : ℝ))⁻¹) atTop (𝓝 1) :=
    by simpa using hdiff.inv₀ one_ne_zero
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop k, eventually_gt_atTop (1 : ℕ)] with d hd h1
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hk.trans hd
  have hl : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast h1)
  have hl' : 0 < Real.log ((d : ℝ) / (k : ℝ)) :=
    Real.log_pos ((one_lt_div hkR).mpr (by exact_mod_cast hd))
  rw [FHKL.scale, Real.log_div hdR.ne' hkR.ne']
  rw [Real.log_div hdR.ne' hkR.ne'] at hl'
  have hs : 1 - Real.log (k : ℝ) / Real.log (d : ℝ) ≠ 0 := by
    have hh := (div_lt_one hl).mpr (by linarith)
    exact sub_ne_zero.mpr (ne_of_gt hh)
  field_simp [hdR.ne',hl.ne',hl'.ne',hs]

private theorem normalizedScalar_fixed {D : ℕ → ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hD : ∀ d k, 0 ≤ D d k)
    {k : ℕ} (hk : 0 < k)
    (hf : Tendsto (fun d : ℕ => D d k / (FHKL.scale d)^k) atTop (𝓝 (c^k))) :
    Tendsto (fun d : ℕ => normalizedScalar D d k) atTop (𝓝 c) := by
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hroot :=
    ((Real.continuous_rpow_const (inv_nonneg.mpr hkr.le)).tendsto (c ^ k)).comp
      hf
  have hcp : (c ^ k) ^ ((k : ℝ)⁻¹) = c := by
    rw [← Real.rpow_natCast_mul hc, mul_inv_cancel₀ hkr.ne', Real.rpow_one]
  change Tendsto
    (fun d : ℕ => (D d k / (FHKL.scale d)^k) ^ ((k : ℝ)⁻¹))
    atTop (𝓝 ((c^k)^((k : ℝ)⁻¹))) at hroot
  rw [hcp] at hroot
  have hm := hroot.mul (fixed_sublinear_scale_ratio hk)
  rw [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hs : 0 < FHKL.scale d := FHKL.scale_pos hd
  have hμ : 0 ≤ D d k := hD d k
  rw [Real.div_rpow hμ (pow_nonneg hs.le _) _, ← Real.rpow_natCast_mul hs.le,
    mul_inv_cancel₀ hkr.ne',Real.rpow_one,normalizedScalar]
  field_simp [hs.ne']

/-- Exact scalar sublinear limit from an audited fixed-order theorem,
small-circle bound, and actual root witness lower estimate. -/
theorem scalar_markov_sublinear_of_tail_and_circle
    (Adm : ℕ → ℝ[X] → Prop) (x : ℝ) {g : ℝ} (hg : 0 < g)
    (hzero : ∀ d, Adm d 0) (henv : ScalarCircleEnvelope Adm x (g/Real.pi))
    (htail : ∀ d k : ℕ, k ≤ d → 0 ≤ cotTailAvailable k d →
      ((g/2) * cotTailAvailable k d)^k ≤ sSup (FHKL.derivativeValues Adm x d k))
    (hfixed : ∀ j : ℕ, 0 < j →
      Tendsto (fun d : ℕ => sSup (FHKL.derivativeValues Adm x d j) / (FHKL.scale d)^j)
        atTop (𝓝 ((g/Real.pi)^j)))
    {k : ℕ → ℕ} (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => normalizedScalar (fun d k => sSup (FHKL.derivativeValues Adm x d k)) d (k d))
      atTop (𝓝 (g/Real.pi)) := by
  let D := fun d j => sSup (FHKL.derivativeValues Adm x d j)
  have hD (d j : ℕ) : 0 ≤ D d j := by
    apply Real.sSup_nonneg
    intro v hv
    obtain ⟨p,hp,rfl⟩ := hv
    exact abs_nonneg _
  have hc : 0 < g / Real.pi := div_pos hg Real.pi_pos
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    let L := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
    let S := fun d : ℕ => (d : ℝ) * L d
    have hS : ∀ᶠ d in atTop, 0 < S d := by
      have hL := (tendsto_sublinear_log hk hsub).eventually (eventually_gt_atTop (0 : ℝ))
      filter_upwards [hL,eventually_gt_atTop (0 : ℕ)] with d hL' hd
      exact mul_pos (by exact_mod_cast hd) hL'
    have hle : ∀ᶠ d in atTop, k d ≤ d := by
      have h := (tendsto_order.mp hsub).2 1 zero_lt_one
      filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with d hd hd0
      have hp : 0 < (d : ℝ) := by exact_mod_cast hd0
      have h' : (k d : ℝ) < (d : ℝ) := (div_lt_one hp).mp hd
      exact (show k d < d by exact_mod_cast h').le
    have hratio := cotTailAvailable_tendsto hk hle hsub
    have hpos := (tendsto_order.mp hratio).1 0 (show 0 < 2 / Real.pi by positivity)
    have hlow : Tendsto (fun d : ℕ => (g/2) * (cotTailAvailable (k d) d / S d))
        atTop (𝓝 (g/Real.pi)) := by
      have h := hratio.const_mul (g/2)
      rwa [show (g/2) * (2 / Real.pi) = g/Real.pi by ring] at h
    have hev := (tendsto_order.mp hlow).1 a ha
    filter_upwards [hk,hle,hS,hpos,hev] with d hd hkd hSd hTd hlow'
    have hkr : 0 < (k d : ℝ) := by exact_mod_cast hd
    have hT : 0 ≤ cotTailAvailable (k d) d :=
      ((div_pos_iff_of_pos_right hSd).mp hTd).le
    have hh := Real.rpow_le_rpow (pow_nonneg (mul_nonneg (by positivity : 0 ≤ g/2) hT) _)
      (htail d (k d) hkd hT) (inv_nonneg.mpr hkr.le)
    rw [← Real.rpow_natCast_mul (mul_nonneg (by positivity : 0 ≤ g/2) hT),
      mul_inv_cancel₀ hkr.ne',Real.rpow_one] at hh
    rw [← mul_div_assoc] at hlow'
    exact hlow'.trans_le (div_le_div_of_nonneg_right hh hSd.le)
  · intro a ha
    let ε := (a - g/Real.pi)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨K,hK⟩ := eventually_scalar_sublinear_upper_large_orders Adm x hc hzero henv hk hsub hε
    have hfin : ∀ᶠ d in atTop, ∀ j : Fin K, 0 < j.val → normalizedScalar D d j.val < a := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : 0 < j.val
      · have hf := (tendsto_order.mp (normalizedScalar_fixed hc.le hD hj (hfixed j.val hj))).2 a ha
        exact hf.mono (fun _ hd _ => hd)
      · exact Eventually.of_forall (fun _ h => (hj h).elim)
    filter_upwards [hk,hK,hfin] with d hd hlarge hsmall
    by_cases hl : K ≤ k d
    · exact (hlarge hl).trans_lt (show g/Real.pi + ε < a by dsimp [ε]; linarith)
    · exact hsmall ⟨k d,lt_of_not_ge hl⟩ hd

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.eventually_scalar_sublinear_upper_large_orders

#print axioms FHKL.MarkovV09.scalar_circle_of_affine
#print axioms FHKL.MarkovV09.scalar_markov_sublinear_of_tail_and_circle

