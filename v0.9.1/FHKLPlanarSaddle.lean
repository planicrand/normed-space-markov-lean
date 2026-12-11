import FHKLPlanarCoercive
import FHKLPlanarDirectional
import FHKLPowerOrders
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Variational convergence tools for the proportional directional spectrum. -/

open Polynomial Filter Set
open scoped Topology ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- The variational value is finite under the affine pressure lower bounds. -/
theorem bddBelow_pressure_objective (P : ℝ → ℝ) (hP : ∀ u, max 0 u ≤ P u)
    {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) :
    BddBelow (Set.range (fun u => P u - α*u)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u,rfl⟩
  rcases le_or_gt 0 u with hu | hu
  · have hh := mul_le_mul_of_nonneg_right hα' hu
    linarith [(le_max_right (0:ℝ) u).trans (hP u)]
  · have hh := mul_nonpos_of_nonneg_of_nonpos hα hu.le
    linarith [(le_max_left (0:ℝ) u).trans (hP u)]

/-- Pointwise upper comparisons and any bounded-radius lower comparisons
suffice for the variational exponent; no differentiability of the limiting
pressure is needed for this final limiting step. -/
theorem tendsto_pressure_variational_of_comparisons
    (P : ℝ → ℝ) (F β δ : ℕ → ℝ) {α M : ℝ}
    (hP : ∀ u, max 0 u ≤ P u) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hβ : Tendsto β atTop (𝓝 α)) (hδ : Tendsto δ atTop (𝓝 0))
    (hu : ∀ v : ℝ, ∀ᶠ d in atTop, F d ≤ P v - β d*v + δ d)
    (hl : ∀ᶠ d in atTop, ∃ v : ℝ, |v| ≤ M ∧ P v - β d*v - δ d ≤ F d) :
    Tendsto F atTop (𝓝 (sInf (Set.range (fun u => P u - α*u)))) := by
  let A := Set.range (fun u : ℝ => P u - α*u)
  have hn : A.Nonempty := range_nonempty _
  have hb : BddBelow A := bddBelow_pressure_objective P hP hα hα'
  apply tendsto_order.mpr
  constructor
  · intro b h
    change b < sInf A at h
    have ht : Tendsto (fun d => sInf A - |β d-α| *M - δ d) atTop (𝓝 (sInf A)) := by
      have hg := ((hβ.sub_const α).abs.mul_const M)
      rw [sub_self, abs_zero, zero_mul] at hg
      simpa only [sub_zero] using ((tendsto_const_nhds (x := sInf A)).sub hg).sub hδ
    filter_upwards [hl, ht.eventually (lt_mem_nhds h)] with d hd hh
    obtain ⟨v, hv, hvF⟩ := hd
    have hi : sInf A ≤ P v - α*v := csInf_le hb ⟨v,rfl⟩
    have hmul : (β d-α)*v ≤ |β d-α| *M := by
      calc
        _ ≤ |(β d-α)*v| := le_abs_self _
        _ = |β d-α| *|v| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    linarith
  · intro b h
    change sInf A < b at h
    obtain ⟨_, hv, hv'⟩ := exists_lt_of_csInf_lt hn h
    obtain ⟨v, rfl⟩ := hv
    have ht : Tendsto (fun d => P v - β d*v + δ d) atTop (𝓝 (P v - α*v)) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := P v)).sub (hβ.mul_const v)).add hδ
    filter_upwards [hu v, ht.eventually (gt_mem_nhds hv')] with d hd hh
    exact hd.trans_lt hh

/-- Finite lower comparison at a bounded log-radius, with all losses explicit.
The two variable orders are the factor degree (n) and the spare degree (m). -/
theorem planar_pressure_lower_window
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (x y : E) (hy : y ≠ 0)
    (hxy : ∀ t : ℝ, x + t • y ≠ 0)
    (hWsym : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    (hW1 : ∀ t : ℝ, 1 ≤ ‖x + t • y‖)
    (hWt : ∀ t : ℝ, |t| ≤ ‖x + t • y‖)
    {m n k : ℕ} (hn : 2 ≤ n) (hm : 0 < m) (hmk : m ≤ k) (hk : k ≤ n)
    (hwidth : 32 * (n:ℝ) ≤ (m:ℝ)^2)
    {η : ℝ} (hη : 0 < η)
    (hβ : η ≤ ((k:ℝ)-(m:ℝ)/2)/(n:ℝ))
    (hβ' : ((k:ℝ)-(m:ℝ)/2)/(n:ℝ) ≤ 1-η) :
    ∃ (u : ℝ) (j : ℕ), k-m ≤ j ∧ j ≤ k ∧
      |u| ≤ (sechPressure (fun t : ℝ => ‖x + t • y‖) 0 +
        Real.log (20*(n:ℝ))/(n:ℝ))/η ∧
      0 < directionalCoefficient (fun t : ℝ => ‖x + t • y‖) (n+m) k ∧
      (n:ℝ) * sechPressure (fun t : ℝ => ‖x + t • y‖) u - (j:ℝ)*u -
        Real.log (20*(n:ℝ)) - Real.log (2*((m:ℝ)+1)) ≤
        Real.log (directionalCoefficient (fun t : ℝ => ‖x + t • y‖) (n+m) k) := by
  let W : ℝ → ℝ := fun t => ‖x + t • y‖
  have hWpos : ∀ t, 0 < W t := fun t => norm_pos_iff.mpr (hxy t)
  have hWc : Continuous W := by dsimp [W]; fun_prop
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨q, B, hqd, hB, hB', hqz, hqb, hqS, _⟩ :=
    uniform_planar_spectral_factor hdim x y hy hxy n hn
  obtain ⟨h0, hs⟩ := hqS hWsym
  obtain ⟨A, hAd, hA0, hAe, hAz⟩ := rotated_spectral_factor_real hqz h0.1 hs
  rw [Polynomial.coeff_zero_eq_eval_zero] at hA0
  have hAp := real_stable_coefficients_positive hA0 hAz
  obtain ⟨r, j, hr, hjm, hj, hmean, hlow⟩ := directionalCoefficient_ge_window hW1 hWt
    hqd (hAd.trans hqd) hA0 hAe hqz (fun t => (hqb t).2) hm hmk hk hwidth
  let u := Real.log r
  have hur : Real.exp u = r := Real.exp_log hr
  let J : ℝ → ℝ := fun v => Real.log (A.eval (Real.exp v)) / (n:ℝ)
  have hBc : Real.log B ≤ Real.log (20*(n:ℝ)) :=
    Real.log_le_log (zero_lt_one.trans_le hB) hB'
  have hpressure (v : ℝ) :
      MeasureTheory.Integrable (fun t => sechKernel t * Real.log (W (Real.exp (v+t)))) ∧
      J v ≤ sechPressure W v ∧
      sechPressure W v - Real.log (20*(n:ℝ))/(n:ℝ) ≤ J v := by
    have hp := spectral_factor_sech_pressure (by omega : 0 < n) hB hqz hWc hWpos hWsym hqb v
    have he : ‖q.eval ((Real.exp v:ℂ)*Complex.I)‖ = A.eval (Real.exp v) := by
      rw [mul_comm, ← hAe, Polynomial.eval_map]
      change ‖A.eval₂ Complex.ofRealHom (Complex.ofRealHom (Real.exp v))‖ = _
      rw [Polynomial.eval₂_at_apply]
      change ‖((A.eval (Real.exp v):ℝ):ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (eval_pos_of_coefficients hAp (Real.exp_pos _).le)]
    rw [he] at hp
    refine ⟨hp.1, sub_nonneg.mp hp.2.1, ?_⟩
    exact sub_le_comm.mp (hp.2.2.trans (div_le_div_of_nonneg_right hBc hnR.le))
  have hmin : J u - (((k:ℝ)-(m:ℝ)/2)/(n:ℝ))*u ≤ J 0 := by
    have hh := log_eval_exp_sub_tiltedMean_le hAp u 0
    rw [hur, hmean, mul_zero, sub_zero] at hh
    have hh' := div_le_div_of_nonneg_right hh hnR.le
    dsimp [J]
    rw [hur]
    linarith only [hh', show (Real.log (A.eval r) - ((k:ℝ)-(m:ℝ)/2)*u)/(n:ℝ) =
      Real.log (A.eval r)/(n:ℝ) - (((k:ℝ)-(m:ℝ)/2)/(n:ℝ))*u by ring]
  have hu := abs_saddle_le_of_uniform_pressure (sechPressure W) J hη hβ hβ'
      (fun v => max_zero_le_sechPressure hW1 hWt v (hpressure v).1)
      (hpressure u).2.2 (hpressure 0).2.1 hmin
  have hden : 0 < 2*((m:ℝ)+1) := by positivity
  have hApos := eval_pos_of_coefficients hAp hr.le
  let D := directionalCoefficient W (n+m) k
  have hDr : 0 < D * r^j := (div_pos hApos hden).trans_le hlow
  have hD : 0 < D := pos_of_mul_pos_left hDr (pow_nonneg hr.le _)
  have hl := Real.log_le_log (div_pos hApos hden) hlow
  change Real.log (A.eval r / (2*((m:ℝ)+1))) ≤ Real.log (D*r^j) at hl
  rw [Real.log_div hApos.ne' hden.ne', Real.log_mul hD.ne' (pow_ne_zero _ hr.ne'),
    Real.log_pow] at hl
  have hp := (hpressure u).2.2
  dsimp [J] at hp
  rw [hur, le_div_iff₀ hnR] at hp
  have he : (sechPressure W u - Real.log (20*(n:ℝ))/(n:ℝ))*(n:ℝ) =
      (n:ℝ)*sechPressure W u - Real.log (20*(n:ℝ)) := by field_simp
  rw [he] at hp
  exact ⟨u, j, hjm, hj, hu, hD, by linarith only [hl, hp]⟩

/-- The variational limit for a directional spectrum, given an explicit
sublinear degree budget large enough for the finite Chebyshev step. -/
theorem planar_directional_log_tendsto_of_budget
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (x y : E) (hy : y ≠ 0)
    (hxy : ∀ t : ℝ, x + t • y ≠ 0)
    (hWsym : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    (hW1 : ∀ t : ℝ, 1 ≤ ‖x + t • y‖)
    (hWt : ∀ t : ℝ, |t| ≤ ‖x + t • y‖)
    (k m : ℕ → ℕ) {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α))
    (hm : Tendsto (fun d => (m d:ℝ)/(d:ℝ)) atTop (𝓝 0))
    (hbudget : ∀ᶠ d in atTop, 0 < m d ∧ 32 * ((d-m d:ℕ):ℝ) ≤ (m d:ℝ)^2) :
    Tendsto (fun d => Real.log (directionalCoefficient (fun t : ℝ => ‖x+t • y‖) d (k d)) / (d:ℝ))
      atTop (𝓝 (sInf (Set.range (fun u =>
        sechPressure (fun t : ℝ => ‖x+t • y‖) u - α*u)))) := by
  let W : ℝ → ℝ := fun t => ‖x+t • y‖
  let P := sechPressure W
  let S := sInf (Set.range (fun v => P v - α*v))
  let n : ℕ → ℕ := fun d => d-m d
  let F := fun d : ℕ => Real.log (directionalCoefficient W d (k d))/(d:ℝ)
  change Tendsto F atTop (𝓝 S)
  have hlogfun : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hmle : ∀ᶠ d in atTop, m d ≤ d := by
    filter_upwards [(tendsto_order.mp hm).2 1 zero_lt_one, eventually_gt_atTop (0:ℕ)] with d h hd
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    exact_mod_cast ((div_lt_one hdR).mp h).le
  have hn : Tendsto (fun d => (n d:ℝ)/(d:ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hm
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hmle, eventually_gt_atTop (0:ℕ)] with d hmd hd
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    change 1 - (m d:ℝ)/(d:ℝ) = ((d-m d:ℕ):ℝ)/(d:ℝ)
    rw [Nat.cast_sub hmd, sub_div, div_self hdR]
  have hnat : Tendsto (fun d => (n d:ℝ)) atTop atTop := by
    have h := hn.pos_mul_atTop zero_lt_one
      (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    exact div_mul_cancel₀ _ hdR
  have hn2 : ∀ᶠ d in atTop, 2 ≤ n d := by
    filter_upwards [hnat.eventually (eventually_ge_atTop (2:ℝ))] with d hd
    exact_mod_cast hd
  have hmlk : ∀ᶠ d in atTop, m d ≤ k d := by
    filter_upwards [tendsto_order.mp hm |>.2 (α/2) (by linarith),
      tendsto_order.mp hk |>.1 (α/2) (by linarith), eventually_gt_atTop (0:ℕ)] with d h₁ h₂ hd
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    exact_mod_cast (div_le_div_iff_of_pos_right hdR).mp (h₁.trans h₂).le
  have hkln : ∀ᶠ d in atTop, k d ≤ n d := by
    filter_upwards [tendsto_order.mp hk |>.2 ((1+α)/2) (by linarith),
      tendsto_order.mp hn |>.1 ((1+α)/2) (by linarith), eventually_gt_atTop (0:ℕ)] with d h₁ h₂ hd
    have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
    exact_mod_cast (div_le_div_iff_of_pos_right hdR).mp (h₁.trans h₂).le
  have Hβ : Tendsto (fun d => ((k d:ℝ)-(m d:ℝ)/2)/(n d:ℝ)) atTop (𝓝 α) := by
    have hh := (hk.sub (hm.div_const 2)).div hn one_ne_zero
    rw [zero_div, sub_zero, div_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ), hn2] with d hd hnd
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hnR : (n d:ℝ) ≠ 0 := by exact_mod_cast (show n d ≠ 0 by omega)
    change ((k d:ℝ)/(d:ℝ) - ((m d:ℝ)/(d:ℝ))/2)/((n d:ℝ)/(d:ℝ)) = _
    field_simp
  let η := min α (1-α) / 2
  have hη : 0 < η := div_pos (lt_min hα (sub_pos.mpr hα')) (by norm_num)
  have hηl : η < α := by dsimp [η]; linarith [min_le_left α (1-α)]
  have hηr : α < 1-η := by dsimp [η]; linarith [min_le_right α (1-α)]
  have hlogN : Tendsto (fun d => Real.log (20*(n d:ℝ))/(n d:ℝ)) atTop (𝓝 0) := by
    have hh := ((hlogfun.comp hnat).add
      ((tendsto_const_nhds (x := Real.log 20)).div_atTop hnat))
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn2] with d hd
    have hnR : (n d:ℝ) ≠ 0 := by exact_mod_cast (show n d ≠ 0 by omega)
    change Real.log (n d:ℝ)/(n d:ℝ) + Real.log 20/(n d:ℝ) = _
    rw [Real.log_mul (by norm_num : (20:ℝ) ≠ 0) hnR, add_div, add_comm]
  have hlfin : ∀ᶠ d in atTop, ∃ u : ℝ, ∃ j : ℕ,
      k d-m d ≤ j ∧ j ≤ k d ∧ |u| ≤ (P 0 + 1)/η ∧
      0 < directionalCoefficient W d (k d) ∧
      (n d:ℝ)*P u-(j:ℝ)*u-Real.log (20*(n d:ℝ))-Real.log (2*((m d:ℝ)+1)) ≤
        Real.log (directionalCoefficient W d (k d)) := by
    filter_upwards [hmle, hn2, hmlk, hkln, hbudget,
      (tendsto_order.mp Hβ).1 η hηl, (tendsto_order.mp Hβ).2 (1-η) hηr,
      (tendsto_order.mp hlogN).2 1 zero_lt_one] with d hmd hd hnmk hnk hw hηd hηd' he
    obtain ⟨u,j,hj₁,hj₂,hu,hD,hF⟩ := planar_pressure_lower_window hdim x y hy hxy hWsym
      hW1 hWt hd hw.1 hnmk hnk hw.2 hη hηd.le hηd'.le
    have hnd : n d + m d = d := Nat.sub_add_cancel hmd
    rw [hnd] at hD hF
    exact ⟨u,j,hj₁,hj₂,hu.trans (div_le_div_of_nonneg_right (by linarith) hη.le),hD,hF⟩
  have hP (v : ℝ) : max 0 v ≤ P v := by
    have ⟨q,B,_,hB,_,hqz,hqb,_,_⟩ := uniform_planar_spectral_factor hdim x y hy hxy 2 le_rfl
    have hWc : Continuous W := by dsimp [W]; fun_prop
    have hWpos (t : ℝ) : 0 < W t := norm_pos_iff.mpr (hxy t)
    have hp := spectral_factor_sech_pressure (by norm_num : 0 < (2:ℕ)) hB hqz hWc
      hWpos hWsym hqb v
    exact max_zero_le_sechPressure hW1 hWt v hp.1
  have hsbd := bddBelow_pressure_objective P hP hα.le hα'.le
  have hlogD : Tendsto (fun d : ℕ => Real.log (20*(d:ℝ))/(d:ℝ)) atTop (𝓝 0) := by
    have hdlim : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hh := (hlogfun.comp hdlim).add ((tendsto_const_nhds (x := Real.log 20)).div_atTop hdlim)
    rw [add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    change Real.log (d:ℝ)/(d:ℝ) + Real.log 20/(d:ℝ) = _
    rw [Real.log_mul (by norm_num : (20:ℝ) ≠ 0) hdR, add_div, add_comm]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let M := (P 0 + 1)/η
    have hM : 0 ≤ M := div_nonneg (by linarith [(le_max_left (0:ℝ) 0).trans (hP 0)]) hη.le
    let err : ℕ → ℝ := fun d => |((n d:ℝ)/(d:ℝ))*α - (k d:ℝ)/(d:ℝ)| + (m d:ℝ)/(d:ℝ)
    have herr : Tendsto err atTop (𝓝 0) := by
      have hh := (((hn.mul_const α).sub hk).abs).add hm
      simpa only [one_mul, sub_self, abs_zero, zero_add] using hh
    have hsmall : Tendsto (fun d => ((n d:ℝ)/(d:ℝ))*S - err d*M -
        Real.log (20*(d:ℝ))/(d:ℝ) - Real.log (20*(d:ℝ))/(d:ℝ)) atTop (𝓝 S) := by
      simpa only [one_mul, zero_mul, sub_zero] using
        (((hn.mul_const S).sub (herr.mul_const M)).sub hlogD).sub hlogD
    filter_upwards [hlfin, hn2, hmle, eventually_ge_atTop (2:ℕ),
      hsmall.eventually (lt_mem_nhds hb)] with d hwin hnd hmd hd hbelow
    obtain ⟨u,j,hjmin,hjmax,hu,_,hF⟩ := hwin
    have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hnR : (0:ℝ) < n d := by exact_mod_cast (show 0 < n d by omega)
    have hnLd : (n d:ℝ) ≤ (d:ℝ) := by exact_mod_cast Nat.sub_le d (m d)
    have hml : (m d:ℝ) ≤ (d:ℝ) := by exact_mod_cast hmd
    have hs : ((n d:ℝ)/(d:ℝ))*S ≤ ((n d:ℝ)/(d:ℝ))*(P u - α*u) :=
      mul_le_mul_of_nonneg_left (csInf_le hsbd ⟨u,rfl⟩) (div_nonneg hnR.le hdR.le)
    have hjR : (j:ℝ) ≤ k d := by exact_mod_cast hjmax
    have hdiff : (k d:ℝ)-(j:ℝ) ≤ (m d:ℝ) := by
      have hh : k d ≤ m d + j := by omega
      exact sub_le_iff_le_add.mpr (by exact_mod_cast hh)
    have hjerr : |((n d:ℝ)/(d:ℝ))*α - (j:ℝ)/(d:ℝ)| ≤ err d := by
      have he : ((n d:ℝ)/(d:ℝ))*α - (j:ℝ)/(d:ℝ) =
          (((n d:ℝ)/(d:ℝ))*α - (k d:ℝ)/(d:ℝ)) + (((k d:ℝ)-(j:ℝ))/(d:ℝ)) := by ring
      rw [he]
      exact (abs_add_le _ _).trans (add_le_add_left
        (by rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hjR) hdR.le)]
            exact div_le_div_of_nonneg_right hdiff hdR.le) _)
    have herrnn : 0 ≤ err d := add_nonneg (abs_nonneg _) (by positivity)
    have hjprod : -err d*M ≤ (((n d:ℝ)/(d:ℝ))*α - (j:ℝ)/(d:ℝ))*u := by
      have hh := (mul_le_mul hjerr hu (abs_nonneg _) herrnn)
      rw [← abs_mul] at hh
      simpa only [neg_mul] using (abs_le.mp hh).1
    have hlog₁ : Real.log (20*(n d:ℝ))/(d:ℝ) ≤ Real.log (20*(d:ℝ))/(d:ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hdR.le
    have hd2R : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hlog₂ : Real.log (2*((m d:ℝ)+1))/(d:ℝ) ≤ Real.log (20*(d:ℝ))/(d:ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hdR.le
    have hf := div_le_div_of_nonneg_right hF hdR.le
    change _ ≤ F d at hf
    rw [sub_div, sub_div, sub_div] at hf
    have he : ((n d:ℝ)/(d:ℝ))*(P u - α*u) +
        (((n d:ℝ)/(d:ℝ))*α - (j:ℝ)/(d:ℝ))*u =
        ((n d:ℝ)*P u)/(d:ℝ) - ((j:ℝ)*u)/(d:ℝ) := by ring
    linarith only [hs, hjprod, hlog₁, hlog₂, hf, he, hbelow]
  · intro b hb
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hb
    have ht := ((tendsto_const_nhds (x := P u)).sub (hk.mul_const u)).add hlogD
    rw [add_zero] at ht
    filter_upwards [hlfin, eventually_ge_atTop (2:ℕ), ht.eventually (gt_mem_nhds hu)] with d hd h₂ h₃
    obtain ⟨v,j,_,_,_,hD,_⟩ := hd
    have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have h := Real.log_le_log hD (planar_directionalCoefficient_upper
      hdim x y hy hxy hWsym h₂ (k d) u)
    change Real.log (directionalCoefficient W d (k d)) ≤
      Real.log ((20*(d:ℝ))*Real.exp ((d:ℝ)*P u-(k d:ℝ)*u)) at h
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
    have hh := div_le_div_of_nonneg_right h hdR.le
    change F d ≤ _ at hh
    rw [add_div, sub_div, mul_div_cancel_left₀ _ hdR.ne'] at hh
    calc
      F d ≤ P u - ((k d:ℝ)/(d:ℝ))*u + Real.log (20*(d:ℝ))/(d:ℝ) := by
        linarith only [hh, show ((k d:ℝ)*u)/(d:ℝ) = ((k d:ℝ)/(d:ℝ))*u by ring]
      _ < b := h₃

/-- The floor of (d^{3/4}) meets the spare-degree requirements. -/
theorem planar_spare_degree_budget :
    (∀ᶠ d in atTop, 0 < FHKL.MarkovV091.powerOrder (3/4) d ∧
      32 * ((d-FHKL.MarkovV091.powerOrder (3/4) d:ℕ):ℝ) ≤
        (FHKL.MarkovV091.powerOrder (3/4) d:ℝ)^2) := by
  let m := FHKL.MarkovV091.powerOrder (3/4)
  have hm := FHKL.MarkovV091.powerOrder_ratio_of_rpow (by norm_num : (0:ℝ) < 3/4)
  have hx : Tendsto (fun d : ℕ => (d:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  have hh := (hm.pow 2).pos_mul_atTop (by norm_num : (0:ℝ) < (1:ℝ)^2) hx
  have ht : Tendsto (fun d : ℕ => (m d:ℝ)^2 / (d:ℝ)) atTop atTop := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    have hdR : (0:ℝ) < d := by exact_mod_cast hd
    change ((m d:ℝ)/(d:ℝ)^(3/4:ℝ))^2 * (d:ℝ)^(1/2:ℝ) =
      (m d:ℝ)^2/(d:ℝ)
    rw [div_pow, ← Real.rpow_mul_natCast hdR.le]
    norm_num
    rw [show (1/2:ℝ) = (3/2:ℝ)-1 by norm_num, Real.rpow_sub hdR, Real.rpow_one]
    field_simp [Real.rpow_pos_of_pos hdR (3/2:ℝ) |>.ne']
  filter_upwards [FHKL.MarkovV091.powerOrder_pos (by norm_num : (0:ℝ) < 3/4),
    ht.eventually (eventually_ge_atTop (32:ℝ)), eventually_gt_atTop (0:ℕ)] with d hm0 h32 hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hn : ((d-m d:ℕ):ℝ) ≤ (d:ℝ) := by exact_mod_cast Nat.sub_le d (m d)
  exact ⟨hm0, (mul_le_mul_of_nonneg_left hn (by positivity)).trans ((le_div_iff₀ hdR).mp h32)⟩

/-- Exact variational limit for proportional real directional coefficients in a
normalized sign-invariant normed plane. -/
theorem planar_directional_log_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (x y : E) (hy : y ≠ 0)
    (hxy : ∀ t : ℝ, x + t • y ≠ 0)
    (hWsym : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    (hW1 : ∀ t : ℝ, 1 ≤ ‖x + t • y‖)
    (hWt : ∀ t : ℝ, |t| ≤ ‖x + t • y‖)
    (k : ℕ → ℕ) {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α)) :
    Tendsto (fun d => Real.log (directionalCoefficient (fun t : ℝ => ‖x+t • y‖) d (k d))/(d:ℝ))
      atTop (𝓝 (sInf (Set.range (fun u =>
        sechPressure (fun t : ℝ => ‖x+t • y‖) u - α*u)))) :=
  planar_directional_log_tendsto_of_budget hdim x y hy hxy hWsym hW1 hWt k
    (FHKL.MarkovV091.powerOrder (3/4)) hα hα' hk
    (FHKL.MarkovV091.powerOrder_ratio (by norm_num) (by norm_num))
    planar_spare_degree_budget

private theorem planar_logFactorial_normalized_tendsto :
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
    have hh := div_le_div_of_nonneg_right (FHKL.MarkovV09.log_factorial_upper hn) hn'.le
    have he : ((n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1+Real.log (n:ℝ))/(n:ℝ) =
        Real.log (n:ℝ)+(-1+((n:ℝ)⁻¹+Real.log (n:ℝ)/(n:ℝ))) := by
      field_simp [hn'.ne']
      ring
    rw [he] at hh
    linarith

private theorem planar_proportional_tendsto_atTop {k : ℕ → ℕ} {α : ℝ}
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

/-- The (k)th-root form of the directional spectrum via Stirling. -/
theorem planar_directional_root_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (x y : E) (hy : y ≠ 0)
    (hxy : ∀ t : ℝ, x + t • y ≠ 0)
    (hWsym : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    (hW1 : ∀ t : ℝ, 1 ≤ ‖x + t • y‖)
    (hWt : ∀ t : ℝ, |t| ≤ ‖x + t • y‖)
    (k : ℕ → ℕ) {α : ℝ} (hα : 0 < α) (hα' : α < 1)
    (hk : Tendsto (fun d => (k d:ℝ)/(d:ℝ)) atTop (𝓝 α)) :
    Tendsto (fun d => (FHKL.MarkovV091.Weighted.jet
      (fun t : ℝ => Real.log ‖x+t • y‖) 0 d (k d)) ^ ((k d:ℝ)⁻¹) / (d:ℝ))
      atTop (𝓝 (α/Real.exp 1 * Real.exp ((sInf (Set.range (fun u =>
        sechPressure (fun t : ℝ => ‖x+t • y‖) u - α*u)))/α))) := by
  let W : ℝ → ℝ := fun t => ‖x+t • y‖
  let P := sechPressure W
  let S := sInf (Set.range (fun u => P u - α*u))
  let D := fun d => FHKL.MarkovV091.Weighted.jet (Real.log ∘ W) 0 d (k d)
  change Tendsto (fun d => (D d)^((k d:ℝ)⁻¹)/(d:ℝ)) atTop (𝓝 (α/Real.exp 1 * Real.exp (S/α)))
  have hkt := planar_proportional_tendsto_atTop hα hk
  have hC := (planar_directional_log_tendsto hdim x y hy hxy hWsym hW1 hWt k hα hα' hk).div hk hα.ne'
  have hF := planar_logFactorial_normalized_tendsto.comp hkt
  have h := hk.mul (Real.continuous_exp.continuousAt.tendsto.comp (hC.add hF))
  have hv : α * Real.exp (S/α + (-1:ℝ)) = α/Real.exp 1 * Real.exp (S/α) := by
    rw [Real.exp_add, Real.exp_neg]
    ring
  change Tendsto _ atTop (𝓝 (α * Real.exp (S/α + (-1:ℝ)))) at h
  rw [hv] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), hkt.eventually (eventually_gt_atTop (0:ℕ)),
    (tendsto_order.mp hk).2 1 hα'] with d hd hk0 hkd
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  have hkp : 0 < (k d:ℝ) := by exact_mod_cast hk0
  have hkn : k d ≤ d := by exact_mod_cast ((div_lt_one hdp).mp hkd).le
  have hfac : 0 < ((k d).factorial:ℝ) := by positivity
  have hDc : 1 ≤ directionalCoefficient W d (k d) := by
    have hh := coefficient_le_directionalCoefficient_of_degree_budget hW1 hWt
      (q := (X:ℂ[X])^(k d)) (n := k d) (d := d) (j := k d) (k := k d)
      (by simp) le_rfl (by simpa using hkn) (fun t => by
        simpa [norm_pow, Complex.norm_real, Real.norm_eq_abs] using
          pow_le_pow_left₀ (abs_nonneg t) (hWt t) (k d))
    simpa using hh
  have hDp : 0 < D d := by
    change 1 ≤ D d / ((k d).factorial:ℝ) at hDc
    linarith [(le_div_iff₀ hfac).mp hDc]
  change ((k d:ℝ)/(d:ℝ))*Real.exp
    ((Real.log (D d/((k d).factorial:ℝ))/(d:ℝ))/((k d:ℝ)/(d:ℝ)) +
      (Real.log ((k d).factorial:ℝ)/(k d:ℝ)-Real.log (k d:ℝ))) = _
  rw [Real.log_div hDp.ne' hfac.ne', Real.rpow_def_of_pos hDp]
  have he : ((Real.log (D d)-Real.log ((k d).factorial:ℝ))/(d:ℝ))/((k d:ℝ)/(d:ℝ)) +
      (Real.log ((k d).factorial:ℝ)/(k d:ℝ)-Real.log (k d:ℝ)) =
      Real.log (D d)*(k d:ℝ)⁻¹-Real.log (k d:ℝ) := by
    field_simp [hdp.ne',hkp.ne']
    ring
  rw [he, Real.exp_sub, Real.exp_log hkp]
  field_simp [hdp.ne',hkp.ne']

end FHKL.MarkovV091.Spectral
