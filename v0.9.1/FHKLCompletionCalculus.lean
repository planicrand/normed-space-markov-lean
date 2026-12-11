import FHKLAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Polynomial Filter
open scoped Topology
noncomputable section
namespace FHKL.Completion

private theorem log_nat_atTop :
    Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem degree_mul_eps :
    Tendsto (fun d : ℕ => (d : ℝ) * epsScale d) atTop (𝓝 0) := by
  apply (tendsto_inv_atTop_zero.comp log_nat_atTop).congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hn : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  change (Real.log (d : ℝ))⁻¹ = (d : ℝ) * ((d : ℝ) * Real.log (d : ℝ))⁻¹
  rw [mul_inv_rev, mul_left_comm (d : ℝ), mul_inv_cancel₀ hn, mul_one]

theorem eps_tendsto :
    Tendsto epsScale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ log_nat_atTop)

theorem degree_mul_eps_log :
    Tendsto (fun d : ℕ => (d : ℝ) * epsScale d * Real.log (epsScale d)⁻¹) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
  have ht : Tendsto (fun d : ℕ => 1 + Real.log (Real.log (d:ℝ)) / Real.log (d:ℝ))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.add (h.comp log_nat_atTop)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd0 : 0 < (d : ℝ) := by linarith
  have hl := Real.log_pos hd1
  simp only [epsScale, scale, inv_inv, Real.log_mul hd0.ne' hl.ne']
  field_simp [hd0.ne', hl.ne']

theorem envelope_transfer_proved : ScaleEnvelopeTransfer := by
  intro hP hC R hR δ hδ
  obtain ⟨C, η, hC0, hη, hc⟩ := hC R hR
  have hlim : Tendsto (fun d : ℕ => C * ((d : ℝ) * epsScale d) +
      (R / Real.pi) * |(d : ℝ) * epsScale d * Real.log (epsScale d)⁻¹ - 1|)
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := C)).mul degree_mul_eps
    have h2 := (degree_mul_eps_log.sub (tendsto_const_nhds (x := (1:ℝ)))).abs
    simpa using h1.add ((tendsto_const_nhds (x := R / Real.pi)).mul h2)
  have he := (tendsto_order.1 eps_tendsto).2 η hη
  have hl := (tendsto_order.1 hlim).2 δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.and (hl.and (eventually_ge_atTop (2 : ℕ))))
  refine ⟨N, ?_⟩
  intro d hd p hp w hw
  obtain ⟨hed, hld, hdd⟩ := hN d hd
  have he0 : 0 < epsScale d := inv_pos.mpr (scale_pos hdd)
  have hc' := (abs_le.1 (hc _ he0 hed.le w hw)).2
  have hd0 : 0 ≤ (d : ℝ) := by positivity
  have him := (Complex.abs_im_le_norm w).trans hw
  have hi0 : 0 ≤ |w.im| / Real.pi := by positivity
  let t : ℝ := (d : ℝ) * epsScale d * Real.log (epsScale d)⁻¹
  have hdiff : (|w.im| / Real.pi) * (t - 1) ≤ (R / Real.pi) * |t - 1| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hi0).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right him Real.pi_pos.le) (abs_nonneg _))
  have hbound :
      (d : ℝ) * poisson (1 + (epsScale d : ℂ) * w) ≤ (1/Real.pi) * |w.im| + δ := by
    calc
      _ ≤ (d : ℝ) * (C * epsScale d + epsScale d * |w.im| / Real.pi *
          Real.log (epsScale d)⁻¹) := mul_le_mul_of_nonneg_left (by linarith only [hc']) hd0
      _ = (1/Real.pi) * |w.im| +
          (C * ((d : ℝ) * epsScale d) + (|w.im| / Real.pi) * (t - 1)) := by dsimp [t]; ring
      _ ≤ _ := by linarith only [hdiff, hld]
  exact (hP d p hp _).trans (Real.exp_le_exp.mpr hbound)

private theorem cos_iterated_shift (k : ℕ) :
    iteratedDeriv k Complex.cos =
      fun z => Complex.cos (z + (k : ℂ) * Real.pi / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    change deriv (fun y => Complex.cos (y + (k : ℂ) * Real.pi / 2)) z = _
    rw [deriv_comp_add_const, Complex.deriv_cos, ← Complex.cos_add_pi_div_two]
    push_cast
    congr 1
    ring

theorem phase_derivative_proved : PhaseDerivative := by
  intro σ k hσ
  refine ⟨by unfold phaseLimit; fun_prop, ?_⟩
  let c : ℂ := -((k : ℂ) * Real.pi / 2)
  have hcf : ContDiff ℂ k (fun z : ℂ => Complex.cos (z+c)) := by fun_prop
  have he : phaseLimit σ k = fun z => (fun y => Complex.cos (y+c)) ((σ:ℂ)*z) := by
    funext z
    simp [phaseLimit, c, sub_eq_add_neg]
  rw [he, iteratedDeriv_comp_const_mul hcf, iteratedDeriv_comp_add_const, cos_iterated_shift]
  simp [c, norm_pow, abs_of_nonneg hσ]


private theorem disk_to_locally {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : diskConverges f g) : TendstoLocallyUniformlyOn f g atTop Set.univ := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2
  intro K _ hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℂ)).1 hK.isBounded
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  obtain ⟨N,hN⟩ := h (max 1 r) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) δ hδ
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have hh : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hr hz
  rw [dist_comm, dist_eq_norm]
  exact hN n hn z (hh.trans (le_max_right _ _))

private theorem locally_iterated_deriv {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn f g atTop Set.univ) (hf : ∀ n, Differentiable ℂ (f n))
    (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (f n)) (iteratedDeriv k g)
      atTop Set.univ := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih =>
    have hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (iteratedDeriv k (f n)) Set.univ :=
      Eventually.of_forall fun n =>
        (ContDiff.differentiable_iteratedDeriv' k (hf n).contDiff).differentiableOn
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hd isOpen_univ

private theorem iterated_scaled (x : ℝ) (d : ℕ) (p : ℝ[X]) (k : ℕ) :
    iteratedDeriv k (scaled x d p) =
      fun z => ((epsScale d : ℂ)^k) * scaled x d (polyDeriv k p) z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, deriv_const_mul_field']
    funext z
    rw [polyDeriv_succ]
    have hA : HasDerivAt (fun w : ℂ => (x : ℂ) + (epsScale d : ℂ) * w)
        (epsScale d : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (epsScale d : ℂ)).const_add (x : ℂ)
    have hd := (((complexify (polyDeriv k p)).hasDerivAt _).comp z hA).deriv
    have hE : deriv (scaled x d (polyDeriv k p)) z =
        (epsScale d : ℂ) * scaled x d (polyDeriv k p).derivative z := by
      change deriv (fun y : ℂ => (complexify (polyDeriv k p)).eval
        ((x : ℂ) + (epsScale d : ℂ) * y)) z = _
      simpa [scaled, complexify, Function.comp_def, Polynomial.derivative_map, mul_comm] using hd
    rw [hE, pow_succ, mul_assoc]

private theorem scaled_norm_at_zero (x : ℝ) (d : ℕ) (p : ℝ[X]) (k : ℕ) (hd : 2 ≤ d) :
    ‖iteratedDeriv k (scaled x d p) 0‖ = normalizedJet x d k p := by
  have hc (q : ℝ[X]) : (complexify q).eval (x : ℂ) = ((q.eval x : ℝ) : ℂ) := by
    change (q.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) x) = (algebraMap ℝ ℂ) (q.eval x)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  rw [iterated_scaled]
  simp [scaled, hc, normalizedJet, norm_pow, epsScale, abs_of_pos (scale_pos hd),
    inv_pow, div_eq_mul_inv, mul_comm]

theorem jet_convergence_proved : JetConvergence := by
  intro x d p F hd _ h k
  have h₁ := locally_iterated_deriv (disk_to_locally h) (fun n => by unfold scaled; fun_prop) k
  have h₂ : Tendsto (fun n => iteratedDeriv k (scaled x (d n) (p n)) 0)
      atTop (𝓝 (iteratedDeriv k F 0)) := h₁.tendsto_at (Set.mem_univ 0)
  have h₃ : Tendsto (fun n => normalizedJet x (d n) k (p n)) atTop
      (𝓝 ‖iteratedDeriv k F 0‖) := by
    apply h₂.norm.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact scaled_norm_at_zero x (d n) (p n) k (hn.trans (hd n))
  rw [Metric.tendsto_atTop] at h₃
  intro ε hε
  obtain ⟨N,hN⟩ := h₃ ε hε
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

end FHKL.Completion
