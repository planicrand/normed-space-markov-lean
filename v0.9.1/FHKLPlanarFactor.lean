import FHKLPlanarNet
import FHKLSpectralFactor
import FHKLCompletionPoisson

open Polynomial Complex Set Filter Module
open scoped ComplexConjugate Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

/-- Half-plane factors of the same degree and boundary modulus are unique once
their complex values at the origin agree. -/
theorem upperHalfPlane_factor_unique {p q : ℂ[X]} (hd : p.natDegree = q.natDegree)
    (hp : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hn : ∀ t : ℝ, ‖p.eval (t : ℂ)‖ = ‖q.eval (t : ℂ)‖)
    (h0 : p.eval 0 = q.eval 0) : p = q := by
  let F : ℂ → ℂ := fun z => p.eval z / q.eval z
  have hpt : p.coeff p.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hp0 => hp 0 (by simp) (by simp [hp0]))
  have hqt : q.coeff q.natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hq0 => hq 0 (by simp) (by simp [hq0]))
  have hupper (z : ℂ) (hz : 0 ≤ z.im) : ‖F z‖ = 1 := by
    have hl := FHKL.Completion.polynomial_quotient_upper_half_plane hd.le le_rfl hqt
      hq (fun t => by rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr (hq _ (by simp)))]) hz
    have hr := FHKL.Completion.polynomial_quotient_upper_half_plane hd.ge le_rfl hpt
      hp (fun t => by rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr (hp _ (by simp)))]) hz
    change ‖p.eval z / q.eval z‖ ≤ 1 at hl
    change ‖q.eval z / p.eval z‖ ≤ 1 at hr
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hq z hz))] at hl
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hp z hz))] at hr
    simp [F, hl.antisymm hr, norm_ne_zero_iff.mpr (hq z hz)]
  have hh : ∀ᶠ z : ℂ in 𝓝 I, 0 < z.im :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simp)
  have hloc : ∀ᶠ z : ℂ in 𝓝 I, F z = F I := by
    apply Complex.eventually_eq_of_isLocalMax_norm
    · filter_upwards [hh] with z hz
      exact p.differentiable.differentiableAt.div q.differentiable.differentiableAt (hq z hz.le)
    · filter_upwards [hh] with z hz
      change ‖F z‖ ≤ ‖F I‖
      rw [hupper z hz.le, hupper I (by simp)]
  have he : (fun z => p.eval z) =ᶠ[𝓝 I] (fun z => (C (F I) * q).eval z) := by
    filter_upwards [hh, hloc] with z hz he
    simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
      (div_eq_iff (hq z hz.le)).mp he
  have hf := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
    (AnalyticOnNhd.eval_polynomial p)
    (AnalyticOnNhd.eval_polynomial (C (F I) * q)) he
  have h := congrFun hf 0
  rw [Polynomial.eval_mul, Polynomial.eval_C, h0] at h
  have hc : F I = 1 := (mul_left_inj' (hq 0 (by simp))).mp (by simpa only [one_mul] using h.symm)
  exact Polynomial.funext (fun z => by simpa [hc] using congrFun hf z)

/-- Normalize the phase of a factor at zero. For an even boundary modulus,
uniqueness implies the reflected-conjugated polynomial is exactly the same factor. -/
theorem normalize_spectral_factor (q : ℂ[X])
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) :
    ∃ p : ℂ[X], p.natDegree = q.natDegree ∧
      (∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖p.eval z‖ = ‖q.eval z‖) ∧
      (0 < (p.eval 0).re ∧ (p.eval 0).im = 0) ∧
      ((∀ t : ℝ, ‖q.eval ((-t : ℝ) : ℂ)‖ = ‖q.eval (t : ℂ)‖) →
        ∀ z : ℂ, p.eval (-conj z) = conj (p.eval z)) := by
  have hq0 := hq 0 (by simp)
  let c : ℂ := (‖q.eval 0‖ : ℂ) / q.eval 0
  have hc : ‖c‖ = 1 := by
    simp [c, Complex.norm_real, norm_ne_zero_iff.mpr hq0]
  have hc0 : c ≠ 0 := by intro h; simp [h] at hc
  let p := C c * q
  have hp (z : ℂ) : p.eval z = c * q.eval z := by simp [p]
  have hpd : p.natDegree = q.natDegree := Polynomial.natDegree_C_mul hc0
  have hpz : ∀ z : ℂ, 0 ≤ z.im → p.eval z ≠ 0 :=
    fun z hz => hp z ▸ mul_ne_zero hc0 (hq z hz)
  have hpn (z : ℂ) : ‖p.eval z‖ = ‖q.eval z‖ := by rw [hp, norm_mul, hc, one_mul]
  have hp0 : p.eval 0 = (‖q.eval 0‖ : ℂ) := by rw [hp, div_mul_cancel₀ _ hq0]
  refine ⟨p, hpd, hpz, hpn, ⟨by rw [hp0, Complex.ofReal_re]; exact norm_pos_iff.mpr hq0,
    by simp [hp0]⟩, ?_⟩
  intro heven
  let P := (p.map conj).comp (-X)
  have hP (z : ℂ) : P.eval z = conj (p.eval (-conj z)) := by
    rw [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_map]
    conv_rhs => rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]
    simp
  have hPd : P.natDegree = p.natDegree := by
    simp [P, Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective
      (f := starRingEnd ℂ) (starRingEnd ℂ).injective]
  have hPz (z : ℂ) (hz : 0 ≤ z.im) : P.eval z ≠ 0 := by
    rw [hP]
    exact fun h => hpz (-conj z) (by simpa using hz) ((starRingEnd ℂ).injective (by simpa only [map_zero] using h))
  have hPn (t : ℝ) : ‖P.eval (t : ℂ)‖ = ‖p.eval (t : ℂ)‖ := by
    rw [hP, Complex.conj_ofReal, Complex.norm_conj, hpn, hpn]
    simpa using heven t
  have hP0 : P.eval 0 = p.eval 0 := by rw [hP]; simp [hp0]
  have hEq : P = p := upperHalfPlane_factor_unique hPd hPz hpz hPn hP0
  intro z
  have h := hP z
  rw [hEq] at h
  simpa only [Complex.conj_conj] using (congrArg conj h).symm

/-- The uniform spectral factor on an affine line in a real normed plane.
The constant (20) is absolute, including the optional symmetric construction. -/
theorem uniform_planar_spectral_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 2) (x y : E) (hy : y ≠ 0) (hxy : ∀ t : ℝ, x + t • y ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ (q : ℂ[X]) (B : ℝ), q.natDegree = n ∧ 1 ≤ B ∧ B ≤ 20 * (n : ℝ) ∧
      (∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) ∧
      (∀ t : ℝ, B⁻¹ * ‖x + t • y‖ ^ n ≤ ‖q.eval (t : ℂ)‖ ∧
        ‖q.eval (t : ℂ)‖ ≤ ‖x + t • y‖ ^ n) ∧
      ((∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖) →
        (0 < (q.eval 0).re ∧ (q.eval 0).im = 0) ∧
        ∀ z : ℂ, q.eval (-conj z) = conj (q.eval z)) ∧
      (∀ u v : ℝ, 0 < v →
        MeasureTheory.Integrable (fun t : ℝ =>
          FHKL.Completion.kernel u v t * Real.log ‖q.eval (t : ℂ)‖) ∧
        Real.log ‖q.eval (FHKL.Completion.upperPoint u v)‖ =
          (1 / Real.pi) * ∫ t : ℝ, FHKL.Completion.kernel u v t * Real.log ‖q.eval (t : ℂ)‖) := by
  classical
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  let ε : ℝ := (2 * (n : ℝ))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε < 1 := by
    dsimp [ε]
    rw [inv_lt_one₀ (by positivity)]
    linarith
  let W : ℝ → ℝ := fun t => ‖x + t • y‖
  have hW (t : ℝ) : 0 < W t := norm_pos_iff.mpr (hxy t)
  let Sym := ∀ t : ℝ, W (-t) = W t
  let η := 1 - ε
  have hη : 0 < η := sub_pos.mpr hε1
  obtain ⟨s, hsn, hs, hsc, hcover⟩ :=
    exists_dual_unitBall_norming_family (E := E) ε hε
  let ι := {f : E →L[ℝ] ℝ // f ∈ s}
  haveI : Nonempty ι := by obtain ⟨f, hf⟩ := hsn; exact ⟨⟨f, hf⟩⟩
  let a₀ : ι → ℝ := fun f => f.val x
  let b₀ : ι → ℝ := fun f => f.val y
  let a : ι ⊕ ι → ℝ := Sum.elim a₀ a₀
  let b : ι ⊕ ι → ℝ := Sum.elim b₀ (fun f => if Sym then -b₀ f else b₀ f)
  have hlinear (f : ι) (t : ℝ) : a₀ f + b₀ f * t = f.val (x + t • y) := by
    simp [a₀, b₀, mul_comm]
  have hbound (f : ι) (t : ℝ) : |a₀ f + b₀ f * t| ≤ W t := by
    rw [hlinear]
    have hh := mul_le_mul_of_nonneg_right (hs f.val f.property) (norm_nonneg (x + t • y))
    exact (f.val.le_opNorm _).trans (by simpa [W] using hh)
  have hu (i : ι ⊕ ι) (t : ℝ) : |a i + b i * t| ≤ W t := by
    cases i with
    | inl f => exact hbound f t
    | inr f =>
      change |a₀ f + (if Sym then -b₀ f else b₀ f) * t| ≤ W t
      by_cases he : Sym
      · rw [if_pos he, neg_mul, ← mul_neg, ← he t]
        exact hbound f (-t)
      · rw [if_neg he]
        exact hbound f t
  have hl (t : ℝ) : ∃ i : ι ⊕ ι, η * W t ≤ |a i + b i * t| := by
    obtain ⟨f, hf, hb⟩ := hcover (x + t • y)
    refine ⟨Sum.inl ⟨f, hf⟩, ?_⟩
    change η * W t ≤ |a₀ ⟨f, hf⟩ + b₀ ⟨f, hf⟩ * t|
    rwa [hlinear]
  have hb : ∃ i : ι ⊕ ι, b i ≠ 0 := by
    obtain ⟨f, hf, hb⟩ := hcover y
    refine ⟨Sum.inl ⟨f, hf⟩, ?_⟩
    exact abs_pos.mp ((mul_pos hη (norm_pos_iff.mpr hy)).trans_le hb)
  obtain ⟨q₀, hqd, hqz, hqsq, hqb⟩ :=
    exists_spectral_factor_of_affine_family a b W η n hη hW hu hl hb
  obtain ⟨q, hqd', hqz', hnorm, hq0, hsym⟩ := normalize_spectral_factor q₀ hqz
  let m : ℝ := Fintype.card (ι ⊕ ι)
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast Fintype.card_pos
  have hm' : m = 2 * (s.card : ℝ) := by simp [m, ι, Fintype.card_sum, two_mul]
  have hmle : m ≤ (10 * (n : ℝ)) ^ 2 := by
    rw [hd] at hsc
    have he : 1 + 2 / ε = 1 + 4 * (n : ℝ) := by simp [ε, div_eq_mul_inv]; ring
    rw [he] at hsc
    have hsquare : (1 + 4 * (n : ℝ)) ^ 2 ≤ (5 * (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [hm']
    nlinarith only [hsc, hsquare, sq_nonneg (n : ℝ)]
  have hmsqrt : Real.sqrt m ≤ 10 * (n : ℝ) := by
    rw [← Real.sqrt_sq (show 0 ≤ 10 * (n : ℝ) by positivity)]
    exact Real.sqrt_le_sqrt hmle
  have hηpow : (1/2 : ℝ) ≤ η ^ n := by
    have hh := one_add_mul_le_pow (a := -ε) (by linarith) n
    have he : (n : ℝ) * ε = 1/2 := by dsimp [ε]; field_simp
    rw [mul_neg, he] at hh
    simpa only [show (1 : ℝ) + -(1/2) = 1/2 by norm_num, ← sub_eq_add_neg] using hh
  have hdcoef : (20 * (n : ℝ))⁻¹ ≤ η ^ n / Real.sqrt m := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hm), inv_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith only [hmsqrt, mul_le_mul_of_nonneg_right hηpow (show 0 ≤ 20 * (n : ℝ) by positivity)]
  refine ⟨q, 20 * (n : ℝ), hqd'.trans hqd, by linarith, le_rfl, hqz', ?_, ?_, ?_⟩
  · intro t
    rw [hnorm]
    exact ⟨(mul_le_mul_of_nonneg_right hdcoef (pow_nonneg (hW t).le _)).trans (hqb t).1,
      (hqb t).2⟩
  · intro he
    refine ⟨hq0, hsym ?_⟩
    intro t
    have hsq : ‖q₀.eval ((-t : ℝ) : ℂ)‖ ^ 2 = ‖q₀.eval (t : ℂ)‖ ^ 2 := by
      rw [hqsq, hqsq, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [a, b, Sum.elim_inl, Sum.elim_inr, if_pos (show Sym from he),
        mul_neg, neg_mul, neg_neg]
      rw [add_comm]
    exact (le_of_sq_le_sq hsq.le (norm_nonneg _)).antisymm
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  · intro u v hv
    exact FHKL.Completion.polynomial_log_eq_poisson_of_upperHalfPlane_zeroFree q u v hv hqz'

/-- Specialization to (t\mapsto N(1,s+t)) in any real coordinate basis. -/
theorem uniform_coordinate_planar_spectral_factor
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : Basis (Fin 2) ℝ E) (s : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (q : ℂ[X]) (B : ℝ), q.natDegree = n ∧ 1 ≤ B ∧ B ≤ 20 * (n : ℝ) ∧
      (∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0) ∧
      (∀ t : ℝ, B⁻¹ * ‖e 0 + (s + t) • e 1‖ ^ n ≤ ‖q.eval (t : ℂ)‖ ∧
        ‖q.eval (t : ℂ)‖ ≤ ‖e 0 + (s + t) • e 1‖ ^ n) ∧
      ((∀ t : ℝ, ‖e 0 + (s - t) • e 1‖ = ‖e 0 + (s + t) • e 1‖) →
        (0 < (q.eval 0).re ∧ (q.eval 0).im = 0) ∧
        ∀ z : ℂ, q.eval (-conj z) = conj (q.eval z)) ∧
      (∀ u v : ℝ, 0 < v →
        MeasureTheory.Integrable (fun t : ℝ =>
          FHKL.Completion.kernel u v t * Real.log ‖q.eval (t : ℂ)‖) ∧
        Real.log ‖q.eval (FHKL.Completion.upperPoint u v)‖ =
          (1 / Real.pi) * ∫ t : ℝ, FHKL.Completion.kernel u v t * Real.log ‖q.eval (t : ℂ)‖) := by
  have hdim : finrank ℝ E = 2 := by simpa using (Module.finrank_eq_card_basis e)
  have hne : e 1 ≠ 0 := e.ne_zero 1
  have hall (t : ℝ) : e 0 + s • e 1 + t • e 1 ≠ 0 := by
    intro h
    have h₀ := congrArg (fun z => e.repr z 0) h
    simp at h₀
  simpa only [add_smul, ← add_assoc, sub_eq_add_neg] using
    uniform_planar_spectral_factor hdim (e 0 + s • e 1) (e 1) hne hall n hn

end FHKL.MarkovV091.Spectral
