import FHKLNormUpper
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform smoothness and the finite-dimensional norming-face formula. -/
open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace FHKL.NormMarkov
open NormGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Uniform smoothness in terms of the modulus on the unit sphere. -/
def UniformSmooth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  Tendsto (fun t : ℝ => modulus X t / t) (𝓝[>] 0) (𝓝 0)

theorem uniformSmooth_iff_initialSlope_zero (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    UniformSmooth X ↔ initialSlope X = 0 := by
  constructor
  · intro h
    exact tendsto_nhds_unique (modulus_ratio_tendsto X) h
  · intro h
    simpa only [UniformSmooth,h] using modulus_ratio_tendsto X

theorem markov_vanishes_iff_uniformSmooth (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) (hk : 0 < k) :
    Tendsto (fun d : ℕ => markovConstant X d k / (scale d)^k) atTop (𝓝 0) ↔
      UniformSmooth X := by
  have h := markov_asymptotic X k hk
  constructor
  · intro h0
    apply (uniformSmooth_iff_initialSlope_zero X).2
    exact (target_eq_zero_iff X hk).1 (tendsto_nhds_unique h h0)
  · intro hs
    have hz := (target_eq_zero_iff X hk).2 ((uniformSmooth_iff_initialSlope_zero X).1 hs)
    change Tendsto _ _ (𝓝 (target X k)) at h
    rwa [hz] at h

/-- The largest norming-face diameter, tested against unit directions.
The order of the two functionals is free, so this supremum agrees with the
one using absolute values. -/
def faceWidth (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ := width X 0

theorem faceWidth_le_twice_initialSlope (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    faceWidth X ≤ 2*initialSlope X := by
  unfold faceWidth width
  apply csSup_le (Set.insert_nonempty _ _)
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · have := initialSlope_nonneg X; positivity
  obtain ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩ := hu
  have hf' : Norms f x := by simpa using hf
  have hg' : Norms g x := by simpa using hg
  have h : ∀ t > 0, f y-g y ≤ 2*(modulus X t/t) := by
    intro t ht
    have h₁ := (le_abs_self (f (x+t • y))).trans (abs_apply_le f hf'.1 (x+t • y))
    have h₂ := (le_abs_self (g (x-t • y))).trans (abs_apply_le g hg'.1 (x-t • y))
    rw [map_add, map_smul, smul_eq_mul,hf'.2,hx] at h₁
    rw [map_sub, map_smul, smul_eq_mul,hg'.2,hx] at h₂
    have hmod : symmetricIncrement x y t ≤ modulus X t := by
      let S := insert 0 {u : ℝ | ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ u = symmetricIncrement x y t}
      change symmetricIncrement x y t ≤ sSup S
      have hmem : symmetricIncrement x y t ∈ S :=
        Set.mem_insert_of_mem _ (by exact ⟨x,y,hx,hy,rfl⟩)
      apply le_csSup _ hmem
      use t
      intro v hv
      rcases Set.mem_insert_iff.mp hv with rfl | hv
      · exact ht.le
      · obtain ⟨x',y',hx',hy',rfl⟩ := hv
        exact symmetricIncrement_le hx' hy' ht.le
    unfold symmetricIncrement at hmod
    rw [← mul_div_assoc,le_div_iff₀ ht]
    linarith
  have hδ : Tendsto liftDelta atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨liftDelta_lim,Eventually.of_forall liftDelta_pos⟩
  exact ge_of_tendsto (((modulus_ratio_tendsto X).comp hδ).const_mul 2)
    (Eventually.of_forall fun d => h _ (liftDelta_pos d))

/-- Compactness closes the graph of the norming-face problem at scale zero. -/
theorem faceWidth_eq_twice_initialSlope (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    faceWidth X = 2*initialSlope X := by
  refine le_antisymm (faceWidth_le_twice_initialSlope X) ?_
  have hB : BddAbove (insert 0 {u : ℝ | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f x ∧ Norms g x ∧ u = f y-g y}) := by
    use 2
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · norm_num
    · obtain ⟨x,y,f,g,_,hy,hf,hg,rfl⟩ := hv
      have h₁ := (abs_le.mp (abs_apply_le f hf.1 y)).2
      have h₂ := (abs_le.mp (abs_apply_le g hg.1 y)).1
      linarith
  have hfW : faceWidth X =
      sSup (insert 0 {u : ℝ | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f x ∧ Norms g x ∧ u = f y-g y}) := by
    simp [faceWidth,width]
  have hn : 0 ≤ faceWidth X := by rw [hfW]; exact le_csSup hB (Set.mem_insert _ _)
  by_contra! hlt
  obtain ⟨c,hc,hc'⟩ := exists_between hlt
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 (width_sequence_lim (X := X))).1 c hc')
  have hd (n : ℕ) : ∃ (x y : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f (x+liftDelta (n+N) • y) ∧
      Norms g (x-liftDelta (n+N) • y) ∧ c < f y-g y :=
    exists_large_slope_gap (hn.trans hc.le) (hN _ (by omega))
  choose x y f g hp using hd
  let Z := X × X × (X →L[ℝ] ℝ) × (X →L[ℝ] ℝ)
  let z (n : ℕ) : Z := (x n,y n,f n,g n)
  have hcompact : IsCompact (Metric.closedBall (0:Z) 1) := isCompact_closedBall _ _
  have hmem (n : ℕ) : z n ∈ Metric.closedBall (0:Z) 1 := by
    obtain ⟨hx,hy,hf,hg,_⟩ := hp n
    change dist ((x n,y n,f n,g n) : Z) 0 ≤ 1
    rw [dist_zero_right]
    change ‖((x n,y n,f n,g n) : X × X × (X →L[ℝ] ℝ) × (X →L[ℝ] ℝ))‖ ≤ 1
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,hx,hy]
    exact max_le le_rfl (max_le le_rfl (max_le hf.1 hg.1))
  obtain ⟨⟨x₀,y₀,f₀,g₀⟩,_,φ,hφ,hlim⟩ := hcompact.tendsto_subseq hmem
  have hx : Tendsto (x ∘ φ) atTop (𝓝 x₀) := continuous_fst.continuousAt.tendsto.comp hlim
  have hy : Tendsto (y ∘ φ) atTop (𝓝 y₀) := continuous_snd.fst.continuousAt.tendsto.comp hlim
  have hf : Tendsto (f ∘ φ) atTop (𝓝 f₀) := continuous_snd.snd.fst.continuousAt.tendsto.comp hlim
  have hg : Tendsto (g ∘ φ) atTop (𝓝 g₀) := continuous_snd.snd.snd.continuousAt.tendsto.comp hlim
  have hδ : Tendsto (fun n => liftDelta (φ n+N)) atTop (𝓝 0) :=
    liftDelta_lim.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have hplus : Tendsto (fun n => x (φ n)+liftDelta (φ n+N) • y (φ n)) atTop (𝓝 x₀) := by
    simpa using hx.add (hδ.smul hy)
  have hminus : Tendsto (fun n => x (φ n)-liftDelta (φ n+N) • y (φ n)) atTop (𝓝 x₀) := by
    simpa using hx.sub (hδ.smul hy)
  have h_eval {F : ℕ → X →L[ℝ] ℝ} {v : ℕ → X} {a : X →L[ℝ] ℝ} {b : X}
      (hF : Tendsto F atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) :
      Tendsto (fun n => F n (v n)) atTop (𝓝 (a b)) :=
    (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hF.prodMk_nhds hv)
  have hx₀ : ‖x₀‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hx.norm tendsto_const_nhds
      (Eventually.of_forall fun n => (hp (φ n)).1)
  have hy₀ : ‖y₀‖ = 1 :=
    tendsto_nhds_unique_of_eventuallyEq hy.norm tendsto_const_nhds
      (Eventually.of_forall fun n => (hp (φ n)).2.1)
  have hf₀ : Norms f₀ x₀ := ⟨le_of_tendsto hf.norm (Eventually.of_forall fun n => (hp (φ n)).2.2.1.1),
    tendsto_nhds_unique_of_eventuallyEq (h_eval hf hplus) hplus.norm
      (Eventually.of_forall fun n => (hp (φ n)).2.2.1.2)⟩
  have hg₀ : Norms g₀ x₀ := ⟨le_of_tendsto hg.norm (Eventually.of_forall fun n => (hp (φ n)).2.2.2.1.1),
    tendsto_nhds_unique_of_eventuallyEq (h_eval hg hminus) hminus.norm
      (Eventually.of_forall fun n => (hp (φ n)).2.2.2.1.2)⟩
  have hge : c ≤ f₀ y₀-g₀ y₀ := ge_of_tendsto ((h_eval hf hy).sub (h_eval hg hy))
    (Eventually.of_forall fun n => (hp (φ n)).2.2.2.2.le)
  have hle : f₀ y₀-g₀ y₀ ≤ faceWidth X := by
    rw [hfW]
    apply le_csSup hB
    exact Set.mem_insert_of_mem _ ⟨x₀,y₀,f₀,g₀,hx₀,hy₀,hf₀,hg₀,rfl⟩
  exact (not_le.mpr hc) (hge.trans hle)

/-- Supremum of the actual operator-norm diameters of all norming faces. -/
def faceDiameter (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sSup (insert 0 {v | ∃ (x : X) (f g : X →L[ℝ] ℝ),
    ‖x‖ = 1 ∧ Norms f x ∧ Norms g x ∧ v = ‖f-g‖})

theorem faceWidth_eq_faceDiameter (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    faceWidth X = faceDiameter X := by
  let W := insert 0 {v : ℝ | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f x ∧ Norms g x ∧ v = f y-g y}
  let D := insert 0 {v : ℝ | ∃ (x : X) (f g : X →L[ℝ] ℝ),
    ‖x‖ = 1 ∧ Norms f x ∧ Norms g x ∧ v = ‖f-g‖}
  have hW : faceWidth X = sSup W := by simp [faceWidth,width,W]
  change faceWidth X = sSup D
  rw [hW]
  have hDreal (x : X) (f g : X →L[ℝ] ℝ) (hx : ‖x‖ = 1)
      (hf : Norms f x) (hg : Norms g x) : ‖f-g‖ ∈ D :=
    Set.mem_insert_of_mem _ (by exact ⟨x,f,g,hx,hf,hg,rfl⟩)
  have hB : BddAbove D := by
    use 2
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · norm_num
    obtain ⟨x,f,g,_,hf,hg,rfl⟩ := hv
    exact (norm_sub_le f g).trans (by linarith [hf.1,hg.1])
  have hD0 : 0 ≤ sSup D := le_csSup hB (mem_insert _ _)
  have hop (f g : X →L[ℝ] ℝ) (y : X) (hy : ‖y‖ = 1) :
      f y-g y ≤ ‖f-g‖ := by
    have hh := (f-g).le_opNorm y
    rw [hy, mul_one] at hh
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hh)
  have hWb : BddAbove W := by
    use 2
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · norm_num
    obtain ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩ := hv
    exact (hop f g y hy).trans ((norm_sub_le f g).trans (by linarith [hf.1,hg.1]))
  have hW0 : 0 ≤ sSup W := le_csSup hWb (mem_insert _ _)
  have hw (x y : X) (f g : X →L[ℝ] ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
      (hf : Norms f x) (hg : Norms g x) : f y-g y ≤ sSup W :=
    le_csSup hWb (Set.mem_insert_of_mem _ (by exact ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩))
  apply le_antisymm
  · apply csSup_le (Set.insert_nonempty _ _)
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact hD0
    obtain ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩ := hv
    exact (hop f g y hy).trans (le_csSup hB (hDreal x f g hx hf hg))
  · apply csSup_le (Set.insert_nonempty _ _)
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl | hv
    · exact hW0
    obtain ⟨x,f,g,hx,hf,hg,rfl⟩ := hv
    apply (f-g).opNorm_le_bound hW0
    intro y
    by_cases h0 : y = 0
    · simp [h0]
    let r := ‖y‖
    let u := r⁻¹ • y
    have hr : 0 < r := norm_pos_iff.mpr h0
    have hu : ‖u‖ = 1 := by
      change ‖r⁻¹ • y‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact inv_mul_cancel₀ hr.ne'
    have hxy : r • u = y := by simp [u, smul_smul, hr.ne']
    have h : |f u-g u| ≤ sSup W := abs_le.2 ⟨by linarith [hw x u g f hx hu hg hf], hw x u f g hx hu hf hg⟩
    conv_lhs => rw [← hxy]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, Real.norm_eq_abs]
    simp only [ContinuousLinearMap.sub_apply]
    exact (mul_le_mul_of_nonneg_left h hr.le).trans_eq (mul_comm _ _)

theorem markov_asymptotic_finiteDimensional (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (k : ℕ) (hk : 0 < k) :
    Tendsto (fun d : ℕ => markovConstant X d k / (scale d)^k) atTop
      (𝓝 ((faceDiameter X/Real.pi)^k)) := by
  rw [← faceWidth_eq_faceDiameter, faceWidth_eq_twice_initialSlope]
  exact markov_asymptotic X k hk

end FHKL.NormMarkov
