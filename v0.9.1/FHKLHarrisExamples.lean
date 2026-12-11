import FHKLVectorMarkov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
open Set
open scoped ENNReal
noncomputable section
namespace FHKL.MarkovV091

theorem harrisLift_compact_continuous (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Nontrivial K] : HarrisLift C(K, ℝ) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne K
  have hdis : Disjoint ({a}:Set K) {b} := Set.disjoint_singleton.mpr hab
  obtain ⟨s,hs,ht,hv⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton hdis
  let x : C(K, ℝ) := 1
  let y : C(K, ℝ) := 1-(2:ℝ) • s
  have hsa : s a = 0 := hs (mem_singleton a)
  have hsb : s b = 1 := ht (mem_singleton b)
  refine harrisLift_of_max_evaluations (ContinuousMap.evalCLM ℝ a) (ContinuousMap.evalCLM ℝ b) x y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply (ContinuousMap.norm_le x (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    simp [x]
  · apply (ContinuousMap.norm_le y (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    change |1-2*s i| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hv i).2],by linarith [(hv i).1]⟩
  · rfl
  · rfl
  · change 1-2*s a = 1
    rw [hsa]; norm_num
  · change 1-2*s b = -1
    rw [hsb]; norm_num
  · intro z
    exact max_le (by simpa [Real.norm_eq_abs] using z.norm_coe_le_norm a)
      (by simpa [Real.norm_eq_abs] using z.norm_coe_le_norm b)

theorem harrisLift_finite_max (ι : Type*) [Fintype ι] [Nontrivial ι] :
    HarrisLift (ι → ℝ) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let x : ι → ℝ := fun _ => 1
  let y : ι → ℝ := fun i => if i = b then -1 else 1
  refine harrisLift_of_max_evaluations (ContinuousLinearMap.proj a) (ContinuousLinearMap.proj b)
    x y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (by simp [x])
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_
    intro i
    by_cases h : i = b <;> simp [y,h]
  · rfl
  · rfl
  · simp [y,hab]
  · simp [y]
  · intro z
    exact max_le (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z a)
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z b)

theorem harrisLift_finite_l1 (ι : Type*) [Fintype ι] [Nontrivial ι] :
    HarrisLift (PiLp 1 (fun _ : ι => ℝ)) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let x : PiLp 1 (fun _ : ι => ℝ) := WithLp.toLp 1 (Pi.single a (1:ℝ))
  let y : PiLp 1 (fun _ : ι => ℝ) := WithLp.toLp 1 (Pi.single b (1:ℝ))
  refine ⟨PiLp.proj 1 (fun _ : ι => ℝ) a,PiLp.proj 1 (fun _ : ι => ℝ) b,x,y,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [x,PiLp.norm_toLp_single]
  · simp [y,PiLp.norm_toLp_single]
  · simp [x]
  · simp [y,hab]
  · simp [x,hab.symm]
  · simp [y]
  · intro z
    have hNorm : ‖z‖ = ∑ i, |z i| := by
      rw [PiLp.norm_eq_sum (by norm_num : 0 < (1:ℝ≥0∞).toReal)]
      simp [Real.norm_eq_abs]
    rw [hNorm]
    change |z a| + |z b| ≤ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg (s := {a,b}) (t := Finset.univ)
      (f := fun i => |z i|) (Finset.subset_univ _) (fun i _ _ => abs_nonneg _)
    simpa [hab] using hs


private def lpEval {ι : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : ι) : lp (fun _ : ι => ℝ) p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => z i
      map_add' := by intro z w; rfl
      map_smul' := by intro c z; rfl } 1 (by
    intro z
    simpa only [one_mul] using lp.norm_apply_le_norm
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' z i)

theorem harrisLift_sequence_l1 (ι : Type*) [Nontrivial ι] : HarrisLift (lp (fun _ : ι => ℝ) 1) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let x : lp (fun _ : ι => ℝ) 1 := lp.single 1 a 1
  let y : lp (fun _ : ι => ℝ) 1 := lp.single 1 b 1
  refine ⟨lpEval 1 a,lpEval 1 b,x,y,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [x,lp.norm_single]
  · simp [y,lp.norm_single]
  · change x a = 1
    simp [x]
  · change y a = 0
    simp [y,hab]
  · change x b = 0
    simp [x,hab.symm]
  · change y b = 1
    simp [y]
  · intro z
    change |z a|+|z b| ≤ ‖z‖
    have h : HasSum (fun i : ι => |z i|) ‖z‖ := by
      simpa [Real.norm_eq_abs] using lp.hasSum_norm (by norm_num : 0 < (1:ℝ≥0∞).toReal) z
    have hh := h.summable.sum_le_tsum {a,b} (fun i _ => abs_nonneg (z i))
    rw [h.tsum_eq] at hh
    simpa [hab] using hh

theorem harrisLift_sequence_infty (ι : Type*) [Nontrivial ι] : HarrisLift (lp (fun _ : ι => ℝ) ∞) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let fa : lp (fun _ : ι => ℝ) ∞ := lp.single ∞ a 1
  let fb : lp (fun _ : ι => ℝ) ∞ := lp.single ∞ b 1
  let x := fa+fb
  let y := fa-fb
  have hfa (i : ι) : fa i = if i = a then 1 else 0 := by by_cases hi : i = a <;> simp [fa,hi]
  have hfb (i : ι) : fb i = if i = b then 1 else 0 := by by_cases hi : i = b <;> simp [fb,hi]
  refine harrisLift_of_max_evaluations (lpEval ∞ a) (lpEval ∞ b) x y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply (lp.isLUB_norm x).2
    rintro _ ⟨i,rfl⟩
    change ‖fa i+fb i‖ ≤ 1
    rw [hfa,hfb]
    by_cases h : i = a
    · subst i; simp [hab]
    · by_cases h' : i = b
      · subst i; simp [hab.symm]
      · simp [h,h']
  · apply (lp.isLUB_norm y).2
    rintro _ ⟨i,rfl⟩
    change ‖fa i-fb i‖ ≤ 1
    rw [hfa,hfb]
    by_cases h : i = a
    · subst i; simp [hab]
    · by_cases h' : i = b
      · subst i; simp [hab.symm]
      · simp [h,h']
  · change fa a+fb a = 1; simp [hfa,hfb,hab]
  · change fa b+fb b = 1; simp [hfa,hfb,hab.symm]
  · change fa a-fb a = 1; simp [hfa,hfb,hab]
  · change fa b-fb b = -1; simp [hfa,hfb,hab.symm]
  · intro z
    change max |z a| |z b| ≤ ‖z‖
    exact max_le (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero z a)
      (by simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero z b)


open scoped ZeroAtInfty in
private def c0Single {ι : Type*} [TopologicalSpace ι] [DiscreteTopology ι] (a : ι) :
    C₀(ι, ℝ) := by
  classical
  refine ⟨⟨fun i => if i = a then 1 else 0,continuous_of_discreteTopology⟩,?_⟩
  rw [Filter.cocompact_eq_cofinite]
  apply tendsto_const_nhds.congr'
  filter_upwards [(Set.finite_singleton a).compl_mem_cofinite] with i hi
  exact (if_neg hi).symm

open scoped ZeroAtInfty in
private def c0Eval {ι : Type*} [TopologicalSpace ι] (i : ι) : C₀(ι, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => z i
      map_add' := by intro z w; rfl
      map_smul' := by intro c z; rfl } 1 (by
    intro z
    simpa only [one_mul,ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using z.toBCF.norm_coe_le_norm i)

open scoped ZeroAtInfty in
theorem harrisLift_c0 (ι : Type*) [TopologicalSpace ι] [DiscreteTopology ι] [Nontrivial ι] :
    HarrisLift C₀(ι, ℝ) := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne ι
  let fa := c0Single a
  let fb := c0Single b
  let x := fa+fb
  let y := fa-fb
  have hfa (i : ι) : fa i = if i = a then 1 else 0 := rfl
  have hfb (i : ι) : fb i = if i = b then 1 else 0 := rfl
  refine harrisLift_of_max_evaluations (c0Eval a) (c0Eval b) x y ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    change ‖fa i+fb i‖ ≤ 1
    rw [hfa,hfb]
    by_cases h : i = a
    · subst i; simp [hab]
    · by_cases h' : i = b
      · subst i; simp [hab.symm]
      · simp [h,h']
  · rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    apply (BoundedContinuousFunction.norm_le (by norm_num : (0:ℝ) ≤ 1)).mpr
    intro i
    change ‖fa i-fb i‖ ≤ 1
    rw [hfa,hfb]
    by_cases h : i = a
    · subst i; simp [hab]
    · by_cases h' : i = b
      · subst i; simp [hab.symm]
      · simp [h,h']
  · change fa a+fb a = 1; simp [hfa,hfb,hab]
  · change fa b+fb b = 1; simp [hfa,hfb,hab.symm]
  · change fa a-fb a = 1; simp [hfa,hfb,hab]
  · change fa b-fb b = -1; simp [hfa,hfb,hab.symm]
  · intro z
    exact max_le (by simpa only [Real.norm_eq_abs,ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using z.toBCF.norm_coe_le_norm a)
      (by simpa only [Real.norm_eq_abs,ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using z.toBCF.norm_coe_le_norm b)


open MeasureTheory

private def integralEval {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α) :
    Lp ℝ 1 μ →L[ℝ] ℝ :=
  L1.integralCLM.comp (LpToLpRestrictCLM α ℝ ℝ μ 1 s)

private theorem integralEval_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Set α)
    (f : Lp ℝ 1 μ) : integralEval μ s f = ∫ t in s, f t ∂μ := by
  unfold integralEval
  rw [ContinuousLinearMap.comp_apply,← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (LpToLpRestrictCLM_coeFn ℝ s f)

theorem harrisLift_measure_l1 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t)
    (hs₀ : 0 < μ s) (ht₀ : 0 < μ t) (hsfin : μ s < ⊤) (htfin : μ t < ⊤) :
    HarrisLift (Lp ℝ 1 μ) := by
  let x : Lp ℝ 1 μ := indicatorConstLp 1 hs hsfin.ne (μ.real s)⁻¹
  let y : Lp ℝ 1 μ := indicatorConstLp 1 ht htfin.ne (μ.real t)⁻¹
  have hsp : 0 < μ.real s := ENNReal.toReal_pos hs₀.ne' hsfin.ne
  have htp : 0 < μ.real t := ENNReal.toReal_pos ht₀.ne' htfin.ne
  refine ⟨integralEval μ s,integralEval μ t,x,y,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold x
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Real.norm_eq_abs,abs_of_pos hsp,hsp.ne']
  · unfold y
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Real.norm_eq_abs,abs_of_pos htp,htp.ne']
  · unfold x
    rw [integralEval_apply,setIntegral_indicatorConstLp hs hs hsfin.ne,inter_self,smul_eq_mul]
    exact mul_inv_cancel₀ hsp.ne'
  · unfold y
    rw [integralEval_apply,setIntegral_indicatorConstLp hs ht htfin.ne,
      Set.disjoint_iff_inter_eq_empty.mp hst.symm,measureReal_empty,zero_smul]
  · unfold x
    rw [integralEval_apply,setIntegral_indicatorConstLp ht hs hsfin.ne,
      Set.disjoint_iff_inter_eq_empty.mp hst,measureReal_empty,zero_smul]
  · unfold y
    rw [integralEval_apply,setIntegral_indicatorConstLp ht ht htfin.ne,inter_self,smul_eq_mul]
    exact mul_inv_cancel₀ htp.ne'
  · intro z
    rw [integralEval_apply,integralEval_apply,← Real.norm_eq_abs,← Real.norm_eq_abs,L1.norm_eq_integral_norm]
    calc
      _ ≤ (∫ x in s, ‖z x‖ ∂μ)+(∫ x in t, ‖z x‖ ∂μ) :=
        add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
      _ = ∫ x in s ∪ t, ‖z x‖ ∂μ := (setIntegral_union hst ht
        (L1.integrable_coeFn z).norm.integrableOn (L1.integrable_coeFn z).norm.integrableOn).symm
      _ ≤ _ := setIntegral_le_integral (L1.integrable_coeFn z).norm
        (Filter.Eventually.of_forall fun _ => norm_nonneg _)


abbrev L1Plane := PiLp 1 (fun _ : Fin 2 => ℝ)

def harrisBasis (i : Fin 2) : L1Plane := WithLp.toLp 1 (Pi.single i 1)

theorem l1Plane_norm (z : L1Plane) : ‖z‖ = |z 0|+|z 1| := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1:ℝ≥0∞).toReal),Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

theorem harrisLift_iff_plane_map (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HarrisLift X ↔ ∃ (T : X →L[ℝ] L1Plane) (x y : X), ‖T‖ ≤ 1 ∧
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ T x = harrisBasis 0 ∧ T y = harrisBasis 1 := by
  constructor
  · rintro ⟨u,v,x,y,hx,hy,hux,huy,hvx,hvy,h⟩
    let T : X →L[ℝ] L1Plane :=
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi (fun i : Fin 2 => if i = 0 then u else v))
    have hT (z : X) (i : Fin 2) : (T z) i = (if i = 0 then u else v) z := rfl
    have hT0 (z : X) : (T z) 0 = u z := by rw [hT,if_pos rfl]
    have hT1 (z : X) : (T z) 1 = v z := by rw [hT,if_neg (show (1:Fin 2) ≠ 0 by decide)]
    refine ⟨T,x,y,T.opNorm_le_bound zero_le_one (fun z => ?_),hx,hy,?_,?_⟩
    · rw [one_mul,l1Plane_norm,hT0,hT1]
      exact h z
    · ext i
      fin_cases i
      · simp [hT0,hux,harrisBasis]
      · simp [hT1,hvx,harrisBasis]
    · ext i
      fin_cases i
      · simp [hT0,huy,harrisBasis]
      · simp [hT1,hvy,harrisBasis]
  · rintro ⟨T,x,y,hT,hx,hy,hTx,hTy⟩
    let u := (PiLp.proj 1 (fun _ : Fin 2 => ℝ) 0).comp T
    let v := (PiLp.proj 1 (fun _ : Fin 2 => ℝ) 1).comp T
    refine ⟨u,v,x,y,hx,hy,?_,?_,?_,?_,?_⟩
    · change (T x) 0 = 1; simp [hTx,harrisBasis]
    · change (T y) 0 = 0; simp [hTy,harrisBasis]
    · change (T x) 1 = 0; simp [hTx,harrisBasis]
    · change (T y) 1 = 1; simp [hTy,harrisBasis]
    · intro z
      change |(T z) 0|+|(T z) 1| ≤ ‖z‖
      rw [← l1Plane_norm]
      have hz : ‖T‖*‖z‖ ≤ 1*‖z‖ := mul_le_mul_of_nonneg_right hT (norm_nonneg z)
      simpa only [one_mul] using (T.le_opNorm z).trans hz

theorem paper_harris_reduction (X Y : Type*) [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℝ X] [NormedSpace ℝ Y] (d k : ℕ) :
    vectorMarkov X Y d k ≤ FHKL.MOrder d k ∧
    (∀ [Nontrivial Y] (T : X →L[ℝ] L1Plane) (x y : X), ‖T‖ ≤ 1 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      T x = harrisBasis 0 → T y = harrisBasis 1 → vectorMarkov X Y d k = FHKL.MOrder d k) := by
  refine ⟨harris_vector_bound d k,?_⟩
  intro _ T x y hT hx hy hTx hTy
  exact harris_vector_equality ((harrisLift_iff_plane_map X).mpr ⟨T,x,y,hT,hx,hy,hTx,hTy⟩) d k

end FHKL.MarkovV091
