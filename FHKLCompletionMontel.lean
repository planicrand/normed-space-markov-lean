import FHKLAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.UniformSpace.Ascoli

open Filter
open scoped Topology BigOperators
noncomputable section
namespace FHKL.Completion

theorem normal_family_proved : NormalFamily := by
  classical
  intro f σ hf henv
  have hbounded (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n z, ‖z‖ ≤ R → ‖f n z‖ ≤ C := by
    obtain ⟨N, hN⟩ := henv R hR 1 zero_lt_one
    have hb (n : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ z : ℂ, ‖z‖ ≤ R → ‖f n z‖ ≤ b := by
      obtain ⟨b,hb⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image
        ((continuous_norm.comp (hf n).continuous).continuousOn)
      exact ⟨max 0 b,le_max_left _ _,fun z hz =>
        (hb ⟨z, by simpa [Metric.mem_closedBall,dist_zero_right] using hz,rfl⟩).trans (le_max_right _ _)⟩
    choose b hb0 hb using hb
    let C := (∑ n ∈ Finset.range N, b n) + Real.exp (|σ| * R+1)
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_nonneg (fun n _ => hb0 n)
    refine ⟨C, by dsimp [C]; positivity, ?_⟩
    intro n z hz
    by_cases hn : N ≤ n
    · apply (hN n hn z hz).trans
      have hs : σ * |z.im| ≤ |σ| * R :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm z).trans hz) (abs_nonneg _))
      exact (Real.exp_le_exp.2 (add_le_add_right hs _)).trans (by dsimp [C]; linarith only [hsum])
    · have hn' : n ∈ Finset.range N := Finset.mem_range.2 (lt_of_not_ge hn)
      exact (hb n z hz).trans ((Finset.single_le_sum (f := b) (fun m _ => hb0 m) hn').trans
        (by dsimp [C]; linarith only [Real.exp_pos (|σ| * R+1)]))
  have heq : Equicontinuous f := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨C,hC,hbound⟩ := hbounded (‖x‖+2) (by positivity)
    let D : ℝ := C+1
    have hD : 0 < D := by dsimp [D]; linarith
    let S := Metric.closedBall x 1
    have hder (n : ℕ) (y : ℂ) (hy : y ∈ S) : ‖deriv (f n) y‖ ≤ C := by
      have hC' (z : ℂ) (hz : z ∈ Metric.sphere y 1) : ‖f n z‖ ≤ C := by
        apply hbound
        have hzy : ‖z-y‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hyx : ‖y-x‖ ≤ 1 := by simpa [S, Metric.mem_closedBall,dist_eq_norm] using hy
        calc
          ‖z‖ = ‖(z-y)+(y-x)+x‖ := by congr 1; abel
          _ ≤ (‖z-y‖+‖y-x‖)+‖x‖ :=
            (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
          _ ≤ _ := by linarith
      simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        zero_lt_one (hf n).diffContOnCl hC'
    refine ⟨min 1 (ε/D), lt_min zero_lt_one (div_pos hε hD), ?_⟩
    intro y hy n
    have hy₁ : y ∈ S := (hy.trans_le (min_le_left _ _)).le
    have hx₁ : x ∈ S := Metric.mem_closedBall_self zero_le_one
    have hL := (convex_closedBall x (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hf n y)) (fun y hy => by rw [← norm_deriv_eq_norm_fderiv]; exact hder n y hy)
      hx₁ hy₁
    rw [dist_comm, dist_eq_norm]
    apply hL.trans_lt
    have hδ : ‖y-x‖ < ε/D := by
      simpa [dist_eq_norm] using hy.trans_le (min_le_right _ _)
    have hl := (lt_div_iff₀ hD).1 hδ
    exact (mul_le_mul_of_nonneg_right (show C ≤ D by dsimp [D]; linarith) (norm_nonneg _)).trans_lt
      (by rwa [mul_comm] at hl)
  let maps : ℕ → C(ℂ,ℂ) := fun n => ⟨f n,(hf n).continuous⟩
  letI : T2Space (UniformOnFun ℂ ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_sUnion.mpr ⟨{x},isCompact_singleton,Set.mem_singleton x⟩)
  have hcompact : IsCompact (closure (Set.range maps)) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set ℂ | IsCompact K}) (F := fun (g : C(ℂ,ℂ)) => (g : ℂ → ℂ))
      (fun _ h => h) ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _
      have hr : Equicontinuous (fun (g : Set.range maps) => (g.1 : ℂ → ℂ)) := by
        rw [equicontinuous_iff_range] at heq ⊢
        have he : Set.range (fun (g : Set.range maps) => (g.1 : ℂ → ℂ)) = Set.range f := by
          ext g
          constructor
          · rintro ⟨⟨v, n, rfl⟩, rfl⟩
            exact ⟨n,rfl⟩
          · rintro ⟨n,rfl⟩
            exact ⟨⟨maps n,Set.mem_range_self n⟩,rfl⟩
        rwa [he]
      exact hr.equicontinuousOn K
    · intro K _ x _
      obtain ⟨C, _, hC⟩ := hbounded (‖x‖+1) (by positivity)
      refine ⟨Metric.closedBall 0 C,isCompact_closedBall _ _,?_⟩
      rintro g ⟨n,rfl⟩
      simpa [maps, Metric.mem_closedBall, dist_zero_right] using
        hC n x (le_add_of_nonneg_right zero_le_one)
  obtain ⟨F,_,φ,hφ,ht⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  have hlocal : TendstoLocallyUniformlyOn (fun n => f (φ n)) F atTop Set.univ :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 ht).tendstoLocallyUniformlyOn
  have hdiff : Differentiable ℂ F :=
    differentiableOn_univ.mp (hlocal.differentiableOn
      (Eventually.of_forall (fun n => (hf (φ n)).differentiableOn)) isOpen_univ)
  refine ⟨φ,F,hφ,hdiff,?_ ,?_⟩
  · intro R hR ε hε
    have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hlocal
      (Metric.closedBall (0:ℂ) R) (Set.subset_univ _) (isCompact_closedBall _ _)
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hU) ε hε)
    refine ⟨N,fun n hn z hz => ?_⟩
    have h := hN n hn z (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)
    rw [dist_comm, dist_eq_norm] at h
    exact h
  · intro w
    have hwlim : Tendsto (fun n => ‖f (φ n) w‖) atTop (𝓝 ‖F w‖) :=
      (hlocal.tendsto_at (Set.mem_univ w)).norm
    have hδ (δ : ℝ) (hδ0 : 0 < δ) : ‖F w‖ ≤ Real.exp (σ*|w.im| + δ) := by
      obtain ⟨N,hN⟩ := henv (‖w‖+1) (by positivity) δ hδ0
      apply le_of_tendsto hwlim
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
      exact hN (φ n) hn w (by linarith)
    have hexp : Tendsto (fun δ : ℝ => Real.exp (σ*|w.im| + δ)) (𝓝[>] 0)
        (𝓝 (Real.exp (σ*|w.im|))) := by
      have hcon : Continuous (fun δ : ℝ => Real.exp (σ*|w.im| + δ)) := by fun_prop
      simpa using (hcon.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto _ (𝓝[>] (0:ℝ)) _)
    exact ge_of_tendsto hexp (eventually_mem_nhdsWithin.mono hδ)

end FHKL.Completion
