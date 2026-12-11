import FHKLHarrisLift
import FHKLPlanarNormBounds
import FHKLGeneralWeighted

open Module Filter Polynomial
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral
open FHKL.NormMarkov FHKL.MarkovV091.Harris

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The supremum of ordinary directional derivatives of unit-ball-bounded
real homogeneous polynomials at the two distinguished vectors. -/
def homogeneousDirectional (x y : E) (d k : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ A : Form E d,
    (∀ z : E, ‖z‖ ≤ 1 → |diagonal A z| ≤ 1) ∧ a = |directional k A x y|}

theorem planar_slice_ne_zero (e : Basis (Fin 2) ℝ E) (t : ℝ) :
    e 0 + t • e 1 ≠ 0 := by
  intro h
  have h₀ := congrArg (fun z => e.repr z 0) h
  simp [Basis.repr_self] at h₀

/-- Exact equality of the two admissible derivative-value sets, hence also
of their suprema, over every norm on a real plane. No symmetry is needed. -/
theorem homogeneousDirectional_eq_jet
    [FiniteDimensional ℝ E] (e : Basis (Fin 2) ℝ E) (d k : ℕ) :
    homogeneousDirectional (e 0) (e 1) d k =
      FHKL.MarkovV091.Weighted.jet (fun t => Real.log ‖e 0 + t • e 1‖) 0 d k := by
  have hW (t : ℝ) : 0 < ‖e 0 + t • e 1‖ :=
    norm_pos_iff.mpr (planar_slice_ne_zero e t)
  let u : E →L[ℝ] ℝ := (e.coord 0).toContinuousLinearMap
  let v : E →L[ℝ] ℝ := (e.coord 1).toContinuousLinearMap
  have hu0 : u (e 0) = 1 := by simp [u]
  have hu1 : u (e 1) = 0 := by simp [u]
  have hv0 : v (e 0) = 0 := by simp [v]
  have hv1 : v (e 1) = 1 := by simp [v]
  have hcoord (z : E) : u z • e 0 + v z • e 1 = z := by
    simpa only [u, v, LinearMap.coe_toContinuousLinearMap', Basis.coord_apply, Fin.sum_univ_two] using e.sum_repr z
  unfold homogeneousDirectional FHKL.MarkovV091.Weighted.jet
  congr 1
  ext a
  change (∃ A : Form E d, (∀ z : E, ‖z‖ ≤ 1 → |diagonal A z| ≤ 1) ∧
    a = |directional k A (e 0) (e 1)|) ↔ _
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨slicePoly A (e 0) (e 1), ⟨slicePoly_degree A _ _, ?_⟩, ?_⟩
    · intro t
      simp only [Real.exp_nat_mul, Real.exp_log (hW t), slicePoly_eval]
      exact (admissible_iff_unitBall A).mpr hA _
    · exact congrArg abs (directional_eq_eval A _ _ k)
  · rintro ⟨p, hp, rfl⟩
    let A := scalarLift d p u v
    have hb (z : E) (hz : u z ≠ 0) : |diagonal A z| ≤ ‖z‖^d := by
      have h := hp.2 (v z / u z)
      change |p.eval (v z / u z)| ≤
        Real.exp ((d : ℝ)*Real.log ‖e 0 + (v z / u z) • e 1‖) at h
      rw [Real.exp_nat_mul, Real.exp_log (hW _)] at h
      have he : u z • (e 0 + (v z / u z) • e 1) = z := by
        rw [smul_add, smul_smul, show u z * (v z / u z) = v z by field_simp, hcoord]
      rw [show A = scalarLift d p u v from rfl, scalarLift_diag_div u v z hp.1 hz,
        abs_mul, abs_pow]
      calc
        _ ≤ |u z|^d * ‖e 0 + (v z/u z) • e 1‖^d :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = ‖z‖^d := by rw [← mul_pow, ← Real.norm_eq_abs, ← norm_smul, he]
    have ha : admissible A := by
      intro z
      by_cases hz : u z = 0
      · have hdiag : Continuous (diagonal A) :=
          A.cont.comp (continuous_pi fun _ => continuous_id)
        have ht : Tendsto (fun t : ℝ => z + t • e 0) (𝓝[Set.Ioi 0] 0) (𝓝 z) := by
          simpa using ((continuous_const.add (continuous_id.smul continuous_const)) :
            Continuous (fun t : ℝ => z + t • e 0)).continuousAt.tendsto.mono_left
              (nhdsWithin_le_nhds : 𝓝[Set.Ioi 0] (0 : ℝ) ≤ 𝓝 0)
        apply le_of_tendsto_of_tendsto (hdiag.continuousAt.tendsto.comp ht).abs (ht.norm.pow d)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hpos : 0 < t := ht
        exact hb _ (by simpa [hz, hu0] using hpos.ne')
      · exact hb z hz
    refine ⟨A, (admissible_iff_unitBall A).mp ha, ?_⟩
    have he : (fun t : ℝ => diagonal A (e 0 + t • e 1)) = fun t : ℝ => p.eval t := by
      funext t
      rw [show A = scalarLift d p u v from rfl, scalarLift_diag_div u v _ hp.1
        (by simp [hu0, hu1])]
      simp [hu0, hu1, hv0, hv1]
    rw [directional, he, iteratedDeriv_eval_eq]

end FHKL.MarkovV091.Spectral
