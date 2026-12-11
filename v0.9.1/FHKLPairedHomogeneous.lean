import FHKLPairedScalar
import FHKLPlanarHomogeneous

open Module Filter Polynomial
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Paired
open FHKL.NormMarkov FHKL.MarkovV091.Harris FHKL.MarkovV091.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The paired derivative data use one and the same polynomial on both sides. -/
def pairedHomogeneous (e : Basis (Fin 2) ℝ E) (s : ℝ) (d j : ℕ) : ℝ :=
  sSup {a : ℝ | ∃ A : Form E d,
    (∀ z : E, ‖z‖ ≤ 1 → |diagonal A z| ≤ 1) ∧
    a = |((slicePoly A (e 0+s • e 1) (e 1)) *
      reflect (slicePoly A (e 0+s • e 1) (e 1))).coeff (2*j)|}

/-- Every admissible affine slice is realized by a single real homogeneous
polynomial, including the growth condition on the missing coordinate axis. -/
theorem affine_slice_realized (e : Basis (Fin 2) ℝ E) (s : ℝ)
    {d : ℕ} {p : ℝ[X]} (hp : sliceAdmissible (fun t => ‖e 0+(s+t) • e 1‖) d p) :
    ∃ A : Form E d, admissible A ∧ slicePoly A (e 0+s • e 1) (e 1) = p := by
  let x := e 0+s • e 1
  let y := e 1
  let u : E →L[ℝ] ℝ := (e.coord 0).toContinuousLinearMap
  let v : E →L[ℝ] ℝ := (e.coord 1).toContinuousLinearMap - s • u
  have hu0 : u x = 1 := by simp [u,x]
  have hu1 : u y = 0 := by simp [u,y]
  have hv0 : v x = 0 := by simp [v,x,u]
  have hv1 : v y = 1 := by simp [v,y,u]
  have hcoord (z : E) : u z • x + v z • y = z := by
    have he : (e.repr z 0) • e 0 + (e.repr z 1) • e 1 = z := by
      simpa only [Fin.sum_univ_two] using e.sum_repr z
    change (e.coord 0 z) • (e 0+s • e 1) +
      (e.coord 1 z - s * e.coord 0 z) • e 1 = z
    calc
      _ = (e.repr z 0) • e 0 + (e.repr z 1) • e 1 := by
        rw [smul_add,smul_smul,sub_smul,Basis.coord_apply,Basis.coord_apply,
          mul_comm (e.repr z 0) s]
        abel
      _ = z := he
  let A := scalarLift d p u v
  have hb (z : E) (hz : u z ≠ 0) : |diagonal A z| ≤ ‖z‖^d := by
    have hh := hp.2 (v z / u z)
    change |p.eval (v z/u z)| ≤ ‖e 0+(s+v z/u z) • e 1‖^d at hh
    rw [add_smul, ← add_assoc] at hh
    have he : u z • (x + (v z / u z) • y) = z := by
      rw [smul_add,smul_smul,show u z * (v z/u z) = v z by field_simp,hcoord]
    rw [show A = scalarLift d p u v from rfl,scalarLift_diag_div u v z hp.1 hz,abs_mul,abs_pow]
    calc
      _ ≤ |u z|^d * ‖x+(v z/u z) • y‖^d :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = ‖z‖^d := by rw [← mul_pow,← Real.norm_eq_abs,← norm_smul,he]
  refine ⟨A,?_,?_⟩
  · intro z
    by_cases hz : u z = 0
    · have hdiag : Continuous (diagonal A) := A.cont.comp (continuous_pi fun _ => continuous_id)
      have ht : Tendsto (fun t : ℝ => z+t • x) (𝓝[Set.Ioi 0] 0) (𝓝 z) := by
        simpa using ((continuous_const.add (continuous_id.smul continuous_const)) :
          Continuous (fun t : ℝ => z+t • x)).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[Set.Ioi 0] (0:ℝ) ≤ 𝓝 0)
      apply le_of_tendsto_of_tendsto (hdiag.continuousAt.tendsto.comp ht).abs (ht.norm.pow d)
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : 0 < t := ht
      exact hb _ (by simpa [hz,hu0] using hpos.ne')
    · exact hb z hz
  · apply Polynomial.funext
    intro t
    change (slicePoly A x y).eval t = _
    rw [slicePoly_eval, show A = scalarLift d p u v from rfl,
      scalarLift_diag_div u v _ hp.1 (by simp [hu0,hu1])]
    simp [hu0,hu1,hv0,hv1]

theorem pairedHomogeneous_eq_scalar (e : Basis (Fin 2) ℝ E) (s : ℝ) (d j : ℕ) :
    pairedHomogeneous e s d j = pairedScalar (fun t => ‖e 0+(s+t) • e 1‖) d j := by
  unfold pairedHomogeneous pairedScalar pairValues
  congr 1
  ext z
  constructor
  · rintro ⟨A,hA,rfl⟩
    refine ⟨_,⟨slicePoly_degree A _ _,?_⟩,rfl⟩
    intro t
    rw [slicePoly_eval]
    change _ ≤ ‖e 0+(s+t) • e 1‖^d
    rw [add_smul,← add_assoc]
    exact (admissible_iff_unitBall A).mpr hA _
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨A,hA,h⟩ := affine_slice_realized e s hp
    exact ⟨A,(admissible_iff_unitBall A).mp hA,by rw [h]⟩

end FHKL.MarkovV091.Paired
