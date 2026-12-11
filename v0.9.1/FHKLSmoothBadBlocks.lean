import FHKLBlockSmooth
import FHKLReflexiveTransport
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter Set Real FHKL FHKL.NormMarkov
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace FHKL.MarkovV091

theorem finite_lp_squared_slice_differentiable {ι : Type*} [Fintype ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p.toReal)
    (x y : PiLp p (fun _ : ι => ℝ)) :
    DifferentiableAt ℝ (fun t : ℝ => ‖x+t • y‖^2) 0 := by
  by_cases hx : x=0
  · subst x
    have he : (fun t : ℝ => ‖(0 : PiLp p (fun _ : ι => ℝ))+t • y‖^2) = fun t => t^2*‖y‖^2 := by
      funext t
      rw [zero_add,norm_smul,norm_eq_abs,mul_pow,sq_abs]
    rw [he]
    fun_prop
  · let P := p.toReal
    have hP := zero_lt_one.trans hp
    let S (t : ℝ) := ∑ i, |x i+t*y i|^P
    have hN (t : ℝ) : ‖x+t • y‖ = (S t)^(1/P) := by
      simpa only [S,Real.norm_eq_abs] using PiLp.norm_eq_sum hP (x+t • y)
    have hEq : (fun t : ℝ => ‖x+t • y‖^2) = fun t => (S t)^(2/P) := by
      funext t
      rw [hN,← rpow_natCast,← rpow_mul (Finset.sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _)]
      congr 1; norm_num; ring
    have hS0 : 0 ≤ S 0 := Finset.sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
    have hS : S 0 ≠ 0 := by
      intro he
      have hh := hN 0
      rw [zero_smul,add_zero,he,zero_rpow (by positivity : 1/P ≠ 0)] at hh
      exact hx (norm_eq_zero.mp hh)
    have hd : DifferentiableAt ℝ S 0 := by
      unfold S
      apply DifferentiableAt.fun_sum
      intro i _
      exact ((absPower_hasDerivAt P (x i+0*y i) hp).differentiableAt.comp 0
        (by fun_prop : DifferentiableAt ℝ (fun t : ℝ => x i+t*y i) 0))
    rw [hEq]
    exact hd.rpow_const (Or.inl hS)

section Blocks
variable (p : ℕ → ℝ≥0∞) [∀ n, Fact (1 ≤ p n)]

abbrev PowerBlock (n : ℕ) := PiLp (p n) (fun _ : Fin 2 => ℝ)
abbrev PowerBlockSum := lp (PowerBlock p) 2

theorem powerBlockSum_smooth (hp : ∀ n, 1 < (p n).toReal) :
    NormSmooth (PowerBlockSum p) :=
  lp2_normSmooth_of_block_slices (fun n x y => finite_lp_squared_slice_differentiable (hp n) x y)

private def blockFactor (n : ℕ) : ℝ := 2*(1/2:ℝ)^(1/(p n).toReal)
omit [∀ n, Fact (1 ≤ p n)] in
private theorem blockFactor_pos (n : ℕ) : 0 < blockFactor p n := by
  unfold blockFactor; positivity

omit [∀ n, Fact (1 ≤ p n)] in
private theorem block_two_coordinates_bound (n : ℕ) (hp : 1 < (p n).toReal) (z : PowerBlock p n) :
    |z 0|+|z 1| ≤ blockFactor p n*‖z‖ := by
  let s := (p n).toReal
  let x := |z 0|
  let y := |z 1|
  have hs : 0 < s := zero_lt_one.trans hp
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hc := convexOn_rpow hp.le
  have h := hc.2 (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hy)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+(1/2)=1 by norm_num)
  simp only [smul_eq_mul] at h
  have hh : ((x+y)/2)^s ≤ (1/2)*(x^s+y^s) := by
    convert h using 1 <;> dsimp only [s] <;> ring
  have hZ : ‖z‖ = (x^s+y^s)^(1/s) := by
    simpa only [x,y,s,Fin.sum_univ_two,norm_eq_abs] using PiLp.norm_eq_sum hs z
  have hpw := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ (x+y)/2) s)
    hh (by positivity : 0 ≤ 1/s)
  rw [← Real.rpow_mul (by positivity : 0 ≤ (x+y)/2),mul_one_div_cancel hs.ne',Real.rpow_one,
    Real.mul_rpow (by norm_num : 0 ≤ (1/2:ℝ)) (by positivity : 0 ≤ x^s+y^s),← hZ] at hpw
  unfold blockFactor
  change x+y ≤ 2*((1/2:ℝ)^(1/s))*‖z‖
  linarith only [hpw]

private def blockCoordinate (n : ℕ) (i : Fin 2) : PowerBlockSum p →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => z n i
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }
    1 (fun z => by
      rw [one_mul]
      exact (PiLp.norm_apply_le (z n) i).trans (lp.norm_apply_le_norm (by norm_num) z n))

private def blockAxis (n : ℕ) (i : Fin 2) : PowerBlockSum p :=
  lp.single 2 n (WithLp.toLp (p n) (Pi.single i (1:ℝ)))

private theorem blockAxis_norm (n : ℕ) (i : Fin 2) (_hp : 1 < (p n).toReal) :
    ‖blockAxis p n i‖ = 1 := by
  unfold blockAxis
  rw [lp.norm_single (by norm_num)]
  simp [PiLp.norm_toLp_single]

private theorem blockCoordinate_axis (n : ℕ) (i j : Fin 2) :
    blockCoordinate p n i (blockAxis p n j) = if i=j then 1 else 0 := by
  change blockAxis p n j n i = _
  unfold blockAxis
  rw [lp.single_apply_self]
  simp [Pi.single_apply]

theorem powerBlockSum_markov_eq (hp : ∀ n, 1 < (p n).toReal)
    (hlim : Tendsto (fun n => (p n).toReal) atTop (𝓝 1)) (d k : ℕ) :
    markovConstant (PowerBlockSum p) d k = MOrder d k := by
  refine le_antisymm (Harris.normed_markov_le_MOrder _ d k) ?_
  apply csSup_le (FHKL.derivativeValues_nonempty _ _ _ _ (FHKL.zero_harris d))
  rintro _ ⟨P,hP,rfl⟩
  have hbLim : Tendsto (blockFactor p) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).div hlim one_ne_zero
    have hh := ((continuousAt_const_rpow (by norm_num : (1/2:ℝ) ≠ 0)).tendsto.comp h).const_mul 2
    change Tendsto (fun n : ℕ => 2*(1/2:ℝ)^(1/(p n).toReal)) atTop (𝓝 1)
    simpa [one_div] using hh
  have hf n : |(FHKL.polyDeriv k P).eval 0|/(blockFactor p n)^d ≤
      markovConstant (PowerBlockSum p) d k := by
    let A := blockFactor p n
    let u := A⁻¹ • blockCoordinate p n 0
    let v := A⁻¹ • blockCoordinate p n 1
    let x := blockAxis p n 0
    let y := blockAxis p n 1
    have hA : 0 < A := blockFactor_pos p n
    have hUX : u (A • x) = 1 := by
      simp [u,x,map_smul,smul_eq_mul,blockCoordinate_axis,hA.ne']
    have hUY : u (A • y) = 0 := by simp [u,y,map_smul,smul_eq_mul,blockCoordinate_axis]
    have hVX : v (A • x) = 0 := by simp [v,x,map_smul,smul_eq_mul,blockCoordinate_axis]
    have hVY : v (A • y) = 1 := by
      simp [v,y,map_smul,smul_eq_mul,blockCoordinate_axis,hA.ne']
    have hc (z : PowerBlockSum p) : |u z|+|v z| ≤ ‖z‖ := by
      have h := block_two_coordinates_bound p n (hp n) (z n)
      change |A⁻¹ * z n 0|+|A⁻¹ * z n 1| ≤ ‖z‖
      rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hA.le),← mul_add]
      have hh := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hA.le)
      rw [← mul_assoc,inv_mul_cancel₀ hA.ne',one_mul] at hh
      exact hh.trans (lp.norm_apply_le_norm (by norm_num) z n)
    let B := Harris.scalarLift d P u v
    have hB := Harris.scalarLift_admissible hP u v (A • x) hUX hc
    have hdirection (xx yy : PowerBlockSum p) (hk : ℕ) := directional_smul_both hk B xx yy hA.ne' A
    have hJ := Harris.scalarLift_directional (k:=k) hP u v (A • x) (A • y) hUX hUY hVX hVY
    rw [hdirection x y k,div_self hA.ne',one_pow,mul_one] at hJ
    rw [← hJ,abs_mul,abs_of_nonneg (pow_nonneg hA.le _),mul_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hA.ne')]
    exact le_csSup (bounded_derivativeValues _ d k) (mem_insert_of_mem _
      ⟨B,x,y,hB,(blockAxis_norm p n 0 (hp n)).le,(blockAxis_norm p n 1 (hp n)).le,rfl⟩)
  have hlim' : Tendsto (fun n => |(FHKL.polyDeriv k P).eval 0|/(blockFactor p n)^d)
      atTop (𝓝 |(FHKL.polyDeriv k P).eval 0|) := by
    simpa only [one_pow,div_one] using (tendsto_const_nhds.div (hbLim.pow d) (by simp))
  exact le_of_tendsto hlim' (Eventually.of_forall hf)

end Blocks
end FHKL.MarkovV091
