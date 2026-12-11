import FHKLAnalytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Quantitative Poisson estimate at the corner of the FHKL weight. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace FHKL.Completion

private theorem corner_weight_nonneg (s : ℝ) : 0 ≤ weightLog (1+s) :=
  Real.log_nonneg (le_max_left _ _)

private theorem corner_weight_small {a s : ℝ} (ha : 0 ≤ a) (hs : |s| ≤ a) :
    weightLog (1+s) ≤ a := by
  have h : max 1 |1+s| ≤ 1+a := by
    apply max_le (by linarith)
    exact (abs_add_le 1 s).trans (by rw [abs_one]; linarith)
  exact (Real.log_le_log (by positivity) h).trans (by
    have := Real.log_le_sub_one_of_pos (show 0 < 1+a by linarith)
    linarith)

theorem corner_weight_linear {s : ℝ} (hs : 0 ≤ s) :
    |weightLog (1+s) - s| ≤ s^2 := by
  have hp : 0 < 1+s := by linarith
  have h := Real.log_le_sub_one_of_pos hp
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hsub : 1 - (1+s)⁻¹ = s/(1+s) := by
    field_simp [hp.ne']
    ring
  have hsq : s - s/(1+s) = s^2/(1+s) := by
    field_simp [hp.ne']
    ring
  have hdiv : s^2/(1+s) ≤ s^2 :=
    (div_le_iff₀ hp).2 (by nlinarith only [mul_nonneg (sq_nonneg s) hs])
  rw [weightLog, abs_of_pos hp, max_eq_right (by linarith : 1 ≤ 1+s)]
  rw [abs_of_nonpos (by linarith : Real.log (1+s) - s ≤ 0)]
  linarith only [hi,hsub,hsq,hdiv]

def corner_denom (x y s : ℝ) := (s-x)^2+y^2

theorem corner_denom_pos (x s : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < corner_denom x y s := by
  unfold corner_denom
  positivity

theorem corner_denom_lower {a x y s : ℝ} (hx : |x| ≤ a/2) (hs : a < |s|) :
    s^2 ≤ 4*corner_denom x y s := by
  have htri : |s| ≤ |s-x|+|x| := by
    calc
      |s| = |s-x+x| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hle : |s| ≤ 2*|s-x| := by linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg s) hle 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  unfold corner_denom
  nlinarith only [hsq, sq_nonneg y]

private theorem corner_denom_error {a x y s : ℝ}
    (ha : 0 ≤ a) (hx : |x| ≤ a/2) (hy : 0 ≤ y) (hya : y ≤ a/2) (hs : a < s) :
    |s^2-corner_denom x y s| ≤ 3*a*s := by
  have hxe : |x| ≤ a := by linarith
  have hye : y ≤ a := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hx2 := pow_le_pow_left₀ (abs_nonneg x) hxe 2
  rw [sq_abs] at hx2
  have hy2 := pow_le_pow_left₀ hy hye 2
  have has := mul_le_mul_of_nonneg_left hs.le ha
  have hab := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*s by positivity)
  have hterm : |2*s*x| ≤ a*s := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*s by positivity)]
    linarith only [hab, show 2*s*(a/2)=a*s by ring]
  calc
    _ = |2*s*x - (x^2+y^2)| := by unfold corner_denom; ring_nf
    _ ≤ |2*s*x| + (x^2+y^2) := by
      simpa only [abs_of_nonneg (show 0 ≤ x^2+y^2 by positivity)] using
        (show |2*s*x - (x^2+y^2)| ≤ |2*s*x| + |x^2+y^2| by
          simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (2*s*x) (-(x^2+y^2)))
    _ ≤ _ := by nlinarith only [hterm,hx2,hy2,has]

private theorem corner_middle {a x y s : ℝ}
    (ha : 0 < a) (hx : |x| ≤ a/2) (hy : 0 < y) (hya : y ≤ a/2) (hs : a < s) :
    |y*weightLog (1+s)/corner_denom x y s - y*s⁻¹| ≤ 4*y + (12*y*a)*s⁻¹^2 := by
  have hs0 : 0 < s := ha.trans hs
  have hD := corner_denom_pos x s hy
  have hDlo : s^2 ≤ 4*corner_denom x y s :=
    corner_denom_lower hx (by rwa [abs_of_pos hs0])
  have hDe := corner_denom_error ha.le hx hy.le hya hs
  have hW := corner_weight_linear hs0.le
  have ht : y*weightLog (1+s)/corner_denom x y s - y*s⁻¹ =
      y*(weightLog (1+s)-s)/corner_denom x y s +
      y*(s^2-corner_denom x y s)/(s*corner_denom x y s) := by
    field_simp [hD.ne',hs0.ne']
    ring
  rw [ht]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div,abs_mul,abs_of_pos hy,abs_of_pos hD]
    apply (div_le_iff₀ hD).2
    exact (mul_le_mul_of_nonneg_left hW hy.le).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hDlo hy.le])
  · rw [abs_div,abs_mul,abs_of_pos hy,abs_of_pos (mul_pos hs0 hD)]
    apply (div_le_iff₀ (mul_pos hs0 hD)).2
    apply (mul_le_mul_of_nonneg_left hDe hy.le).trans
    have hmult := mul_le_mul_of_nonneg_left hDlo (show 0 ≤ 3*y*a/s by positivity)
    have he : 3*y*a/s*s^2 = y*(3*a*s) := by field_simp [hs0.ne']
    have he' : 3*y*a/s*(4*corner_denom x y s) =
      (12*y*a)*s⁻¹^2*(s*corner_denom x y s) := by field_simp [hs0.ne']; norm_num
    rw [he,he'] at hmult
    nlinarith only [hmult]


def corner_kernel (x y s : ℝ) := y/corner_denom x y s

theorem corner_kernel_nonneg {x y s : ℝ} (hy : 0 < y) :
    0 ≤ corner_kernel x y s :=
  div_nonneg hy.le (corner_denom_pos x s hy).le

theorem corner_kernel_mass (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (corner_kernel x y) ∧ (∫ s, corner_kernel x y s) = Real.pi := by
  let g : ℝ → ℝ := fun t => (1+t^2)⁻¹
  have he (s : ℝ) : corner_kernel x y s = y⁻¹ * g (y⁻¹*(s-x)) := by
    have h1 : 1+(y⁻¹*(s-x))^2 ≠ 0 := by positivity
    unfold corner_kernel corner_denom g
    field_simp [hy.ne', h1, (corner_denom_pos x s hy).ne']
    ring
  let h := fun t => g (y⁻¹*t)
  have hh : Integrable h :=
    (integrable_comp_mul_left_iff g (inv_ne_zero hy.ne')).2 integrable_inv_one_add_sq
  have hie : corner_kernel x y = fun s => y⁻¹ * h (-x+s) := by
    funext s
    rw [he]
    congr 2
    ring
  rw [hie]
  refine ⟨(hh.comp_add_left (-x)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add_left_eq_self]
  dsimp [h]
  rw [Measure.integral_comp_mul_left, integral_univ_inv_one_add_sq]
  rw [inv_inv, abs_of_pos hy, smul_eq_mul]
  field_simp

private def corner_tail_pos (s : ℝ) : ℝ :=
  (Ioi (1:ℝ)).indicator (fun t => t ^ (-(3/2):ℝ)) s

def corner_tail (s : ℝ) : ℝ := corner_tail_pos s + corner_tail_pos (-s)

theorem corner_tail_nonneg (s : ℝ) : 0 ≤ corner_tail s := by
  have hp (t : ℝ) : 0 ≤ corner_tail_pos t := by
    unfold corner_tail_pos
    by_cases h : t ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem h]
      exact Real.rpow_nonneg (zero_le_one.trans h.le) _
    · rw [indicator_of_notMem h]
  exact add_nonneg (hp s) (hp (-s))

theorem corner_tail_eq {s : ℝ} (hs : 1 < |s|) :
    corner_tail s = |s| ^ (-(3/2):ℝ) := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    simp [corner_tail,corner_tail_pos,indicator_of_mem (show s ∈ Ioi (1:ℝ) from hs),
      indicator_of_notMem (show -s ∉ Ioi (1:ℝ) by simp; linarith)]
  · rw [abs_of_nonpos h] at hs ⊢
    simp [corner_tail,corner_tail_pos,indicator_of_mem (show -s ∈ Ioi (1:ℝ) from hs),
      indicator_of_notMem (show s ∉ Ioi (1:ℝ) by simp; linarith)]

theorem corner_tail_mass : Integrable corner_tail ∧ (∫ s, corner_tail s) = 4 := by
  have h : Integrable corner_tail_pos :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  refine ⟨h.add h.comp_neg, ?_⟩
  unfold corner_tail
  rw [integral_add h h.comp_neg, integral_neg_eq_self]
  simp only [corner_tail_pos, integral_indicator measurableSet_Ioi,
    integral_Ioi_rpow_of_lt (by norm_num : (-(3/2):ℝ) < -1) zero_lt_one]
  norm_num

private theorem corner_far {a x y s : ℝ} (ha : a ≤ 1) (hx : |x| ≤ a/2) (hy : 0 < y)
    (hs : 1 < |s|) :
    y*weightLog (1+s)/corner_denom x y s ≤ 16*y*corner_tail s := by
  have hr : 0 < |s| := by linarith
  have hl₁ : max 1 |1+s| ≤ 2*|s| := by
    apply max_le (by linarith)
    exact (abs_add_le 1 s).trans (by rw [abs_one]; linarith)
  have hl₂ : weightLog (1+s) ≤ Real.log 2 + Real.log |s| := by
    unfold weightLog
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hr.ne']
    exact Real.log_le_log (by positivity) hl₁
  have hl₃ := Real.log_le_rpow_div hr.le (by norm_num : (0:ℝ) < 1/2)
  have hl₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hpow : 1 ≤ |s| ^ (1/2:ℝ) := Real.one_le_rpow hs.le (by norm_num)
  have hW : weightLog (1+s) ≤ 4*(|s| ^ (1/2:ℝ)) := by linarith only [hl₂,hl₃,hl₄,hpow]
  have hd := corner_denom_pos x s hy
  have hlo : |s|^2 ≤ 4*corner_denom x y s := by
    rw [sq_abs]
    exact corner_denom_lower hx (ha.trans_lt hs)
  rw [corner_tail_eq hs]
  apply (div_le_iff₀ hd).2
  apply (mul_le_mul_of_nonneg_left hW hy.le).trans
  have he : |s| ^ (-(3/2):ℝ) * |s|^2 = |s| ^ (1/2:ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hr]
    norm_num
  have hh := mul_le_mul_of_nonneg_left hlo (show 0 ≤ 4*y*|s| ^ (-(3/2):ℝ) by positivity)
  calc
    _ = (4*y*|s| ^ (-(3/2):ℝ))*|s|^2 := by rw [mul_assoc,he]; ring
    _ ≤ _ := by nlinarith only [hh]


private theorem corner_rpow_neg_two {s : ℝ} (hs : 0 ≤ s) :
    s ^ (-2:ℝ) = s⁻¹^2 := by
  rw [Real.rpow_neg hs]
  simpa only [← Real.rpow_natCast s 2] using (inv_pow s 2).symm

/-- The kernel integral minus the contribution of the linearized corner on the
middle interval is uniformly controlled, even for arbitrarily small height. -/
theorem corner_integral_error {a x y : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hx : |x| ≤ a/2) (hy : 0 < y) (hy1 : y ≤ a/2) :
    |(∫ s : ℝ, y*weightLog (1+s)/corner_denom x y s) - y*Real.log a⁻¹| ≤
    Real.pi*a+80*y := by
  let f : ℝ → ℝ := fun s => y*weightLog (1+s)/corner_denom x y s
  let g : ℝ → ℝ := (Ioc a 1).indicator (fun s => y*s⁻¹)
  let N : ℝ → ℝ := fun s => a*corner_kernel x y s
  let M : ℝ → ℝ := (Ioc (0:ℝ) 1).indicator (fun _ => 4*y)
  let E : ℝ → ℝ := (Ioi a).indicator (fun s => (12*y*a)*s^(-2:ℝ))
  let T : ℝ → ℝ := fun s => 16*y*corner_tail s
  have hg0 : IntervalIntegrable (fun s : ℝ => s⁻¹) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_id.inv₀
    intro z hz
    rw [uIcc_of_le ha1] at hz
    exact (ha.trans_le hz.1).ne'
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).1 hg0).const_mul _)
  have hgI : (∫ s, g s) = y*Real.log a⁻¹ := by
    unfold g
    rw [integral_indicator measurableSet_Ioc, integral_const_mul, ← intervalIntegral.integral_of_le ha1,
      integral_inv, one_div]
    rw [uIcc_of_le ha1]
    exact fun h => (not_le.mpr ha) h.1
  obtain ⟨hk, hkI⟩ := corner_kernel_mass x hy
  have hN : Integrable N := hk.const_mul _
  have hNI : (∫ s, N s) = a*Real.pi := by unfold N; rw [integral_const_mul,hkI]
  have hM : Integrable M :=
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp [Real.volume_Ioc]))
  have hMI : (∫ s, M s) = 4*y := by
    unfold M
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const]
    simp
  have hE : Integrable E :=
    (integrable_indicator_iff measurableSet_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).const_mul _)
  have hEI : (∫ s, E s) = 12*y := by
    unfold E
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
    norm_num [Real.rpow_neg ha.le]
    field_simp
  have hT : Integrable T := corner_tail_mass.1.const_mul _
  have hTI : (∫ s, T s) = 64*y := by unfold T; rw [integral_const_mul,corner_tail_mass.2]; ring
  have hN0 (s : ℝ) : 0 ≤ N s := mul_nonneg ha.le (corner_kernel_nonneg hy)
  have hM0 (s : ℝ) : 0 ≤ M s := by
    by_cases h : s ∈ Ioc (0:ℝ) 1
    · unfold M; rw [indicator_of_mem h]; positivity
    · unfold M; rw [indicator_of_notMem h]
  have hE0 (s : ℝ) : 0 ≤ E s := by
    by_cases h : s ∈ Ioi a
    · unfold E; rw [indicator_of_mem h]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (ha.le.trans h.le) _)
    · unfold E; rw [indicator_of_notMem h]
  have hT0 (s : ℝ) : 0 ≤ T s := mul_nonneg (by positivity) (corner_tail_nonneg s)
  have hf0 (s : ℝ) : 0 ≤ f s :=
    div_nonneg (mul_nonneg hy.le (corner_weight_nonneg s)) (corner_denom_pos x s hy).le
  have hdom (s : ℝ) : |f s-g s| ≤ N s+M s+E s+T s := by
    by_cases hnear : |s| ≤ a
    · have hg' : g s = 0 := by
        unfold g
        exact indicator_of_notMem (fun h => (not_le.mpr h.1) ((le_abs_self s).trans hnear)) _
      rw [hg',sub_zero,abs_of_nonneg (hf0 s)]
      have hb := mul_le_mul_of_nonneg_left (corner_weight_small ha.le hnear) (corner_kernel_nonneg hy (x := x) (s := s))
      have hne : f s ≤ N s := by
        calc
          f s = corner_kernel x y s*weightLog (1+s) := by unfold f corner_kernel; ring
          _ ≤ corner_kernel x y s*a := hb
          _ = N s := by unfold N; ring
      linarith [hM0 s,hE0 s,hT0 s]
    · by_cases hfar : 1 < |s|
      · have hg' : g s = 0 := by
          unfold g
          apply indicator_of_notMem
          intro h
          exact (not_le.mpr hfar) (by rw [abs_of_nonneg (ha.le.trans h.1.le)]; exact h.2)
        rw [hg',sub_zero,abs_of_nonneg (hf0 s)]
        have hh : f s ≤ T s := corner_far ha1 hx hy hfar
        linarith [hN0 s,hM0 s,hE0 s]
      · rcases le_total 0 s with hsp | hsn
        · rw [abs_of_nonneg hsp] at hnear hfar
          have hsa := lt_of_not_ge hnear
          have hs1 := le_of_not_gt hfar
          have hg' : g s = y*s⁻¹ := by unfold g; rw [indicator_of_mem (show s ∈ Ioc a 1 from ⟨hsa,hs1⟩)]
          have hM' : M s = 4*y := by unfold M; rw [indicator_of_mem (show s ∈ Ioc (0:ℝ) 1 from ⟨ha.trans hsa,hs1⟩)]
          have hE' : E s = (12*y*a)*s⁻¹^2 := by
            unfold E
            rw [indicator_of_mem (show s ∈ Ioi a from hsa), corner_rpow_neg_two hsp]
          rw [hg',hM',hE']
          have hh := corner_middle ha hx hy hy1 hsa
          change |f s-y*s⁻¹| ≤ _ at hh
          linarith only [hh,hN0 s,hT0 s]
        · have hg' : g s = 0 := by
            unfold g
            exact indicator_of_notMem (fun h => (not_le.mpr h.1) (hsn.trans ha.le)) _
          have hfs : f s = 0 := by
            rw [abs_of_nonpos hsn] at hfar
            have hh : 0 ≤ 1+s := by linarith
            simp [f,weightLog,abs_of_nonneg hh,max_eq_left (by linarith : 1+s ≤ 1)]
          rw [hfs,hg',sub_zero,abs_zero]
          linarith only [hN0 s,hM0 s,hE0 s,hT0 s]
  have hW : Continuous (fun s : ℝ => weightLog (1+s)) := by
    unfold weightLog
    apply Continuous.log _ (fun _ => by positivity)
    fun_prop
  have hfm : Measurable f := by
    dsimp [f,corner_denom]
    exact (measurable_const.mul hW.measurable).div (by fun_prop)
  have hB := ((hN.add hM).add hE).add hT
  have hdiff : Integrable (fun s => f s - g s) :=
    hB.mono' (hfm.aestronglyMeasurable.sub hg.aestronglyMeasurable)
      (Eventually.of_forall (fun s => by simpa only [Real.norm_eq_abs] using hdom s))
  have hf : Integrable f := by
    convert hdiff.add hg using 1
    funext s
    exact (sub_add_cancel (f s) (g s)).symm
  have hb := norm_integral_le_of_norm_le (f := fun s => f s - g s) hB
    (Eventually.of_forall (fun s => by simpa only [Real.norm_eq_abs] using hdom s))
  have hBT : (∫ s, (N+M+E+T) s) = (∫ s, (N+M+E) s)+(∫ s, T s) :=
    integral_add ((hN.add hM).add hE) hT
  have hBE : (∫ s, (N+M+E) s) = (∫ s, (N+M) s)+(∫ s, E s) :=
    integral_add (hN.add hM) hE
  have hBM : (∫ s, (N+M) s) = (∫ s, N s)+(∫ s, M s) :=
    integral_add hN hM
  rw [integral_sub hf hg, hgI, hBT,hBE,hBM,hNI,hMI,hEI,hTI, Real.norm_eq_abs] at hb
  change |(∫ s, f s) - y*Real.log a⁻¹| ≤ _
  linarith only [hb]


/-- Uniform first-order corner expansion, including the real axis. -/
theorem corner_scaling_proved : CornerScaling := by
  intro R hR
  let A := 2*R+1
  let C := (1/Real.pi) * (Real.pi*A+(80+|Real.log A|)*R) + R
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, A⁻¹, hC, inv_pos.mpr hA, ?_⟩
  intro e he heA w hw
  let a := A*e
  let x := e*w.re
  let y := e*|w.im|
  let z : ℂ := 1+(e:ℂ)*w
  have ha : 0 < a := mul_pos hA he
  have ha1 : a ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left heA hA.le
    rw [mul_inv_cancel₀ hA.ne'] at h
    exact h
  have hx : |x| ≤ e*R := by
    unfold x
    rw [abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hw) he.le
  have hy : y ≤ e*R :=
    mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm w).trans hw) he.le
  have hcoord : e*R ≤ a/2 := by
    dsimp [a,A]
    nlinarith only [he]
  have hre : z.re = 1+x := by simp [z,x,Complex.mul_re]
  have him : |z.im| = y := by simp [z,y,Complex.mul_im,abs_mul,abs_of_pos he]
  change |poisson z - y / Real.pi * Real.log e⁻¹| ≤ C*e
  by_cases hz : z.im = 0
  · have hy0 : y = 0 := by rw [←him,hz,abs_zero]
    rw [poisson,if_pos hz,hy0,zero_div,zero_mul,sub_zero,hre,
      abs_of_nonneg (corner_weight_nonneg x)]
    exact (corner_weight_small (by positivity) hx).trans (by
      have hCR : R ≤ C := by
        unfold C
        apply le_add_of_nonneg_left
        positivity
      simpa only [mul_comm e R] using mul_le_mul_of_nonneg_right hCR he.le)
  · have hypos : 0 < y := by rw [←him]; exact abs_pos.mpr hz
    let I : ℝ := ∫ s : ℝ, y*weightLog (1+s)/corner_denom x y s
    have hpo : poisson z = (1/Real.pi)*I := by
      rw [poisson,if_neg hz]
      congr 1
      rw [← integral_add_left_eq_self
        (fun t : ℝ => |z.im| *weightLog t/((t-z.re)^2+z.im^2)) 1]
      unfold I
      congr 1
      funext s
      rw [hre,him,← sq_abs z.im,him]
      unfold corner_denom
      ring
    have hI : |I-y*Real.log a⁻¹| ≤ Real.pi*a+80*y :=
      corner_integral_error ha ha1 (hx.trans hcoord) hypos (hy.trans hcoord)
    have hlog : Real.log a⁻¹-Real.log e⁻¹ = -Real.log A := by
      simp only [a,Real.log_inv,Real.log_mul hA.ne' he.ne']
      ring
    have hlin : |I-y*Real.log e⁻¹| ≤ Real.pi*a+(80+|Real.log A|)*y := by
      calc
        _ = |(I-y*Real.log a⁻¹)+y*(Real.log a⁻¹-Real.log e⁻¹)| := by ring_nf
        _ ≤ |I-y*Real.log a⁻¹| + y*|Real.log A| := by
          have h := abs_add_le (I-y*Real.log a⁻¹) (y*(Real.log a⁻¹-Real.log e⁻¹))
          rw [hlog]
          rwa [hlog,abs_mul,abs_of_pos hypos,abs_neg] at h
        _ ≤ _ := by nlinarith only [hI]
    rw [hpo,show (1/Real.pi)*I-y/Real.pi*Real.log e⁻¹ =
      (1/Real.pi)*(I-y*Real.log e⁻¹) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 1/Real.pi)]
    have hpoly := mul_le_mul_of_nonneg_left hy (show 0 ≤ 80+|Real.log A| by positivity)
    have hb : Real.pi*a+(80+|Real.log A|)*y ≤
        (Real.pi*A+(80+|Real.log A|)*R)*e := by
      dsimp only [a]
      nlinarith only [hpoly]
    exact (mul_le_mul_of_nonneg_left (hlin.trans hb) (by positivity)).trans (by
      unfold C
      nlinarith only [mul_nonneg hR.le he.le])

end FHKL.Completion
