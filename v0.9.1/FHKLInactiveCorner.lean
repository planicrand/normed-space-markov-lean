import FHKLWeightedLimits
import FHKLAnalytic
import MarkovSublinearSaddle
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import FHKLNormUpper

open Polynomial Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology
noncomputable section
namespace FHKL.MarkovV091

def inactiveBump (η t : ℝ) : ℝ :=
  if |t| ≤ 1/4 then η+|t| else
    if |t| ≤ 1/2 then (η+1/4)*(2-4*|t|) else 0

def inactiveWeight (η t : ℝ) : ℝ :=
  Real.log (max 1 |t|) + inactiveBump η t

theorem inactiveWeight_local (η : ℝ) {t : ℝ} (ht : |t| ≤ 1/4) :
    inactiveWeight η t = η+|t| := by
  rw [inactiveWeight,inactiveBump,if_pos ht,max_eq_left (ht.trans (show (1/4:ℝ) ≤ 1 by norm_num)),Real.log_one,zero_add]

private def joukowskiInterval (w : ℂ) : ℂ := (10+w+w⁻¹)/4

private def joukowskiLift (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (d+1),
    C (p.coeff j) * X^(d-j) * ((X^2+C 10*X+1)*C (1/4))^j

private theorem joukowskiLift_eval {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    {w : ℂ} (hw : w ≠ 0) :
    (joukowskiLift d p).eval w = w^d * p.eval (joukowskiInterval w) := by
  rw [joukowskiLift,Polynomial.eval_finset_sum,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hs : (w^2+10*w+1)*(1/4:ℂ) = w*joukowskiInterval w := by
    unfold joukowskiInterval
    field_simp
    ring
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one]
  rw [hs,mul_pow]
  rw [show w^d = w^(d-j)*w^j by rw [← pow_add,Nat.sub_add_cancel hjd]]
  ring

private theorem joukowskiInterval_circle {w : ℂ} (hw : ‖w‖ = 1) :
    joukowskiInterval w = (((5+w.re)/2:ℝ):ℂ) ∧ (5+w.re)/2 ∈ Icc (2:ℝ) 3 := by
  have h := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq,hw,one_pow,Complex.ofReal_one] at h
  have hw' : w ≠ 0 := by intro h; simp [h] at hw
  have he : w⁻¹ = conj w := by
    apply mul_left_cancel₀ hw'
    rw [mul_inv_cancel₀ hw',h]
  refine ⟨?_,?_⟩
  · unfold joukowskiInterval
    rw [he,show 10+w+conj w = 10+((2*w.re:ℝ):ℂ) by
      apply Complex.ext
      · simp [Complex.add_re,Complex.conj_re]; ring
      · simp [Complex.add_im,Complex.conj_im]]
    push_cast
    ring
  · have hb := Complex.abs_re_le_norm w
    rw [hw,abs_le] at hb
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

private theorem exists_preimage_unit {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w : ℂ, w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ ‖w⁻¹‖ ≤ 15 ∧ joukowskiInterval w = z := by
  let α := 2*z-5
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (α^2-1) (by decide : 0 < (2:ℕ))
  have ha : ‖α‖ ≤ 7 := by
    unfold α
    exact (norm_sub_le _ _).trans (by norm_num [norm_mul]; linarith)
  have hbn : ‖b‖ ≤ 8 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← norm_pow,hb]
    calc
      _ ≤ ‖α^2‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ 8^2 := by
        rw [norm_pow,norm_one]
        nlinarith [norm_nonneg α]
  have hprod : (α+b)*(α-b) = 1 := by
    calc
      _ = α^2-b^2 := by ring
      _ = _ := by rw [hb]; ring
  have hnorm : ‖α+b‖*‖α-b‖ = 1 := by rw [← norm_mul,hprod,norm_one]
  have hbuild (w v : ℂ) (hW : ‖w‖ ≤ 1) (hV : ‖v‖ ≤ 15)
      (hWV : w*v = 1) (hadd : w+v = 2*α) :
      w ≠ 0 ∧ ‖w‖ ≤ 1 ∧ ‖w⁻¹‖ ≤ 15 ∧ joukowskiInterval w = z := by
    have hw : w ≠ 0 := by intro hz; simp [hz] at hWV
    have hvi : w⁻¹ = v := by
      apply mul_left_cancel₀ hw
      rw [mul_inv_cancel₀ hw,hWV]
    refine ⟨hw,hW,hvi ▸ hV,?_⟩
    unfold joukowskiInterval
    rw [hvi,add_assoc,hadd]
    unfold α
    ring
  by_cases hh : ‖α+b‖ ≤ 1
  · refine ⟨α+b,hbuild _ _ hh ((norm_sub_le _ _).trans (by linarith)) hprod (by ring)⟩
  · have hl : ‖α-b‖ ≤ 1 := by
      have ha := lt_of_not_ge hh
      by_contra! hf
      have hs := mul_lt_mul_of_pos_left hf (show 0 < ‖α+b‖ by linarith)
      rw [mul_one,hnorm] at hs
      linarith
    refine ⟨α-b,hbuild (α-b) (α+b) hl ((norm_add_le _ _).trans (by linarith)) (?_) (by ring)⟩
    rwa [mul_comm]

theorem polynomial_interval_to_disk {d : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ d)
    (hb : ∀ t ∈ Icc (2:ℝ) 3, ‖p.eval (t:ℂ)‖ ≤ 3^d)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖p.eval z‖ ≤ 45^d := by
  let g := joukowskiLift d p
  obtain ⟨w,hw,hwn,hwin,he⟩ := exists_preimage_unit hz
  have hB : ‖g.eval w‖ ≤ 3^d := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball 0 1)
      Metric.isBounded_ball g.differentiable.diffContOnCl
    · rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
      intro v hv
      have hv' : ‖v‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hv
      have hvn : v ≠ 0 := by intro h; simp [h] at hv'
      obtain ⟨hJ,hJ'⟩ := joukowskiInterval_circle hv'
      rw [show g = joukowskiLift d p from rfl,joukowskiLift_eval hp hvn,hJ,norm_mul,
        norm_pow,hv',one_pow,one_mul]
      exact hb _ hJ'
    · rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)]
      simpa [Metric.mem_closedBall,dist_eq_norm] using hwn
  have hprod : (w⁻¹)^d*g.eval w = p.eval z := by
    rw [show g = joukowskiLift d p from rfl,joukowskiLift_eval hp hw,he,← mul_assoc,
      ← mul_pow,inv_mul_cancel₀ hw,one_pow,one_mul]
  rw [← hprod,norm_mul,norm_pow]
  calc
    _ ≤ 15^d * 3^d := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hwin _) hB (norm_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

theorem inactive_weight_jet_bound (η : ℝ) (d k : ℕ) :
    Weighted.jet (inactiveWeight η) 0 d k ≤ (k.factorial:ℝ)*45^d := by
  unfold Weighted.jet
  apply csSup_le (Weighted.derivativeValues_nonempty _ _ _ _)
  rintro a ⟨p,hp,rfl⟩
  let q := FHKL.complexify p
  have hreal (t : ℝ) : q.eval (t:ℂ) = ((p.eval t : ℝ):ℂ) := by
    unfold q FHKL.complexify
    rw [Polynomial.eval_map]
    change p.eval₂ Complex.ofRealHom (Complex.ofRealHom t) = _
    rw [Polynomial.eval₂_at_apply]
    rfl
  have hb (t : ℝ) (ht : t ∈ Icc (2:ℝ) 3) : ‖q.eval (t:ℂ)‖ ≤ 3^d := by
    have hpos : 0 < t := by linarith [ht.1]
    have h := hp.2 t
    change |p.eval t| ≤ Real.exp ((d:ℝ)*inactiveWeight η t) at h
    rw [inactiveWeight,inactiveBump,abs_of_pos hpos,if_neg (by linarith [ht.1]),
      if_neg (by linarith [ht.1]),add_zero,max_eq_right (by linarith [ht.1]),
      Real.exp_nat_mul,Real.exp_log hpos] at h
    rw [hreal,Complex.norm_real,Real.norm_eq_abs]
    exact h.trans (pow_le_pow_left₀ hpos.le ht.2 _)
  have hdq : q.natDegree ≤ d := Polynomial.natDegree_map_le.trans hp.1
  have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) 1) : ‖q.eval z‖ ≤ 45^d :=
    polynomial_interval_to_disk hdq hb (by
      have h : ‖z‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
      exact h.le)
  have h := FHKL.MarkovV09.norm_iteratedDeriv_le_circle (by norm_num : (0:ℝ) < 1)
    q.differentiable hcircle k
  rw [Weighted.iteratedDeriv_eval_complex,one_pow,div_one] at h
  have he : ((Polynomial.derivative^[k]) q).eval 0 =
      (((FHKL.polyDeriv k p).eval 0 : ℝ) : ℂ) := by
    dsimp only [q,FHKL.complexify]
    rw [Polynomial.iterate_derivative_map,FHKL.NormMarkov.polyDeriv_eq_iterate]
    change (FHKL.complexify ((Polynomial.derivative^[k]) p)).eval ((0:ℝ):ℂ) = _
    unfold FHKL.complexify
    rw [Polynomial.eval_map]
    change ((Polynomial.derivative^[k]) p).eval₂ Complex.ofRealHom (Complex.ofRealHom 0) = _
    rw [Polynomial.eval₂_at_apply]
    rfl
  change ‖((Polynomial.derivative^[k]) q).eval 0‖ ≤ _ at h
  rwa [he,Complex.norm_real,Real.norm_eq_abs] at h

theorem paper_inactive_corner (η : ℝ) (_hη : Real.log 45 < η) :
    inactiveWeight η 0 = η ∧
    (∀ t : ℝ, |t| ≤ 1/4 → inactiveWeight η t-inactiveWeight η 0 = |t|) ∧
    (∀ d k : ℕ, Weighted.jet (inactiveWeight η) 0 d k ≤ (k.factorial:ℝ)*45^d) ∧
    (∀ k : ℕ, ∀ᶠ d : ℕ in atTop,
      Weighted.jet (inactiveWeight η) 0 d k /
        (Real.exp ((d:ℝ)*inactiveWeight η 0)*(FHKL.scale d)^k) ≤
        (k.factorial:ℝ)*(45/Real.exp η)^d) := by
  have h₀ : inactiveWeight η 0 = η := by simpa using inactiveWeight_local η (t := 0) (by norm_num)
  refine ⟨h₀,?_,inactive_weight_jet_bound η,fun k => ?_⟩
  · intro t ht
    rw [inactiveWeight_local η ht,h₀,add_sub_cancel_left]
  · filter_upwards [eventually_ge_atTop (3:ℕ)] with d hd
    have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd
    have hs : 1 ≤ FHKL.scale d := by
      have hL : (1:ℝ) ≤ Real.log (d:ℝ) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_d9.le.trans (by linarith))
      unfold FHKL.scale
      exact (show (1:ℝ)*1 ≤ (d:ℝ)*Real.log (d:ℝ) by
        exact mul_le_mul (by linarith) hL (by norm_num) (by linarith)).trans_eq' (by norm_num)
    have hB : 0 < Real.exp η ^ d := by positivity
    rw [h₀,Real.exp_nat_mul]
    calc
      _ ≤ ((k.factorial:ℝ)*45^d)/(Real.exp η^d*(FHKL.scale d)^k) :=
        div_le_div_of_nonneg_right (inactive_weight_jet_bound η d k) (by positivity)
      _ ≤ ((k.factorial:ℝ)*45^d)/(Real.exp η^d) :=
        div_le_div_of_nonneg_left (by positivity) hB
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hs) hB.le)
      _ = _ := by rw [mul_div_assoc,div_pow]

/-- The displayed eventual bound really decays geometrically, on the
manuscript's exact normalization. -/
theorem paper_inactive_corner_limit (η : ℝ) (hη : Real.log 45 < η) (k : ℕ) :
    Tendsto (fun d : ℕ => Weighted.jet (inactiveWeight η) 0 d k /
      (Real.exp ((d:ℝ)*inactiveWeight η 0)*(FHKL.scale d)^k)) atTop (𝓝 0) := by
  obtain ⟨_,_,_,hU⟩ := paper_inactive_corner η hη
  have hρ : (45:ℝ)/Real.exp η < 1 := by
    apply (div_lt_one (Real.exp_pos _)).mpr
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 45)]
    exact Real.exp_lt_exp.mpr hη
  have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (45:ℝ)/Real.exp η by positivity) hρ).const_mul (k.factorial:ℝ)
  rw [mul_zero] at hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ (hU k)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hJ : 0 ≤ Weighted.jet (inactiveWeight η) 0 d k := by
    apply le_csSup (Weighted.jet_bddAbove _ _ _ _)
    refine ⟨0,⟨by simp,fun t => ?_⟩,?_⟩
    · simp; positivity
    · simp [FHKL.NormMarkov.polyDeriv_eq_iterate]
  have hs : 0 ≤ FHKL.scale d := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  exact div_nonneg hJ (mul_nonneg (Real.exp_pos _).le (pow_nonneg hs _))

end FHKL.MarkovV091
