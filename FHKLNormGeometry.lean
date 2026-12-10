import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Tactic

/-!
# Norm geometry for the general-space Markov asymptotic (preprint v0.7)

The two finite-scale estimates, the common-value normalization, and the exact
identification of the limiting slope are independent of polynomial analysis.
-/

open Set Filter
open scoped Topology

noncomputable section
namespace FHKL.NormGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The norming functional has norm at most one; equality follows away from zero. -/
def Norms (f : X →L[ℝ] ℝ) (z : X) : Prop :=
  ‖f‖ ≤ 1 ∧ f z = ‖z‖

theorem norms_exists (z : X) : ∃ f : X →L[ℝ] ℝ, Norms f z :=
  exists_dual_vector'' ℝ z

theorem abs_apply_le (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1) (z : X) :
    |f z| ≤ ‖z‖ := by
  calc
    |f z| = ‖f z‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖z‖ := f.le_opNorm z
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = ‖z‖ := one_mul _

/-- A slice of the symmetric norm increment. -/
def symmetricIncrement (x y : X) (t : ℝ) : ℝ :=
  (‖x + t • y‖ + ‖x - t • y‖) / 2 - 1

theorem symmetricIncrement_nonneg {x y : X} (hx : ‖x‖ = 1) (t : ℝ) :
    0 ≤ symmetricIncrement x y t := by
  have he : (x + t • y) + (x - t • y) = (2 : ℝ) • x := by
    rw [two_smul]
    abel
  have h := norm_add_le (x + t • y) (x - t • y)
  rw [he, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at h
  unfold symmetricIncrement
  linarith

theorem symmetricIncrement_le {x y : X} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) : symmetricIncrement x y t ≤ t := by
  have h₁ := norm_add_le x (t • y)
  have h₂ := norm_sub_le x (t • y)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hy, hx, mul_one] at h₁ h₂
  unfold symmetricIncrement
  linarith

/-- Modulus of smoothness. Adjoin zero so the trivial space is covered. -/
def modulus (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) : ℝ :=
  sSup (insert 0 {u | ∃ x y : X, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ u = symmetricIncrement x y t})

/-- Extremal slope difference from supporting functionals at the two endpoints. -/
def width (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) : ℝ :=
  sSup (insert 0 {u | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f (x + t • y) ∧ Norms g (x - t • y) ∧ u = f y - g y})

theorem width_le_two (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) :
    width X t ≤ 2 := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro u hu
  rcases Set.mem_insert_iff.mp hu with h | h
  · rw [h]; norm_num
  · obtain ⟨x, y, f, g, _, hy, hf, hg, rfl⟩ := h
    have h₁ := (abs_le.mp (abs_apply_le f hf.1 y)).2
    have h₂ := (abs_le.mp (abs_apply_le g hg.1 y)).1
    linarith

theorem modulus_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) :
    0 ≤ modulus X t := by
  apply le_csSup _ (Set.mem_insert _ _)
  use |t|
  intro u hu
  rcases Set.mem_insert_iff.mp hu with h | h
  · simp [h]
  · obtain ⟨x, y, hx, hy, rfl⟩ := h
    have h₁ := norm_add_le x (t • y)
    have h₂ := norm_sub_le x (t • y)
    rw [norm_smul, Real.norm_eq_abs, hx, hy, mul_one] at h₁ h₂
    unfold symmetricIncrement
    linarith

theorem modulus_le (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : ℝ} (ht : 0 ≤ t) : modulus X t ≤ t := by
  apply csSup_le (Set.insert_nonempty _ _)
  intro u hu
  rcases Set.mem_insert_iff.mp hu with h | h
  · simpa [h] using ht
  · obtain ⟨x, y, hx, hy, rfl⟩ := h
    exact symmetricIncrement_le hx hy ht

/-- First half of the secant estimate, with the endpoints at scale `t`. -/
theorem twice_modulus_le_mul_width (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] {t : ℝ} (ht : 0 < t) :
    2 * modulus X t ≤ t * width X t := by
  have hwB : BddAbove (insert 0 {u : ℝ | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f (x + t • y) ∧ Norms g (x - t • y) ∧
      u = f y - g y}) := by
    use 2
    intro u hu
    rcases Set.mem_insert_iff.mp hu with h | h
    · rw [h]; norm_num
    · obtain ⟨x, y, f, g, _, hy, hf, hg, rfl⟩ := h
      have h₁ := (abs_le.mp (abs_apply_le f hf.1 y)).2
      have h₂ := (abs_le.mp (abs_apply_le g hg.1 y)).1
      linarith
  have hw0 : 0 ≤ width X t := le_csSup hwB (Set.mem_insert _ _)
  have h := csSup_le (s := insert 0 {u : ℝ | ∃ x y : X,
       ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ u = symmetricIncrement x y t})
       (Set.insert_nonempty _ _) (a := t * width X t / 2) (by
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · positivity
    · obtain ⟨x, y, hx, hy, rfl⟩ := hu
      obtain ⟨f, hf⟩ := norms_exists (x + t • y)
      obtain ⟨g, hg⟩ := norms_exists (x - t • y)
      have hf' := hf.2
      have hg' := hg.2
      rw [map_add, map_smul, smul_eq_mul] at hf'
      rw [map_sub, map_smul, smul_eq_mul] at hg'
      have hfx := (abs_le.mp (abs_apply_le f hf.1 x)).2
      have hgx := (abs_le.mp (abs_apply_le g hg.1 x)).2
      have hw : f y - g y ≤ width X t :=
        le_csSup hwB (Set.mem_insert_of_mem _ ⟨x, y, f, g, hx, hy, hf, hg, rfl⟩)
      have htw := mul_le_mul_of_nonneg_left hw ht.le
      unfold symmetricIncrement
      linarith)
  change modulus X t ≤ _ at h
  linarith

/-- The upper secant estimate is valid for every dilation b > 1. -/
theorem dilation_mul_width_le (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] {t b : ℝ} (ht : 0 < t) (hb : 1 < b) :
    (b - 1) * t * width X t ≤ 2 * modulus X (b*t) := by
  have hp : 0 < (b - 1) * t := mul_pos (sub_pos.mpr hb) ht
  have hmB : BddAbove (insert 0 {u : ℝ | ∃ x y : X,
       ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ u = symmetricIncrement x y (b*t)}) := by
    use b*t
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · positivity
    · obtain ⟨x, y, hx, hy, rfl⟩ := hu
      exact symmetricIncrement_le hx hy (by positivity)
  have h : width X t ≤ 2 * modulus X (b*t) / ((b - 1) * t) := by
    apply csSup_le (Set.insert_nonempty _ _)
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact div_nonneg (mul_nonneg (by norm_num) (modulus_nonneg X _)) hp.le
    · obtain ⟨x, y, f, g, hx, hy, hf, hg, rfl⟩ := hu
      have hf' := hf.2
      have hg' := hg.2
      rw [map_add, map_smul, smul_eq_mul] at hf'
      rw [map_sub, map_smul, smul_eq_mul] at hg'
      have ha := (abs_le.mp (abs_apply_le f hf.1 (x + (b*t) • y))).2
      have hc := (abs_le.mp (abs_apply_le g hg.1 (x - (b*t) • y))).2
      rw [map_add, map_smul, smul_eq_mul] at ha
      rw [map_sub, map_smul, smul_eq_mul] at hc
      have h0 := symmetricIncrement_nonneg (y := y) hx t
      have hbnd : symmetricIncrement x y (b*t) ≤ modulus X (b*t) :=
        le_csSup hmB (Set.mem_insert_of_mem _ ⟨x, y, hx, hy, rfl⟩)
      unfold symmetricIncrement at h0 hbnd
      apply (le_div_iff₀ hp).2
      nlinarith only [hf', hg', ha, hc, h0, hbnd]
  simpa [mul_comm] using (le_div_iff₀ hp).1 h


/-- Convex chord estimate along one side of a real affine line. -/
theorem norm_segment_le (x y : X) {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖x + s • y‖ ≤ (1 - s/t) * ‖x‖ + (s/t) * ‖x + t • y‖ := by
  have ha : 0 ≤ s/t := div_nonneg hs ht.le
  have hb : s/t ≤ 1 := (div_le_iff₀ ht).2 (by simpa using hst)
  have hm : (s/t)*t = s := div_mul_cancel₀ _ ht.ne'
  have hv : x + s • y = (1 - s/t) • x + (s/t) • (x + t • y) := by
    rw [smul_add, smul_smul, hm, ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
  rw [hv]
  calc
    _ ≤ ‖(1 - s/t) • x‖ + ‖(s/t) • (x + t • y)‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                    abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg ha]

/-- The affine majorant on the positive side used in the Poisson upper bound. -/
theorem norm_le_one_add_slope {x y : X} {f : X →L[ℝ] ℝ} {s t : ℝ}
    (hx : ‖x‖ = 1) (hf : Norms f (x + t • y)) (ht : 0 < t)
    (hs : 0 ≤ s) (hst : s ≤ t) : ‖x+s • y‖ ≤ 1 + s * f y := by
  have hfx := (abs_le.mp (abs_apply_le f hf.1 x)).2
  have he := hf.2
  rw [map_add, map_smul, smul_eq_mul] at he
  have hend : ‖x + t • y‖ ≤ 1 + t * f y := by linarith
  calc
    _ ≤ (1 - s/t) * ‖x‖ + (s/t) * ‖x+t • y‖ := norm_segment_le x y ht hs hst
    _ ≤ (1 - s/t) + (s/t) * (1 + t * f y) := by
      rw [hx, mul_one]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hend (div_nonneg hs ht.le)) _
    _ = _ := by field_simp; ring

/-- The corresponding negative half of the affine majorant. -/
theorem norm_sub_le_one_sub_slope {x y : X} {f : X →L[ℝ] ℝ} {s t : ℝ}
    (hx : ‖x‖ = 1) (hf : Norms f (x - t • y)) (ht : 0 < t)
    (hs : 0 ≤ s) (hst : s ≤ t) : ‖x-s • y‖ ≤ 1 - s * f y := by
  have h := norm_le_one_add_slope (y := -y) hx (by simpa [sub_eq_add_neg] using hf) ht hs hst
  simpa [sub_eq_add_neg] using h

theorem symmetricIncrement_chord {x y : X} (hx : ‖x‖ = 1)
    {s t : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hst : s ≤ t) :
    symmetricIncrement x y s ≤ (s/t) * symmetricIncrement x y t := by
  have h₁ := norm_segment_le x y ht hs hst
  have h₂ := norm_segment_le x (-y) ht hs hst
  simp only [smul_neg, ← sub_eq_add_neg, hx, mul_one] at h₁ h₂
  unfold symmetricIncrement
  linarith only [h₁, h₂]

theorem modulus_ratio_mono (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : modulus X s / s ≤ modulus X t / t := by
  have ht : 0 < t := hs.trans_le hst
  have hb : BddAbove (insert 0 {u : ℝ | ∃ x y : X,
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ u = symmetricIncrement x y t}) := by
    use t
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · exact ht.le
    · obtain ⟨x,y,hx,hy,rfl⟩ := hu
      exact symmetricIncrement_le hx hy ht.le
  apply (div_le_iff₀ hs).2
  apply csSup_le (Set.insert_nonempty _ _)
  intro u hu
  rcases Set.mem_insert_iff.mp hu with rfl | hu
  · exact mul_nonneg (div_nonneg (modulus_nonneg X _) ht.le) hs.le
  · obtain ⟨x,y,hx,hy,rfl⟩ := hu
    have hu₀ : symmetricIncrement x y t ≤ modulus X t :=
      le_csSup hb (Set.mem_insert_of_mem _ ⟨x,y,hx,hy,rfl⟩)
    calc
      _ ≤ s/t * symmetricIncrement x y t := symmetricIncrement_chord hx ht hs.le hst
      _ ≤ s/t * modulus X t := mul_le_mul_of_nonneg_left hu₀ (div_nonneg hs.le ht.le)
      _ = _ := by ring

/-- Reweight a supporting functional while keeping it inside the dual unit ball. -/
theorem normalize_functional {x : X} (f : X →L[ℝ] ℝ) (hf : ‖f‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hx : r ≤ f x) :
    ‖(r / f x) • f‖ ≤ 1 ∧ ((r / f x) • f) x = r := by
  have hfx : 0 < f x := hr.trans_le hx
  have hs : 0 ≤ r / f x := div_nonneg hr.le hfx.le
  constructor
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    calc
      _ ≤ (r / f x) * 1 := mul_le_mul_of_nonneg_left hf hs
      _ ≤ 1 := by rw [mul_one]; exact (div_le_iff₀ hfx).2 (by simpa using hx)
  · simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact div_mul_cancel₀ _ hfx.ne'

/-- The actual nearby norming functionals admit a common value `1 - 2t`. -/
theorem nearby_common_value {x y : X} {t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : 0 ≤ t) (hlt : t < 1/2) {f g : X →L[ℝ] ℝ}
    (hf : Norms f (x+t • y)) (hg : Norms g (x-t • y)) :
    1-2*t ≤ f x ∧ 1-2*t ≤ g x ∧
    ∃ f' g' : X →L[ℝ] ℝ, ‖f'‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧
      f' x = 1-2*t ∧ g' x = 1-2*t ∧
      (∀ z, f' z = ((1-2*t) / f x) * f z) ∧
      (∀ z, g' z = ((1-2*t) / g x) * g z) := by
  have hback₁ := norm_sub_le (x+t • y) (t • y)
  have hback₂ := norm_add_le (x-t • y) (t • y)
  rw [add_sub_cancel_right, hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hy, mul_one] at hback₁
  rw [sub_add_cancel, hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hy, mul_one] at hback₂
  have hfy := (abs_le.mp (abs_apply_le f hf.1 y)).2
  have hgy := (abs_le.mp (abs_apply_le g hg.1 y)).1
  have hf' := hf.2
  have hg' := hg.2
  rw [map_add, map_smul, smul_eq_mul] at hf'
  rw [map_sub, map_smul, smul_eq_mul] at hg'
  have hlf : 1-2*t ≤ f x := by
    have ha := mul_le_mul_of_nonneg_left hfy ht
    rw [hy, mul_one] at ha
    linarith only [hf', hback₁, ha]
  have hlg : 1-2*t ≤ g x := by
    have ha := mul_le_mul_of_nonneg_left hgy ht
    rw [hy, mul_neg, mul_one] at ha
    linarith only [hg', hback₂, ha]
  have hpos : 0 < 1-2*t := by linarith
  obtain ⟨hfN,hfV⟩ := normalize_functional f hf.1 hpos hlf
  obtain ⟨hgN,hgV⟩ := normalize_functional g hg.1 hpos hlg
  exact ⟨hlf, hlg, _, _, hfN, hgN, hfV, hgV, fun _ => rfl, fun _ => rfl⟩


/-- The right-hand derivative of the modulus at zero, defined by a real infimum. -/
def initialSlope (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : ℝ :=
  sInf (Set.range fun t : Set.Ioi (0 : ℝ) => modulus X (t : ℝ) / (t : ℝ))

private theorem ratioRange_bdd (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    BddBelow (Set.range fun t : Set.Ioi (0 : ℝ) => modulus X (t : ℝ) / (t : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact div_nonneg (modulus_nonneg X _) t.property.le

theorem initialSlope_le_ratio (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {t : ℝ} (ht : 0 < t) : initialSlope X ≤ modulus X t / t :=
  csInf_le (ratioRange_bdd X) ⟨⟨t, ht⟩, rfl⟩

theorem initialSlope_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    0 ≤ initialSlope X := by
  apply le_csInf
  · exact ⟨modulus X 1 / 1, ⟨(⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)), rfl⟩⟩
  · rintro z ⟨t,rfl⟩
    exact div_nonneg (modulus_nonneg X _) t.property.le

theorem modulus_ratio_tendsto (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Tendsto (fun t : ℝ => modulus X t / t) (𝓝[Set.Ioi 0] 0) (𝓝 (initialSlope X)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hn : (Set.range fun t : Set.Ioi (0 : ℝ) => modulus X (t : ℝ) / (t : ℝ)).Nonempty :=
    ⟨modulus X 1 / 1, ⟨(⟨1, by norm_num⟩ : Set.Ioi (0 : ℝ)), rfl⟩⟩
  obtain ⟨u,⟨a,rfl⟩,ha⟩ := exists_lt_of_csInf_lt hn
    (show initialSlope X < initialSlope X + ε by linarith)
  refine ⟨(a:ℝ), a.property, ?_⟩
  intro t ht hd
  have ht' : 0 < t := ht
  have hta : t < (a:ℝ) := by simpa [Real.dist_eq, abs_of_pos ht'] using hd
  have hlow := initialSlope_le_ratio X ht'
  have hhi := modulus_ratio_mono X ht' hta.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-- Exact identification of the nearby width: no compactness or dimension hypothesis. -/
theorem width_tendsto_twice_initialSlope (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    Tendsto (width X) (𝓝[Set.Ioi 0] 0) (𝓝 (2 * initialSlope X)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let b : ℝ := 1 + 8/ε
  have hb : 1 < b := by unfold b; linarith [show 0 < 8/ε by positivity]
  have hb₀ : 0 < b := by linarith
  have herr : 2 / (b-1) = ε/4 := by
    have he : ε ≠ 0 := hε.ne'
    unfold b
    field_simp
    ring
  obtain ⟨δ,hδ,hnear⟩ := Metric.tendsto_nhdsWithin_nhds.1 (modulus_ratio_tendsto X)
    (ε/4) (by positivity)
  refine ⟨δ/b, div_pos hδ hb₀, ?_⟩
  intro t ht htd
  have ht₀ : 0 < t := ht
  have hbt₀ : 0 < b*t := mul_pos hb₀ ht₀
  have hlt : t < δ/b := by simpa [Real.dist_eq, abs_of_pos ht₀] using htd
  have hbtd : b*t < δ := by
    have hh := (lt_div_iff₀ hb₀).1 hlt
    simpa [mul_comm] using hh
  have hn := @hnear (b*t) hbt₀ (by simpa [Real.dist_eq, abs_mul, abs_of_pos hb₀, abs_of_pos ht₀] using hbtd)
  rw [Real.dist_eq] at hn
  have hlo : 2*initialSlope X ≤ width X t := by
    have h := initialSlope_le_ratio X ht₀
    have h₂ := twice_modulus_le_mul_width X ht₀
    apply (le_div_iff₀ ht₀).1 at h
    apply (mul_le_mul_iff_left₀ ht₀).1
    nlinarith only [h,h₂]
  have hhi : width X t ≤ 2 * (modulus X (b*t) / (b*t)) + ε/4 := by
    have hp : 0 < (b-1)*t := mul_pos (sub_pos.mpr hb) ht₀
    have hu := dilation_mul_width_le X ht₀ hb
    have hq : modulus X (b*t)/(b*t) ≤ 1 :=
      (div_le_iff₀ hbt₀).2 (by simpa using modulus_le X hbt₀.le)
    calc
      _ ≤ 2*modulus X (b*t)/((b-1)*t) :=
        (le_div_iff₀ hp).2 (by simpa [mul_comm] using hu)
      _ = 2*(modulus X (b*t)/(b*t)) +
          (2/(b-1))*(modulus X (b*t)/(b*t)) := by
        field_simp [hb₀.ne', ht₀.ne', (sub_pos.mpr hb).ne']
        ring
      _ ≤ _ := by
        rw [← herr]
        have hq' := mul_le_mul_of_nonneg_left hq (div_nonneg (by norm_num) (sub_nonneg.mpr hb.le) : 0 ≤ 2/(b-1))
        linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith [(abs_lt.mp hn).2]


/-- A two-sided linear majorant for the norm of the real affine slice. -/
theorem norm_slice_le_piecewise {x y : X} {f g : X →L[ℝ] ℝ} {t u : ℝ}
    (hx : ‖x‖ = 1) (hf : Norms f (x+t • y)) (hg : Norms g (x-t • y))
    (ht : 0 < t) (hu : |u| ≤ t) :
    ‖x+u • y‖ ≤ if 0 ≤ u then 1+u*f y else 1+u*g y := by
  split_ifs with h
  · exact norm_le_one_add_slope hx hf ht h ((abs_le.mp hu).2)
  · have h₁ : 0 ≤ -u := by linarith
    have h₂ : -u ≤ t := by linarith [(abs_le.mp hu).1]
    have h₃ := norm_sub_le_one_sub_slope hx hg ht h₁ h₂
    simpa [sub_eq_add_neg] using h₃

/-- Dividing by the value at the central point perturbs the slope by O(t). -/
theorem normalized_slope_error {a u t : ℝ} (ht : 0 ≤ t) (hlt : t < 1/2)
    (ha : |a| ≤ 1) (hu : 1-2*t ≤ u) (hu' : u ≤ 1) :
    |a/u-a| ≤ 2*t/(1-2*t) := by
  have hp : 0 < 1-2*t := by linarith
  have hu₀ : 0 < u := hp.trans_le hu
  have he : a/u-a = a*(1-u)/u := by field_simp
  rw [he, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu'), abs_of_pos hu₀]
  calc
    _ ≤ (1-u)/u := by
      apply div_le_div_of_nonneg_right _ hu₀.le
      simpa using (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu'))
    _ ≤ (2*t)/u := div_le_div_of_nonneg_right (by linarith) hu₀.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hp hu

/-- All finite-scale data of the normalized two-functional lower witness. -/
theorem nearby_normalized_pair {x y : X} {t : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ht : 0 ≤ t) (hlt : t < 1/2) {f g : X →L[ℝ] ℝ}
    (hf : Norms f (x+t • y)) (hg : Norms g (x-t • y)) :
    ∃ f' g' : X →L[ℝ] ℝ, ‖f'‖ ≤ 1 ∧ ‖g'‖ ≤ 1 ∧
      f' x = 1-2*t ∧ g' x = 1-2*t ∧
      ∃ a b : ℝ, (∀ s : ℝ, f' (x+s • y) = (1-2*t)*(1+a*s)) ∧
        (∀ s : ℝ, g' (x+s • y) = (1-2*t)*(1+b*s)) ∧
        |(a-b) - (f y-g y)| ≤ 4*t/(1-2*t) := by
  obtain ⟨hfx,hgx,f',g',hfN,hgN,hfV,hgV,hf',hg'⟩ :=
    nearby_common_value hx hy ht hlt hf hg
  let a : ℝ := f y / f x
  let b : ℝ := g y / g x
  have hfa : |f y| ≤ 1 := by simpa only [hy] using abs_apply_le f hf.1 y
  have hga : |g y| ≤ 1 := by simpa only [hy] using abs_apply_le g hg.1 y
  have hfp : f x ≤ 1 := by simpa only [hx] using (abs_le.mp (abs_apply_le f hf.1 x)).2
  have hgp : g x ≤ 1 := by simpa only [hx] using (abs_le.mp (abs_apply_le g hg.1 x)).2
  refine ⟨f',g',hfN,hgN,hfV,hgV,a,b,?_,?_,?_⟩
  · intro s
    rw [map_add, map_smul, smul_eq_mul, hfV, hf']
    unfold a
    ring
  · intro s
    rw [map_add, map_smul, smul_eq_mul, hgV, hg']
    unfold b
    ring
  · rw [show (a-b)-(f y-g y) = (a-f y)+(g y-b) by ring]
    calc
      _ ≤ |a-f y| + |g y-b| := abs_add_le _ _
      _ = |a-f y| + |b-g y| := by rw [abs_sub_comm (g y) b]
      _ ≤ 2*t/(1-2*t) + 2*t/(1-2*t) :=
        add_le_add (normalized_slope_error ht hlt hfa hfx hfp)
          (normalized_slope_error ht hlt hga hgx hgp)
      _ = _ := by ring

end FHKL.NormGeometry
