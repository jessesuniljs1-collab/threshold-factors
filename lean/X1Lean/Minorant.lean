import Mathlib

open Real Set MeasureTheory
namespace X1
noncomputable section

def minorant (y : ℝ) := cos (√(min y (π ^ 2)))

theorem minorant_eq (y : ℝ) :
    minorant y = if y ≤ π ^ 2 then cos (√y) else -1 := by
  unfold minorant
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), sqrt_sq pi_pos.le, cos_pi]

theorem cos_sqrt_convex : ConvexOn ℝ (Icc 0 (π ^ 2)) (fun y => cos (√y)) := by
  have d (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => cos (√y)) (-(sin (√x) / √x) / 2) x := by
    convert ((hasDerivAt_id' x).sqrt hx.ne').cos using 1; ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc _ _) (by fun_prop)
  · rw [interior_Icc]
    exact fun x hx => (d x hx.1).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro x hx y hy h
  rw [(d x hx.1).deriv, (d y hy.1).deriv]
  have mem (z : ℝ) (hz : z ∈ Ioo 0 (π ^ 2)) : √z ∈ Icc 0 π \ ({0} : Set ℝ) :=
    ⟨⟨sqrt_nonneg _, sqrt_le_iff.mpr ⟨pi_pos.le, hz.2.le⟩⟩, (sqrt_pos.mpr hz.1).ne'⟩
  have hs := strictConcaveOn_sin_Icc.concaveOn.slope_anti
    (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩) (mem x hx) (mem y hy) (sqrt_le_sqrt h)
  simp only [slope_def_field, sin_zero, sub_zero] at hs
  linarith

theorem minorant_convex : ConvexOn ℝ (Ici 0) minorant := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have mem (z : ℝ) (hz : z ∈ Ici (0 : ℝ)) : min z (π ^ 2) ∈ Icc 0 (π ^ 2) :=
    ⟨le_min hz (sq_nonneg _), min_le_right _ _⟩
  have h := cos_sqrt_convex.1 (mem x hx) (mem y hy) ha hb hab
  refine le_trans ?_ (cos_sqrt_convex.2 (mem x hx) (mem y hy) ha hb hab)
  apply antitoneOn_cos
  · exact ⟨sqrt_nonneg _, sqrt_le_iff.mpr ⟨pi_pos.le, h.2⟩⟩
  · exact ⟨sqrt_nonneg _, sqrt_le_iff.mpr ⟨pi_pos.le, min_le_right _ _⟩⟩
  apply sqrt_le_sqrt
  exact le_min (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)) h.2

theorem minorant_le_cos (t x : ℝ) : minorant (t ^ 2 * x ^ 2) ≤ cos (t * x) := by
  rw [minorant_eq, ← mul_pow]
  split_ifs
  · rw [sqrt_sq_eq_abs, cos_abs]
  · exact neg_one_le_cos _

theorem cosine_jensen (μ : Measure ℝ) [IsProbabilityMeasure μ] (t σ : ℝ)
    (hi : Integrable (fun x : ℝ => x ^ 2) μ) (hm : ∫ x, x ^ 2 ∂μ = σ ^ 2)
    (h : t * σ ∈ Icc 0 π) : cos (t * σ) ≤ ∫ x, cos (t * x) ∂μ := by
  have ic (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun x => cos (f x)) μ :=
    (integrable_const (1 : ℝ)).mono' (continuous_cos.comp hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa using abs_cos_le_one (f x))
  have hc : Continuous minorant := by unfold minorant; fun_prop
  have ig : Integrable (minorant ∘ fun x : ℝ => t ^ 2 * x ^ 2) μ :=
    ic (fun x => √(min (t ^ 2 * x ^ 2) (π ^ 2))) (by fun_prop)
  have hj := minorant_convex.map_integral_le hc.continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x : ℝ => show t ^ 2 * x ^ 2 ∈ Ici (0 : ℝ) from
      mem_Ici.mpr (mul_nonneg (sq_nonneg t) (sq_nonneg x))) (hi.const_mul (t ^ 2)) ig
  rw [integral_const_mul, hm, ← mul_pow, minorant_eq, ite_eq_left (pow_le_pow_left₀ h.1 h.2 2),
    sqrt_sq h.1] at hj
  exact hj.trans (integral_mono ig (ic (fun x => t * x) (by fun_prop)) (minorant_le_cos t))

#print axioms minorant_eq
#print axioms cos_sqrt_convex
#print axioms minorant_convex
#print axioms minorant_le_cos
#print axioms cosine_jensen
end
end X1
