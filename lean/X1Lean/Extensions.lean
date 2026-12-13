import X1Lean.RealCore

/-! Interval adaptation of RealCore.order_four and remaining real consequences. -/
open Set Real
namespace X1

theorem order_four_interval (u u' u'' : ℝ → ℝ) (M T : ℝ) (hT : 0 ≤ T)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t)
    (hM : ∀ t ∈ Icc 0 T, |u'' t| ≤ M) (h0 : u 0 = 1) (hT0 : u T = 0) (h0' : u' 0 = 0) (hT' : u' T = 0) :
    4 ≤ M * T ^ 2 := by
  -- φ(t) = u t + M t²/2 has φ'' = u'' + M ≥ 0
  have hφ' : ∀ t, HasDerivAt (fun s => u' s + M * s) (u'' t + M) t := by
    intro t
    convert (hu' t).add ((hasDerivAt_id' t).const_mul M) using 1; ring
  have hmonoφ' : MonotoneOn (fun s => u' s + M * s) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t _ => (hφ' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hφ' t).deriv]
      have := hM t (interior_subset ht)
      linarith [neg_abs_le (u'' t)]
  have hφ : ∀ t, HasDerivAt (fun s => u s + M * s ^ 2 / 2) (u' t + M * t) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => M * s ^ 2 / 2) (M * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul M).div_const 2
      convert this using 1; push_cast; ring
    exact (hu t).add h2
  have hmonoφ : MonotoneOn (fun s => u s + M * s ^ 2 / 2) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun t _ => (hφ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      rw [(hφ t).deriv]
      have := hmonoφ' (left_mem_Icc.mpr hT) ht' ht'.1
      simp only [h0', mul_zero, add_zero] at this
      linarith
  -- ψ(t) = u t - M (T - t)²/2 has ψ'' = u'' - M ≤ 0
  have hψ' : ∀ t, HasDerivAt (fun s => u' s + M * (T - s)) (u'' t - M) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => M * (T - s)) (M * (-1)) t := by
      have := ((hasDerivAt_id t).const_sub T).const_mul M
      simpa using this
    have := (hu' t).add h1
    convert this using 1; ring
  have hantiψ' : AntitoneOn (fun s => u' s + M * (T - s)) (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t _ => (hψ' t).continuousAt.continuousWithinAt
    · exact fun t _ => (hψ' t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hψ' t).deriv]
      have := hM t (interior_subset ht)
      linarith [le_abs_self (u'' t)]
  have hψ : ∀ t, HasDerivAt (fun s => u s - M * (T - s) ^ 2 / 2) (u' t + M * (T - t)) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => M * (T - s) ^ 2 / 2) (M * (2 * (T - t) * (-1)) / 2) t := by
      have hsub : HasDerivAt (fun s : ℝ => T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
      have := ((hsub.pow 2).const_mul M).div_const 2
      convert this using 1; push_cast; ring
    have := (hu t).sub h2
    convert this using 1; ring
  have hmonoψ : MonotoneOn (fun s => u s - M * (T - s) ^ 2 / 2) (Icc 0 T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
    · exact fun t _ => (hψ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hψ t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      rw [(hψ t).deriv]
      have := hantiψ' ht' (right_mem_Icc.mpr hT) ht'.2
      simp only [hT', sub_self, mul_zero, add_zero] at this
      linarith
  have hT2 : (0 : ℝ) ≤ T / 2 := by linarith
  have hm : T / 2 ∈ Icc 0 T := ⟨hT2, by linarith⟩
  have a1 := hmonoφ (left_mem_Icc.mpr hT) hm hm.1
  have a2 := hmonoψ hm (right_mem_Icc.mpr hT) hm.2
  simp only [h0, hT0] at a1 a2
  nlinarith [a1, a2]

theorem order_four_complex (χ : ℝ → ℂ) (σ T : ℝ) (hT : 0 ≤ T) (hc : ContDiff ℝ 2 χ)
    (h0 : χ 0 = 1) (hz : χ T = 0) (hd : deriv χ 0 = 0) (he : deriv χ T = 0)
    (hb : ∀ t ∈ Icc 0 T, ‖deriv (deriv χ) t‖ ≤ σ ^ 2) : 4 ≤ σ ^ 2 * T ^ 2 := by
  have hc' : ContDiff ℝ 1 (deriv χ) := hc.deriv'
  apply order_four_interval (fun t => (χ t).re) (fun t => (deriv χ t).re)
    (fun t => (deriv (deriv χ) t).re) _ _ hT
  · exact fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hc.differentiable (by norm_num) t).hasDerivAt
  · exact fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (hc'.differentiable (by norm_num) t).hasDerivAt
  · exact fun t ht => (Complex.abs_re_le_norm _).trans (hb t ht)
  all_goals simp [h0, hz, hd, he]

theorem g2_strictMono : StrictMono g2 := by
  intro x y h
  unfold g2
  linarith

theorem g3_derivative (x : ℝ) : deriv g3 x = 45*x^2 - 210*x + 259 ∧ 0 < deriv g3 x := by
  have h : HasDerivAt g3 (45*x^2 - 210*x + 259) x := by
    convert ((((hasDerivAt_pow 3 x).const_mul 15).sub
      ((hasDerivAt_pow 2 x).const_mul 105)).add ((hasDerivAt_id' x).const_mul 259)).sub_const 225
      using 1
    · funext y
      simp only [g3, g4, Pi.add_apply, Pi.sub_apply] <;> ring
    · norm_num <;> ring
  rw [h.deriv]
  exact ⟨rfl, by nlinarith [sq_nonneg (3*x - 7)]⟩

theorem g4_derivative (x : ℝ) : deriv g4 x = 315*x^2 - 1680*x + 2352 ∧ 0 < deriv g4 x := by
  have h : HasDerivAt g4 (315*x^2 - 1680*x + 2352) x := by
    convert ((((hasDerivAt_pow 3 x).const_mul 105).sub
      ((hasDerivAt_pow 2 x).const_mul 840)).add ((hasDerivAt_id' x).const_mul 2352)).sub_const 2304
      using 1
    · funext y
      simp only [g3, g4, Pi.add_apply, Pi.sub_apply] <;> ring
    · norm_num <;> ring
  rw [h.deriv]
  exact ⟨rfl, by nlinarith [sq_nonneg (3*x - 8)]⟩

theorem propH_disk (r s : ℝ) (hs : 0 ≤ s)
    (h : ∀ θ : ℝ, 0 ≤ θ → θ < π / (2 * √r) → r * θ - π / 2 < π * s) :
    r ≤ (2*s + 1)^2 := by
  by_cases hr : 0 < r
  · have hp := sqrt_pos.mpr hr
    let θ := π * (2*s + 1) / (2*r)
    have he : θ = π * (2*s + 1) / (2*r) := rfl
    have hn : 0 ≤ θ := by rw [he]; positivity
    have hθ : π / (2 * √r) ≤ θ := by
      by_contra! ht
      have hh := h θ hn ht
      rw [he] at hh
      field_simp at hh
      linarith
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)] at hθ
    have hb : √r ≤ 2*s+1 := by
      apply le_of_mul_le_mul_left _ (show 0 < 2*π*√r by positivity)
      rw [mul_assoc (2*π), ← sq, sq_sqrt hr.le]
      linarith
    exact (sq_sqrt hr.le).symm.le.trans (pow_le_pow_left₀ hp.le hb 2)
  · exact (le_of_not_gt hr).trans (sq_nonneg _)

#print axioms order_four_interval
#print axioms order_four_complex
#print axioms g2_strictMono
#print axioms g3_derivative
#print axioms g4_derivative
#print axioms propH_disk
end X1
