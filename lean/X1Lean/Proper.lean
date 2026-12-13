import X1Lean.Crossings

/-! Removing the limiting constant from a rational characteristic function. -/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal
namespace X1
noncomputable section

/-- A rational transform which vanishes at infinity loses one unit of numerator degree. -/
theorem numerator_degree_of_vanishing {f : ℝ → ℂ} {N : ℕ} (hN : 0 < N)
    {P Q : ℂ[X]} (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N)
    (H : ∀ᶠ t : ℝ in atTop, P.eval (t : ℂ) = f t * Q.eval (t : ℂ))
    (hl : Tendsto f atTop (𝓝 0)) : P.natDegree ≤ N-1 := by
  have he (t : ℝ) (ht : t ≠ 0) (ht' : P.eval (t : ℂ) = f t * Q.eval (t : ℂ)) :
      (P.reflect N).eval (↑(t⁻¹) : ℂ) = f t * (Q.reflect N).eval (↑(t⁻¹) : ℂ) := by
    let := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr ht)
    have hP := eval₂_reflect_mul_pow (RingHom.id ℂ) (t : ℂ) N P hp
    have hQ := eval₂_reflect_mul_pow (RingHom.id ℂ) (t : ℂ) N Q hq
    rw [eval₂_id, eval₂_id, invOf_eq_inv, ← Complex.ofReal_inv] at hP hQ
    apply mul_right_cancel₀ (pow_ne_zero N (Complex.ofReal_ne_zero.mpr ht))
    rw [mul_assoc, hP, hQ, ht']
  have ht0 := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hP0 := ((P.reflect N).continuous.continuousAt.tendsto).comp ht0
  have hQ0 := ((Q.reflect N).continuous.continuousAt.tendsto).comp ht0
  have hzero : (P.reflect N).eval 0 = 0 := by
    apply tendsto_nhds_unique hP0
    apply ((zero_mul ((Q.reflect N).eval (0 : ℂ))) ▸ (hl.mul hQ0)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ), H] with t ht ht'
    exact (he t ht.ne' ht').symm
  have hcoeff : P.coeff N = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero] at hzero
    exact hzero
  by_contra! hn
  have heq : P.natDegree = N := by omega
  have hlead : P.leadingCoeff = 0 := by simpa [leadingCoeff, heq] using hcoeff
  simp [leadingCoeff_eq_zero.mp hlead] at hn

/-- A rational transform which vanishes at infinity is strictly proper at the given budget. -/
theorem ratio_proper_of_vanishing {f : ℝ → ℂ} {N : ℕ} (hN : 0 < N)
    (h : Ratio f Complex.ofReal N N) (hl : Tendsto f atTop (𝓝 0)) :
    Ratio f Complex.ofReal (N-1) N := by
  obtain ⟨P,Q,hp,hq,H⟩ := h
  exact ⟨P,Q,numerator_degree_of_vanishing hN hp hq (Eventually.of_forall fun t => (H t).2) hl,hq,H⟩

#print axioms numerator_degree_of_vanishing
#print axioms ratio_proper_of_vanishing
end
end X1

