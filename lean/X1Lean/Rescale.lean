import X1Lean.LaplaceBoundary

/-! Round 12 (Claude): mean-one rescaling preserves the rational Laplace class.
If `ν` is a probability law on `[0, ∞)` with finite second moment, positive mean `m` and a reduced Laplace
fraction of type `(N, N)`, then `ν.map (· / m)` lies in `RationalLaplaceLaw N` and its variance is
`Var ν / m²`. This is the normalization step of the sharpness construction (Codex 12L). -/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal NNReal
namespace X1
noncomputable section

/-- The rescaled probability measure `ν.map (· / m)`. -/
def rescaleLaw (ν : ProbabilityMeasure ℝ) (m : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(ν : Measure ℝ).map (fun x => x / m),
    (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable fun x : ℝ => x / m).aemeasurable).mpr inferInstance⟩

lemma rescaleLaw_coe (ν : ProbabilityMeasure ℝ) (m : ℝ) :
    (rescaleLaw ν m : Measure ℝ) = (ν : Measure ℝ).map (fun x => x / m) := rfl

lemma laplaceLaw_rescale (ν : ProbabilityMeasure ℝ) (m : ℝ) (z : ℂ) :
    laplaceLaw (rescaleLaw ν m : Measure ℝ) z = laplaceLaw (ν : Measure ℝ) (z / m) := by
  rw [laplaceLaw, laplaceLaw, rescaleLaw_coe,
    integral_map (by fun_prop : Measurable fun x : ℝ => x / m).aemeasurable (by fun_prop)]
  congr 1
  funext x
  congr 1
  push_cast
  ring

/-- Polynomial substitution `X ↦ X / m`. -/
def scaleSubst (m : ℝ) : ℂ[X] := C ((m : ℂ)⁻¹) * X

lemma eval_comp_scaleSubst (P : ℂ[X]) (m : ℝ) (z : ℂ) :
    (P.comp (scaleSubst m)).eval z = P.eval (z / m) := by
  rw [eval_comp]
  simp only [scaleSubst, eval_mul, eval_C, eval_X]
  rw [div_eq_mul_inv, mul_comm]

lemma natDegree_comp_scaleSubst_le (P : ℂ[X]) (m : ℝ) :
    (P.comp (scaleSubst m)).natDegree ≤ P.natDegree := by
  refine (natDegree_comp_le).trans ?_
  have h : (scaleSubst m).natDegree ≤ 1 := by
    unfold scaleSubst
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc P.natDegree * (scaleSubst m).natDegree ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ h
    _ = P.natDegree := mul_one _

lemma isCoprime_comp_scaleSubst {P Q : ℂ[X]} (h : IsCoprime P Q) (m : ℝ) :
    IsCoprime (P.comp (scaleSubst m)) (Q.comp (scaleSubst m)) := by
  exact h.map (compRingHom (scaleSubst m))

/-- Mean-one rescaling preserves `RationalLaplaceLaw N`. -/
theorem rationalLaplaceLaw_rescale {N : ℕ} (ν : ProbabilityMeasure ℝ)
    (h2 : MemLp (id : ℝ → ℝ) 2 (ν : Measure ℝ))
    (hs : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (hm : 0 < ∫ x, id x ∂(ν : Measure ℝ))
    (hr : ∃ P Q : ℂ[X], P.natDegree ≤ N ∧ Q.natDegree ≤ N ∧ IsCoprime P Q ∧
      ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw (ν : Measure ℝ) z * Q.eval z) :
    RationalLaplaceLaw N (rescaleLaw ν (∫ x, id x ∂(ν : Measure ℝ))) := by
  set m := ∫ x, id x ∂(ν : Measure ℝ) with hm_def
  have hmeas : AEMeasurable (fun x : ℝ => x / m) (ν : Measure ℝ) := by fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- second moment
    rw [rescaleLaw_coe, memLp_map_measure_iff (by fun_prop) hmeas]
    have : ((id : ℝ → ℝ) ∘ fun x : ℝ => x / m) = fun x => (m⁻¹) * id x := by
      funext x; simp [div_eq_inv_mul]
    rw [this]
    exact h2.const_mul _
  · -- mean one
    rw [rescaleLaw_coe, integral_map hmeas (by fun_prop)]
    simp only [id]
    rw [integral_div]
    exact div_self hm.ne'
  · -- support in [0, ∞)
    rw [rescaleLaw_coe, ae_map_iff hmeas measurableSet_Ici]
    exact hs.mono fun x hx => div_nonneg hx hm.le
  · obtain ⟨P, Q, hP, hQ, hc, he⟩ := hr
    refine ⟨P.comp (scaleSubst m), Q.comp (scaleSubst m),
      (natDegree_comp_scaleSubst_le P m).trans hP, (natDegree_comp_scaleSubst_le Q m).trans hQ,
      isCoprime_comp_scaleSubst hc m, fun z hz => ?_⟩
    rw [eval_comp_scaleSubst, eval_comp_scaleSubst, laplaceLaw_rescale]
    apply he
    have : (z / (m : ℂ)).re = z.re / m := by
      simp
    rw [this]
    exact div_pos hz hm

/-- The variance of the rescaled law. -/
theorem variance_rescale (ν : ProbabilityMeasure ℝ) (m : ℝ) :
    variance id (rescaleLaw ν m : Measure ℝ) = variance id (ν : Measure ℝ) / m ^ 2 := by
  rw [rescaleLaw_coe, variance_map (by fun_prop)
    (by fun_prop : AEMeasurable (fun x : ℝ => x / m) (ν : Measure ℝ))]
  have : ((id : ℝ → ℝ) ∘ fun x : ℝ => x / m) = fun x => (m⁻¹) * id x := by
    funext x; simp [div_eq_inv_mul]
  rw [this, variance_const_mul]
  rw [inv_pow, div_eq_inv_mul]

end
end X1

#print axioms X1.rationalLaplaceLaw_rescale
#print axioms X1.variance_rescale
