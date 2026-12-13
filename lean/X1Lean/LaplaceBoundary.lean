import X1Lean.RationalLimit

/-! A reduced rational Laplace transform gives the rational characteristic function
used by the variance bounds. The passage to the imaginary axis uses dominated convergence. -/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal
namespace X1
noncomputable section

def laplaceLaw (μ : Measure ℝ) (z : ℂ) :=
  ∫ x : ℝ, Complex.exp (-(z * x)) ∂μ

/-- The boundary value is the characteristic function at the opposite imaginary coordinate. -/
theorem laplaceLaw_boundary (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) :
    Tendsto (fun n : ℕ => laplaceLaw μ (((↑n : ℂ) + 1)⁻¹ - (t : ℂ)*Complex.I))
      atTop (𝓝 (charFun μ t)) := by
  let z (n : ℕ) : ℂ := (((n : ℂ)+1)⁻¹ - (t : ℂ)*Complex.I)
  have hz : Tendsto z atTop (𝓝 (-(t : ℂ)*Complex.I)) := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hc := (Complex.continuous_ofReal.tendsto 0).comp ht
    convert hc.sub (tendsto_const_nhds (x := (t : ℂ)*Complex.I)) using 1
    · ext n
      simp [z]
    · simp
  rw [charFun_apply_real]
  unfold laplaceLaw
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    fun_prop
  · exact integrable_const _
  · intro n
    filter_upwards [hs] with x hx
    have hn : 0 ≤ (((n : ℂ)+1)⁻¹ - (t : ℂ)*Complex.I).re := by
      have hc : ((n : ℂ)+1)⁻¹ = (((n : ℝ)+1)⁻¹ : ℝ) := by push_cast; rfl
      rw [hc]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, sub_zero]
      positivity
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg hn hx)
  · filter_upwards with x
    have hx := Complex.continuous_exp.continuousAt.tendsto.comp ((hz.mul_const (x : ℂ)).neg)
    rw [show -(-(t : ℂ)*Complex.I*(x : ℂ)) = (t : ℂ)*(x : ℂ)*Complex.I by ring] at hx
    exact hx

theorem ratio_of_laplace (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) {P Q : ℂ[X]} {p q : ℕ}
    (hp : P.natDegree ≤ p) (hq : Q.natDegree ≤ q) (hc : IsCoprime P Q)
    (hr : ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw μ z * Q.eval z) :
    Ratio (charFun μ) Complex.ofReal p q := by
  let W : ℂ[X] := C (-Complex.I) * X
  have hw : W.natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  refine ⟨P.comp W, Q.comp W, natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hp hw),
    natDegree_comp_le.trans (by simpa using Nat.mul_le_mul hq hw), ?_⟩
  intro t
  let z (n : ℕ) : ℂ := (((n : ℂ)+1)⁻¹ - (t : ℂ)*Complex.I)
  have hz : Tendsto z atTop (𝓝 (-(t : ℂ)*Complex.I)) := by
    have ht : Tendsto (fun n : ℕ => ((n : ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hc' := (Complex.continuous_ofReal.tendsto 0).comp ht
    convert hc'.sub (tendsto_const_nhds (x := (t : ℂ)*Complex.I)) using 1
    · ext n
      simp [z]
    · simp
  have hp' := (P.continuous.continuousAt.tendsto).comp hz
  have hq' := (Q.continuous.continuousAt.tendsto).comp hz
  have hh := (laplaceLaw_boundary μ hs t).mul hq'
  have hpos (n : ℕ) : 0 < (z n).re := by
    have he : ((n : ℂ)+1)⁻¹ = (((n : ℝ)+1)⁻¹ : ℝ) := by push_cast; rfl
    simp only [z, he, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_self, sub_zero]
    positivity
  have hR : P.eval (-(t : ℂ)*Complex.I) =
      charFun μ t * Q.eval (-(t : ℂ)*Complex.I) := by
    apply tendsto_nhds_unique hp'
    exact hh.congr' (Eventually.of_forall fun n => (hr (z n) (hpos n)).symm)
  have hQ : Q.eval (-(t : ℂ)*Complex.I) ≠ 0 := by
    intro hzero
    have hP : P.eval (-(t : ℂ)*Complex.I) = 0 := by rw [hR, hzero, mul_zero]
    obtain ⟨A,B,hbez⟩ := hc
    have he := congrArg (eval (-(t : ℂ)*Complex.I)) hbez
    simp only [eval_add, eval_mul, eval_one, hP, hzero, mul_zero, add_zero] at he
    exact zero_ne_one he
  simpa [W, neg_mul, mul_comm Complex.I] using And.intro hQ hR

/-- Mean-one laws described by a reduced Laplace fraction of type (N,N).
Nonnegative support and a finite second moment are part of this class. -/
def RationalLaplaceLaw (N : ℕ) (μ : ProbabilityMeasure ℝ) : Prop :=
  MemLp (id : ℝ → ℝ) 2 (μ : Measure ℝ) ∧ (∫ x, id x ∂(μ : Measure ℝ)) = 1 ∧
  (∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) ∧
  ∃ P Q : ℂ[X], P.natDegree ≤ N ∧ Q.natDegree ≤ N ∧ IsCoprime P Q ∧
    ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw (μ : Measure ℝ) z * Q.eval z

theorem rationalLaplaceLaw_to_rational {N : ℕ} {μ : ProbabilityMeasure ℝ}
    (h : RationalLaplaceLaw N μ) : RationalLaw N μ := by
  obtain ⟨hm,ha,hs,P,Q,hP,hQ,hc,hr⟩ := h
  exact ⟨hm,ha,ratio_of_laplace _ hs hP hQ hc hr⟩

theorem liminf_rationalLaplace_variance :
    1 ≤ liminf (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N) atTop :=
  liminf_varianceInf_of_rational _ fun _ _ => rationalLaplaceLaw_to_rational


theorem propH_laplace_order {N : ℕ} {μ : ProbabilityMeasure ℝ}
    (h : RationalLaplaceLaw N μ) :
    1 / (2*(N : ℝ) + 1)^2 ≤ variance id (μ : Measure ℝ) := by
  obtain ⟨hi,hm,hr⟩ := rationalLaplaceLaw_to_rational h
  exact propH_mean_one_order _ hi hm hr

theorem propH_laplace_proper (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) {P Q : ℂ[X]}
    (hp : P.natDegree ≤ N-1) (hq : Q.natDegree ≤ N) (hc : IsCoprime P Q)
    (hr : ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw μ z * Q.eval z) :
    1 / (2*(N : ℝ))^2 ≤ variance id μ :=
  propH_mean_one_proper μ hN hi hm (ratio_of_laplace μ hs hp hq hc hr)

#print axioms propH_laplace_order
#print axioms propH_laplace_proper

#print axioms laplaceLaw_boundary
#print axioms ratio_of_laplace
#print axioms rationalLaplaceLaw_to_rational
#print axioms liminf_rationalLaplace_variance
end
end X1

