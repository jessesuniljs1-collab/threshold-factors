import X1Lean.LaplaceBoundary
import X1Lean.Proper
import X1Lean.Atom

/-! Strict properness after removing any mass at the origin. -/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal
namespace X1
noncomputable section

theorem laplaceLaw_tendsto_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, 0 < x) :
    Tendsto (fun t : ℝ => laplaceLaw μ (t : ℂ)) atTop (𝓝 0) := by
  unfold laplaceLaw
  rw [← integral_zero (α := ℝ) (μ := μ) (G := ℂ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun t => by fun_prop
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    filter_upwards [hs] with x hx
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hx.le))
  · exact integrable_const _
  · filter_upwards [hs] with x hx
    have harg : Tendsto (fun t : ℝ => -(t*x)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hx)
    have hh := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp harg)
    simpa [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg] using hh

theorem propH_laplace_atom_free (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 < x) {P Q : ℂ[X]}
    (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N) (hc : IsCoprime P Q)
    (hr : ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw μ z * Q.eval z) :
    1 / (2*(N : ℝ))^2 ≤ variance id μ := by
  have he : ∀ᶠ t : ℝ in atTop, P.eval (t : ℂ) = laplaceLaw μ (t : ℂ) * Q.eval (t : ℂ) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact hr _ (by simpa using ht)
  have hP := numerator_degree_of_vanishing hN hp hq he (laplaceLaw_tendsto_zero μ hs)
  exact propH_laplace_proper μ hN hi hm (hs.mono fun _ hx => hx.le) hP hq hc hr

theorem laplaceLaw_zero_atom_mixture (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hμ : μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • Measure.dirac 0)
    (hs : ∀ᵐ x ∂ν, 0 ≤ x) (z : ℂ) (hz : 0 ≤ z.re) :
    laplaceLaw μ z = (a : ℂ) * laplaceLaw ν z + (1-(a : ℂ)) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (-(z*x))) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards [hs] with x hx
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact neg_nonpos.mpr (mul_nonneg hz hx)
  rw [laplaceLaw, hμ, integral_add_measure (hi.smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]
  simp [laplaceLaw, Complex.real_smul]

theorem propH_laplace_zero_atom (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : ℝ} {N : ℕ} (hN : 0 < N)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hμ : μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • Measure.dirac 0)
    (hiμ : MemLp (id : ℝ → ℝ) 2 μ) (hiν : MemLp (id : ℝ → ℝ) 2 ν)
    (hm : ∫ x, id x ∂μ = 1) (hs : ∀ᵐ x ∂ν, 0 < x)
    {P Q : ℂ[X]} (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N) (hc : IsCoprime P Q)
    (hr : ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw μ z * Q.eval z) :
    1 / (2*(N : ℝ))^2 ≤ variance id μ := by
  let A : ℂ[X] := C ((a : ℂ)⁻¹) * (P - C (1-(a : ℂ)) * Q)
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hA : A.natDegree ≤ N :=
    natDegree_mul_le.trans (by
      rw [natDegree_C, zero_add]
      exact (natDegree_sub_le_of_le hp (natDegree_mul_le.trans (by simpa using hq))).trans
        (max_le le_rfl le_rfl))
  have hrel : C (a : ℂ) * A + C (1-(a : ℂ)) * Q = P := by
    unfold A
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul, sub_add_cancel]
  have hac : IsCoprime A Q := by
    obtain ⟨U,V,hU⟩ := hc
    refine ⟨U * C (a : ℂ), U * C (1-(a : ℂ)) + V, ?_⟩
    linear_combination hU + U*hrel
  have hrA (z : ℂ) (hz : 0 < z.re) : A.eval z = laplaceLaw ν z * Q.eval z := by
    have h := hr z hz
    rw [laplaceLaw_zero_atom_mixture μ ν ha.le ha1 hμ (hs.mono fun _ hx => hx.le) z hz.le] at h
    simp only [A, eval_mul, eval_C, eval_sub, h]
    field_simp
    ring
  have he : ∀ᶠ t : ℝ in atTop, A.eval (t : ℂ) = laplaceLaw ν (t : ℂ) * Q.eval (t : ℂ) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact hrA _ (by simpa using ht)
  have hP := numerator_degree_of_vanishing hN hA hq he (laplaceLaw_tendsto_zero ν hs)
  exact propH_zero_atom_mixture μ ν hN ha ha1 hμ hiμ hiν hm
    (ratio_of_laplace ν (hs.mono fun _ hx => hx.le) hP hq hac hrA)


/-- A nonnegative mean-one law splits into its atom at zero and a probability
law on the strictly positive reals. -/
theorem positive_component (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∃ (a : ℝ) (ν : Measure ℝ), IsProbabilityMeasure ν ∧ 0 < a ∧ a ≤ 1 ∧
      μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • Measure.dirac 0 ∧
      MemLp (id : ℝ → ℝ) 2 ν ∧ ∀ᵐ x ∂ν, 0 < x := by
  let E : Set ℝ := {0}ᶜ
  have hE : MeasurableSet E := (measurableSet_singleton _).compl
  let w := μ E
  have hw1 : w ≤ 1 := prob_le_one
  have hsplit : μ.restrict E + μ {0} • Measure.dirac 0 = μ := by
    rw [← Measure.restrict_singleton, ← show Eᶜ = ({0} : Set ℝ) by simp [E],
      Measure.restrict_add_restrict_compl hE]
  have hw : w ≠ 0 := by
    intro hz
    have hzero : μ.restrict E = 0 := Measure.restrict_eq_zero.mpr hz
    rw [hzero, zero_add] at hsplit
    have he : (∫ x, id x ∂μ) = 0 := by
      rw [← hsplit, integral_smul_measure, integral_dirac]
      simp
    exact zero_ne_one (he.symm.trans hm)
  have hwt : w ≠ ∞ := hw1.trans_lt ENNReal.one_lt_top |>.ne
  let a := w.toReal
  let ν := w⁻¹ • μ.restrict E
  have hν : IsProbabilityMeasure ν := by
    constructor
    change (w⁻¹ • μ.restrict E) univ = 1
    rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel hw hwt]
  have hmass : w • ν = μ.restrict E := by
    change w • (w⁻¹ • μ.restrict E) = _
    rw [smul_smul, ENNReal.mul_inv_cancel hw hwt, one_smul]
  have ha : ENNReal.ofReal a = w := ENNReal.ofReal_toReal hwt
  have he : μ {0} = ENNReal.ofReal (1-a) := by
    rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one, ha]
    rw [show w = μ ({0} : Set ℝ)ᶜ by rfl, measure_compl (measurableSet_singleton _)
      (measure_ne_top μ _), measure_univ, ENNReal.sub_sub_cancel ENNReal.one_ne_top (prob_le_one : μ {0} ≤ 1)]
  refine ⟨a,ν,hν,ENNReal.toReal_pos hw hwt,?_,?_,?_,?_⟩
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top hw1
  · rw [ha, hmass, ← he, hsplit]
  · exact (hi.restrict E).smul_measure (ENNReal.inv_ne_top.mpr hw)
  · apply Measure.ae_smul_measure _ w⁻¹
    filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem hE] with x hx hxe
    exact lt_of_le_of_ne hx (Ne.symm hxe)

theorem propH_laplace_all (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) {P Q : ℂ[X]}
    (hp : P.natDegree ≤ N) (hq : Q.natDegree ≤ N) (hc : IsCoprime P Q)
    (hr : ∀ z : ℂ, 0 < z.re → P.eval z = laplaceLaw μ z * Q.eval z) :
    1 / (2*(N : ℝ))^2 ≤ variance id μ := by
  obtain ⟨a,ν,hν,ha,ha1,hμ,hiν,hsν⟩ := positive_component μ hi hm hs
  exact propH_laplace_zero_atom μ ν hN ha ha1 hμ hi hiν hm hsν hp hq hc hr


theorem propH_varianceInf_laplace {N : ℕ} (hN : 0 < N) :
    ENNReal.ofReal (1 / (2*(N : ℝ))^2) ≤ varianceInf RationalLaplaceLaw N := by
  unfold varianceInf
  apply le_iInf
  intro μ
  obtain ⟨hi,hm,hs,P,Q,hp,hq,hc,hr⟩ := μ.property
  exact ENNReal.ofReal_le_ofReal (propH_laplace_all _ hN hi hm hs hp hq hc hr)

#print axioms propH_varianceInf_laplace

#print axioms positive_component
#print axioms propH_laplace_all

#print axioms laplaceLaw_tendsto_zero
#print axioms propH_laplace_atom_free
#print axioms laplaceLaw_zero_atom_mixture
#print axioms propH_laplace_zero_atom
end
end X1

