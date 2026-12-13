import X1Lean.LaplaceBoundary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! Round 12 (Claude): the class `RationalLaplaceLaw N` is nonempty for every `N ≥ 1`.
The standard exponential law has mean one, finite second moment, support in `[0, ∞)` and
Laplace transform `1/(1+z)`, a reduced fraction of type `(0,1)`. Hence `varianceInf` is finite,
so the liminf theorem `liminf_rationalLaplace_variance` is not vacuous. -/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal NNReal
namespace X1
noncomputable section

/-- The exponential density `e^{-x}` as an `ℝ≥0`-valued function. -/
def expDens (x : ℝ) : ℝ≥0 := ⟨Real.exp (-x), (Real.exp_pos _).le⟩

lemma coe_expDens (x : ℝ) : (expDens x : ℝ) = Real.exp (-x) := rfl

lemma measurable_expDens : Measurable expDens :=
  (Real.measurable_exp.comp measurable_neg).subtype_mk

/-- The standard exponential law, as a measure on `ℝ`. -/
def expMeas : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => (expDens x : ℝ≥0∞))

lemma integrableOn_exp_neg_mul_pow (n : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ n) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]

lemma integral_expMeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ x, g x ∂expMeas = ∫ x in Ioi (0 : ℝ), Real.exp (-x) • g x := by
  rw [expMeas, integral_withDensity_eq_integral_smul measurable_expDens]
  rfl

instance : IsProbabilityMeasure expMeas := by
  constructor
  rw [expMeas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := integrableOn_exp_neg_mul_pow 0
  simp only [pow_zero, mul_one] at h1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => Real.exp (-x) :=
    Eventually.of_forall fun x => (Real.exp_pos _).le
  have := ofReal_integral_eq_lintegral_ofReal h1 hnn
  rw [integral_exp_neg_Ioi_zero, ENNReal.ofReal_one] at this
  rw [this]
  refine lintegral_congr fun x => ?_
  exact (ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos (-x)).le).symm

/-- The standard exponential law as a probability measure. -/
def expLaw : ProbabilityMeasure ℝ := ⟨expMeas, inferInstance⟩

lemma expLaw_coe : (expLaw : Measure ℝ) = expMeas := rfl

lemma laplaceLaw_expMeas {z : ℂ} (hz : 0 < z.re) :
    laplaceLaw expMeas z = 1 / (1 + z) := by
  rw [laplaceLaw, integral_expMeas]
  have hre : (-(1 + z)).re < 0 := by simp; linarith
  have hne : (1 + z) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have key : ∀ x : ℝ, (Real.exp (-x)) • Complex.exp (-(z * x)) = Complex.exp (-(1 + z) * x) := by
    intro x
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [key]
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

lemma integral_id_expMeas : ∫ x, id x ∂expMeas = 1 := by
  rw [integral_expMeas]
  have h := Real.Gamma_eq_integral (s := 2) two_pos
  rw [Real.Gamma_two] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [id, smul_eq_mul]
  norm_num

lemma memLp_id_expMeas : MemLp (id : ℝ → ℝ) 2 expMeas := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, expMeas,
    integrable_withDensity_iff_integrable_smul measurable_expDens]
  have h : Integrable (fun x : ℝ => Real.exp (-x) * x ^ 2) (volume.restrict (Ioi (0 : ℝ))) :=
    integrableOn_exp_neg_mul_pow 2
  refine h.congr (Eventually.of_forall fun x => ?_)
  change Real.exp (-x) * x ^ 2 = expDens x • (id x) ^ 2
  rw [NNReal.smul_def, coe_expDens, smul_eq_mul]
  rfl

lemma ae_nonneg_expMeas : ∀ᵐ x ∂expMeas, 0 ≤ x := by
  have h : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => le_of_lt hx
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Non-emptiness witness: the standard exponential law lies in every class with `N ≥ 1`. -/
theorem rationalLaplaceLaw_expLaw {N : ℕ} (hN : 1 ≤ N) : RationalLaplaceLaw N expLaw := by
  refine ⟨memLp_id_expMeas, integral_id_expMeas, ae_nonneg_expMeas, C 1, X + C 1, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [natDegree_X_add_C]; exact hN
  · rw [map_one]; exact isCoprime_one_left
  · intro z hz
    rw [expLaw_coe, laplaceLaw_expMeas hz]
    have hne : (1 + z) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    simp only [eval_C, eval_add, eval_X]
    field_simp
    ring

/-- Consequently the infimum in `liminf_rationalLaplace_variance` is finite for every `N ≥ 1`. -/
theorem varianceInf_laplace_lt_top {N : ℕ} (hN : 1 ≤ N) :
    varianceInf RationalLaplaceLaw N < ⊤ :=
  lt_of_le_of_lt (iInf_le _ ⟨expLaw, rationalLaplaceLaw_expLaw hN⟩) ENNReal.ofReal_lt_top

end
end X1

#print axioms X1.rationalLaplaceLaw_expLaw
#print axioms X1.varianceInf_laplace_lt_top
#print axioms X1.laplaceLaw_expMeas
