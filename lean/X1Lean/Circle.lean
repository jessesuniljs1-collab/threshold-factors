import Mathlib

open MeasureTheory Set AddCircle
namespace X1
variable {T : ℝ} [Fact (0 < T)]

/-- Integration as a continuous complex linear functional for any finite circle measure. -/
noncomputable def circleIntegral (μ : Measure (AddCircle T)) [IsFiniteMeasure μ] :
    C(AddCircle T, ℂ) →L[ℂ] ℂ := by
  have hi (f : C(AddCircle T, ℂ)) : Integrable f μ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let L : C(AddCircle T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (hi f) (hi g)
      map_smul' := fun c f => integral_smul c f }
  exact L.mkContinuous (μ.real univ) fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall f.norm_coe_le_norm)

/-- Fourier characters determine finite positive Borel measures, including singular ones. -/
theorem circle_ext {μ ν : Measure (AddCircle T)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, (∫ x, fourier n x ∂μ) = ∫ x, fourier n x ∂ν) : μ = ν := by
  have eq : circleIntegral μ = circleIntegral ν := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (span_fourier_closure_eq_top (T := T)))
    rintro _ ⟨n, rfl⟩
    exact h n
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(AddCircle T, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have he : (∫ x, (f x : ℂ) ∂μ) = ∫ x, (f x : ℂ) ∂ν :=
    DFunLike.congr_fun eq g
  rw [integral_complex_ofReal, integral_complex_ofReal] at he
  exact Complex.ofReal_injective he

theorem circle_haar_of_vanishing (ν : Measure (AddCircle T)) [IsFiniteMeasure ν]
    (h : ∀ n : ℤ, n ≠ 0 → (∫ x, fourier n x ∂ν) = 0) :
    ν = ν univ • haarAddCircle := by
  let : IsFiniteMeasure (ν univ • (haarAddCircle : Measure (AddCircle T))) :=
    Measure.smul_finite _ (measure_ne_top ν univ)
  apply circle_ext
  intro n
  rw [integral_smul_measure]
  by_cases hn : n = 0
  · subst n
    simp only [fourier_zero, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  · have hh : (∫ x : AddCircle T, fourier n x ∂haarAddCircle) = 0 := by
      have hh' := congrFun (fourierCoeff_const (T := T) (1 : ℂ)) (-n)
      simpa [fourierCoeff, smul_eq_mul, Pi.single_apply, hn, -fourier_apply] using hh'
    rw [h n hn, hh, smul_zero]

#print axioms circleIntegral
#print axioms circle_ext
#print axioms circle_haar_of_vanishing
end X1
