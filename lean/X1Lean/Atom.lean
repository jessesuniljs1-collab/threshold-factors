import X1Lean.Normalize

/-! Conditioning on the component away from an atom at zero. -/

open Real MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace X1
noncomputable section

set_option maxHeartbeats 400000 in
/-- Transferring the strict-proper bound across a mixture with an atom at zero.
The component ν is rescaled to mean one before applying the bound. -/
theorem propH_zero_atom_mixture (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a : ℝ} {N : ℕ} (hN : 0 < N)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (hμ : μ = ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • Measure.dirac 0)
    (hiμ : MemLp (id : ℝ → ℝ) 2 μ) (hiν : MemLp (id : ℝ → ℝ) 2 ν)
    (hm : ∫ x, id x ∂μ = 1)
    (h : Ratio (charFun ν) Complex.ofReal (N-1) N) :
    1 / (2*(N : ℝ))^2 ≤ variance id μ := by
  have hi1 : Integrable (id : ℝ → ℝ) ν :=
    memLp_one_iff_integrable.mp (hiν.mono_exponent (by norm_num))
  have hi2 := (memLp_two_iff_integrable_sq (by fun_prop)).mp hiν
  have hmix (f : ℝ → ℝ) (hf : Measurable f) (hfν : Integrable f ν) (hf0 : f 0 = 0) :
      (∫ x, f x ∂μ) = a * (∫ x, f x ∂ν) := by
    rw [hμ, integral_add_measure (hfν.smul_measure ENNReal.ofReal_ne_top)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, hf0,
      ENNReal.toReal_ofReal ha.le]
    simp [smul_eq_mul]
  have hmν := (hmix id measurable_id hi1 rfl).symm.trans hm
  have hqν := hmix (fun x => x^2) (by fun_prop) hi2 (by simp)
  let ρ := ν.map (a * ·)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hiρ : MemLp (id : ℝ → ℝ) 2 ρ := by
    dsimp only [ρ]
    rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
    exact hiν.const_mul a
  have hmρ : ∫ x, id x ∂ρ = 1 := by
    dsimp only [ρ]
    rw [integral_map (by fun_prop) (by fun_prop)]
    change (∫ x, a*x ∂ν) = 1
    rwa [integral_const_mul]
  have hqρ : (∫ x, x^2 ∂ρ) = a^2 * (∫ x, x^2 ∂ν) := by
    dsimp only [ρ]
    rw [integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
    congr 1
    ext x
    ring
  have hrat : Ratio (charFun ρ) Complex.ofReal (N-1) N := by
    have he : charFun ρ = fun t => charFun ν (a*t) := funext (charFun_map_mul a)
    rw [he]
    exact ratio_rescale h a
  have hbound := propH_mean_one_proper ρ hN hiρ hmρ hrat
  rw [variance_eq_sub hiρ, hmρ] at hbound
  rw [variance_eq_sub hiμ, hm]
  simp only [id_eq, Pi.pow_apply] at hbound ⊢
  rw [hqρ] at hbound
  rw [hqν]
  have hpass := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha1))
    (integral_nonneg (μ := ν) (fun x : ℝ => sq_nonneg x))
  nlinarith

#print axioms propH_zero_atom_mixture

end
end X1
