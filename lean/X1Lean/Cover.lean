import X1Lean.Circle
import X1Lean.Harmonic
import X1Lean.Minorant

/-! Theorem F. Discard right-isolated zeros twice, then compare
the wrapped law and its second-moment measure on an open arc. -/

open Real MeasureTheory AddCircle Set Filter Topology
open scoped ENNReal
namespace X1
noncomputable section

/-- Except at a countable set of zeros, the derivative vanishes. -/
theorem exceptional_zeros (f : ℝ → ℂ) :
    {x | f x = 0 ∧ deriv f x ≠ 0}.Countable := by
  let s := {x | f x = 0}
  refine (countable_setOfPred_isolated_right_within (s := s)).mono ?_
  rintro x ⟨hx, hd⟩
  refine ⟨hx, ?_⟩
  by_contra hn
  have hu : UniqueDiffWithinAt ℝ s x := by
    rw [uniqueDiffWithinAt_iff_accPt, accPt_principal_iff_nhdsWithin]
    exact Filter.NeBot.mono ⟨hn⟩ (nhdsWithin_mono x fun y hy => ⟨hy.1, ne_of_gt hy.2⟩)
  apply hd
  by_cases hf : DifferentiableAt ℝ f x
  · have hz : HasDerivWithinAt f 0 s x :=
      (hasDerivAt_const x (0 : ℂ)).hasDerivWithinAt.congr (fun _ hy => hy) hx
    exact (hf.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (hz.derivWithin hu)
  · exact deriv_zero_of_not_differentiableAt hf

theorem ae_lattice_deriv (f : ℝ → ℂ) :
    ∀ᵐ h : ℝ ∂volume, ∀ k : ℕ, 1 ≤ k → f (k * h) = 0 → deriv f (k * h) = 0 := by
  rw [ae_all_iff]
  intro k
  by_cases hk : 1 ≤ k
  · have hkn : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hc := (exceptional_zeros f).preimage
      (show Function.Injective (fun h : ℝ => k * h) from fun _ _ he => mul_left_cancel₀ hkn he)
    rw [ae_iff]
    refine measure_mono_null ?_ (hc.measure_zero volume)
    intro x hx
    simp only [mem_ofPred_eq, not_forall] at hx
    obtain ⟨_, h1, h2⟩ := hx
    exact ⟨h1, h2⟩
  · exact Eventually.of_forall fun _ h => (hk h).elim

abbrev Phase := AddCircle (2 * π)
local instance phasePositive : Fact (0 < 2 * π) := ⟨by positivity⟩
def wrap (h : ℝ) (x : ℝ) : Phase := ↑(h * x)

theorem wrap_continuous (h : ℝ) : Continuous (wrap h) := by
  unfold wrap
  fun_prop

theorem wrapped_haar (μ : Measure ℝ) [IsFiniteMeasure μ] (h : ℝ)
    (hz : ∀ k : ℕ, 1 ≤ k → charFun μ (k * h) = 0) :
    μ.map (wrap h) = μ univ • haarAddCircle := by
  have hw := (wrap_continuous h).measurable
  rw [circle_haar_of_vanishing (μ.map (wrap h)) ?_, Measure.map_apply hw MeasurableSet.univ,
    preimage_univ]
  intro n hn
  have z : charFun μ (n * h) = 0 := by
    cases n with
    | ofNat k => simpa using hz k (Nat.one_le_iff_ne_zero.mpr fun he => hn (by simp [he]))
    | negSucc k =>
      rw [Int.cast_negSucc, neg_mul, charFun_neg]
      simpa using congrArg (starRingEnd ℂ) (hz (k+1) (by omega))
  rw [integral_map hw.aemeasurable (fourier n).continuous.aestronglyMeasurable, ← z,
    charFun_apply_real]
  apply integral_congr_ae
  filter_upwards with x
  unfold wrap
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

/-- The positive measure with density x². -/
def weighted (μ : Measure ℝ) := μ.withDensity (fun x => ENNReal.ofReal (x ^ 2))

theorem weighted_mass {μ : Measure ℝ} (hi : Integrable (fun x => x ^ 2) μ) :
    weighted μ univ = ENNReal.ofReal (∫ x, x ^ 2 ∂μ) := by
  rw [weighted, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => sq_nonneg x)]

theorem weighted_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hi : Integrable (fun x => x ^ 2) μ) (t : ℝ)
    (hz : deriv (deriv (charFun μ)) t = 0) : charFun (weighted μ) t = 0 := by
  have hm : MemLp (id : ℝ → ℝ) (↑(2 : ℕ)) μ := by
    norm_num
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hi
  have he := iteratedDeriv_charFun (t := t) hm
  rw [iteratedDeriv_succ, iteratedDeriv_one, hz] at he
  rw [charFun_apply_real, weighted, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow]
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ Complex.I_ne_zero)

/-- An open arc beyond hσ has positive Haar mass and strictly greater
weighted mass than proportionality allows. -/
theorem antipodal (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ h : ℝ)
    (hs : 0 < σ) (hh : 0 < h) (hp : h * σ < π)
    (hu : μ.map (wrap h) = haarAddCircle)
    (hv : (weighted μ).map (wrap h) = ENNReal.ofReal (σ^2) • haarAddCircle) : False := by
  let A := {z : Phase | h * σ < ‖z‖}
  have ho : IsOpen A := isOpen_lt continuous_const continuous_norm
  have ha : A.Nonempty := by
    refine ⟨↑((2 * π) / 2 : ℝ), ?_⟩
    change h * σ < ‖(↑((2 * π) / 2 : ℝ) : Phase)‖
    rw [AddCircle.norm_half_period_eq, abs_of_pos (by positivity)]
    linarith
  let S := wrap h ⁻¹' A
  have hw := (wrap_continuous h).measurable
  have hS : MeasurableSet S := hw ho.measurableSet
  have eq : μ S = haarAddCircle A :=
    (Measure.map_apply hw ho.measurableSet).symm.trans (congrArg (fun m : Measure Phase => m A) hu)
  have hne : μ.restrict S ≠ 0 := by
    rw [Ne, ← Measure.measure_univ_eq_zero, Measure.restrict_apply_univ, eq]
    exact (ho.measure_pos _ ha).ne'
  have lt : (∫⁻ _ in S, ENNReal.ofReal (σ^2) ∂μ) <
      ∫⁻ x in S, ENNReal.ofReal (x^2) ∂μ := by
    apply lintegral_strict_mono hne (by fun_prop)
    · simp only [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    filter_upwards [ae_restrict_mem hS] with x hx
    change h * σ < ‖(↑(h * x) : Phase)‖ at hx
    have hx' : σ < |x| := by
      by_contra! hle
      have hb : |h * x| ≤ h * σ := by
        rw [abs_mul, abs_of_pos hh]
        exact mul_le_mul_of_nonneg_left hle hh.le
      rw [(AddCircle.norm_coe_eq_abs_iff (2 * π) (by positivity)).2 (by
        rw [abs_of_pos (by positivity : 0 < 2 * π)]; linarith)] at hx
      exact hx.not_ge hb
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg σ)).2
    nlinarith [sq_abs x]
  rw [lintegral_const, Measure.restrict_apply_univ, eq,
    ← withDensity_apply _ hS] at lt
  have he := congrArg (fun m : Measure Phase => m A) hv
  change (weighted μ).map (wrap h) A = _ at he
  rw [Measure.map_apply hw ho.measurableSet] at he
  exact lt.ne he.symm

theorem lattice_cover (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ)
    (hs : 0 < σ) (hi : Integrable (fun x => x ^ 2) μ)
    (hm : ∫ x, x ^ 2 ∂μ = σ ^ 2) :
    ∀ᵐ h : ℝ ∂volume, 0 < h → h * σ < π →
      ∃ k : ℕ, 1 ≤ k ∧ charFun μ (k * h) ≠ 0 := by
  have hw := (weighted_mass hi).trans (congrArg ENNReal.ofReal hm)
  let : IsFiniteMeasure (weighted μ) := ⟨by rw [hw]; exact ENNReal.ofReal_lt_top⟩
  filter_upwards [ae_lattice_deriv (charFun μ), ae_lattice_deriv (deriv (charFun μ))]
    with h h1 h2
  intro hh hp
  by_contra! hz
  apply antipodal μ σ h hs hh hp
  · simpa using wrapped_haar μ h hz
  · rw [wrapped_haar (weighted μ) h (fun k hk =>
      weighted_zero hi _ (h2 k hk (h1 k hk (hz k hk)))), hw]

/-- The first-zero estimate, including frequency zero. -/
theorem charFun_re_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ t : ℝ)
    (hi : Integrable (fun x => x ^ 2) μ) (hm : ∫ x, x ^ 2 ∂μ = σ ^ 2)
    (ht : 0 ≤ t * σ) (hp : t * σ < π / 2) : 0 < (charFun μ t).re := by
  have hc := cosine_jensen μ t σ hi hm ⟨ht, by linarith [pi_pos]⟩
  have hf : Integrable (fun x : ℝ => Complex.exp (↑(t * x) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have he := integral_re hf
  simp only [RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] at he
  rw [charFun_apply_real]
  simp only [← Complex.ofReal_mul]
  rw [← he]
  exact lt_of_lt_of_le (Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hp⟩) hc

theorem measure_inequality_moment (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ)
    (hs : 0 < σ) (hi : Integrable (fun x => x ^ 2) μ)
    (hm : ∫ x, x ^ 2 ∂μ = σ ^ 2) :
    ENNReal.ofReal (π / σ) ≤ volume {t : ℝ | 0 < t ∧ charFun μ t ≠ 0} := by
  let a := π / (2 * σ)
  have ha : 0 < a := by unfold a; positivity
  have he : 2 * a = π / σ := by unfold a; field_simp
  rw [← he]
  apply harmonic_volume a ha
  · exact (isOpen_Ioi (a := (0 : ℝ))).inter
      (isOpen_ne_fun continuous_charFun continuous_const)
  · intro t ht
    have hp := (lt_div_iff₀ (by positivity : 0 < 2 * σ)).mp ht.2
    refine ⟨ht.1, ?_⟩
    intro hz
    have hr := charFun_re_pos μ σ t hi hm (mul_nonneg ht.1.le hs.le) (by linarith)
    simp [hz] at hr
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (lattice_cover μ σ hs hi hm)] with h hh hc
    have h0 := ha.trans hh.1
    obtain ⟨k, hk, hz⟩ := hc h0 ((lt_div_iff₀ hs).mp (hh.2.trans_eq he))
    have hk' : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact ⟨k, hk, mul_pos hk' h0, hz⟩

open ProbabilityTheory

/-- Theorem F for a probability law on ℝ with positive finite variance. -/
theorem measure_inequality (μ : Measure ℝ) [IsProbabilityMeasure μ] (σ : ℝ)
    (hs : 0 < σ) (hi : MemLp (id : ℝ → ℝ) 2 μ)
    (hv : variance id μ = σ ^ 2) :
    ENNReal.ofReal (π / σ) ≤ volume {t : ℝ | 0 < t ∧ charFun μ t ≠ 0} := by
  let c := -(∫ x, id x ∂μ)
  let ν := μ.map (· + c)
  have hf : Measurable (fun x : ℝ => x + c) := by fun_prop
  let : IsProbabilityMeasure ν := ⟨by unfold ν; rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hj : Integrable (fun x => x ^ 2) ν := by
    unfold ν
    rw [integrable_map_measure (by fun_prop) hf.aemeasurable]
    exact (memLp_two_iff_integrable_sq (by fun_prop)).mp (hi.add (memLp_const c))
  have hm : ∫ x, x ^ 2 ∂ν = σ ^ 2 := by
    unfold ν
    rw [integral_map hf.aemeasurable (by fun_prop)]
    rw [variance_eq_integral measurable_id.aemeasurable] at hv
    simpa [sub_eq_add_neg, c] using hv
  have h := measure_inequality_moment ν σ hs hj hm
  simpa [ν, charFun_map_add_const, Complex.exp_ne_zero] using h

#print axioms exceptional_zeros
#print axioms ae_lattice_deriv
#print axioms wrap_continuous
#print axioms wrapped_haar
#print axioms weighted_mass
#print axioms weighted_zero
#print axioms antipodal
#print axioms lattice_cover
#print axioms charFun_re_pos
#print axioms measure_inequality_moment
#print axioms measure_inequality
end
end X1
