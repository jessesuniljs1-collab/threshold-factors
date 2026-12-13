import X1Lean.LinePhase
import X1Lean.Normalize

/-! The asymptotic lower bound for the variance infimum over rational laws. -/

open Real MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal
namespace X1
noncomputable section

theorem first_moment_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (fun x : ℝ => x^2) μ) :
    Integrable id μ ∧ (∫ x, |x| ∂μ) ≤ (∫ x, x^2 ∂μ) + 1 := by
  have h (x : ℝ) : |x| ≤ x^2 + 1 := by
    rw [← sq_abs x]
    nlinarith [sq_nonneg (|x| - 1/2)]
  have hj := hi.add (integrable_const (1 : ℝ))
  have h1 : Integrable id μ :=
    hj.mono' (by fun_prop) (Eventually.of_forall (by simpa [Real.norm_eq_abs] using h))
  refine ⟨h1, ?_⟩
  have hb := integral_mono h1.abs hj h
  simpa [integral_add hi (integrable_const (1 : ℝ))] using hb

theorem liminf_rational_moments (μ : ℕ → ProbabilityMeasure ℝ)
    (D : ℕ → ℕ) (hD : Tendsto D atTop atTop) (b : ℝ)
    (hi : ∀ n, Integrable (fun x : ℝ => x^2) (μ n : Measure ℝ))
    (hb : ∀ n, (∫ x, x^2 ∂(μ n : Measure ℝ)) ≤ b)
    (h : ∀ n, Ratio (shifted (μ n : Measure ℝ) (D n)) Complex.ofReal (D n) (D n)) :
    1 ≤ liminf (fun n => momentCost (μ n)) atTop := by
  have hd : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hD
  have hpos : ∀ᶠ n in atTop, 0 < (D n : ℝ) := hd.eventually (eventually_gt_atTop 0)
  have he : Tendsto (fun n => (∫ x, |x| ∂(μ n : Measure ℝ)) / (D n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero'
    · exact Eventually.of_forall (fun n => div_nonneg (integral_nonneg fun x => abs_nonneg x)
        (Nat.cast_nonneg (D n)))
    · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right
        ((first_moment_bound (μ n : Measure ℝ) (hi n)).2.trans (add_le_add_left (hb n) 1))
        (Nat.cast_nonneg (D n))
    · exact tendsto_const_nhds.div_atTop hd
  have hlim := liminf_of_phase μ 1 one_pos (fun n => n) (fun n => D n)
    (fun _ => ENNReal.ofReal π) tendsto_natCast_atTop_atTop he (by simp)
    (by
      filter_upwards [hpos] with n hn
      have h1 := (first_moment_bound (μ n : Measure ℝ) (hi n)).1
      refine ⟨hn, h1, ?_⟩
      have hbudget := line_phase_budget _ h1 hn (h n)
      rw [show π * ((D n : ℝ) + (D n : ℝ)) / (2*(D n : ℝ)) = π by
        field_simp; ring] at hbudget
      exact (lintegral_mono' (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) le_rfl).trans hbudget)
  simpa using hlim

/-- Laws of mean one with a pole-free rational characteristic function of type (N,N). -/
def RationalLaw (N : ℕ) (μ : ProbabilityMeasure ℝ) : Prop :=
  MemLp (id : ℝ → ℝ) 2 (μ : Measure ℝ) ∧ (∫ x, id x ∂(μ : Measure ℝ)) = 1 ∧
    Ratio (charFun (μ : Measure ℝ)) Complex.ofReal N N

def scaledRationalInf (N : ℕ) : ℝ≥0∞ :=
  sInf {c | ∃ μ : ProbabilityMeasure ℝ, RationalLaw N μ ∧
    c = ENNReal.ofReal ((N : ℝ)^2 * variance id (μ : Measure ℝ))}

theorem liminf_scaledRationalInf : 1 ≤ liminf scaledRationalInf atTop := by
  apply (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).2
  intro b hb
  by_contra hn
  have hf : ∃ᶠ N in atTop, scaledRationalInf N ≤ b := by
    simpa [Filter.Frequently] using hn
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  choose D hD hsmall using frequently_atTop.mp hf
  have hd : Tendsto D atTop atTop := tendsto_atTop_mono hD tendsto_id
  have hw n : ∃ μ : ProbabilityMeasure ℝ, RationalLaw (D n) μ ∧
      ENNReal.ofReal ((D n : ℝ)^2 * variance id (μ : Measure ℝ)) < c := by
    by_contra! hno
    have hlow : c ≤ scaledRationalInf (D n) := by
      apply le_sInf
      rintro _ ⟨μ,hμ,rfl⟩
      exact hno μ hμ
    exact hbc.not_ge (hlow.trans (hsmall n))
  choose μ hμ hcμ using hw
  let ν (n : ℕ) : ProbabilityMeasure ℝ := ⟨centerScale (μ n : Measure ℝ) 1 (D n), inferInstance⟩
  have hi n := centerScale_integrable_sq (μ n : Measure ℝ) (hμ n).1 1 (D n)
  have hm n := centerScale_moment (μ n : Measure ℝ) 1 (D n) (hμ n).2.1
  have hcν n : (∫ x, x^2 ∂(ν n : Measure ℝ)) ≤ c.toReal := by
    change (∫ x, x^2 ∂centerScale (μ n : Measure ℝ) 1 (D n)) ≤ _
    rw [hm n]
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      ((hcμ n).le.trans_eq (ENNReal.ofReal_toReal (hc.trans ENNReal.one_lt_top).ne).symm)
  have hr n : Ratio (shifted (ν n : Measure ℝ) (D n)) Complex.ofReal (D n) (D n) := by
    simpa [ν] using ratio_shifted_centerScale (μ n : Measure ℝ) (hμ n).2.2 1 (D n)
  have hlim := liminf_rational_moments ν D hd c.toReal hi hcν hr
  have hcost (n : ℕ) : momentCost (ν n) ≤ c := by
    unfold momentCost
    change (∫⁻ x, ENNReal.ofReal (x^2) ∂centerScale (μ n : Measure ℝ) 1 (D n)) ≤ c
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun x => sq_nonneg x)]
    exact (ENNReal.ofReal_le_ofReal (hcν n)).trans_eq
      (ENNReal.ofReal_toReal (hc.trans ENNReal.one_lt_top).ne)
  exact hc.not_ge (hlim.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hcost))))


/-- Variance infimum for any family of laws, with infinity for an empty family. -/
def varianceInf (family : ℕ → ProbabilityMeasure ℝ → Prop) (N : ℕ) : ℝ≥0∞ :=
  ⨅ μ : {μ : ProbabilityMeasure ℝ // family N μ},
    ENNReal.ofReal (variance id (μ.val : Measure ℝ))

theorem liminf_varianceInf_of_rational (family : ℕ → ProbabilityMeasure ℝ → Prop)
    (hf : ∀ N μ, family N μ → RationalLaw N μ) :
    1 ≤ liminf (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf family N) atTop := by
  refine liminf_scaledRationalInf.trans (liminf_le_liminf (hu := by isBoundedDefault) (hv := by isBoundedDefault) ?_)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hne : (N : ℝ≥0∞)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN.ne')
  have htop : (N : ℝ≥0∞)^2 ≠ ∞ := by simp
  unfold varianceInf
  rw [ENNReal.mul_iInf_of_ne hne htop]
  apply le_iInf
  intro μ
  have hx := sInf_le (s := {c | ∃ ν : ProbabilityMeasure ℝ, RationalLaw N ν ∧
    c = ENNReal.ofReal ((N : ℝ)^2 * variance id (ν : Measure ℝ))})
    (show ENNReal.ofReal ((N : ℝ)^2 * variance id (μ.val : Measure ℝ)) ∈ _ from
      ⟨μ.val, hf N μ.val μ.property, rfl⟩)
  unfold scaledRationalInf
  simpa [ENNReal.ofReal_mul (sq_nonneg (N : ℝ)), ENNReal.ofReal_pow (Nat.cast_nonneg N)] using hx

#print axioms liminf_varianceInf_of_rational

#print axioms first_moment_bound
#print axioms liminf_rational_moments
#print axioms liminf_scaledRationalInf
end
end X1

