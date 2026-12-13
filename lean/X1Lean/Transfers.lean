import X1Lean.Cover
import X1Lean.Extensions

/-! Conditional phase transfers and the weak limit argument for Theorem F. -/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace X1
noncomputable section

/-- The line transfer with the upper bound on the lifted phase as input.
Here μ is the law after subtracting mean one. -/
theorem propH_line_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v n : ℝ) (hv : 0 < v) (hn : 0 ≤ n) (hi : Integrable (fun x => x ^ 2) μ)
    (hm : ∫ x, x ^ 2 ∂μ = v)
    (phase : ∀ T : ℝ, 0 ≤ T → (∀ t ∈ Icc 0 T, 0 < (charFun μ t).re) →
      T + (charFun μ T).arg ≤ π * n / 2) :
    1 / (n + 1) ^ 2 ≤ v := by
  apply propH_core v n hv hn
  intro T hT h
  have hs := Real.sqrt_pos.mpr hv
  have ht := (lt_div_iff₀ (by positivity : 0 < 2 * √v)).mp h
  have hr (t : ℝ) (hmem : t ∈ Icc 0 T) : 0 < (charFun μ t).re := by
    apply charFun_re_pos μ (√v) t hi (hm.trans (Real.sq_sqrt hv.le).symm)
      (mul_nonneg hmem.1 hs.le)
    linarith [mul_le_mul_of_nonneg_right hmem.2 hs.le]
  have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (hr T ⟨hT, le_rfl⟩)))).1
  linarith [phase T hT hr]

/-- No positivity hypothesis on the second moment is needed here. -/
theorem moment_of_volume_cap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (d : ℝ) (hd : 0 < d) (hi : Integrable (fun x => x ^ 2) μ)
    (cap : volume {t : ℝ | 0 < t ∧ charFun μ t ≠ 0} ≤ ENNReal.ofReal (π / d)) :
    d ^ 2 ≤ ∫ x, x ^ 2 ∂μ := by
  let v := ∫ x, x ^ 2 ∂μ
  have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg x
  have hm : v = (√v)^2 := (Real.sq_sqrt hv).symm
  by_cases hz : v = 0
  · have hs : {t : ℝ | 0 < t ∧ charFun μ t ≠ 0} = Ioi 0 := by
      ext t
      refine ⟨fun h => h.1, fun ht => ⟨ht, ?_⟩⟩
      intro he
      have hp := charFun_re_pos μ 0 t hi (by simpa using hz) (by simp)
        (by simpa using pi_pos)
      simp [he] at hp
    rw [hs, Real.volume_Ioi] at cap
    exact (ENNReal.ofReal_lt_top.not_ge cap).elim
  have hpos := Real.sqrt_pos.mpr (lt_of_le_of_ne hv (Ne.symm hz))
  have h := (measure_inequality_moment μ (√v) hpos hi hm).trans cap
  have he := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ π / d)).mp h
  have hl : d ≤ √v := by
    by_contra! hb
    exact (div_lt_div_of_pos_left pi_pos hpos hb).not_ge he
  change d ^ 2 ≤ v
  nlinarith [Real.sq_sqrt hv]

/-- Extracting a limiting law with the phase cap along frequently
small costs suffices. Extended reals allow divergent sequences. -/
theorem liminf_transfer (u : ℕ → ℝ≥0∞) (d : ℝ) (hd : 0 < d)
    (extract : ∀ b : ℝ≥0∞, (∃ᶠ n in atTop, u n ≤ b) →
      ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ Integrable (fun x => x ^ 2) μ ∧
        ENNReal.ofReal (∫ x, x ^ 2 ∂μ) ≤ b ∧
        volume {t : ℝ | 0 < t ∧ charFun μ t ≠ 0} ≤ ENNReal.ofReal (π / d)) :
    ENNReal.ofReal (d ^ 2) ≤ liminf u atTop := by
  apply (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).2
  intro b hb
  by_contra hn
  obtain ⟨μ, hμ, hi, hm, hc⟩ := extract b (by simpa [Filter.Frequently] using hn)
  exact hb.not_ge ((ENNReal.ofReal_le_ofReal (moment_of_volume_cap μ d hd hi hc)).trans hm)

/-- The disk form, for μ the law after subtracting r. -/
theorem propH_disk_transfer (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (r s : ℝ) (hr : 0 < r) (hs : 0 ≤ s) (hi : Integrable (fun x => x ^ 2) μ)
    (hm : ∫ x, x ^ 2 ∂μ = r)
    (phase : ∀ T : ℝ, 0 ≤ T → T ≤ π → (∀ t ∈ Icc 0 T, 0 < (charFun μ t).re) →
      r * T + (charFun μ T).arg ≤ π * s) :
    r ≤ (2*s + 1)^2 := by
  by_cases hsmall : r < 1 / 4
  · nlinarith [sq_nonneg s]
  apply propH_disk r s hs
  intro T hT h
  have hp := Real.sqrt_pos.mpr hr
  have ht := (lt_div_iff₀ (by positivity : 0 < 2 * √r)).mp h
  have hre (t : ℝ) (hmem : t ∈ Icc 0 T) : 0 < (charFun μ t).re := by
    apply charFun_re_pos μ (√r) t hi (hm.trans (Real.sq_sqrt hr.le).symm)
      (mul_nonneg hmem.1 hp.le)
    linarith [mul_le_mul_of_nonneg_right hmem.2 hp.le]
  have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
    (Or.inl (hre T ⟨hT, le_rfl⟩)))).1
  have hhalf : 1 ≤ 2 * √r := by nlinarith [Real.sq_sqrt hr.le]
  have hπ : T ≤ π := by linarith [mul_le_mul_of_nonneg_left hhalf hT]
  linarith [phase T hT hπ hre]

/-- Extended second moment, including laws without an L² hypothesis. -/
def momentCost (μ : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(μ : Measure ℝ)

/-- Markov's inequality gives tightness of a bounded second-moment family. -/
theorem moment_compact (b : ℝ≥0∞) (hb : b ≠ ∞) :
    IsCompact (closure {μ : ProbabilityMeasure ℝ | momentCost μ ≤ b}) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let R := (b / ε).toReal + 1
  have hR : 1 ≤ R := by unfold R; exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hpos : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr (by linarith)
  refine ⟨Icc (-R) R, isCompact_Icc, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  change momentCost μ ≤ b at hμ
  have he : b / ε ≤ ENNReal.ofReal R := by
    calc
      _ = ENNReal.ofReal (b / ε).toReal :=
        (ENNReal.ofReal_toReal (ENNReal.div_ne_top hb hε.ne')).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by unfold R; linarith)
  have hmul := (ENNReal.div_le_iff_le_mul (Or.inl hε.ne') (Or.inr hpos.ne')).mp he
  refine le_trans (measure_mono (t := {x : ℝ | ENNReal.ofReal R ≤ ENNReal.ofReal (x^2)}) ?_)
    ((meas_ge_le_lintegral_div (by fun_prop) hpos.ne' ENNReal.ofReal_ne_top).trans ?_)
  · intro x hx
    apply ENNReal.ofReal_le_ofReal
    change ¬ (-R ≤ x ∧ x ≤ R) at hx
    rcases not_and_or.mp hx with h | h <;> nlinarith
  · rw [ENNReal.div_le_iff hpos.ne' ENNReal.ofReal_ne_top, mul_comm ε]
    exact hμ.trans hmul

/-- Portmanteau passes the one-sided bound to a weak limit. -/
theorem moment_limit (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (ht : Tendsto μ atTop (𝓝 ν)) (b : ℝ≥0∞) (hb : ∀ n, momentCost (μ n) ≤ b) :
    momentCost ν ≤ b := by
  have h : momentCost ν ≤ liminf (fun n => momentCost (μ n)) atTop :=
    lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs := fun n => (μ n : Measure ℝ)) (f := fun x : ℝ => x ^ 2)
      (by fun_prop) (fun x => sq_nonneg x)
      (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht ho)
  exact h.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hb)))

/-- A cap for every weak limit along indices tending to infinity suffices.
The original laws need no common moment bound. -/
theorem liminf_of_limit_caps (μ : ℕ → ProbabilityMeasure ℝ) (d : ℝ) (hd : 0 < d)
    (cap : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop → ∀ ν : ProbabilityMeasure ℝ,
      Tendsto (μ ∘ φ) atTop (𝓝 ν) →
      volume {t : ℝ | 0 < t ∧ charFun (ν : Measure ℝ) t ≠ 0} ≤ ENNReal.ofReal (π / d)) :
    ENNReal.ofReal (d ^ 2) ≤ liminf (fun n => momentCost (μ n)) atTop := by
  apply (le_liminf_iff (by isBoundedDefault) (by isBoundedDefault)).2
  intro b hb
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, momentCost (μ n) ≤ b := by
    simpa [Filter.Frequently] using hn
  choose ψ hge hψ using frequently_atTop.mp hfreq
  have hψt : Tendsto ψ atTop atTop := tendsto_atTop_mono hge tendsto_id
  have hbt := hb.trans ENNReal.ofReal_lt_top
  obtain ⟨ν, _, φ, hφ, ht⟩ := (moment_compact b hbt.ne).tendsto_subseq
    (x := μ ∘ ψ) (fun n => subset_closure (hψ n))
  have hv := moment_limit _ ν ht b (fun n => hψ (φ n))
  have hc := cap (ψ ∘ φ) (hψt.comp hφ.tendsto_atTop) ν ht
  have hnn : 0 ≤ᵐ[(ν : Measure ℝ)] fun x => x ^ 2 := Eventually.of_forall fun x => sq_nonneg x
  have hi : Integrable (fun x => x ^ 2) (ν : Measure ℝ) :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 (hv.trans_lt hbt)⟩
  have hl := ENNReal.ofReal_le_ofReal (moment_of_volume_cap ν d hd hi hc)
  rw [ofReal_integral_eq_lintegral_ofReal hi hnn] at hl
  exact hb.not_ge (hl.trans hv)

/-- A phase budget on expanding frequency windows passes to the limit by Fatou.
The integrand is the positive part of 1 - ε/|χ| off zeros, zero at zeros. -/
theorem volume_cap_of_windows (μ : ℕ → ProbabilityMeasure ℝ) (ν : ProbabilityMeasure ℝ)
    (ht : Tendsto μ atTop (𝓝 ν)) (R ε : ℕ → ℝ) (C : ℕ → ℝ≥0∞) (c : ℝ≥0∞)
    (hR : Tendsto R atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 c))
    (budget : ∀ᶠ n in atTop,
      (∫⁻ t in Ioo 0 (R n), ENNReal.ofReal
        ((‖charFun (μ n : Measure ℝ) t‖ - ε n) / ‖charFun (μ n : Measure ℝ) t‖)) ≤ C n) :
    volume {t : ℝ | 0 < t ∧ charFun (ν : Measure ℝ) t ≠ 0} ≤ c := by
  let w (n : ℕ) := (Ioo 0 (R n)).indicator (fun t : ℝ => ENNReal.ofReal
    ((‖charFun (μ n : Measure ℝ) t‖ - ε n) / ‖charFun (μ n : Measure ℝ) t‖))
  have hw (n : ℕ) : Measurable (w n) := by
    apply Measurable.indicator _ measurableSet_Ioo
    have hm := (continuous_charFun (μ := (μ n : Measure ℝ))).measurable.norm
    exact ((hm.sub measurable_const).div hm).ennreal_ofReal
  have hb : ∀ᶠ n in atTop, (∫⁻ t, w n t) ≤ C n := by
    filter_upwards [budget] with n hn
    unfold w
    rw [lintegral_indicator measurableSet_Ioo]
    exact hn
  let E := {t : ℝ | 0 < t ∧ charFun (ν : Measure ℝ) t ≠ 0}
  have hE : MeasurableSet E :=
    ((isOpen_Ioi (a := (0 : ℝ))).inter (isOpen_ne_fun
      (continuous_charFun (μ := (ν : Measure ℝ))) (continuous_const (y := (0 : ℂ))))).measurableSet
  change volume E ≤ c
  rw [← lintegral_indicator_one hE]
  refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le hw).trans
    ((liminf_le_liminf hb).trans hC.liminf_eq.le))
  intro t
  by_cases hx : t ∈ E
  · rw [indicator_of_mem hx]
    have hn := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp ht t).norm
    have h0 := norm_ne_zero_iff.mpr hx.2
    have hl : Tendsto (fun n => w n t) atTop (𝓝 1) := by
      have heq : (fun n => w n t) =ᶠ[atTop] fun n => ENNReal.ofReal
          ((‖charFun (μ n : Measure ℝ) t‖ - ε n) / ‖charFun (μ n : Measure ℝ) t‖) := by
        filter_upwards [hR.eventually (eventually_gt_atTop t)] with n hn'
        exact indicator_of_mem (show t ∈ Ioo 0 (R n) from ⟨hx.1, hn'⟩) _
      apply Tendsto.congr' heq.symm
      simpa only [Pi.div_apply, sub_zero, div_self h0, ENNReal.ofReal_one] using
        ENNReal.tendsto_ofReal ((hn.sub he).div hn h0)
    exact hl.liminf_eq.ge
  · rw [indicator_of_notMem hx]
    exact bot_le

/-- Liminf transfer with hypotheses only on the approximating laws. -/
theorem liminf_of_windows (μ : ℕ → ProbabilityMeasure ℝ) (d : ℝ) (hd : 0 < d)
    (R ε : ℕ → ℝ) (C : ℕ → ℝ≥0∞)
    (hR : Tendsto R atTop atTop) (he : Tendsto ε atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 (ENNReal.ofReal (π / d))))
    (budget : ∀ᶠ n in atTop,
      (∫⁻ t in Ioo 0 (R n), ENNReal.ofReal
        ((‖charFun (μ n : Measure ℝ) t‖ - ε n) / ‖charFun (μ n : Measure ℝ) t‖)) ≤ C n) :
    ENNReal.ofReal (d ^ 2) ≤ liminf (fun n => momentCost (μ n)) atTop := by
  apply liminf_of_limit_caps μ d hd
  intro φ hφ ν ht
  exact volume_cap_of_windows _ ν ht (R ∘ φ) (ε ∘ φ) (C ∘ φ) _
    (hR.comp hφ) (he.comp hφ) (hC.comp hφ) (hφ.eventually budget)

/-- Absolute first moment controls the speed of the characteristic function. -/
theorem charFun_speed (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (id : ℝ → ℝ) μ) (t : ℝ) :
    ‖deriv (charFun μ) t‖ ≤ ∫ x, |x| ∂μ := by
  have hm : MemLp (id : ℝ → ℝ) (↑(1 : ℕ)) μ := by
    simpa using (memLp_one_iff_integrable.mpr hi)
  have he := iteratedDeriv_charFun (t := t) hm
  rw [iteratedDeriv_one, pow_one] at he
  rw [he, norm_mul, Complex.norm_I, one_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_mul, pow_one, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Normalized positive argument velocity of exp(iDt)χ(t), off its zeros. -/
def phaseRate (μ : Measure ℝ) (D t : ℝ) : ℝ≥0∞ :=
  if charFun μ t = 0 then 0 else
    ENNReal.ofReal (1 + (deriv (charFun μ) t / charFun μ t).im / D)

theorem phaseRate_lower (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable (id : ℝ → ℝ) μ) (D t : ℝ) (hD : 0 < D) :
    ENNReal.ofReal ((‖charFun μ t‖ - (∫ x, |x| ∂μ) / D) / ‖charFun μ t‖) ≤
      phaseRate μ D t := by
  unfold phaseRate
  split_ifs with hz
  · simp [hz]
  apply ENNReal.ofReal_le_ofReal
  have hp := norm_pos_iff.mpr hz
  have hl := (abs_le.mp (Complex.abs_im_le_norm (deriv (charFun μ) t / charFun μ t))).1
  rw [norm_div] at hl
  calc
    _ = 1 + (-((∫ x, |x| ∂μ) / ‖charFun μ t‖)) / D := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply div_le_div_of_nonneg_right _ hD.le
      exact (neg_le_neg (div_le_div_of_nonneg_right (charFun_speed μ hi t) hp.le)).trans hl

/-- A phase integral bound for the approximants implies the asymptotic
second-moment lower bound. D is the positive translation frequency. -/
theorem liminf_of_phase (μ : ℕ → ProbabilityMeasure ℝ) (d : ℝ) (hd : 0 < d)
    (R D : ℕ → ℝ) (C : ℕ → ℝ≥0∞)
    (hR : Tendsto R atTop atTop)
    (he : Tendsto (fun n => (∫ x, |x| ∂(μ n : Measure ℝ)) / D n) atTop (𝓝 0))
    (hC : Tendsto C atTop (𝓝 (ENNReal.ofReal (π / d))))
    (budget : ∀ᶠ n in atTop, 0 < D n ∧ Integrable id (μ n : Measure ℝ) ∧
      (∫⁻ t in Ioo 0 (R n), phaseRate (μ n) (D n) t) ≤ C n) :
    ENNReal.ofReal (d ^ 2) ≤ liminf (fun n => momentCost (μ n)) atTop := by
  apply liminf_of_windows μ d hd R _ C hR he hC
  filter_upwards [budget] with n hn
  exact (lintegral_mono (fun t => phaseRate_lower _ hn.2.1 (D n) t hn.1)).trans hn.2.2

#print axioms propH_line_transfer
#print axioms moment_of_volume_cap
#print axioms liminf_transfer
#print axioms propH_disk_transfer
#print axioms moment_compact
#print axioms moment_limit
#print axioms liminf_of_limit_caps
#print axioms volume_cap_of_windows
#print axioms liminf_of_windows
#print axioms charFun_speed
#print axioms phaseRate_lower
#print axioms liminf_of_phase
end
end X1
