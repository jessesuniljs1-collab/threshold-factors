import X1Lean.Crossings

/-! Translation and scaling for the rational-law bounds. -/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal InnerProductSpace
namespace X1
noncomputable section

def centerScale (μ : Measure ℝ) (a L : ℝ) : Measure ℝ :=
  (μ.map (· + -a)).map (L * ·)

instance centerScale_probability (μ : Measure ℝ) [IsProbabilityMeasure μ] (a L : ℝ) :
    IsProbabilityMeasure (centerScale μ a L) := by
  unfold centerScale
  apply (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem centerScale_shifted (μ : Measure ℝ) (a L t : ℝ) :
    shifted (centerScale μ a L) (L*a) t = charFun μ (L*t) := by
  rw [shifted, centerScale, charFun_map_mul, charFun_map_add_const]
  have h : Complex.exp (↑⟪-a, L*t⟫_ℝ * Complex.I) = wave (-(L*a*t)) := by
    change _ = Complex.exp (_ * Complex.I)
    congr 2
    simp
    ring
  rw [h, wave_neg, mul_comm (charFun μ (L*t)), ← mul_assoc, mul_inv_cancel₀ (wave_ne _), one_mul]

theorem centerScale_integrable_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hm : MemLp (id : ℝ → ℝ) 2 μ) (a L : ℝ) :
    Integrable (fun x : ℝ => x^2) (centerScale μ a L) := by
  rw [centerScale, integrable_map_measure (by fun_prop) (by fun_prop : Measurable (L * ·)).aemeasurable,
    integrable_map_measure (by fun_prop) (by fun_prop : Measurable (· + -a)).aemeasurable]
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mp
  exact (hm.add (memLp_const (-a))).const_mul L

theorem centerScale_moment (μ : Measure ℝ) (a L : ℝ)
    (ha : ∫ x, id x ∂μ = a) :
    (∫ x, x^2 ∂centerScale μ a L) = L^2 * variance id μ := by
  rw [centerScale, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), variance_eq_integral measurable_id.aemeasurable,
    ha, ← integral_const_mul]
  congr 1
  ext x
  simp only [id_eq]
  ring

theorem ratio_rescale {f : ℝ → ℂ} {p q : ℕ} (h : Ratio f Complex.ofReal p q) (L : ℝ) :
    Ratio (fun t => f (L*t)) Complex.ofReal p q := by
  obtain ⟨P,Q,hp,hq,H⟩ := h
  let Z : ℂ[X] := C (L : ℂ) * X
  have hZ : Z.natDegree ≤ 1 := by
    exact natDegree_mul_le.trans (by simp)
  refine ⟨P.comp Z, Q.comp Z, natDegree_comp_le.trans ?_, natDegree_comp_le.trans ?_, ?_⟩
  · simpa using Nat.mul_le_mul hp hZ
  · simpa using Nat.mul_le_mul hq hZ
  intro t
  simpa [Z, Complex.ofReal_mul] using H (L*t)

theorem ratio_shifted_centerScale (μ : Measure ℝ) {p q : ℕ}
    (h : Ratio (charFun μ) Complex.ofReal p q) (a L : ℝ) :
    Ratio (shifted (centerScale μ a L) (L*a)) Complex.ofReal p q := by
  have he := funext (centerScale_shifted μ a L)
  rw [he]
  exact ratio_rescale h L


theorem propH_mean_one_line (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℕ}
    (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (h : Ratio (charFun μ) Complex.ofReal p q) :
    1 / ((p : ℝ) + q + 1)^2 ≤ variance id μ := by
  let ν := centerScale μ 1 1
  have hint := centerScale_integrable_sq μ hi 1 1
  have hvar : (∫ x, x^2 ∂ν) = variance id μ := by
    simpa [ν] using centerScale_moment μ 1 1 hm
  have hrat : Ratio (shifted ν 1) Complex.ofReal p q := by
    simpa [ν] using ratio_shifted_centerScale μ h 1 1
  have hp : 0 < variance id μ := by
    by_contra! hnonpos
    have hz : variance id μ = 0 := le_antisymm hnonpos (variance_nonneg id μ)
    let T := π*((p : ℝ) + q + 1)
    have hT : 0 ≤ T := by positivity
    have hh (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < (charFun ν t).re :=
      charFun_re_pos ν 0 t hint (by simp [hvar, hz]) (by simp) (by simp [pi_pos])
    have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (hh T ⟨hT,le_rfl⟩)))).1
    have hb := phase_of_cross ν (D := 1) hT
      (fun _ _ _ _ hx => Complex.ofReal_injective hx) (line_cross hrat) hh
    push_cast at hb
    dsimp [T] at hb
    linarith [pi_pos]
  exact propH_rational_line ν hp hint hvar hrat

theorem propH_mean_one_order (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (h : Ratio (charFun μ) Complex.ofReal N N) :
    1 / (2*(N : ℝ) + 1)^2 ≤ variance id μ := by
  convert propH_mean_one_line μ hi hm h using 1
  ring

theorem propH_mean_one_proper (μ : Measure ℝ) [IsProbabilityMeasure μ] {N : ℕ}
    (hN : 0 < N) (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = 1)
    (h : Ratio (charFun μ) Complex.ofReal (N-1) N) :
    1 / (2*(N : ℝ))^2 ≤ variance id μ := by
  convert propH_mean_one_line μ hi hm h using 1
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

theorem propH_disk_law (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ} {s : ℕ} (hr : 0 < r)
    (hi : MemLp (id : ℝ → ℝ) 2 μ) (hm : ∫ x, id x ∂μ = r)
    (hv : variance id μ = r) (h : Ratio (charFun μ) wave s s) :
    r ≤ (2*(s : ℝ) + 1)^2 := by
  have he : shifted (centerScale μ r 1) r = charFun μ := by
    funext t
    simpa using centerScale_shifted μ r 1 t
  apply propH_rational_disk (centerScale μ r 1) hr (centerScale_integrable_sq μ hi r 1)
  · simpa [hv] using centerScale_moment μ r 1 hm
  · rwa [he]


#print axioms propH_mean_one_line
#print axioms propH_mean_one_order
#print axioms propH_mean_one_proper
#print axioms propH_disk_law

#print axioms centerScale_probability
#print axioms centerScale_shifted
#print axioms centerScale_integrable_sq
#print axioms centerScale_moment
#print axioms ratio_rescale
#print axioms ratio_shifted_centerScale
end
end X1

