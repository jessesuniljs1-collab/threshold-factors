import X1Lean.Crossings

/-! The positive logarithmic derivative of a real-frequency rational transform. -/

open Real MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal ComplexConjugate
namespace X1
noncomputable section

def cauchyTerm (a : ℂ) (t : ℝ) : ℝ :=
  |a.im| / ((t - a.re)^2 + a.im^2)

theorem cauchyTerm_nonneg (a : ℂ) (t : ℝ) : 0 ≤ cauchyTerm a t := by
  unfold cauchyTerm
  positivity

theorem inv_linear_im (a : ℂ) (t : ℝ) :
    |(( (t : ℂ) - a)⁻¹).im| = cauchyTerm a t := by
  simp [Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    abs_div, cauchyTerm, ← sq, abs_of_nonneg (add_nonneg (sq_nonneg (t-a.re)) (sq_nonneg a.im))]

theorem cauchyTerm_lintegral (a : ℂ) :
    (∫⁻ t, ENNReal.ofReal (cauchyTerm a t)) ≤ ENNReal.ofReal π := by
  by_cases ha : a.im = 0
  · simp [cauchyTerm, ha]
  let b := |a.im|
  have hb : 0 < b := abs_pos.mpr ha
  let g (t : ℝ) := (1 + (b⁻¹ * t)^2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_mul_sq (inv_ne_zero hb.ne')
  have hgf : ∫ t, g t = π*b := by
    simp [g, abs_inv, abs_of_pos hb, div_eq_mul_inv]
  have he (t : ℝ) : cauchyTerm a t = b⁻¹ * g (t + -a.re) := by
    have hs : a.im^2 = b^2 := (sq_abs a.im).symm
    unfold cauchyTerm g
    rw [hs, show |a.im| = b by rfl]
    have hh : 0 < (t - a.re)^2 + b^2 := by positivity
    have h1 : 0 < 1 + (b⁻¹ * (t + -a.re))^2 := by positivity
    field_simp [hb.ne', hh.ne', h1.ne']
    <;> ring
  have hI : Integrable (fun t => cauchyTerm a t) := by
    simp_rw [he]
    exact (hg.comp_add_right _).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall (cauchyTerm_nonneg a))]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [he]
  rw [integral_const_mul, integral_add_right_eq_self, hgf]
  field_simp <;> rfl

theorem eval_roots_prod (P : ℂ[X]) (t : ℝ) :
    P.eval (t : ℂ) = P.leadingCoeff * (P.roots.map (fun a => (t : ℂ)-a)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  congr 2
  simp

theorem logDeriv_multiset_linear (r : Multiset ℂ) (t : ℝ)
    (h : (r.map (fun a => (t : ℂ)-a)).prod ≠ 0) :
    logDeriv (fun x : ℝ => (r.map (fun a => (x : ℂ)-a)).prod) t =
      (r.map (fun a => ((t : ℂ)-a)⁻¹)).sum := by
  have hdiff (s : Multiset ℂ) : DifferentiableAt ℝ
      (fun x : ℝ => (s.map (fun a => (x : ℂ)-a)).prod) t := by
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (by fun_prop : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ)-a) t).mul ih
  induction r using Multiset.induction with
  | empty => simp [logDeriv_const]
  | cons a r ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at h ⊢
      have ha : (t : ℂ) - a ≠ 0 := fun he => h (by simp [he])
      have hr : (r.map (fun a => (t : ℂ)-a)).prod ≠ 0 := fun he => h (by simp [he])
      rw [logDeriv_fun_mul t ha hr, ih hr]
      · have hh : HasDerivAt (fun x : ℝ => (x : ℂ)-a) 1 t := by
          simpa [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const a
        rw [logDeriv_apply, hh.deriv, one_div]
      · fun_prop
      · exact hdiff r

theorem logDeriv_eval_roots (P : ℂ[X]) (t : ℝ) (h : P.eval (t : ℂ) ≠ 0) :
    logDeriv (fun x : ℝ => P.eval (x : ℂ)) t =
      (P.roots.map (fun a => ((t : ℂ)-a)⁻¹)).sum := by
  simp only [eval_roots_prod] at h ⊢
  rw [logDeriv_const_mul t _ (fun he => h (by simp [he]))]
  exact logDeriv_multiset_linear _ _ (fun he => h (by simp [he]))


def rationalRate (f : ℝ → ℂ) (D t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((logDeriv f t).im / D)

theorem line_rate_identification (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : Integrable id μ) {D : ℝ} (hD : 0 < D) (t : ℝ) :
    phaseRate μ D t = rationalRate (shifted μ D) D t := by
  unfold phaseRate rationalRate
  by_cases hχ : charFun μ t = 0
  · simp [hχ, logDeriv_apply, shifted]
  have hE : HasDerivAt (fun x : ℝ => wave (D*x))
      (wave (D*t) * ((D : ℂ) * Complex.I)) t := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (D : ℂ)).mul_const Complex.I
    simpa [wave, Circle.coe_exp, Complex.ofRealCLM_apply, Complex.ofReal_mul] using h.cexp
  have hm : MemLp (id : ℝ → ℝ) (↑(1 : ℕ)) μ := by
    simpa using (memLp_one_iff_integrable.mpr hi)
  have hdiff : DifferentiableAt ℝ (charFun μ) t :=
    (contDiff_charFun hm).differentiable (by simp) t
  unfold shifted
  rw [if_neg hχ, logDeriv_fun_mul (f := fun x : ℝ => wave (D*x)) t (wave_ne _) hχ hE.differentiableAt hdiff,
    logDeriv_apply, hE.deriv, mul_div_cancel_left₀ _ (wave_ne _), Complex.add_im,
    Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_one, zero_mul, add_zero, logDeriv_apply, add_div, div_self hD.ne']

theorem rationalRate_even {f : ℝ → ℂ} (hd : Differentiable ℝ f)
    (hf : ∀ t, f (-t) = conj (f t)) (D t : ℝ) :
    rationalRate f D (-t) = rationalRate f D t := by
  have hd' := deriv_comp_neg (f := f) (x := t)
  have he : (fun x : ℝ => f (-x)) = fun x => conj (f x) := funext hf
  rw [he] at hd'
  have hc := ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t (hd t).hasDerivAt).deriv
  change deriv (fun x : ℝ => conj (f x)) t = conj (deriv f t) at hc
  rw [hc] at hd'
  have hh : deriv f (-t) = -conj (deriv f t) := neg_eq_iff_eq_neg.mp hd'.symm
  rw [rationalRate, rationalRate, logDeriv_apply, logDeriv_apply, hf, hh,
    neg_div, ← map_div₀, Complex.neg_im, Complex.conj_im, neg_neg]

theorem logDeriv_ratio {f : ℝ → ℂ} {P Q : ℂ[X]}
    (h : ∀ t : ℝ, Q.eval (t : ℂ) ≠ 0 ∧ P.eval (t : ℂ) = f t * Q.eval (t : ℂ))
    (t : ℝ) (hf : f t ≠ 0) :
    logDeriv f t = (P.roots.map (fun a => ((t : ℂ)-a)⁻¹)).sum -
      (Q.roots.map (fun a => ((t : ℂ)-a)⁻¹)).sum := by
  have he : f = fun x : ℝ => P.eval (x : ℂ) / Q.eval (x : ℂ) := by
    funext x
    exact (eq_div_iff (h x).1).2 (h x).2.symm
  have hp : P.eval (t : ℂ) ≠ 0 := by rw [(h t).2]; exact mul_ne_zero hf (h t).1
  rw [he, logDeriv_fun_div t hp (h t).1, logDeriv_eval_roots _ _ hp,
    logDeriv_eval_roots _ _ (h t).1]
  · exact ((P.hasDerivAt (t : ℂ)).comp_ofReal (z := t)).differentiableAt
  · exact ((Q.hasDerivAt (t : ℂ)).comp_ofReal (z := t)).differentiableAt

theorem sum_im_abs_le (r : Multiset ℂ) (t : ℝ) :
    |((r.map (fun a => ((t : ℂ)-a)⁻¹)).sum).im| ≤
      (r.map (fun a => cauchyTerm a t)).sum := by
  induction r using Multiset.induction with
  | empty => simp
  | cons a r ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      exact (abs_add_le _ _).trans (add_le_add (inv_linear_im a t).le ih)

theorem cauchySum_lintegral (r : Multiset ℂ) {D : ℝ} (hD : 0 < D) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((r.map (fun a => cauchyTerm a t)).sum / D)) ≤
      ENNReal.ofReal ((r.card : ℝ) * π / D) := by
  have hnn (t : ℝ) (s : Multiset ℂ) :
      0 ≤ (s.map (fun a => cauchyTerm a t)).sum :=
    Multiset.sum_nonneg (by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
        exact cauchyTerm_nonneg a t)
  induction r using Multiset.induction with
  | empty => simp
  | cons a r ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
      have hm : Measurable (fun t => ENNReal.ofReal (cauchyTerm a t / D)) := by
        unfold cauchyTerm
        fun_prop
      simp_rw [add_div, ENNReal.ofReal_add (div_nonneg (cauchyTerm_nonneg _ _) hD.le)
        (div_nonneg (hnn _ _) hD.le)]
      rw [lintegral_add_left hm, add_mul, add_div,
        ENNReal.ofReal_add (by positivity) (by positivity), one_mul, add_comm]
      apply add_le_add ih
      simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (cauchyTerm_nonneg _ _)]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul pi_pos.le]
      exact mul_le_mul_left (cauchyTerm_lintegral _) _


theorem half_line_budget {g : ℝ → ℝ≥0∞} (hm : Measurable g)
    (he : ∀ t, g (-t) = g t) {C : ℝ}
    (h : (∫⁻ t, g t) ≤ ENNReal.ofReal (2*C)) :
    (∫⁻ t in Ioi (0:ℝ), g t) ≤ ENNReal.ofReal C := by
  have heq : (∫⁻ t in Iio (0:ℝ), g t) = ∫⁻ t in Ioi (0:ℝ), g t := by
    conv_lhs => rw [← Measure.map_neg_eq_self (volume : Measure ℝ),
      setLIntegral_map measurableSet_Iio hm (by fun_prop : Measurable (fun t : ℝ => -t))]
    simp only [he]
    congr 1
    ext x
    simp
  have hU : (∫⁻ t in Ioi (0:ℝ) ∪ Iio (0:ℝ), g t) ≤ ENNReal.ofReal (2*C) :=
    (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans h
  rw [lintegral_union measurableSet_Iio (by rw [disjoint_left]; intro x hx hy; exact (not_lt_of_ge (mem_Ioi.mp hx).le) (mem_Iio.mp hy)), heq,
    ← two_mul, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat] at hU
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := by simp
  have h2z : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  exact (ENNReal.mul_le_mul_iff_right h2z h2).mp hU

theorem rational_half_budget {f : ℝ → ℂ} {p q : ℕ} (h : Ratio f Complex.ofReal p q)
    (hs : ∀ t, f (-t) = conj (f t)) {D : ℝ} (hD : 0 < D) :
    (∫⁻ t in Ioi (0:ℝ), rationalRate f D t) ≤ ENNReal.ofReal (π*((p:ℝ)+q)/(2*D)) := by
  obtain ⟨P,Q,hp,hq,H⟩ := h
  have he : f = fun x : ℝ => P.eval (x : ℂ) / Q.eval (x : ℂ) := by
    funext x
    exact (eq_div_iff (H x).1).2 (H x).2.symm
  have hd : Differentiable ℝ f := by
    intro x
    rw [he]
    exact ((P.hasDerivAt (x : ℂ)).comp_ofReal (z := x)).differentiableAt.div
      ((Q.hasDerivAt (x : ℂ)).comp_ofReal (z := x)).differentiableAt (H x).1
  apply half_line_budget
  · unfold rationalRate logDeriv
    simp only [Pi.div_apply]
    exact ((Complex.measurable_im.comp ((measurable_deriv f).div hd.continuous.measurable)).div_const _).ennreal_ofReal
  · exact rationalRate_even hd hs D
  let r := P.roots + Q.roots
  refine (lintegral_mono (g := fun t => ENNReal.ofReal
    ((r.map (fun a => cauchyTerm a t)).sum / D)) ?_).trans ?_
  · intro t
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hD.le
    change (logDeriv f t).im ≤ _
    by_cases hf : f t = 0
    · simp only [logDeriv_apply, hf, div_zero, Complex.zero_im]
      exact Multiset.sum_nonneg (by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
        exact cauchyTerm_nonneg a t)
    · rw [logDeriv_ratio H t hf, Complex.sub_im]
      dsimp [r]
      rw [Multiset.map_add, Multiset.sum_add]
      have ha := sum_im_abs_le P.roots t
      have hb := sum_im_abs_le Q.roots t
      linarith [(le_abs_self _).trans ha, (neg_le_abs _).trans hb]
  · apply (cauchySum_lintegral r hD).trans
    apply ENNReal.ofReal_le_ofReal
    have hcard : (r.card : ℝ) ≤ (p:ℝ)+q := by
      dsimp [r]
      rw [Multiset.card_add]
      exact_mod_cast Nat.add_le_add ((card_roots' P).trans hp) ((card_roots' Q).trans hq)
    calc
      _ ≤ ((p:ℝ)+q)*π/D :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard pi_pos.le) hD.le
      _ = _ := by ring

theorem line_phase_budget (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : Integrable id μ)
    {D : ℝ} (hD : 0 < D) {p q : ℕ} (h : Ratio (shifted μ D) Complex.ofReal p q) :
    (∫⁻ t in Ioi (0:ℝ), phaseRate μ D t) ≤ ENNReal.ofReal (π*((p:ℝ)+q)/(2*D)) := by
  simp_rw [line_rate_identification μ hi hD]
  exact rational_half_budget h (shifted_conj μ D) hD

#print axioms half_line_budget
#print axioms rational_half_budget
#print axioms line_phase_budget

#print axioms line_rate_identification
#print axioms rationalRate_even
#print axioms logDeriv_ratio
#print axioms sum_im_abs_le
#print axioms cauchySum_lintegral

#print axioms cauchyTerm_nonneg
#print axioms inv_linear_im
#print axioms cauchyTerm_lintegral
#print axioms eval_roots_prod
#print axioms logDeriv_multiset_linear
#print axioms logDeriv_eval_roots
end
end X1

