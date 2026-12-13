import X1Lean.Transfers

open Real MeasureTheory Set Filter Topology Polynomial
open scoped ENNReal ComplexConjugate
namespace X1
noncomputable section

def wave (t : ℝ) : ℂ := Circle.exp t

theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, Circle.exp_add]

theorem wave_neg (x : ℝ) : wave (-x) = (wave x)⁻¹ := by
  simp [wave, Circle.exp_neg]

theorem wave_ne (x : ℝ) : wave x ≠ 0 := (Circle.exp x).coe_ne_zero

theorem wave_inj : InjOn wave (Ioo (-π) π) := by
  intro x hx y hy h
  exact Circle.exp_injOn_Ico (a := -π) (b := π) (by linarith)
    ⟨hx.1.le,hx.2⟩ ⟨hy.1.le,hy.2⟩ (Subtype.ext h)

def shifted (μ : Measure ℝ) (D t : ℝ) := wave (D*t) * charFun μ t

def Ratio (f z : ℝ → ℂ) (p q : ℕ) : Prop :=
  ∃ P Q : ℂ[X], P.natDegree ≤ p ∧ Q.natDegree ≤ q ∧
    ∀ t, Q.eval (z t) ≠ 0 ∧ P.eval (z t) = f t * Q.eval (z t)

def Cross (f z : ℝ → ℂ) (n : ℕ) : Prop :=
  ∀ c : ℂ, ∃ A : ℂ[X], A.natDegree ≤ n ∧
    ∀ t, A.eval (z t) = 0 ↔ f t = c * f (-t)

theorem line_cross {f : ℝ → ℂ} {p q : ℕ} (h : Ratio f Complex.ofReal p q) :
    Cross f Complex.ofReal (p+q) := by
  obtain ⟨P,Q,hP,hQ,H⟩ := h
  intro c
  refine ⟨P * Q.comp (-X) - C c * (Q * P.comp (-X)), ?_, ?_⟩
  · refine (natDegree_sub_le_of_le ?_ ?_).trans (max_le le_rfl le_rfl)
    · exact natDegree_mul_le.trans (Nat.add_le_add hP
        (natDegree_comp_le.trans (by simpa using hQ)))
    · apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add, add_comm p]
      exact natDegree_mul_le.trans (Nat.add_le_add hQ
        (natDegree_comp_le.trans (by simpa using hP)))
  intro t
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_neg, eval_X, ← Complex.ofReal_neg,
    (H t).2, (H (-t)).2]
  rw [show f t * Q.eval ↑t * Q.eval ↑(-t) - c * (Q.eval ↑t * (f (-t) * Q.eval ↑(-t))) =
    (f t - c * f (-t)) * Q.eval ↑t * Q.eval ↑(-t) by ring]
  have hn : Q.eval (- (t : ℂ)) ≠ 0 := by simpa using (H (-t)).1
  simp [(H t).1, hn, sub_eq_zero]

theorem reflect_wave (P : ℂ[X]) (s : ℕ) (hp : P.natDegree ≤ s) (t : ℝ) :
    (P.reflect s).eval (wave t) = P.eval (wave (-t)) * wave t ^ s := by
  let := invertibleOfNonzero (wave_ne (-t))
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) (wave (-t)) s P hp
  rw [invOf_eq_inv, wave_neg, inv_inv, inv_pow] at h
  simpa [wave_neg, eval₂_at_apply, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero s (wave_ne t))] using h

theorem disk_cross {f : ℝ → ℂ} {s : ℕ} (h : Ratio f wave s s) :
    Cross f wave (2*s) := by
  obtain ⟨P,Q,hP,hQ,H⟩ := h
  intro c
  refine ⟨P * Q.reflect s - C c * (Q * P.reflect s), ?_, ?_⟩
  · rw [two_mul]
    refine (natDegree_sub_le_of_le ?_ ?_).trans (max_le le_rfl le_rfl)
    · exact natDegree_mul_le.trans (Nat.add_le_add hP
        (natDegree_reflect_le.trans (max_le le_rfl hQ)))
    · apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add]
      exact natDegree_mul_le.trans (Nat.add_le_add hQ
        (natDegree_reflect_le.trans (max_le le_rfl hP)))
  intro t
  simp only [eval_sub, eval_mul, eval_C, reflect_wave _ _ hP, reflect_wave _ _ hQ,
    (H t).2, (H (-t)).2]
  generalize_proofs
  rw [show f t * Q.eval (wave t) * (Q.eval (wave (-t)) * wave t ^ s) -
      c * (Q.eval (wave t) * (f (-t) * Q.eval (wave (-t)) * wave t ^ s)) =
      (f t - c * f (-t)) * Q.eval (wave t) * Q.eval (wave (-t)) * wave t ^ s by ring]
  simp [(H t).1, (H (-t)).1, wave_ne, sub_eq_zero]



theorem shifted_conj (μ : Measure ℝ) (D t : ℝ) :
    shifted μ D (-t) = conj (shifted μ D t) := by
  simp only [shifted, mul_neg, charFun_neg, map_mul]
  congr 1
  rw [wave_neg]
  exact Circle.coe_inv_eq_conj (Circle.exp (D*t))

theorem shifted_lift (μ : Measure ℝ) (D t : ℝ) :
    shifted μ D t = (‖charFun μ t‖ : ℂ) * wave (D*t + (charFun μ t).arg) := by
  rw [shifted, wave_add]
  have h := Complex.norm_mul_exp_arg_mul_I (charFun μ t)
  change (‖charFun μ t‖ : ℂ) * wave (charFun μ t).arg = charFun μ t at h
  calc
    _ = wave (D*t) * ((‖charFun μ t‖ : ℂ) * wave (charFun μ t).arg) := by rw [h]
    _ = _ := by ring

theorem cross_of_lift (μ : Measure ℝ) (D t : ℝ) :
    shifted μ D t = wave (2 * (D*t + (charFun μ t).arg)) * shifted μ D (-t) := by
  rw [shifted_conj, shifted_lift, map_mul, Complex.conj_ofReal]
  generalize D*t + (charFun μ t).arg = a
  have hc : conj (wave a) = wave (-a) := by
    rw [wave_neg]
    exact (Circle.coe_inv_eq_conj (Circle.exp a)).symm
  rw [hc, mul_left_comm, ← wave_add, show 2*a + -a = a by ring]

theorem arg_continuousOn_pos (μ : Measure ℝ) [IsFiniteMeasure μ] {S : Set ℝ}
    (h : ∀ t ∈ S, 0 < (charFun μ t).re) :
    ContinuousOn (fun t => (charFun μ t).arg) S :=
  fun t ht => ((Complex.continuousAt_arg (Or.inl (h t ht))).comp
    (continuous_charFun.continuousAt (x := t))).continuousWithinAt

theorem phase_of_cross (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {D T : ℝ} {n : ℕ} {z : ℝ → ℂ} (hT : 0 ≤ T) (hz : InjOn z (Ioo (-T) T))
    (h : Cross (shifted μ D) z n) (hp : ∀ t ∈ Icc 0 T, 0 < (charFun μ t).re) :
    D*T + (charFun μ T).arg ≤ π*n/2 := by
  let L (t : ℝ) := D*t + (charFun μ t).arg
  have hr (t : ℝ) (ht : t ∈ Icc (-T) T) : 0 < (charFun μ t).re := by
    by_cases ht' : 0 ≤ t
    · exact hp t ⟨ht', ht.2⟩
    · have hh := hp (-t) ⟨by linarith, by linarith [ht.1]⟩
      simpa [charFun_neg] using hh
  have hL : ContinuousOn L (Icc (-T) T) :=
    (continuous_const.mul continuous_id).continuousOn.add (arg_continuousOn_pos μ hr)
  have hodd : L (-T) = -L T := by
    have ha := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl (hp T ⟨hT, le_rfl⟩)))).2
    simp [L, charFun_neg, Complex.arg_conj, show (charFun μ T).arg ≠ π by linarith [pi_pos]]
    ring
  by_contra! hf
  have hlow : L (-T) < -(n : ℝ)*π/2 := by rw [hodd]; linarith
  have hhigh : (n : ℝ)*π/2 < L T := by linarith
  let a (k : Fin (n+1)) := ((k : ℕ) : ℝ)*π - (n : ℝ)*π/2
  have ha (k : Fin (n+1)) : a k ∈ Ioo (L (-T)) (L T) := by
    have hb : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast (show (k : ℕ) ≤ n by omega)
    have hc : 0 ≤ ((k : ℕ) : ℝ) := by positivity
    exact ⟨by dsimp [a]; nlinarith [Real.pi_pos], by dsimp [a]; nlinarith [Real.pi_pos]⟩
  have hiv := intermediate_value_Ioo (by linarith : -T ≤ T) hL
  choose t ht htL using fun k => hiv (ha k)
  have hperiod (k : ℕ) : wave ((k : ℝ)*(2*π)) = 1 := by
    induction k with
    | zero => simp [wave]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, wave_add, ih]
      simp [wave]
  let c := wave (-(n : ℝ)*π)
  obtain ⟨A, hA, he⟩ := h c
  have hroot (k : Fin (n+1)) : A.eval (z (t k)) = 0 := by
    apply (he _).2
    have hw : wave (2 * L (t k)) = c := by
      rw [htL k, show 2 * a k = (-(n : ℝ)*π) + ((k : ℕ) : ℝ)*(2*π) by dsimp [a]; ring,
        wave_add, hperiod, mul_one]
    exact hw ▸ cross_of_lift μ D (t k)
  have hnA : A ≠ 0 := by
    intro hnA
    have hh (x : ℝ) := (he x).1 (by simp [hnA])
    have h0 : c = 1 := by simpa [shifted, wave] using (hh 0).symm
    have hh' : 0 < L T := by linarith [mul_nonneg (Nat.cast_nonneg n) pi_pos.le]
    have hhalf : min (π/4) (L T / 2) ∈ Ioo (L (-T)) (L T) := by
      rw [hodd]
      exact ⟨lt_trans (neg_neg_of_pos hh') (lt_min (by positivity) (by positivity)),
        (min_le_right _ _).trans_lt (by linarith)⟩
    obtain ⟨x,hx,hxL⟩ := hiv hhalf
    have hn : shifted μ D (-x) ≠ 0 :=
      mul_ne_zero (wave_ne _) (fun hh' => by simpa [hh'] using hr (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    have hw := mul_right_cancel₀ hn ((cross_of_lift μ D x).symm.trans (hh x))
    rw [h0, ← show wave 0 = 1 by simp [wave]] at hw
    have hpos : 0 < L x := hxL ▸ lt_min (by positivity) (by positivity)
    have hbound : L x ≤ π/4 := hxL ▸ min_le_left _ _
    have := wave_inj (show 2 * L x ∈ Ioo (-π) π from ⟨by linarith, by linarith⟩)
      (show (0 : ℝ) ∈ Ioo (-π) π from ⟨by linarith, pi_pos⟩) hw
    linarith
  have hinj : Function.Injective (fun k => z (t k)) := by
    intro i j hij
    have htij := hz (ht i) (ht j) hij
    have haij : a i = a j := by rw [← htL i, ← htL j, htij]
    apply Fin.ext
    have : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      have heq : ((i : ℕ) : ℝ) * π = ((j : ℕ) : ℝ) * π := by dsimp [a] at haij; linarith
      exact mul_right_cancel₀ pi_ne_zero heq
    exact_mod_cast this
  let ι : Fin (n+1) ↪ ℂ := ⟨_, hinj⟩
  have hcard := Polynomial.card_le_degree_of_subset_roots (p := A)
    (Z := Finset.univ.map ι) (by
      intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_def.mpr hx)
      exact (mem_roots hnA).2 (hroot k))
  have hdeg : n+1 ≤ A.natDegree := by
    simpa [Finset.card_map, Finset.card_univ, Fintype.card_fin, degree_eq_natDegree hnA] using hcard
  omega


/-- The finite line bound for a normalized centered law with rational representation. -/
theorem propH_rational_line (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ} {p q : ℕ} (hv : 0 < v) (hi : Integrable (fun x => x^2) μ)
    (hm : ∫ x, x^2 ∂μ = v) (h : Ratio (shifted μ 1) Complex.ofReal p q) :
    1 / ((p : ℝ) + q + 1)^2 ≤ v := by
  apply propH_line_transfer μ v (p+q) hv (by positivity) hi hm
  intro T hT hp
  simpa using phase_of_cross μ (D := 1) hT
    (fun _ _ _ _ hh => Complex.ofReal_injective hh) (line_cross h) hp

theorem propH_rational_order (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ} {N : ℕ} (hv : 0 < v) (hi : Integrable (fun x => x^2) μ)
    (hm : ∫ x, x^2 ∂μ = v) (h : Ratio (shifted μ 1) Complex.ofReal N N) :
    1 / (2*(N : ℝ) + 1)^2 ≤ v := by
  convert propH_rational_line μ hv hi hm h using 1 <;> ring

theorem propH_rational_proper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {v : ℝ} {N : ℕ} (hN : 0 < N) (hv : 0 < v) (hi : Integrable (fun x => x^2) μ)
    (hm : ∫ x, x^2 ∂μ = v) (h : Ratio (shifted μ 1) Complex.ofReal (N-1) N) :
    1 / (2*(N : ℝ))^2 ≤ v := by
  convert propH_rational_line μ hv hi hm h using 1 <;>
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] <;> ring

theorem propH_rational_disk (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} {s : ℕ} (hr : 0 < r) (hi : Integrable (fun x => x^2) μ)
    (hm : ∫ x, x^2 ∂μ = r) (h : Ratio (shifted μ r) wave s s) :
    r ≤ (2*(s : ℝ)+1)^2 := by
  apply propH_disk_transfer μ r s hr (by positivity) hi hm
  intro T ht hπ hp
  have hinj : InjOn wave (Ioo (-T) T) :=
    wave_inj.mono (Ioo_subset_Ioo (by linarith) hπ)
  push_cast at *
  have hx := phase_of_cross μ ht hinj (disk_cross h) hp
  push_cast at hx
  linarith

#print axioms wave_add
#print axioms wave_neg
#print axioms wave_ne
#print axioms wave_inj
#print axioms line_cross
#print axioms reflect_wave
#print axioms disk_cross
#print axioms shifted_conj
#print axioms shifted_lift
#print axioms cross_of_lift
#print axioms arg_continuousOn_pos
#print axioms phase_of_cross
#print axioms propH_rational_line
#print axioms propH_rational_order
#print axioms propH_rational_proper
#print axioms propH_rational_disk
end
end X1

