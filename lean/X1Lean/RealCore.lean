/-
X1 — real-analysis core lemmas formalized with Mathlib (Claude, round 8; Lean 4.36.0, Mathlib v4.36.0).
No `sorry`, no `native_decide`, no axioms beyond Mathlib's standard ones.
-/
import Mathlib

open Real Set

namespace X1

/-! ### 1. Reduced Gaussian lattice polynomials for k = 2, 3, 4 (Theorem E): strict monotonicity on ℝ,
existence and uniqueness of the root, and its rational bracket. -/

def g2 (V : ℝ) : ℝ := 3 * V - 4
def g3 (V : ℝ) : ℝ := 15 * V ^ 3 - 105 * V ^ 2 + 259 * V - 225
def g4 (V : ℝ) : ℝ := 105 * V ^ 3 - 840 * V ^ 2 + 2352 * V - 2304

theorem g3_strictMono : StrictMono g3 := by
  intro x y hxy
  have hpos : 0 < 15 * (x ^ 2 + x * y + y ^ 2) - 105 * (x + y) + 259 := by
    nlinarith [sq_nonneg (x - 7 / 3), sq_nonneg (y - 7 / 3), sq_nonneg (x + y - 14 / 3)]
  have hfac : g3 y - g3 x = (y - x) * (15 * (x ^ 2 + x * y + y ^ 2) - 105 * (x + y) + 259) := by
    unfold g3; ring
  have : 0 < g3 y - g3 x := by rw [hfac]; exact mul_pos (by linarith) hpos
  linarith

theorem g4_strictMono : StrictMono g4 := by
  intro x y hxy
  have hpos : 0 < 105 * (x ^ 2 + x * y + y ^ 2) - 840 * (x + y) + 2352 := by
    nlinarith [sq_nonneg (x - 8 / 3), sq_nonneg (y - 8 / 3), sq_nonneg (x + y - 16 / 3)]
  have hfac : g4 y - g4 x = (y - x) * (105 * (x ^ 2 + x * y + y ^ 2) - 840 * (x + y) + 2352) := by
    unfold g4; ring
  have : 0 < g4 y - g4 x := by rw [hfac]; exact mul_pos (by linarith) hpos
  linarith

theorem g2_root : g2 (4 / 3) = 0 := by unfold g2; norm_num

theorem g3_root_bracket :
    ∃ V ∈ Ioo (24582300112 / 10 ^ 10 : ℝ) (24582300113 / 10 ^ 10), g3 V = 0 := by
  have hc : ContinuousOn g3 (Icc (24582300112 / 10 ^ 10 : ℝ) (24582300113 / 10 ^ 10)) := by
    unfold g3; fun_prop
  have hl : g3 (24582300112 / 10 ^ 10) < 0 := by unfold g3; norm_num
  have hh : 0 < g3 (24582300113 / 10 ^ 10) := by unfold g3; norm_num
  obtain ⟨V, hV, hV0⟩ := intermediate_value_Ioo (by norm_num) hc ⟨hl, hh⟩
  exact ⟨V, hV, hV0⟩

theorem g4_root_bracket :
    ∃ V ∈ Ioo (27918132880 / 10 ^ 10 : ℝ) (27918132881 / 10 ^ 10), g4 V = 0 := by
  have hc : ContinuousOn g4 (Icc (27918132880 / 10 ^ 10 : ℝ) (27918132881 / 10 ^ 10)) := by
    unfold g4; fun_prop
  have hl : g4 (27918132880 / 10 ^ 10) < 0 := by unfold g4; norm_num
  have hh : 0 < g4 (27918132881 / 10 ^ 10) := by unfold g4; norm_num
  obtain ⟨V, hV, hV0⟩ := intermediate_value_Ioo (by norm_num) hc ⟨hl, hh⟩
  exact ⟨V, hV, hV0⟩

/-- the zero of g3 is unique on ℝ (so γ₆ is the unique root, located in the bracket). -/
theorem g3_root_unique {V W : ℝ} (hV : g3 V = 0) (hW : g3 W = 0) : V = W :=
  g3_strictMono.injective (hV.trans hW.symm)

theorem g4_root_unique {V W : ℝ} (hV : g4 V = 0) (hW : g4 W = 0) : V = W :=
  g4_strictMono.injective (hV.trans hW.symm)

/-! ### 2. Harmonic counting weight (6B §1): for x > 0, the integers k with x < k < 2x satisfy Σ 1/k ≤ 1. -/

theorem harmonic_weight_le_one (x : ℝ) (hx : 0 < x) :
    ∑ k ∈ (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun k : ℕ => x < k ∧ (k : ℝ) < 2 * x), (1 : ℝ) / k ≤ 1 := by
  set m := ⌊x⌋₊ with hm
  set S := (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun k : ℕ => x < k ∧ (k : ℝ) < 2 * x) with hS
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx.le
  have hxm : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsub : S ⊆ Finset.Icc (m + 1) (2 * m + 1) := by
    intro k hk
    rw [hS, Finset.mem_filter] at hk
    obtain ⟨_, hk1, hk2⟩ := hk
    rw [Finset.mem_Icc]
    constructor
    · have : (m : ℝ) < k := lt_of_le_of_lt hmx hk1
      exact_mod_cast this
    · have h2 : (k : ℝ) < 2 * (m : ℝ) + 2 := by linarith
      have h3 : k < 2 * m + 2 := by exact_mod_cast h2
      omega
  have hcard : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
    have h1 : S.card ≤ (Finset.Icc (m + 1) (2 * m + 1)).card := Finset.card_le_card hsub
    have h2 : (Finset.Icc (m + 1) (2 * m + 1)).card = m + 1 := by
      rw [Nat.card_Icc]; omega
    have : S.card ≤ m + 1 := h2 ▸ h1
    exact_mod_cast this
  have hterm : ∀ k ∈ S, (1 : ℝ) / k ≤ 1 / ((m : ℝ) + 1) := by
    intro k hk
    have hk' := hsub hk
    rw [Finset.mem_Icc] at hk'
    have hk1 : (m : ℝ) + 1 ≤ k := by exact_mod_cast hk'.1
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hpos hk1
  calc ∑ k ∈ S, (1 : ℝ) / k ≤ ∑ _k ∈ S, (1 : ℝ) / ((m : ℝ) + 1) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (1 / ((m : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right hcard; positivity
    _ = 1 := by field_simp

/-! ### 3. Order-four lemma (7A §1), real-part form: if u(0) = 1, u(T) = 0, u'(0) = u'(T) = 0 and |u''| ≤ M,
then M T² ≥ 4. Applied to u = Re χ (χ centered characteristic function, M = σ²) it gives Tσ ≥ 2. -/

theorem order_four (u u' u'' : ℝ → ℝ) (M T : ℝ) (hT : 0 ≤ T)
    (hu : ∀ t, HasDerivAt u (u' t) t) (hu' : ∀ t, HasDerivAt u' (u'' t) t)
    (hM : ∀ t, |u'' t| ≤ M) (h0 : u 0 = 1) (hT0 : u T = 0) (h0' : u' 0 = 0) (hT' : u' T = 0) :
    4 ≤ M * T ^ 2 := by
  -- φ(t) = u t + M t²/2 has φ'' = u'' + M ≥ 0
  have hφ' : ∀ t, HasDerivAt (fun s => u' s + M * s) (u'' t + M) t := by
    intro t
    convert (hu' t).add ((hasDerivAt_id' t).const_mul M) using 1; ring
  have hmonoφ' : Monotone (fun s => u' s + M * s) := by
    apply monotone_of_deriv_nonneg
    · intro t; exact (hφ' t).differentiableAt
    · intro t; rw [(hφ' t).deriv]; have := hM t; linarith [neg_abs_le (u'' t)]
  have hφ : ∀ t, HasDerivAt (fun s => u s + M * s ^ 2 / 2) (u' t + M * t) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => M * s ^ 2 / 2) (M * t) t := by
      have := ((hasDerivAt_pow 2 t).const_mul M).div_const 2
      convert this using 1; push_cast; ring
    exact (hu t).add h2
  have hmonoφ : MonotoneOn (fun s => u s + M * s ^ 2 / 2) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hφ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hφ t).deriv]
      have := hmonoφ' (le_of_lt (mem_Ioi.mp ht))
      simp only [h0', mul_zero, add_zero] at this
      linarith
  -- ψ(t) = u t - M (T - t)²/2 has ψ'' = u'' - M ≤ 0
  have hψ' : ∀ t, HasDerivAt (fun s => u' s + M * (T - s)) (u'' t - M) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => M * (T - s)) (M * (-1)) t := by
      have := ((hasDerivAt_id t).const_sub T).const_mul M
      simpa using this
    have := (hu' t).add h1
    convert this using 1; ring
  have hantiψ' : Antitone (fun s => u' s + M * (T - s)) := by
    apply antitone_of_deriv_nonpos
    · intro t; exact (hψ' t).differentiableAt
    · intro t; rw [(hψ' t).deriv]; have := hM t; linarith [le_abs_self (u'' t)]
  have hψ : ∀ t, HasDerivAt (fun s => u s - M * (T - s) ^ 2 / 2) (u' t + M * (T - t)) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => M * (T - s) ^ 2 / 2) (M * (2 * (T - t) * (-1)) / 2) t := by
      have hsub : HasDerivAt (fun s : ℝ => T - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub T
      have := ((hsub.pow 2).const_mul M).div_const 2
      convert this using 1; push_cast; ring
    have := (hu t).sub h2
    convert this using 1; ring
  have hmonoψ : MonotoneOn (fun s => u s - M * (T - s) ^ 2 / 2) (Iic T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic T)
    · exact fun t _ => (hψ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hψ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Iic] at ht
      rw [(hψ t).deriv]
      have := hantiψ' (le_of_lt (mem_Iio.mp ht))
      simp only [hT', sub_self, mul_zero, add_zero] at this
      linarith
  have hT2 : (0 : ℝ) ≤ T / 2 := by linarith
  have a1 := hmonoφ (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr hT2) hT2
  have a2 := hmonoψ (mem_Iic.mpr (by linarith : T / 2 ≤ T)) (mem_Iic.mpr (le_refl T)) (by linarith)
  simp only [h0, hT0] at a1 a2
  nlinarith [a1, a2]

/-! ### 4. Arithmetic core of Proposition H: from the phase-count consequence on [0, π/(2√v)) deduce v ≥ 1/(p+q+1)². -/

theorem propH_core (v n : ℝ) (hv : 0 < v) (hn : 0 ≤ n)
    (h : ∀ T : ℝ, 0 ≤ T → T < π / (2 * √v) → T - π / 2 < π * n / 2) :
    1 / (n + 1) ^ 2 ≤ v := by
  have hs : 0 < √v := Real.sqrt_pos.mpr hv
  have hc : π / (2 * √v) ≤ π * n / 2 + π / 2 := by
    by_contra hcon0
    have hcon := lt_of_not_ge hcon0
    set T := (π / (2 * √v) + (π * n / 2 + π / 2)) / 2 with hTdef
    have hT0 : 0 ≤ T := by
      have : 0 ≤ π * n / 2 + π / 2 := by positivity
      have : 0 < π / (2 * √v) := by positivity
      rw [hTdef]; linarith
    have := h T hT0 (by rw [hTdef]; linarith)
    rw [hTdef] at this
    linarith
  have h1 : 1 ≤ (n + 1) * √v := by
    have hpi : 0 < π := Real.pi_pos
    have : π / (2 * √v) ≤ π * (n + 1) / 2 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hn1 : 0 < n + 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hsq : (√v) ^ 2 = v := Real.sq_sqrt hv.le
  nlinarith [h1, hsq, sq_nonneg ((n + 1) * √v - 1)]

end X1
