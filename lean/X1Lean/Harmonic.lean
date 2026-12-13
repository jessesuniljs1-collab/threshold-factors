import X1Lean.RealCore

open MeasureTheory Set
open scoped ENNReal
namespace X1

/-- Pointwise bound on the density after dilation. -/
theorem harmonic_density (a t : ℝ) (ha : 0 < a) (ht : a < t) (S : ℕ → Set ℝ)
    (hs : ∀ k : ℕ, t ∈ S k → (k : ℝ) * a < t ∧ t < k * (2 * a)) :
    (∑' k : ℕ, (S k).indicator (fun _ => ENNReal.ofReal (1 / (k : ℝ))) t) ≤ 1 := by
  let x := t / (2 * a)
  have hx : 0 < x := div_pos (ha.trans ht) (by positivity)
  let F := (Finset.range (⌊2 * x⌋₊ + 1)).filter (fun k : ℕ => x < k ∧ (k : ℝ) < 2 * x)
  have supp (k : ℕ) (hk : t ∈ S k) : k ∈ F := by
    obtain ⟨h₁,h₂⟩ := hs k hk
    have hu : (k : ℝ) < 2 * x := by
      rw [show 2 * x = t / a by unfold x; field_simp]
      exact (lt_div_iff₀ ha).mpr h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_floor hu.le)), (div_lt_iff₀ (by positivity : 0 < 2 * a)).mpr h₂, hu⟩
  rw [tsum_eq_sum (s := F) (fun k hk => indicator_of_notMem (mt (supp k) hk) _)]
  calc
    _ ≤ ∑ k ∈ F, ENNReal.ofReal (1 / (k : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      by_cases h : t ∈ S k <;> simp [h]
    _ ≤ 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      simpa using ENNReal.ofReal_le_ofReal (harmonic_weight_le_one x hx)

/-- The covering assumption alone supplies the second interval's worth of volume. -/
theorem harmonic_tail (a : ℝ) (ha : 0 < a) (E : Set ℝ) (he : MeasurableSet E)
    (hc : ∀ᵐ h ∂volume.restrict (Ioo a (2 * a)), ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * h ∈ E) :
    ENNReal.ofReal a ≤ volume (E ∩ Ioi a) := by
  let B := E ∩ Ioi a
  let S (k : ℕ) := B ∩ Ioo ((k : ℝ) * a) (k * (2 * a))
  let P (k : ℕ) := (fun h : ℝ => (k : ℝ) * h) ⁻¹' S k
  let f (k : ℕ) := (S k).indicator (fun _ => ENNReal.ofReal (1 / (k : ℝ)))
  have mb : MeasurableSet B := he.inter measurableSet_Ioi
  have ms (k : ℕ) : MeasurableSet (S k) := mb.inter measurableSet_Ioo
  have cover : Ioo a (2 * a) ≤ᵐ[volume] ⋃ k, P k := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hc] with h hh
    intro hmem
    obtain ⟨k,hk,he'⟩ := hh hmem
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hp : (0 : ℝ) < k := by linarith
    have hl := mul_lt_mul_of_pos_left hmem.1 hp
    exact mem_iUnion.mpr ⟨k, ⟨he', lt_of_le_of_lt (le_mul_of_one_le_left ha.le hk') hl⟩,
      hl, mul_lt_mul_of_pos_left hmem.2 hp⟩
  have scale (k : ℕ) : volume (P k) = ∫⁻ t, f k t := by
    unfold f P
    rw [lintegral_indicator_const (ms k)]
    by_cases hk : k = 0
    · subst k
      simp [S]
    · rw [Real.volume_preimage_mul_left (by exact_mod_cast hk : (k : ℝ) ≠ 0),
        abs_of_nonneg (by positivity), one_div]
  have bound (t : ℝ) : (∑' k, f k t) ≤ B.indicator (fun _ => (1 : ℝ≥0∞)) t := by
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht]
      exact harmonic_density a t ha ht.2 S (fun _ h => h.2)
    · have hz (k : ℕ) : f k t = 0 := indicator_of_notMem (fun h : t ∈ S k => ht h.1) _
      simp [hz]
  calc
    ENNReal.ofReal a = volume (Ioo a (2 * a)) := by rw [Real.volume_Ioo, show 2*a-a=a by ring]
    _ ≤ volume (⋃ k, P k) := measure_mono_ae cover
    _ ≤ ∑' k, volume (P k) := measure_iUnion_le _
    _ = ∫⁻ t, ∑' k, f k t := by
      rw [lintegral_tsum (f := f) (fun k => (measurable_const.indicator (ms k)).aemeasurable)]
      exact tsum_congr scale
    _ ≤ ∫⁻ t, B.indicator (fun _ => (1 : ℝ≥0∞)) t := lintegral_mono bound
    _ = volume B := by rw [lintegral_indicator_const mb, one_mul]

theorem harmonic_volume (a : ℝ) (ha : 0 < a) (E : Set ℝ) (he : IsOpen E)
    (hi : Ioo 0 a ⊆ E)
    (hc : ∀ᵐ h ∂volume.restrict (Ioo a (2 * a)), ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * h ∈ E) :
    ENNReal.ofReal (2 * a) ≤ volume E := by
  have hd : Disjoint (Ioo 0 a) (E ∩ Ioi a) :=
    disjoint_left.mpr fun _ h g => (lt_asymm h.2 g.2)
  rw [two_mul, ENNReal.ofReal_add ha.le ha.le]
  calc
    _ ≤ volume (Ioo 0 a) + volume (E ∩ Ioi a) :=
      add_le_add (by simp [Real.volume_Ioo]) (harmonic_tail a ha E he.measurableSet hc)
    _ ≤ volume E := by
      rw [← measure_union hd (he.measurableSet.inter measurableSet_Ioi)]
      exact measure_mono (union_subset hi inter_subset_left)

#print axioms harmonic_density
#print axioms harmonic_tail
#print axioms harmonic_volume
end X1
