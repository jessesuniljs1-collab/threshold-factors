import X1Lean.Cover

/-! The compactly supported cosine profile of the equality example. -/

open Real MeasureTheory Set Filter Topology
open scoped ENNReal
namespace X1
noncomputable section

def cosineProfile (x : ℝ) : ℝ :=
  (Icc (-(π/2)) (π/2)).indicator Real.cos x

theorem cosineProfile_continuous : Continuous cosineProfile := by
  unfold cosineProfile
  rw [← piecewise_eq_indicator]
  apply continuous_piecewise _ Real.continuous_cos.continuousOn continuousOn_const
  intro x hx
  rw [frontier_Icc (by linarith [pi_pos])] at hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx
  change Real.cos x = (0 : ℝ)
  rcases hx with rfl | rfl <;> simp

theorem cosineProfile_pos_iff (x : ℝ) :
    0 < cosineProfile x ↔ x ∈ Ioo (-(π/2)) (π/2) := by
  constructor
  · intro hx
    by_cases h : x ∈ Icc (-(π/2)) (π/2)
    · rw [cosineProfile, indicator_of_mem h] at hx
      refine ⟨lt_of_le_of_ne h.1 ?_, lt_of_le_of_ne h.2 ?_⟩
      · intro he
        rw [← he, cos_neg, cos_pi_div_two] at hx
        exact (lt_irrefl 0) hx
      · intro he
        rw [he, cos_pi_div_two] at hx
        exact (lt_irrefl 0) hx
    · simp [cosineProfile, indicator_of_notMem h] at hx
  · intro hx
    rw [cosineProfile, indicator_of_mem (Ioo_subset_Icc_self hx)]
    exact cos_pos_of_mem_Ioo hx

theorem cosineProfile_nonneg (x : ℝ) : 0 ≤ cosineProfile x := by
  by_cases h : x ∈ Icc (-(π/2)) (π/2)
  · simpa [cosineProfile, indicator_of_mem h] using cos_nonneg_of_mem_Icc h
  · simp [cosineProfile, indicator_of_notMem h]

theorem cosineProfile_compact : HasCompactSupport cosineProfile := by
  apply HasCompactSupport.intro' (K := Icc (-(π/2)) (π/2)) isCompact_Icc isClosed_Icc
  intro x hx
  exact indicator_of_notMem hx _

def profileCorrelation (t : ℝ) : ℝ :=
  ∫ u, cosineProfile u * cosineProfile (u-t)

theorem profileCorrelation_pos_iff (t : ℝ) :
    0 < profileCorrelation t ↔ |t| < π := by
  have hcont : Continuous (fun u => cosineProfile u * cosineProfile (u-t)) :=
    cosineProfile_continuous.mul (cosineProfile_continuous.comp (by fun_prop))
  have hnn : ∀ u, 0 ≤ cosineProfile u * cosineProfile (u-t) :=
    fun u => mul_nonneg (cosineProfile_nonneg _) (cosineProfile_nonneg _)
  constructor
  · intro h
    by_contra! ht
    have hz (u : ℝ) : cosineProfile u * cosineProfile (u-t) = 0 := by
      apply le_antisymm _ (hnn u)
      by_contra! hpos
      have h1 := (cosineProfile_pos_iff u).mp
        ((mul_pos_iff.mp hpos).resolve_right (by
          rintro ⟨hn,_⟩
          exact not_lt_of_ge (cosineProfile_nonneg u) hn) |>.1)
      have h2 := (cosineProfile_pos_iff (u-t)).mp
        ((mul_pos_iff.mp hpos).resolve_right (by
          rintro ⟨hn,_⟩
          exact not_lt_of_ge (cosineProfile_nonneg u) hn) |>.2)
      exact ht.not_gt (abs_lt.mpr ⟨by linarith [h1.1,h2.2], by linarith [h1.2,h2.1]⟩)
    simp [profileCorrelation, hz] at h
  · intro ht
    have hcomp : HasCompactSupport (fun u => cosineProfile u * cosineProfile (u-t)) :=
      cosineProfile_compact.mul_right
    apply integral_pos_of_integrable_nonneg_ne_zero hcont
      (hcont.integrable_of_hasCompactSupport hcomp) hnn (x := t/2)
    obtain ⟨hl,hu⟩ := abs_lt.mp ht
    exact (mul_pos ((cosineProfile_pos_iff _).mpr ⟨by linarith, by linarith⟩)
      ((cosineProfile_pos_iff _).mpr ⟨by linarith, by linarith⟩)).ne'

theorem profileCorrelation_volume :
    volume {t : ℝ | 0 < t ∧ profileCorrelation t ≠ 0} = ENNReal.ofReal π := by
  have hnn t : 0 ≤ profileCorrelation t :=
    integral_nonneg fun _ => mul_nonneg (cosineProfile_nonneg _) (cosineProfile_nonneg _)
  have he : {t : ℝ | 0 < t ∧ profileCorrelation t ≠ 0} = Ioo 0 π := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioo]
    constructor
    · rintro ⟨ht,hnt⟩
      have hh := (profileCorrelation_pos_iff t).mp (lt_of_le_of_ne (hnn t) (Ne.symm hnt))
      exact ⟨ht, (abs_of_pos ht) ▸ hh⟩
    · rintro ⟨ht,hπ⟩
      exact ⟨ht, ((profileCorrelation_pos_iff t).mpr (by rwa [abs_of_pos ht])).ne'⟩
  rw [he, Real.volume_Ioo, sub_zero]


theorem real_indicator_sq (s : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    (s.indicator f x)^2 = s.indicator (fun x => (f x)^2) x := by
  by_cases hx : x ∈ s <;> simp [indicator_of_mem, indicator_of_notMem, hx]

#print axioms real_indicator_sq

theorem cosineProfile_sq_integral : (∫ x, cosineProfile x ^ 2) = π/2 := by
  simp_rw [cosineProfile, real_indicator_sq]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_cos_sq]
  simp

theorem cosineProfile_deriv_ae :
    deriv cosineProfile =ᵐ[volume] (Ioo (-(π/2)) (π/2)).indicator (fun x => -Real.sin x) := by
  have he (a : ℝ) : ∀ᵐ x ∂volume, x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [he (-(π/2)), he (π/2)] with x hx hy
  by_cases h : x ∈ Ioo (-(π/2)) (π/2)
  · rw [indicator_of_mem h, ← Real.deriv_cos]
    exact Filter.EventuallyEq.deriv_eq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) fun y hy' => indicator_of_mem (Ioo_subset_Icc_self hy') _)
  · rw [indicator_of_notMem h]
    have h' : x ∉ Icc (-(π/2)) (π/2) := fun hh =>
      h ⟨lt_of_le_of_ne hh.1 (Ne.symm hx), lt_of_le_of_ne hh.2 hy⟩
    have hh : cosineProfile =ᶠ[𝓝 x] (fun _ => 0) :=
      Filter.mem_of_superset (isClosed_Icc.isOpen_compl.mem_nhds h') fun y hy' => indicator_of_notMem hy' _
    rw [hh.deriv_eq, deriv_const]

theorem cosineProfile_deriv_sq_integral : (∫ x, (deriv cosineProfile x)^2) = π/2 := by
  calc
    _ = ∫ x, ((Ioo (-(π/2)) (π/2)).indicator (fun x => -Real.sin x) x)^2 :=
      integral_congr_ae (cosineProfile_deriv_ae.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx)
    _ = _ := by
      simp_rw [real_indicator_sq, neg_sq]
      rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_sin_sq]
      simp

#print axioms cosineProfile_sq_integral
#print axioms cosineProfile_deriv_ae
#print axioms cosineProfile_deriv_sq_integral


theorem profileCorrelation_at_zero : profileCorrelation 0 = π/2 := by
  simpa [profileCorrelation, pow_two] using cosineProfile_sq_integral

/-- The autocorrelation divided by the energy of the profile. -/
def normalizedCorrelation (t : ℝ) := profileCorrelation t / (π/2)

theorem normalizedCorrelation_at_zero : normalizedCorrelation 0 = 1 := by
  rw [normalizedCorrelation, profileCorrelation_at_zero, div_self (by positivity)]

theorem normalizedCorrelation_volume :
    volume {t : ℝ | 0 < t ∧ normalizedCorrelation t ≠ 0} = ENNReal.ofReal π := by
  have h : {t : ℝ | 0 < t ∧ normalizedCorrelation t ≠ 0} =
      {t : ℝ | 0 < t ∧ profileCorrelation t ≠ 0} := by
    ext t
    simp [normalizedCorrelation, div_eq_zero_iff, pi_ne_zero]
  rw [h, profileCorrelation_volume]


/-- The profile has the displayed weak derivative, with zero boundary terms. -/
theorem cosineProfile_parts (g g' : ℝ → ℝ) (hd : ∀ x, HasDerivAt g (g' x) x)
    (hc : Continuous g') :
    (∫ x, cosineProfile x * g' x) = -(∫ x, deriv cosineProfile x * g x) := by
  let a := -(π/2)
  let b := π/2
  have hab : a ≤ b := by dsimp [a,b]; linarith [pi_pos]
  have h1 : (∫ x, cosineProfile x * g' x) = ∫ x in a..b, cos x * g' x := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1
    ext x
    change ((Icc a b).indicator Real.cos x) * g' x = (Icc a b).indicator (fun y => Real.cos y * g' y) x
    by_cases hx : x ∈ Icc a b <;> simp [indicator_of_mem, indicator_of_notMem, hx]
  have h2 : (∫ x, deriv cosineProfile x * g x) = ∫ x in a..b, -sin x * g x := by
    calc
      _ = ∫ x, ((Ioo a b).indicator (fun x => -sin x)) x * g x :=
        integral_congr_ae (cosineProfile_deriv_ae.mono fun x hx => congrArg (· * g x) hx)
      _ = _ := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
          ← integral_indicator measurableSet_Ioo]
        congr 1
        ext x
        by_cases hx : x ∈ Ioo a b <;> simp [indicator_of_mem, indicator_of_notMem, hx]
  rw [h1,h2, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => Real.hasDerivAt_cos x) (fun x _ => hd x)
    (Real.continuous_sin.neg.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  simp [a,b]

#print axioms cosineProfile_parts

#print axioms profileCorrelation_at_zero
#print axioms normalizedCorrelation_at_zero
#print axioms normalizedCorrelation_volume

#print axioms cosineProfile_continuous
#print axioms cosineProfile_pos_iff
#print axioms cosineProfile_nonneg
#print axioms cosineProfile_compact
#print axioms profileCorrelation_pos_iff
#print axioms profileCorrelation_volume
end
end X1

