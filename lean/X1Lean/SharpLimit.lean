import X1Lean.Rescale
import X1Lean.Witness
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Sharp variance limit for rational Laplace laws

The witnesses are damped squares of finite trigonometric sums with odd sine
counterterms. The first-period moment estimates use the cutoff `L^(-1/8)`.
Mean-one rescaling and the existing liminf theorem give the sharp limit.
-/

open Real MeasureTheory Set Filter Topology Polynomial ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace X1
noncomputable section

/-- Cancel a polynomial gcd wherever the original denominator is nonzero. -/
lemma sharp_reduce_fraction {N : ℕ} {P Q : ℂ[X]} (hp : P.natDegree ≤ N)
    (hq : Q.natDegree ≤ N) {F : ℂ → ℂ}
    (he : ∀ z : ℂ, 0 < z.re → P.eval z = F z * Q.eval z)
    (hn : ∀ z : ℂ, 0 < z.re → Q.eval z ≠ 0) :
    ∃ A B : ℂ[X], A.natDegree ≤ N ∧ B.natDegree ≤ N ∧ IsCoprime A B ∧
      ∀ z : ℂ, 0 < z.re → A.eval z = F z * B.eval z := by
  have hQ : Q ≠ 0 := by
    intro h
    simpa [h] using hn 1 (by simp)
  let G := EuclideanDomain.gcd P Q
  obtain ⟨A, hA⟩ : G ∣ P := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨B, hB⟩ : G ∣ Q := EuclideanDomain.gcd_dvd_right _ _
  have hG : G ≠ 0 := by
    intro h
    exact hQ (by simp [hB, h])
  have hbez : G = P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q :=
    EuclideanDomain.gcd_eq_gcd_ab _ _
  have hc : IsCoprime A B := by
    refine ⟨EuclideanDomain.gcdA P Q, EuclideanDomain.gcdB P Q, ?_⟩
    apply mul_left_cancel₀ hG
    calc
      G * (EuclideanDomain.gcdA P Q * A + EuclideanDomain.gcdB P Q * B) =
          P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q := by
            rw [hA, hB]; ring
      _ = G * 1 := by rw [← hbez, mul_one]
  refine ⟨A, B, ?_, (natDegree_le_of_dvd ⟨G, by rw [hB, mul_comm]⟩ hQ).trans hq, hc, ?_⟩
  · by_cases hP : P = 0
    · have : A = 0 := (mul_eq_zero.mp (hA.symm.trans hP)).resolve_left hG
      simp [this]
    · exact (natDegree_le_of_dvd ⟨G, by rw [hA, mul_comm]⟩ hP).trans hp
  · intro z hz
    have hzB := hn z hz
    rw [hB, eval_mul] at hzB
    have hzG : G.eval z ≠ 0 := fun h => hzB (by simp [h])
    have hid := he z hz
    rw [hA, hB, eval_mul, eval_mul] at hid
    apply mul_left_cancel₀ hzG
    simpa only [mul_left_comm] using hid

/-- Finite simple fractions with left half-plane poles give a reduced presentation. -/
lemma sharp_rational_sum {ι : Type*} (s : Finset ι) (c p : ι → ℂ)
    (hp : ∀ i ∈ s, (p i).re < 0) :
    ∃ P Q : ℂ[X], P.natDegree ≤ s.card ∧ Q.natDegree ≤ s.card ∧ IsCoprime P Q ∧
      ∀ z : ℂ, 0 < z.re → P.eval z = (∑ i ∈ s, c i / (z - p i)) * Q.eval z := by
  classical
  have hex : ∃ P Q : ℂ[X], P.natDegree ≤ s.card ∧ Q.natDegree ≤ s.card ∧
      (∀ z : ℂ, 0 < z.re → P.eval z = (∑ i ∈ s, c i / (z - p i)) * Q.eval z) ∧
      (∀ z : ℂ, 0 < z.re → Q.eval z ≠ 0) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, by simp, by simp, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨P, Q, hP, hQ, he, hn⟩ := ih (fun j hj => hp j (Finset.mem_insert_of_mem hj))
      let R : ℂ[X] := X - C (p i)
      have hR : R.natDegree ≤ 1 := by simp [R, sub_eq_add_neg, ← map_neg]
      have hnR (z : ℂ) (hz : 0 < z.re) : z - p i ≠ 0 := by
        intro h
        have hh := congrArg Complex.re (sub_eq_zero.mp h)
        linarith [hp i (Finset.mem_insert_self i s)]
      refine ⟨C (c i) * Q + P * R, Q * R, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        exact natDegree_add_le_of_degree_le
          ((natDegree_C_mul_le _ _).trans (hQ.trans (Nat.le_succ _)))
          (natDegree_mul_le_of_le hP hR)
      · rw [Finset.card_insert_of_notMem hi]
        exact natDegree_mul_le_of_le hQ hR
      · intro z hz
        simp only [eval_add, eval_mul, eval_C, R, eval_sub, eval_X, Finset.sum_insert hi]
        rw [he z hz]
        field_simp [hnR z hz]
      · intro z hz
        simpa only [eval_mul, R, eval_sub, eval_X, eval_C] using mul_ne_zero (hn z hz) (hnR z hz)
  obtain ⟨P, Q, hP, hQ, he, hn⟩ := hex
  exact sharp_reduce_fraction hP hQ he hn

end
end X1

namespace X1
noncomputable section

/-- The real half-line measure with density `w`. -/
def sharpHalfLine (w : ℝ → ℝ≥0) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => (w x : ℝ≥0∞))

lemma sharpHalfLine_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → ℝ≥0} (hw : Measurable w) (g : ℝ → E) :
    ∫ x, g x ∂sharpHalfLine w = ∫ x in Ioi (0 : ℝ), (w x : ℝ) • g x := by
  rw [sharpHalfLine, integral_withDensity_eq_integral_smul hw]
  rfl

lemma sharpHalfLine_probability {w : ℝ → ℝ≥0} (_hw : Measurable w)
    (hi : IntegrableOn (fun x => (w x : ℝ)) (Ioi (0 : ℝ)))
    (hm : ∫ x in Ioi (0 : ℝ), (w x : ℝ) = 1) :
    IsProbabilityMeasure (sharpHalfLine w) := by
  constructor
  rw [sharpHalfLine, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => NNReal.coe_nonneg (w x))
  rw [hm, ENNReal.ofReal_one] at h
  rw [h]
  exact lintegral_congr fun x => ENNReal.ofReal_coe_nnreal.symm

lemma sharpHalfLine_memLp {w : ℝ → ℝ≥0} (hw : Measurable w)
    (hi : IntegrableOn (fun x => (w x : ℝ) * x ^ 2) (Ioi (0 : ℝ))) :
    MemLp (id : ℝ → ℝ) 2 (sharpHalfLine w) := by
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable, sharpHalfLine,
    integrable_withDensity_iff_integrable_smul hw]
  exact hi

lemma sharpHalfLine_nonneg (w : ℝ → ℝ≥0) :
    ∀ᵐ x ∂sharpHalfLine w, 0 ≤ x := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => le_of_lt hx)

lemma sharpHalfLine_laplace {ι : Type*} (s : Finset ι) (c p : ι → ℂ)
    {w : ℝ → ℝ≥0} (hw : Measurable w) (hp : ∀ i ∈ s, (p i).re < 0)
    (hf : ∀ x : ℝ, 0 < x → ((w x : ℝ) : ℂ) = ∑ i ∈ s, c i * Complex.exp (p i * x))
    {z : ℂ} (hz : 0 < z.re) :
    laplaceLaw (sharpHalfLine w) z = ∑ i ∈ s, c i / (z - p i) := by
  rw [laplaceLaw, sharpHalfLine_integral hw]
  have hre (i : ι) (hi : i ∈ s) : (p i - z).re < 0 := by
    simp only [Complex.sub_re]
    linarith [hp i hi]
  calc
    (∫ x in Ioi (0 : ℝ), (w x : ℝ) • Complex.exp (-(z * x))) =
        ∫ x in Ioi (0 : ℝ), ∑ i ∈ s, c i * Complex.exp ((p i - z) * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      dsimp only
      rw [Complex.real_smul, hf x hx, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc, ← Complex.exp_add, sub_mul, sub_eq_add_neg]
    _ = _ := by
      rw [integral_finsetSum s (fun i hi =>
        (integrableOn_exp_mul_complex_Ioi (hre i hi) 0).const_mul (c i))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_const_mul, integral_exp_mul_complex_Ioi (hre i hi) 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← neg_sub z (p i), div_neg,
        neg_div, neg_neg, mul_one_div]

/-- Any normalized nonnegative damped Fourier sum with the required moments supplies
a mean-one witness. Its degree budget counts frequencies, including zero. -/
theorem sharpHalfLine_witness {ι : Type*} (s : Finset ι) (c p : ι → ℂ)
    {w : ℝ → ℝ≥0} (hw : Measurable w) (hp : ∀ i ∈ s, (p i).re < 0)
    (hf : ∀ x : ℝ, 0 < x → ((w x : ℝ) : ℂ) = ∑ i ∈ s, c i * Complex.exp (p i * x))
    (hi : IntegrableOn (fun x => (w x : ℝ)) (Ioi (0 : ℝ)))
    (hmass : ∫ x in Ioi (0 : ℝ), (w x : ℝ) = 1)
    (h2 : IntegrableOn (fun x => (w x : ℝ) * x ^ 2) (Ioi (0 : ℝ)))
    (hmean : 0 < ∫ x in Ioi (0 : ℝ), (w x : ℝ) * x)
    {N : ℕ} (hN : s.card ≤ N) :
    varianceInf RationalLaplaceLaw N ≤
      ENNReal.ofReal (variance id (sharpHalfLine w) /
        (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) ^ 2) := by
  let ν : ProbabilityMeasure ℝ := ⟨sharpHalfLine w, sharpHalfLine_probability hw hi hmass⟩
  let m := ∫ x, id x ∂(ν : Measure ℝ)
  have hm : m = ∫ x in Ioi (0 : ℝ), (w x : ℝ) * x := by
    exact sharpHalfLine_integral hw id
  obtain ⟨P, Q, hP, hQ, hc, he⟩ := sharp_rational_sum s c p hp
  have hν : RationalLaplaceLaw N (rescaleLaw ν m) :=
    rationalLaplaceLaw_rescale ν (sharpHalfLine_memLp hw h2) (sharpHalfLine_nonneg w)
      (show 0 < m from hm.symm ▸ hmean)
      ⟨P, Q, hP.trans hN, hQ.trans hN, hc, fun z hz => by
        change P.eval z = laplaceLaw (sharpHalfLine w) z * Q.eval z
        rw [sharpHalfLine_laplace s c p hw hp hf hz]
        exact he z hz⟩
  exact (iInf_le _ ⟨rescaleLaw ν m, hν⟩).trans (by rw [variance_rescale, hm]; rfl)

end
end X1


namespace X1
noncomputable section

/-- Split off the first period and translate the rest once. -/
lemma sharp_period_split {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hi : IntegrableOn g (Ioi (0 : ℝ))) :
    (∫ x in Ioi (0 : ℝ), g x) =
      (∫ x in Ioc 0 T, g x) + ∫ x in Ioi (0 : ℝ), g (x + T) := by
  have he : IsClosedEmbedding (fun x : ℝ => x + T) :=
    (Homeomorph.addRight T).isClosedEmbedding
  have hshift := he.measurableEmbedding.setIntegral_map (μ := volume) g (Ioi T)
  have hpre : (fun x : ℝ => x + T) ⁻¹' Ioi T = Ioi (0 : ℝ) := by
    ext x
    simp
  rw [map_add_right_eq_self, hpre] at hshift
  rw [← hshift, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set fun _ hx => hx.1) (hi.mono_set fun _ hx => lt_of_le_of_lt hT hx),
    Ioc_union_Ioi_eq_Ioi hT]

/-- The single-split recurrences for the first three raw moments. -/
lemma sharp_period_moments {w : ℝ → ℝ} {T r : ℝ} (hT : 0 ≤ T)
    (hw : ∀ x : ℝ, 0 < x → w (x + T) = r * w x)
    (hi : IntegrableOn w (Ioi (0 : ℝ)))
    (hj : IntegrableOn (fun x => w x * x) (Ioi (0 : ℝ)))
    (hk : IntegrableOn (fun x => w x * x ^ 2) (Ioi (0 : ℝ))) :
    let m₀ := ∫ x in Ioi (0 : ℝ), w x
    let m₁ := ∫ x in Ioi (0 : ℝ), w x * x
    let m₂ := ∫ x in Ioi (0 : ℝ), w x * x ^ 2
    let I₀ := ∫ x in Ioc 0 T, w x
    let I₁ := ∫ x in Ioc 0 T, w x * x
    let I₂ := ∫ x in Ioc 0 T, w x * x ^ 2
    m₀ = I₀ + r * m₀ ∧
      m₁ = I₁ + r * (m₁ + T * m₀) ∧
      m₂ = I₂ + r * (m₂ + 2 * T * m₁ + T ^ 2 * m₀) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_const_mul]
    refine (sharp_period_split hT hi).trans (congrArg (_ + ·) ?_)
    exact setIntegral_congr_fun measurableSet_Ioi hw
  · refine (sharp_period_split hT hj).trans (congrArg (_ + ·) ?_)
    calc
      (∫ x in Ioi (0 : ℝ), w (x + T) * (x + T)) =
          ∫ x in Ioi (0 : ℝ), r * (w x * x + T * w x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [hw x hx]
        ring
      _ = _ := by
        rw [integral_const_mul, integral_add hj (hi.const_mul T), integral_const_mul]
  · refine (sharp_period_split hT hk).trans (congrArg (_ + ·) ?_)
    calc
      (∫ x in Ioi (0 : ℝ), w (x + T) * (x + T) ^ 2) =
          ∫ x in Ioi (0 : ℝ), r * (w x * x ^ 2 + (2 * T) * (w x * x) + T ^ 2 * w x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        dsimp only
        rw [hw x hx]
        ring
      _ = _ := by
        have hkj : IntegrableOn (fun x => w x * x ^ 2 + (2 * T) * (w x * x)) (Ioi 0) :=
          hk.add (hj.const_mul (2 * T))
        rw [integral_const_mul, integral_add hkj (hi.const_mul (T ^ 2)),
          integral_add hk (hj.const_mul (2 * T)), integral_const_mul, integral_const_mul]


end
end X1


namespace X1
noncomputable section

/-- The coefficient at frequency `k` groups all ordered pairs of frequencies
whose difference is `k`. -/
def sharpFourierCoeff (s : Finset ℤ) (a : ℤ → ℂ) (k : ℤ) : ℂ :=
  ∑ ij ∈ (s ×ˢ s).filter (fun ij => ij.1 - ij.2 = k),
    a ij.1 * star (a ij.2)

def sharpFourierSum (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ s, a j * Complex.exp ((j : ℂ) * Complex.I * x)

lemma sharpFourier_expand (s t : Finset ℤ) (a : ℤ → ℂ)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t) (x : ℝ) :
    (Complex.normSq (sharpFourierSum s a x) : ℂ) =
      ∑ k ∈ t, sharpFourierCoeff s a k * Complex.exp ((k : ℂ) * Complex.I * x) := by
  classical
  let freq : ℤ × ℤ → ℤ := fun ij => ij.1 - ij.2
  have hmaps : ∀ ij ∈ s ×ˢ s, freq ij ∈ t := by
    intro ij hij
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    exact ht _ hi _ hj
  simp only [sharpFourierCoeff, Finset.sum_mul]
  calc
    _ = ∑ ij ∈ s ×ˢ s,
        a ij.1 * star (a ij.2) * Complex.exp ((freq ij : ℂ) * Complex.I * x) := by
      rw [← Complex.mul_conj, sharpFourierSum, map_sum, Finset.sum_mul, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_mul, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, freq]
      rw [mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro ij hij
      have he := (Finset.mem_filter.mp hij).2
      change ij.1 - ij.2 = k at he
      change _ * Complex.exp (((ij.1 - ij.2 : ℤ) : ℂ) * Complex.I * x) = _
      rw [he]

end
end X1


namespace X1
noncomputable section

lemma sharpFourier_periodic (s : Finset ℤ) (a : ℤ → ℂ) :
    Function.Periodic (sharpFourierSum s a) (2 * Real.pi) := by
  intro x
  unfold sharpFourierSum
  apply Finset.sum_congr rfl
  intro j hj
  push_cast
  rw [mul_add, Complex.exp_add]
  have he : Complex.exp ((j : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I j using 2; ring
  rw [he, mul_one]

lemma sharp_integral_character (k : ℤ) (a : ℝ) :
    (∫ x in a..a + 2 * Real.pi, Complex.exp ((k : ℂ) * Complex.I * x)) =
      if k = 0 then (2 * (Real.pi : ℂ)) else 0 := by
  split_ifs with hk
  · subst k
    simp
  · have hne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    rw [integral_exp_mul_complex hne]
    push_cast
    rw [mul_add, Complex.exp_add]
    have he : Complex.exp ((k : ℂ) * Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2; ring
    rw [he, mul_one, sub_self, zero_div]

end
end X1


namespace X1

/-- The single-split equations give the mean and variance, with the
geometric-period contributions isolated explicitly. -/
lemma sharp_period_mean_variance {r T m₁ m₂ I₀ I₁ I₂ : ℝ} (hr : r < 1)
    (h₀ : 1 = I₀ + r * 1) (h₁ : m₁ = I₁ + r * (m₁ + T * 1))
    (h₂ : m₂ = I₂ + r * (m₂ + 2 * T * m₁ + T ^ 2 * 1)) :
    m₁ = I₁ / I₀ + T * r / (1 - r) ∧
      m₂ - m₁ ^ 2 = I₂ / I₀ - (I₁ / I₀) ^ 2 + T ^ 2 * r / (1 - r) ^ 2 := by
  have hI : I₀ = 1 - r := by linarith
  have hn : 1 - r ≠ 0 := (sub_pos.mpr hr).ne'
  have hm₁ : m₁ = (I₁ + T * r) / (1 - r) :=
    (eq_div_iff hn).mpr (by linarith only [h₁])
  have hm₂ : m₂ = (I₂ + r * (2 * T * m₁ + T ^ 2)) / (1 - r) :=
    (eq_div_iff hn).mpr (by linarith only [h₂])
  constructor
  · rw [hm₁, hI, add_div]
  · rw [hm₂, hm₁, hI]
    field_simp
    ring

end X1


namespace X1
noncomputable section

/-- The damped Fourier square, with real shift and normalization. -/
def sharpFourierDensity (s : Finset ℤ) (a : ℤ → ℂ) (β d K : ℝ) (x : ℝ) : ℝ≥0 :=
  Real.toNNReal (K * Real.exp (-β * x) * Complex.normSq (sharpFourierSum s a (x - d)))

lemma sharpFourierDensity_coe (s : Finset ℤ) (a : ℤ → ℂ) (β d K x : ℝ) (hK : 0 ≤ K) :
    (sharpFourierDensity s a β d K x : ℝ) =
      K * Real.exp (-β * x) * Complex.normSq (sharpFourierSum s a (x - d)) :=
  Real.coe_toNNReal _ (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (Complex.normSq_nonneg _))

lemma sharpFourierDensity_measurable (s : Finset ℤ) (a : ℤ → ℂ) (β d K : ℝ) :
    Measurable (sharpFourierDensity s a β d K) := by
  unfold sharpFourierDensity sharpFourierSum
  fun_prop

lemma sharpFourierDensity_shift (s : Finset ℤ) (a : ℤ → ℂ) (β d K : ℝ) (hK : 0 ≤ K) (x : ℝ) :
    (sharpFourierDensity s a β d K (x + 2 * Real.pi) : ℝ) =
      Real.exp (-β * (2 * Real.pi)) * (sharpFourierDensity s a β d K x : ℝ) := by
  rw [sharpFourierDensity_coe _ _ _ _ _ _ hK, sharpFourierDensity_coe _ _ _ _ _ _ hK]
  rw [show x + 2 * Real.pi - d = (x - d) + 2 * Real.pi by ring,
    sharpFourier_periodic, mul_add, Real.exp_add]
  ring

lemma sharpFourierDensity_expand (s t : Finset ℤ) (a : ℤ → ℂ)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t) (β d K : ℝ) (hK : 0 ≤ K) (x : ℝ) :
    ((sharpFourierDensity s a β d K x : ℝ) : ℂ) =
      ∑ k ∈ t, ((K : ℂ) * sharpFourierCoeff s a k *
        Complex.exp (-(k : ℂ) * Complex.I * d)) *
        Complex.exp ((-(β : ℂ) + (k : ℂ) * Complex.I) * x) := by
  rw [sharpFourierDensity_coe _ _ _ _ _ _ hK]
  push_cast
  rw [sharpFourier_expand _ _ _ ht, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he : -(β : ℂ) * x + (k : ℂ) * Complex.I * ((x - d : ℝ) : ℂ) =
      -(k : ℂ) * Complex.I * d + (-(β : ℂ) + (k : ℂ) * Complex.I) * x := by
    push_cast
    ring
  calc
    _ = (K : ℂ) * sharpFourierCoeff s a k *
        Complex.exp (-(β : ℂ) * x + (k : ℂ) * Complex.I * ((x - d : ℝ) : ℂ)) := by
      rw [Complex.exp_add]
      ring
    _ = _ := by rw [he, Complex.exp_add]; ring

end
end X1


namespace X1
noncomputable section

lemma sharpFourier_norm_le (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    ‖sharpFourierSum s a x‖ ≤ ∑ j ∈ s, ‖a j‖ := by
  unfold sharpFourierSum
  refine (norm_sum_le _ _).trans ?_
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j hj
  rw [norm_mul, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

lemma sharp_exp_pow_integrable {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-β * x) * x ^ n) (Ioi 0) := by
  have he := (integrableOn_Ioi_comp_mul_right_iff
    (fun x : ℝ => Real.exp (-x) * x ^ n) 0 hβ).mpr
      (by simpa using integrableOn_exp_neg_mul_pow n)
  refine (he.mul_const (β ^ n)⁻¹).congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [mul_pow, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hβ.ne'), mul_one]
  ring_nf

lemma sharpFourierDensity_moment_integrable (s : Finset ℤ) (a : ℤ → ℂ) {β : ℝ}
    (hβ : 0 < β) (d : ℝ) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (sharpFourierDensity s a β d K x : ℝ) * x ^ n) (Ioi 0) := by
  have ha : 0 ≤ ∑ j ∈ s, ‖a j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ((sharp_exp_pow_integrable hβ n).const_mul (K * (∑ j ∈ s, ‖a j‖) ^ 2)).mono'
    ((NNReal.continuous_coe.measurable.comp
      (sharpFourierDensity_measurable s a β d K)).mul
        (measurable_id.pow_const n)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx₀ : 0 ≤ x := le_of_lt hx
  rw [sharpFourierDensity_coe _ _ _ _ _ _ hK, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le) (Complex.normSq_nonneg _))
      (pow_nonneg hx₀ _)), Complex.normSq_eq_norm_sq]
  calc
    _ ≤ K * Real.exp (-β * x) * (∑ j ∈ s, ‖a j‖) ^ 2 * x ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (sharpFourier_norm_le s a (x - d)) _)
          (by positivity)) (pow_nonneg hx₀ _)
    _ = _ := by ring

/-- The damped Fourier square is admissible once its mass is normalized and
the mean is positive. -/
theorem sharpFourierDensity_witness (s t : Finset ℤ) (a : ℤ → ℂ)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t) {β : ℝ} (hβ : 0 < β) (d : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hmass : ∫ x in Ioi (0 : ℝ), (sharpFourierDensity s a β d K x : ℝ) = 1)
    (hmean : 0 < ∫ x in Ioi (0 : ℝ), (sharpFourierDensity s a β d K x : ℝ) * x)
    {N : ℕ} (hN : t.card ≤ N) :
    varianceInf RationalLaplaceLaw N ≤
      ENNReal.ofReal (variance id (sharpHalfLine (sharpFourierDensity s a β d K)) /
        (∫ x in Ioi (0 : ℝ), (sharpFourierDensity s a β d K x : ℝ) * x) ^ 2) := by
  refine sharpHalfLine_witness t
    (fun k => (K : ℂ) * sharpFourierCoeff s a k * Complex.exp (-(k : ℂ) * Complex.I * d))
    (fun k => -(β : ℂ) + (k : ℂ) * Complex.I)
    (sharpFourierDensity_measurable s a β d K)
    (fun k _ => by simpa [Complex.mul_re] using neg_lt_zero.mpr hβ)
    (fun x _ => sharpFourierDensity_expand s t a ht β d K hK x)
    ?_ hmass (sharpFourierDensity_moment_integrable s a hβ d hK 2) hmean hN
  simpa using sharpFourierDensity_moment_integrable s a hβ d hK 0

end
end X1


namespace X1
noncomputable section

lemma sharpFourierCoeff_zero (s : Finset ℤ) (a : ℤ → ℂ) :
    sharpFourierCoeff s a 0 = ∑ j ∈ s, (Complex.normSq (a j) : ℂ) := by
  rw [sharpFourierCoeff, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [Complex.mul_conj]
  · intro j hj hji
    simp [sub_eq_zero, Ne.symm hji]

/-- Parseval for a finite trigonometric sum, with ordinary Lebesgue measure. -/
lemma sharpFourier_parseval (s t : Finset ℤ) (a : ℤ → ℂ)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t) (hzero : 0 ∈ t) (d : ℝ) :
    (∫ x in d..d + 2 * Real.pi, Complex.normSq (sharpFourierSum s a x)) =
      2 * Real.pi * ∑ j ∈ s, Complex.normSq (a j) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [sharpFourier_expand s t a ht]
  have hi (k : ℤ) (_ : k ∈ t) : IntervalIntegrable
      (fun x : ℝ => sharpFourierCoeff s a k * Complex.exp ((k : ℂ) * Complex.I * x))
      volume d (d + 2 * Real.pi) := by
    have hc : Continuous (fun x : ℝ =>
      sharpFourierCoeff s a k * Complex.exp ((k : ℂ) * Complex.I * x)) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hi]
  simp_rw [intervalIntegral.integral_const_mul, sharp_integral_character]
  rw [Finset.sum_eq_single_of_mem 0 hzero]
  · rw [ite_eq_left rfl, sharpFourierCoeff_zero, mul_comm]
    push_cast
    ring
  · intro k hk hk₀
    simp [hk₀]

end
end X1


namespace X1
noncomputable section

/-- Specialize the rational degree budget to frequencies `0, …, L`. -/
theorem sharpFourierDensity_witness_interval (L : ℕ) (a : ℤ → ℂ)
    {β : ℝ} (hβ : 0 < β) (d : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hmass : ∫ x in Ioi (0 : ℝ), (sharpFourierDensity (Finset.Icc 0 (L : ℤ)) a β d K x : ℝ) = 1)
    (hmean : 0 < ∫ x in Ioi (0 : ℝ),
      (sharpFourierDensity (Finset.Icc 0 (L : ℤ)) a β d K x : ℝ) * x) :
    let w := sharpFourierDensity (Finset.Icc 0 (L : ℤ)) a β d K
    varianceInf RationalLaplaceLaw (2 * L + 1) ≤
      ENNReal.ofReal (variance id (sharpHalfLine w) /
        (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) ^ 2) := by
  have hcard : (Finset.Icc (-(L : ℤ)) (L : ℤ)).card ≤ 2 * L + 1 := by
    rw [Int.card_Icc]
    omega
  refine sharpFourierDensity_witness _ (Finset.Icc (-(L : ℤ)) (L : ℤ)) a
    ?_ hβ d hK hmass hmean hcard
  intro i hi j hj
  simp only [Finset.mem_Icc] at *
  omega

/-- Exact ordinary-time moments of a normalized damped polynomial on the circle. -/
theorem sharpFourierDensity_period_variance (s : Finset ℤ) (a : ℤ → ℂ)
    {β : ℝ} (hβ : 0 < β) (d : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hmass : ∫ x in Ioi (0 : ℝ), (sharpFourierDensity s a β d K x : ℝ) = 1) :
    let w := sharpFourierDensity s a β d K
    let T := 2 * Real.pi
    let r := Real.exp (-β * T)
    let I₀ := ∫ x in Ioc 0 T, (w x : ℝ)
    let I₁ := ∫ x in Ioc 0 T, (w x : ℝ) * x
    let I₂ := ∫ x in Ioc 0 T, (w x : ℝ) * x ^ 2
    (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) = I₁ / I₀ + T * r / (1 - r) ∧
      variance id (sharpHalfLine w) = I₂ / I₀ - (I₁ / I₀) ^ 2 + T ^ 2 * r / (1 - r) ^ 2 := by
  dsimp only
  set w := sharpFourierDensity s a β d K with hw
  have h₀ : IntegrableOn (fun x => (w x : ℝ)) (Ioi 0) := by
    simpa using sharpFourierDensity_moment_integrable s a hβ d hK 0
  have h₁ : IntegrableOn (fun x => (w x : ℝ) * x) (Ioi 0) := by
    simpa using sharpFourierDensity_moment_integrable s a hβ d hK 1
  have h₂ := sharpFourierDensity_moment_integrable s a hβ d hK 2
  have hm := sharpFourierDensity_measurable s a β d K
  let : IsProbabilityMeasure (sharpHalfLine w) := sharpHalfLine_probability hm h₀ hmass
  rw [variance_eq_sub (sharpHalfLine_memLp hm h₂), sharpHalfLine_integral hm,
    sharpHalfLine_integral hm]
  simp only [id, smul_eq_mul]
  obtain ⟨hr₀, hr₁, hr₂⟩ := sharp_period_moments
    (w := fun x => (w x : ℝ)) (show 0 ≤ 2 * Real.pi by positivity)
    (fun x _ => sharpFourierDensity_shift s a β d K hK x) h₀ h₁ h₂
  have hr : Real.exp (-β * (2 * Real.pi)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (by positivity)
  rw [show (∫ x in Ioi (0 : ℝ), (w x : ℝ)) = 1 from hmass] at hr₀ hr₁ hr₂
  exact sharp_period_mean_variance hr hr₀ hr₁ hr₂

end
end X1


namespace X1

/-- Finite generating-function identity for a second-order recurrence. -/
lemma sharp_sine_generating_identity {R : Type*} [CommRing R]
    (a : ℕ → R) (c z : R) (n : ℕ)
    (ha : ∀ j < n, a (j + 2) = 2 * c * a (j + 1) - a j) :
    (1 - 2 * z * c + z ^ 2) * (∑ j ∈ Finset.range n, a (j + 1) * z ^ j) =
      a 1 - z * a 0 - a (n + 1) * z ^ n + a n * z ^ (n + 1) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))]
    rw [show a (n + 1 + 1) = 2 * c * a (n + 1) - a n from ha n (Nat.lt_succ_self n)]
    rw [show z ^ (n + 1 + 1) = z ^ (n + 1) * z from pow_succ z (n + 1), pow_succ z n]
    ring

lemma sharp_sin_step (α : ℝ) (j : ℕ) :
    Real.sin ((↑(j + 2) : ℝ) * α) =
      2 * Real.cos α * Real.sin ((↑(j + 1) : ℝ) * α) - Real.sin ((j : ℝ) * α) := by
  have hplus : (↑(j + 2) : ℝ) * α = (↑(j + 1) : ℝ) * α + α := by push_cast; ring
  have hminus : (j : ℝ) * α = (↑(j + 1) : ℝ) * α - α := by push_cast; ring
  rw [hplus, hminus, Real.sin_add, Real.sin_sub]
  ring

end X1


namespace X1

/-- The endpoint formula that exposes the common numerator of odd sine modes.
Here the first Fourier frequency is shifted to zero. -/
lemma sharp_odd_sine_polynomial (n m : ℕ) (hm : Odd m) (z : ℂ) :
    let α := (m : ℝ) * Real.pi / (n + 1 : ℕ)
    (1 - 2 * z * (Real.cos α : ℂ) + z ^ 2) *
      (∑ j ∈ Finset.range n, (Real.sin ((↑(j + 1) : ℝ) * α) : ℂ) * z ^ j) =
      (Real.sin α : ℂ) * (1 + z ^ (n + 1)) := by
  dsimp only
  let α := (m : ℝ) * Real.pi / (n + 1 : ℕ)
  change (1 - 2 * z * (Real.cos α : ℂ) + z ^ 2) *
      (∑ j ∈ Finset.range n, (Real.sin ((↑(j + 1) : ℝ) * α) : ℂ) * z ^ j) =
      (Real.sin α : ℂ) * (1 + z ^ (n + 1))
  have hmul : (↑(n + 1) : ℝ) * α = (m : ℝ) * Real.pi := by
    dsimp [α]
    have hn : (↑(n + 1) : ℝ) ≠ 0 := by positivity
    field_simp
  have hlast : (n : ℝ) * α = (m : ℝ) * Real.pi - α := by
    rw [← hmul]
    push_cast
    ring
  rw [sharp_sine_generating_identity
    (fun j => (Real.sin ((j : ℝ) * α) : ℂ)) (Real.cos α : ℂ) z n
      (fun j _ => by exact_mod_cast sharp_sin_step α j)]
  rw [hmul, Real.sin_nat_mul_pi, hlast, Real.sin_nat_mul_pi_sub, hm.neg_one_pow]
  simp only [Nat.cast_zero, Nat.cast_one, one_mul, Complex.ofReal_zero, zero_mul, Real.sin_zero,
    mul_zero, sub_zero, neg_mul, neg_neg]
  ring

end X1


namespace X1

/-- All nonconstant modes below the sampling frequency have zero mean. -/
lemma sharp_sum_cos_grid {L : ℕ} {k : ℤ} (hk : k ≠ 0) (hbound : k.natAbs < L) :
    (∑ j ∈ Finset.range L, Real.cos (2 * Real.pi * k * (j : ℝ) / L)) = 0 := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hbound).ne'
  let z := Complex.exp ((2 * (Real.pi : ℂ) * k / L) * Complex.I)
  have hz : z ^ L = 1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    field_simp
  have hne : z ≠ 1 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp he
    have hkm : k = (L : ℤ) * m := by
      apply (@Int.cast_inj ℂ _ _).mp
      linear_combination (norm := (push_cast; field [hL])) hm * (L / (2 * Real.pi * Complex.I))
    have hdiv : (L : ℤ) ∣ k := ⟨m, hkm⟩
    exact hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by simpa using hbound))
  have hsum : (∑ j ∈ Finset.range L, z ^ j) = 0 := by
    have h := geom_sum_mul z L
    rw [hz, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)
  have hre := congrArg Complex.reAddGroupHom hsum
  simp only [map_sum, map_zero] at hre
  rw [← hre]
  apply Finset.sum_congr rfl
  intro j hj
  change _ = (z ^ j).re
  dsimp [z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

/-- Discrete orthogonality for two odd sine modes below the mesh frequency. -/
lemma sharp_odd_sine_orthogonality {L m n : ℕ} (hm : 2 * m + 1 < L) (hn : 2 * n + 1 < L) :
    (∑ j ∈ Finset.range L,
      Real.sin ((2 * m + 1 : ℕ) * Real.pi * (j : ℝ) / L) *
      Real.sin ((2 * n + 1 : ℕ) * Real.pi * (j : ℝ) / L)) =
        if m = n then (L : ℝ) / 2 else 0 := by
  have hpoint (j : ℕ) :
      2 * (Real.sin ((2 * m + 1 : ℕ) * Real.pi * (j : ℝ) / L) *
        Real.sin ((2 * n + 1 : ℕ) * Real.pi * (j : ℝ) / L)) =
      Real.cos (2 * Real.pi * ((m : ℤ) - n : ℤ) * (j : ℝ) / L) -
        Real.cos (2 * Real.pi * (m + n + 1 : ℤ) * (j : ℝ) / L) := by
    rw [← mul_assoc, Real.two_mul_sin_mul_sin]
    congr 2 <;> push_cast <;> ring
  have hsum := Finset.sum_congr (s₁ := Finset.range L) rfl (fun j _ => hpoint j)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hright : (∑ j ∈ Finset.range L,
      Real.cos (2 * Real.pi * (m + n + 1 : ℤ) * (j : ℝ) / L)) = 0 :=
    sharp_sum_cos_grid (by omega) (by omega)
  rw [hright, sub_zero] at hsum
  split_ifs with hmn
  · subst n
    simp at hsum ⊢
    linarith
  · have hleft : (∑ j ∈ Finset.range L,
        Real.cos (2 * Real.pi * ((m : ℤ) - n : ℤ) * (j : ℝ) / L)) = 0 :=
      sharp_sum_cos_grid (by omega) (by omega)
    rw [hleft] at hsum
    linarith

end X1


namespace X1
noncomputable section

/-- A normalized half-line density has positive mean whenever the first moment exists. -/
lemma sharpHalfLine_positive_mean (w : ℝ → ℝ≥0)
    (h₀ : IntegrableOn (fun x => (w x : ℝ)) (Ioi (0 : ℝ)))
    (h₁ : IntegrableOn (fun x => (w x : ℝ) * x) (Ioi (0 : ℝ)))
    (hmass : ∫ x in Ioi (0 : ℝ), (w x : ℝ) = 1) :
    0 < ∫ x in Ioi (0 : ℝ), (w x : ℝ) * x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x => (w x : ℝ) * x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_nonneg (NNReal.coe_nonneg (w x)) (le_of_lt hx)
  apply (integral_pos_iff_support_of_nonneg_ae hnn h₁).mpr
  have hp := (integral_pos_iff_support_of_nonneg
    (fun x => NNReal.coe_nonneg (w x)) h₀).mp (by rw [hmass]; exact zero_lt_one)
  have hs : Function.support (fun x => (w x : ℝ) * x) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      Function.support (fun x => (w x : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      have hx₀ : x ≠ 0 := (show 0 < x from hx).ne'
      simp only [Function.mem_support, mul_ne_zero_iff]
      exact ⟨And.left, fun h => ⟨h, hx₀⟩⟩
  rwa [measure_congr hs]

/-- Normalize the damping constant using the first-period mass. -/
lemma sharpFourierDensity_exists_normalization (s : Finset ℤ) (a : ℤ → ℂ)
    {β : ℝ} (hβ : 0 < β) (d : ℝ)
    (hI : 0 < ∫ x in Ioc (0 : ℝ) (2 * Real.pi),
      (sharpFourierDensity s a β d 1 x : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ (∫ x in Ioi (0 : ℝ), (sharpFourierDensity s a β d K x : ℝ)) = 1 := by
  let w := sharpFourierDensity s a β d 1
  have h₀ : IntegrableOn (fun x => (w x : ℝ)) (Ioi 0) := by
    simpa using sharpFourierDensity_moment_integrable s a hβ d zero_le_one 0
  have h₁ : IntegrableOn (fun x => (w x : ℝ) * x) (Ioi 0) := by
    simpa using sharpFourierDensity_moment_integrable s a hβ d zero_le_one 1
  have h₂ := sharpFourierDensity_moment_integrable s a hβ d zero_le_one 2
  obtain ⟨hm, _, _⟩ := sharp_period_moments
    (w := fun x => (w x : ℝ)) (show 0 ≤ 2 * Real.pi by positivity)
    (fun x _ => sharpFourierDensity_shift s a β d 1 zero_le_one x) h₀ h₁ h₂
  let mass := ∫ x in Ioi (0 : ℝ), (w x : ℝ)
  have hp : 0 < mass := by
    change 0 < ∫ x in Ioi (0 : ℝ), (w x : ℝ)
    rw [hm]
    exact add_pos_of_pos_of_nonneg hI
      (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun x => NNReal.coe_nonneg (w x)))
  refine ⟨mass⁻¹, inv_pos.mpr hp, ?_⟩
  calc
    _ = ∫ x in Ioi (0 : ℝ), mass⁻¹ * (w x : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp [w]
      rw [sharpFourierDensity_coe _ _ _ _ _ _ (inv_nonneg.mpr hp.le),
        sharpFourierDensity_coe _ _ _ _ _ _ zero_le_one]
      ring
    _ = 1 := by rw [integral_const_mul]; exact inv_mul_cancel₀ hp.ne'

end
end X1


namespace X1

/-- Discrete summation by parts against a second-order recurrence.
The two explicit boundary terms vanish for Dirichlet data. -/
lemma sharp_discrete_energy {R : Type*} [CommRing R]
    (a b : ℕ → R) (c : R) (n : ℕ)
    (hb : ∀ j < n, b (j + 2) = 2 * c * b (j + 1) - b j) :
    (∑ j ∈ Finset.range n, (a (j + 1) - a j) * (b (j + 1) - b j)) =
      (2 - 2 * c) * (∑ j ∈ Finset.range n, a (j + 1) * b (j + 1)) +
        a 0 * (b 0 - b 1) + a n * (b (n + 1) - b n) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))]
    rw [show b (n + 1 + 1) = 2 * c * b (n + 1) - b n from hb n (Nat.lt_succ_self n)]
    ring

end X1


namespace X1

/-- The squared norm of a linear combination of orthogonal finite vectors. -/
lemma sharp_sum_sq_orthogonal {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    (u : ι → κ → ℝ) (a c : ι → ℝ)
    (hu : ∀ i ∈ s, ∀ k ∈ s, (∑ j ∈ t, u i j * u k j) = if i = k then c i else 0) :
    (∑ j ∈ t, (∑ i ∈ s, a i * u i j) ^ 2) = ∑ i ∈ s, a i ^ 2 * c i := by
  classical
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  have he (k : ι) (hk : k ∈ s) :
      (∑ j ∈ t, a i * u i j * (a k * u k j)) = a i * a k * (if i = k then c i else 0) := by
    rw [← hu i hi k hk, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [Finset.sum_congr rfl he, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro k hk hki
    simp [Ne.symm hki]

end X1


namespace X1
noncomputable section

/-- The odd sine modes used in the boundary-cancelled family. -/
def sharpSineMode (L m j : ℕ) : ℝ :=
  Real.sin ((2 * m + 1 : ℕ) * Real.pi * (j : ℝ) / L)

lemma sharpSineMode_zero (L m : ℕ) : sharpSineMode L m 0 = 0 := by
  simp [sharpSineMode]

lemma sharpSineMode_end {L : ℕ} (hL : L ≠ 0) (m : ℕ) : sharpSineMode L m L = 0 := by
  unfold sharpSineMode
  rw [mul_div_cancel_right₀ _ (by exact_mod_cast hL), Real.sin_nat_mul_pi]

lemma sharpSineMode_step (L m j : ℕ) :
    sharpSineMode L m (j + 2) =
      2 * Real.cos ((2 * m + 1 : ℕ) * Real.pi / L) * sharpSineMode L m (j + 1) -
        sharpSineMode L m j := by
  have h (i : ℕ) : sharpSineMode L m i = Real.sin ((i : ℝ) * ((2 * m + 1 : ℕ) * Real.pi / L)) := by
    unfold sharpSineMode
    congr 1
    ring
  simp_rw [h]
  exact sharp_sin_step _ j

lemma sharpSineMode_energy {L m n : ℕ} (hm : 2 * m + 1 < L) (hn : 2 * n + 1 < L) :
    (∑ j ∈ Finset.range L,
      (sharpSineMode L m (j + 1) - sharpSineMode L m j) *
      (sharpSineMode L n (j + 1) - sharpSineMode L n j)) =
      if m = n then (L : ℝ) / 2 * (2 - 2 * Real.cos ((2 * n + 1 : ℕ) * Real.pi / L)) else 0 := by
  have hL : L ≠ 0 := (Nat.zero_lt_of_lt hm).ne'
  rw [sharp_discrete_energy _ _ _ _ (fun j _ => sharpSineMode_step L n j),
    sharpSineMode_zero L m, sharpSineMode_end hL m, zero_mul, zero_mul, add_zero, add_zero]
  let f := fun j => sharpSineMode L m j * sharpSineMode L n j
  have hshift : (∑ j ∈ Finset.range L, f (j + 1)) = ∑ j ∈ Finset.range L, f j := by
    have h := (Finset.sum_range_succ f L).symm.trans (Finset.sum_range_succ' f L)
    have hleft : f 0 = 0 := by simp [f, sharpSineMode_zero]
    have hright : f L = 0 := by simp [f, sharpSineMode_end hL]
    simpa only [hleft, hright, add_zero, zero_add] using h.symm
  rw [hshift]
  have horth := sharp_odd_sine_orthogonality hm hn
  change (∑ j ∈ Finset.range L, f j) = _ at horth
  rw [horth]
  split_ifs <;> ring

/-- The coefficients of the fundamental mode and the odd counterterms. -/
def sharpBoundaryWeights (L M m : ℕ) : ℝ :=
  if m = 0 then 1 else
    -Real.sin (Real.pi / L) / ((M : ℝ) * Real.sin ((2 * m + 1 : ℕ) * Real.pi / L))

def sharpBoundarySeq (L M j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), sharpBoundaryWeights L M m * sharpSineMode L m j

lemma sharpBoundarySeq_sum_sq {L M : ℕ} (h : 2 * M + 1 < L) :
    (∑ j ∈ Finset.range L, sharpBoundarySeq L M j ^ 2) =
      ∑ m ∈ Finset.range (M + 1), (sharpBoundaryWeights L M m) ^ 2 * ((L : ℝ) / 2) := by
  unfold sharpBoundarySeq
  refine sharp_sum_sq_orthogonal _ _ _ _ _ (fun i hi k hk => ?_)
  exact sharp_odd_sine_orthogonality (L := L) (m := i) (n := k)
    (by have := Finset.mem_range.mp hi; omega)
    (by have := Finset.mem_range.mp hk; omega)

lemma sharpBoundarySeq_energy {L M : ℕ} (h : 2 * M + 1 < L) :
    (∑ j ∈ Finset.range L, (sharpBoundarySeq L M (j + 1) - sharpBoundarySeq L M j) ^ 2) =
      ∑ m ∈ Finset.range (M + 1), (sharpBoundaryWeights L M m) ^ 2 *
        ((L : ℝ) / 2 * (2 - 2 * Real.cos ((2 * m + 1 : ℕ) * Real.pi / L))) := by
  unfold sharpBoundarySeq
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine sharp_sum_sq_orthogonal _ _ _ _ _ (fun i hi k hk => ?_)
  have he := sharpSineMode_energy (L := L) (m := i) (n := k)
    (by have := Finset.mem_range.mp hi; omega)
    (by have := Finset.mem_range.mp hk; omega)
  rw [he]
  split_ifs with hik
  · rw [hik]
  · rfl

end
end X1


namespace X1
noncomputable section

lemma sharpBoundarySeq_mass_lower {L M : ℕ} (h : 2 * M + 1 < L) :
    (L : ℝ) / 2 ≤ ∑ j ∈ Finset.range L, sharpBoundarySeq L M j ^ 2 := by
  rw [sharpBoundarySeq_sum_sq h]
  have hterm := Finset.single_le_sum
    (f := fun m => sharpBoundaryWeights L M m ^ 2 * ((L : ℝ) / 2))
    (s := Finset.range (M + 1))
    (fun m _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ M))
  simpa [sharpBoundaryWeights] using hterm

/-- A nonzero Fourier square has strictly positive tilted mass in its first period. -/
lemma sharpFourierDensity_first_mass (s t : Finset ℤ) (a : ℤ → ℂ)
    (ht : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t) (hzero : 0 ∈ t)
    (ha : 0 < ∑ j ∈ s, Complex.normSq (a j)) {β : ℝ} (hβ : 0 < β) (d : ℝ) :
    0 < ∫ x in Ioc (0 : ℝ) (2 * Real.pi), (sharpFourierDensity s a β d 1 x : ℝ) := by
  set T := 2 * Real.pi with hT
  have hTpos : 0 < T := by simp [hT, Real.pi_pos]
  let f := fun x => Complex.normSq (sharpFourierSum s a x)
  have hbase : (∫ x in (0 : ℝ)..T, f (x - d)) = T * ∑ j ∈ s, Complex.normSq (a j) := by
    rw [intervalIntegral.integral_comp_sub_right]
    simpa only [hT, zero_add, sub_eq_add_neg, add_comm (2 * Real.pi) (-d)] using
      sharpFourier_parseval s t a ht hzero (-d)
  have hf : Continuous f := by
    apply Complex.continuous_normSq.comp
    unfold sharpFourierSum
    fun_prop
  have hif : IntervalIntegrable (fun x => f (x - d)) volume 0 T :=
    (hf.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hiw : IntegrableOn (fun x => (sharpFourierDensity s a β d 1 x : ℝ)) (Ioi 0) := by
    simpa using sharpFourierDensity_moment_integrable s a hβ d zero_le_one 0
  have hiw' := hiw.mono_set (show Ioc 0 T ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hb : (∫ x in Ioc 0 T, Real.exp (-β * T) * f (x - d)) ≤
      ∫ x in Ioc 0 T, (sharpFourierDensity s a β d 1 x : ℝ) := by
    refine setIntegral_mono_on (hif.1.const_mul _) hiw' measurableSet_Ioc fun x hx => ?_
    rw [sharpFourierDensity_coe _ _ _ _ _ _ zero_le_one, one_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Complex.normSq_nonneg _)
    exact mul_le_mul_of_nonpos_left hx.2 (neg_nonpos.mpr hβ.le)
  have hpos : 0 < Real.exp (-β * T) * (T * ∑ j ∈ s, Complex.normSq (a j)) :=
    mul_pos (Real.exp_pos _) (mul_pos hTpos ha)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hTpos.le, hbase] at hb
  exact hpos.trans_le hb

end
end X1


namespace X1
noncomputable section

/-- Shift the sine polynomial down by one frequency. This preserves its
squared modulus and exposes the degree budget `2 * (L - 2) + 1`. -/
def sharpBoundaryDensity (L M : ℕ) (β d K : ℝ) : ℝ → ℝ≥0 :=
  sharpFourierDensity (Finset.Icc 0 ((L - 2 : ℕ) : ℤ))
    (fun k => sharpBoundarySeq L M (k.toNat + 1)) β d K

theorem sharpBoundaryDensity_normalization {L M : ℕ} (h : 2 * M + 1 < L)
    {β : ℝ} (hβ : 0 < β) (d : ℝ) :
    ∃ K : ℝ, 0 < K ∧ (∫ x in Ioi (0 : ℝ), (sharpBoundaryDensity L M β d K x : ℝ)) = 1 := by
  let s := Finset.Icc (0 : ℤ) ((L - 2 : ℕ) : ℤ)
  let t := Finset.Icc (-((L - 2 : ℕ) : ℤ)) ((L - 2 : ℕ) : ℤ)
  let a : ℤ → ℂ := fun k => sharpBoundarySeq L M (k.toNat + 1)
  have hψ : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t := by
    intro i hi j hj
    simp only [s, t, Finset.mem_Icc] at *
    omega
  have ht : 0 ∈ t := by simp [t]
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have hsum := (half_pos hL).trans_le (sharpBoundarySeq_mass_lower h)
  have hj : ∃ j ∈ Finset.range L, sharpBoundarySeq L M j ≠ 0 := by
    by_contra! he
    rw [Finset.sum_eq_zero (fun j hj => by rw [he j hj]; simp)] at hsum
    exact (lt_irrefl 0) hsum
  obtain ⟨j, hj, hne⟩ := hj
  have hj₀ : j ≠ 0 := by
    rintro rfl
    simp [sharpBoundarySeq, sharpSineMode_zero] at hne
  have hjL := Finset.mem_range.mp hj
  have hk : ((j - 1 : ℕ) : ℤ) ∈ s := by
    simp only [s, Finset.mem_Icc]
    omega
  have hpos : 0 < Complex.normSq (a ((j - 1 : ℕ) : ℤ)) := by
    rw [Complex.normSq_pos]
    have he : ((j - 1 : ℕ) : ℤ).toNat + 1 = j := by omega
    change (sharpBoundarySeq L M (((j - 1 : ℕ) : ℤ).toNat + 1) : ℂ) ≠ 0
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hne
  have ha : 0 < ∑ k ∈ s, Complex.normSq (a k) :=
    hpos.trans_le (Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (a k)) hk)
  exact sharpFourierDensity_exists_normalization s a hβ d
    (sharpFourierDensity_first_mass s t a hψ ht ha hβ d)

theorem sharpBoundaryDensity_witness (L M : ℕ) {β : ℝ} (hβ : 0 < β)
    (d : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hmass : ∫ x in Ioi (0 : ℝ), (sharpBoundaryDensity L M β d K x : ℝ) = 1) :
    let w := sharpBoundaryDensity L M β d K
    varianceInf RationalLaplaceLaw (2 * (L - 2) + 1) ≤
      ENNReal.ofReal (variance id (sharpHalfLine w) /
        (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) ^ 2) := by
  dsimp only
  refine sharpFourierDensity_witness_interval (L - 2) _ hβ d hK hmass ?_
  apply sharpHalfLine_positive_mean _ _ _ hmass
  · simpa [sharpBoundaryDensity] using
      sharpFourierDensity_moment_integrable (Finset.Icc 0 ((L - 2 : ℕ) : ℤ))
        (fun k => sharpBoundarySeq L M (k.toNat + 1)) hβ d hK 0
  · simpa [sharpBoundaryDensity] using
      sharpFourierDensity_moment_integrable (Finset.Icc 0 ((L - 2 : ℕ) : ℤ))
        (fun k => sharpBoundarySeq L M (k.toNat + 1)) hβ d hK 1

end
end X1


namespace X1

/-- Cancellation of the common numerator in a sum of simple reciprocal differences. -/
lemma sharp_reciprocal_sum_bound {M : ℕ} (hM : 0 < M)
    (D : ℕ → ℂ) {d B : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (h₀ : d ≤ ‖D 0‖)
    (hD : ∀ j ∈ Finset.range M, d ≤ ‖D (j + 1)‖)
    (hDiff : ∀ j ∈ Finset.range M, ‖D (j + 1) - D 0‖ ≤ B) :
    ‖(D 0)⁻¹ - (1 / (M : ℂ)) * ∑ j ∈ Finset.range M, (D (j + 1))⁻¹‖ ≤ B / d ^ 2 := by
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hne0 : D 0 ≠ 0 := norm_pos_iff.mp (hd.trans_le h₀)
  have hsplit :
      (D 0)⁻¹ - (1 / (M : ℂ)) * (∑ j ∈ Finset.range M, (D (j + 1))⁻¹) =
      (1 / (M : ℂ)) * ∑ j ∈ Finset.range M, ((D 0)⁻¹ - (D (j + 1))⁻¹) := by
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hsplit, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc
    _ ≤ (1 / (M : ℝ)) * ∑ j ∈ Finset.range M, ‖(D 0)⁻¹ - (D (j + 1))⁻¹‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (M : ℝ)) * ∑ _j ∈ Finset.range M, B / d ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro j hj
      have hjne : D (j + 1) ≠ 0 := norm_pos_iff.mp (hd.trans_le (hD j hj))
      rw [show (D 0)⁻¹ - (D (j + 1))⁻¹ =
        (D (j + 1) - D 0) / (D 0 * D (j + 1)) by field [hne0, hjne],
        norm_div, norm_mul]
      exact div_le_div₀ hB (hDiff j hj) (sq_pos_of_pos hd)
        (by simpa only [pow_two] using mul_le_mul h₀ (hD j hj) hd.le (norm_nonneg _))
    _ = _ := by
      simp [Finset.sum_const, nsmul_eq_mul]
      have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
      field_simp

end X1


namespace X1
noncomputable section

/-- The boundary-cancelled polynomial as a common factor times reciprocal
differences. Only denominators away from their zeros are needed. -/
lemma sharpBoundarySeq_reciprocal_formula {n M : ℕ} (hM : 0 < M) (hL : 2 * M + 1 < n + 1)
    (z : ℂ)
    (hn : ∀ m ∈ Finset.range (M + 1),
      1 - 2 * z * (Real.cos ((2 * m + 1 : ℕ) * Real.pi / (n + 1 : ℕ)) : ℂ) +
        z ^ 2 ≠ 0) :
    let D := fun m : ℕ =>
      1 - 2 * z * (Real.cos ((2 * m + 1 : ℕ) * Real.pi / (n + 1 : ℕ)) : ℂ) + z ^ 2
    (∑ j ∈ Finset.range n, (sharpBoundarySeq (n + 1) M (j + 1) : ℂ) * z ^ j) =
      ((Real.sin (Real.pi / (n + 1 : ℕ)) : ℂ) * (1 + z ^ (n + 1))) *
        ((D 0)⁻¹ - (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, (D (m + 1))⁻¹) := by
  dsimp only
  set D := fun m : ℕ =>
    1 - 2 * z * (Real.cos ((2 * m + 1 : ℕ) * Real.pi / (n + 1 : ℕ)) : ℂ) + z ^ 2 with hD
  let S := fun m : ℕ =>
    ∑ j ∈ Finset.range n, (sharpSineMode (n + 1) m (j + 1) : ℂ) * z ^ j
  let α := fun m : ℕ => (2 * m + 1 : ℕ) * Real.pi / (n + 1 : ℕ)
  have hS (m : ℕ) (hm : m ∈ Finset.range (M + 1)) :
      S m = (Real.sin (α m) : ℂ) * (1 + z ^ (n + 1)) * (D m)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq₀ (hn m hm)).mpr
    rw [mul_comm]
    convert sharp_odd_sine_polynomial n (2 * m + 1) (odd_two_mul_add_one m) z using 2
    unfold S sharpSineMode
    apply Finset.sum_congr rfl
    intro j hj
    congr 3
    ring
  have hα : ∀ m ∈ Finset.range (M + 1), 0 < Real.sin (α m) := by
    intro m hm
    have hmn : 2 * m + 1 < n + 1 := by have := Finset.mem_range.mp hm; omega
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [α]
      positivity
    · apply (div_lt_iff₀ (by positivity)).mpr
      have hlt : (↑(2 * m + 1) : ℝ) < (↑(n + 1) : ℝ) := by exact_mod_cast hmn
      simpa [mul_comm] using mul_lt_mul_of_pos_right hlt Real.pi_pos
  have hform :
      (∑ j ∈ Finset.range n, (sharpBoundarySeq (n + 1) M (j + 1) : ℂ) * z ^ j) =
      ∑ m ∈ Finset.range (M + 1), (sharpBoundaryWeights (n + 1) M m : ℂ) * S m := by
    unfold sharpBoundarySeq S
    push_cast
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hform, Finset.sum_range_succ']
  have h0 : (0 : ℕ) ∈ Finset.range (M + 1) := by simp
  have hα0 : α 0 = Real.pi / (n + 1 : ℕ) := by simp [α]
  rw [hS 0 h0, hα0]
  have hrest :
      (∑ m ∈ Finset.range M, (sharpBoundaryWeights (n + 1) M (m + 1) : ℂ) * S (m + 1)) =
      -(((Real.sin (Real.pi / (n + 1 : ℕ)) : ℂ) * (1 + z ^ (n + 1))) *
        (1 / (M : ℂ)) * ∑ m ∈ Finset.range M, (D (m + 1))⁻¹) := by
    rw [← neg_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m + 1 ∈ Finset.range (M + 1) := by simpa using hm
    have hsin : (Real.sin (α (m + 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hα _ hm').ne'
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hweight : (sharpBoundaryWeights (n + 1) M (m + 1) : ℂ) =
        -(Real.sin (Real.pi / (n + 1 : ℕ)) : ℂ) / ((M : ℂ) * (Real.sin (α (m + 1)) : ℂ)) := by
      simp only [sharpBoundaryWeights, Nat.succ_ne_zero, ite_false, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast, α]
    rw [hweight, hS _ hm']
    field_simp
  rw [hrest]
  simp only [sharpBoundaryWeights, ite_true, Complex.ofReal_one, one_mul]
  ring

end
end X1


namespace X1

/-- Remove the fixed number of counterterms from the final bound by taking its limit. -/
theorem sharp_limsup_of_fixed_counterterms
    (h : ∀ M : ℕ, 0 < M →
      limsup (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N) atTop ≤
        ENNReal.ofReal (1 + (M : ℝ)⁻¹)) :
    limsup (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N) atTop ≤ 1 := by
  have h_inv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun M : ℕ => 1 + (M : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add h_inv
  have he := (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp ht
  rw [ENNReal.ofReal_one] at he
  exact ge_of_tendsto he ((eventually_gt_atTop (0 : ℕ)).mono fun M hM => h M hM)

/-- The first-period variance is bounded by the second moment about any center. -/
lemma sharp_period_variance_le_centered {I₀ I₁ I₂ : ℝ} (hI₀ : 0 < I₀) (c : ℝ) :
    I₂ / I₀ - (I₁ / I₀) ^ 2 ≤ (I₂ - 2 * c * I₁ + c ^ 2 * I₀) / I₀ := by
  have h :
      (I₂ - 2 * c * I₁ + c ^ 2 * I₀) / I₀ - (I₂ / I₀ - (I₁ / I₀) ^ 2) =
        (I₁ / I₀ - c) ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ sq_nonneg (I₁ / I₀ - c))

end X1


#print axioms X1.sharpHalfLine_witness
#print axioms X1.sharpFourierDensity_period_variance
#print axioms X1.sharpFourier_parseval
#print axioms X1.sharpBoundarySeq_sum_sq
#print axioms X1.sharpBoundarySeq_energy
#print axioms X1.sharpBoundaryDensity_normalization
#print axioms X1.sharpBoundaryDensity_witness
#print axioms X1.sharpBoundarySeq_reciprocal_formula
#print axioms X1.sharp_reciprocal_sum_bound
#print axioms X1.sharp_limsup_of_fixed_counterterms


namespace X1
noncomputable section

/-- Parseval in natural-power coordinates on the unit circle. -/
lemma sharp_parseval_powers (n : ℕ) (a : ℕ → ℂ) (d : ℝ) :
    (∫ x in d..d + 2 * Real.pi,
      Complex.normSq (∑ j ∈ Finset.range n, a j * Complex.exp ((x : ℂ) * Complex.I) ^ j)) =
      2 * Real.pi * ∑ j ∈ Finset.range n, Complex.normSq (a j) := by
  let s : Finset ℤ := (Finset.range n).map Nat.castEmbedding
  let t : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hst : ∀ i ∈ s, ∀ j ∈ s, i - j ∈ t := by
    intro i hi j hj
    obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
    simp only [Finset.mem_range] at hi' hj'
    simp only [t, Finset.mem_Icc, Nat.castEmbedding_apply]
    omega
  have hzero : 0 ∈ t := by simp [t]
  have he (x : ℝ) : sharpFourierSum s (fun j => a j.toNat) x =
      ∑ j ∈ Finset.range n, a j * Complex.exp ((x : ℂ) * Complex.I) ^ j := by
    rw [sharpFourierSum, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast, ← Complex.exp_nat_mul]
    congr 2
    ring
  simp_rw [← he]
  rw [sharpFourier_parseval s t _ hst hzero, Finset.sum_map]
  simp

/-- Multiplying by `1-z` takes the first differences of a sequence with zero endpoints. -/
lemma sharp_first_differences {R : Type*} [CommRing R] (a : ℕ → R) (z : R) (n : ℕ) :
    (1 - z) * (∑ j ∈ Finset.range n, a (j + 1) * z ^ j) =
      (∑ j ∈ Finset.range n, (a (j + 1) - a j) * z ^ j) + a 0 - a n * z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ z n]
    ring

lemma sharp_normSq_chord (x : ℝ) :
    Complex.normSq (1 - Complex.exp ((x : ℂ) * Complex.I)) = 2 * (1 - Real.cos x) := by
  rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, norm_one]
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  simp [Complex.conj_re, Complex.mul_re]
  ring

/-- The circular chordal second moment equals the discrete Dirichlet energy. -/
lemma sharp_parseval_energy (n : ℕ) (a : ℕ → ℂ) (h₀ : a 0 = 0) (h₁ : a (n + 1) = 0) (d : ℝ) :
    (∫ x in d..d + 2 * Real.pi,
      2 * (1 - Real.cos x) *
        Complex.normSq (∑ j ∈ Finset.range n, a (j + 1) * Complex.exp ((x : ℂ) * Complex.I) ^ j)) =
      2 * Real.pi * ∑ j ∈ Finset.range (n + 1), Complex.normSq (a (j + 1) - a j) := by
  rw [← sharp_parseval_powers (n + 1) (fun j => a (j + 1) - a j) d]
  congr 1
  funext x
  rw [← sharp_normSq_chord, ← Complex.normSq_mul, sharp_first_differences, h₀, add_zero,
    Finset.sum_range_succ, h₁, zero_sub, neg_mul, sub_eq_add_neg]

end
end X1

#print axioms X1.sharp_parseval_energy


namespace X1
noncomputable section

/-- Mass and second-moment estimates after applying a decreasing exponential
tilt. The central interval is the part from `a` to the end of the period. -/
lemma sharp_tilted_window_bounds {f : ℝ → ℝ} (hf : Continuous f) (hfn : ∀ x, 0 ≤ f x)
    {β a T c B R : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) (haT : a ≤ T)
    (hc : c ∈ Icc 0 T) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (htail : ∀ x ∈ Ioc 0 a, f x ≤ B)
    (hcentral : ∀ x ∈ Ioc a T, (x - c) ^ 2 ≤ R * (2 * (1 - Real.cos (x - c)))) :
    let g := fun x => Real.exp (-β * x) * f x
    let e := fun x => 2 * (1 - Real.cos (x - c)) * f x
    Real.exp (-β * T) * ((∫ x in Ioc 0 T, f x) - a * B) ≤ ∫ x in Ioc 0 T, g x ∧
      (∫ x in Ioc 0 T, g x * (x - c) ^ 2) ≤
        Real.exp (-β * a) * R * (∫ x in Ioc 0 T, e x) + T ^ 2 * (a * B) := by
  dsimp only
  let g := fun x => Real.exp (-β * x) * f x
  let e := fun x => 2 * (1 - Real.cos (x - c)) * f x
  let j := fun x => g x * (x - c) ^ 2
  change _ ≤ (∫ x in Ioc 0 T, g x) ∧ (∫ x in Ioc 0 T, j x) ≤ _
  have hg : Continuous g := by unfold g; fun_prop
  have he : Continuous e := by unfold e; fun_prop
  have hj : Continuous j := by unfold j; fun_prop
  have hT : 0 ≤ T := ha.trans haT
  have split (k : ℝ → ℝ) (hk : Continuous k) :
      (∫ x in Ioc 0 T, k x) = (∫ x in Ioc 0 a, k x) + ∫ x in Ioc a T, k x := by
    rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le ha,
      ← intervalIntegral.integral_of_le haT]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hk.intervalIntegrable _ _) (hk.intervalIntegrable _ _)).symm
  have exp_le {x y : ℝ} (h : x ≤ y) : Real.exp (-β * y) ≤ Real.exp (-β * x) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hβ))
  have hgtail : 0 ≤ ∫ x in Ioc 0 a, g x :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => mul_nonneg (Real.exp_pos _).le (hfn x)
  have hetail : 0 ≤ ∫ x in Ioc 0 a, e x :=
    setIntegral_nonneg measurableSet_Ioc fun x _ =>
      mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr (Real.cos_le_one _))) (hfn x)
  have hcst (q : ℝ) : (∫ x in Ioc (0 : ℝ) a, q) = a * q := by
    rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have hfm : (∫ x in Ioc 0 a, f x) ≤ a * B := by
    rw [← hcst B]
    exact setIntegral_mono_on (hf.intervalIntegrable 0 a).1
      (continuous_const.intervalIntegrable 0 a).1 measurableSet_Ioc htail
  have hgm : Real.exp (-β * T) * (∫ x in Ioc a T, f x) ≤ ∫ x in Ioc a T, g x := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hf.intervalIntegrable a T).1.const_mul _)
      (hg.intervalIntegrable a T).1 measurableSet_Ioc fun x hx =>
        mul_le_mul_of_nonneg_right (exp_le hx.2) (hfn x)
  constructor
  · rw [split f hf, split g hg]
    exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans
      (hgm.trans (le_add_of_nonneg_left hgtail))
  · have hjtail : (∫ x in Ioc 0 a, j x) ≤ T ^ 2 * (a * B) := by
      have hle : (∫ x in Ioc 0 a, j x) ≤ ∫ x in Ioc 0 a, T ^ 2 * B := by
        refine setIntegral_mono_on (hj.intervalIntegrable 0 a).1
          (continuous_const.intervalIntegrable 0 a).1 measurableSet_Ioc fun x hx => ?_
        have hx₀ : 0 ≤ x := le_of_lt hx.1
        have hxT : x ≤ T := hx.2.trans haT
        have hsq : (x - c) ^ 2 ≤ T ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ T - (x - c) by linarith [hc.1])
            (show 0 ≤ T + (x - c) by linarith [hc.2])]
        have hexp : Real.exp (-β * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hx₀)
        calc
          j x ≤ (1 * B) * T ^ 2 :=
            mul_le_mul (mul_le_mul hexp (htail x hx) (hfn x) zero_le_one)
              hsq (sq_nonneg _) (by positivity)
          _ = _ := by ring
      rwa [hcst, mul_left_comm] at hle
    have hjcentral : (∫ x in Ioc a T, j x) ≤
        (Real.exp (-β * a) * R) * ∫ x in Ioc a T, e x := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on (hj.intervalIntegrable a T).1
        ((he.intervalIntegrable a T).1.const_mul _) measurableSet_Ioc fun x hx => ?_
      have hxexp := exp_le (le_of_lt hx.1)
      calc
        j x = (Real.exp (-β * x) * (x - c) ^ 2) * f x := by unfold j g; ring
        _ ≤ (Real.exp (-β * a) * (R * (2 * (1 - Real.cos (x - c))))) * f x :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hxexp (hcentral x hx) (sq_nonneg _) (Real.exp_pos _).le) (hfn x)
        _ = _ := by unfold e; ring
    rw [split j hj, split e he]
    refine (add_le_add hjtail hjcentral).trans ?_
    have : (Real.exp (-β * a) * R) * (∫ x in Ioc a T, e x) ≤
        (Real.exp (-β * a) * R) * ((∫ x in Ioc 0 a, e x) + ∫ x in Ioc a T, e x) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hetail)
        (mul_nonneg (Real.exp_pos _).le hR)
    linarith

end
end X1

#print axioms X1.sharp_tilted_window_bounds


namespace X1

lemma sharp_cos_half_angle (x : ℝ) :
    1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  rw [show Real.cos x = Real.cos (2 * (x / 2)) by congr 1; ring,
    Real.cos_two_mul']
  linarith [Real.sin_sq_add_cos_sq (x / 2)]

lemma sharp_one_sub_cos_upper (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  rw [sharp_cos_half_angle]
  have h : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := Real.sin_sq_le_sq
  nlinarith

lemma sharp_one_sub_cos_lower {θ δ : ℝ} (hδ : 0 ≤ δ)
    (hθ₁ : δ ≤ θ) (hθ₂ : θ ≤ 2 * Real.pi - δ) :
    2 * δ ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos θ := by
  have h (x : ℝ) (h₁ : δ ≤ x) (h₂ : x ≤ Real.pi) :
      2 * δ ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos x := by
    rw [sharp_cos_half_angle]
    have hl := Real.mul_le_sin (x := x / 2) (by linarith) (by linarith)
    have hs : δ / Real.pi ≤ Real.sin (x / 2) := by
      refine le_trans ?_ hl
      rw [show 2 / Real.pi * (x / 2) = x / Real.pi by ring]
      exact div_le_div_of_nonneg_right h₁ Real.pi_pos.le
    have hsq := pow_le_pow_left₀ (div_nonneg hδ Real.pi_pos.le) hs 2
    rw [div_pow] at hsq
    calc
      _ = 2 * (δ ^ 2 / Real.pi ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq zero_le_two
  by_cases ht : θ ≤ Real.pi
  · exact h θ hθ₁ ht
  · rw [← Real.cos_two_pi_sub]
    exact h _ (by linarith) (by linarith)

lemma sharp_unit_denominator (x c : ℝ) :
    let z := Complex.exp ((x : ℂ) * Complex.I)
    1 - 2 * z * (c : ℂ) + z ^ 2 = 2 * z * ((Real.cos x - c : ℝ) : ℂ) := by
  dsimp only
  let z := Complex.exp ((x : ℂ) * Complex.I)
  change 1 - 2 * z * (c : ℂ) + z ^ 2 = 2 * z * ((Real.cos x - c : ℝ) : ℂ)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hsum : 2 * (Real.cos x : ℂ) = z + z⁻¹ := by
    rw [Complex.ofReal_cos, Complex.two_cos]
    change z + Complex.exp (-(x : ℂ) * Complex.I) = _
    rw [neg_mul, Complex.exp_neg]
  have he : z * (2 * (Real.cos x : ℂ)) = z ^ 2 + 1 := by
    rw [hsum, mul_add, mul_inv_cancel₀ hz, pow_two]
  rw [Complex.ofReal_sub]
  linear_combination -he

lemma sharp_unit_denominator_norm (x c : ℝ) :
    let z := Complex.exp ((x : ℂ) * Complex.I)
    ‖1 - 2 * z * (c : ℂ) + z ^ 2‖ = 2 * |Real.cos x - c| := by
  dsimp only
  rw [sharp_unit_denominator, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs]
  simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_self, Real.exp_zero, mul_one]

end X1


namespace X1
noncomputable section

/-- Uniform tail bound on the closed arc away from the peak. The budget
condition ensures each sine-mode denominator stays away from zero. -/
lemma sharpBoundarySeq_arc_bound {n M : ℕ} (hM : 0 < M) (hL : 2 * M + 1 < n + 1)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ₁ : δ ≤ θ) (hθ₂ : θ ≤ 2 * Real.pi - δ)
    (hsmall : (((2 * M + 1 : ℕ) * Real.pi / (n + 1 : ℕ)) ^ 2 / 2 : ℝ) ≤
      δ ^ 2 / Real.pi ^ 2) :
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let A := (((2 * M + 1 : ℕ) * Real.pi / (n + 1 : ℕ)) ^ 2 / 2 : ℝ)
    let d := 2 * δ ^ 2 / Real.pi ^ 2
    ‖∑ j ∈ Finset.range n, (sharpBoundarySeq (n + 1) M (j + 1) : ℂ) * z ^ j‖ ≤
      (2 * (Real.pi / (n + 1 : ℕ))) * (2 * A / d ^ 2) := by
  dsimp only
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let α (m : ℕ) : ℝ := (2 * m + 1 : ℕ) * Real.pi / (n + 1 : ℕ)
  let A := α M ^ 2 / 2
  let d := 2 * δ ^ 2 / Real.pi ^ 2
  let D (m : ℕ) : ℂ := 1 - 2 * z * (Real.cos (α m) : ℂ) + z ^ 2
  change ‖∑ j ∈ Finset.range n, (sharpBoundarySeq (n + 1) M (j + 1) : ℂ) * z ^ j‖ ≤
    (2 * (Real.pi / (n + 1 : ℕ))) * (2 * A / d ^ 2)
  have hA : 0 ≤ A := by unfold A; positivity
  have hd : 0 < d := by unfold d; positivity
  have hsmall' : A ≤ δ ^ 2 / Real.pi ^ 2 := hsmall
  have hcostail : d ≤ 1 - Real.cos θ := sharp_one_sub_cos_lower hδ.le hθ₁ hθ₂
  have hcosmode (m : ℕ) (hm : m ≤ M) : 1 - Real.cos (α m) ≤ A := by
    apply (sharp_one_sub_cos_upper _).trans
    have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hα : α m ≤ α M := by
      unfold α
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * m + 1 ≤ 2 * M + 1 by omega))
          Real.pi_pos.le) hn.le
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by unfold α; positivity) hα 2) zero_le_two
  have hD (m : ℕ) (hm : m ≤ M) : d ≤ ‖D m‖ := by
    change d ≤ ‖1 - 2 * z * (Real.cos (α m) : ℂ) + z ^ 2‖
    have hA' : 2 * A ≤ d := by
      unfold d
      calc
        2 * A ≤ 2 * (δ ^ 2 / Real.pi ^ 2) := mul_le_mul_of_nonneg_left hsmall' zero_le_two
        _ = _ := by ring
    have hc : d / 2 ≤ Real.cos (α m) - Real.cos θ := by
      linarith only [hA', hcostail, hcosmode m hm]
    have hc' : Real.cos θ - Real.cos (α m) ≤ 0 := by linarith only [hd, hc]
    rw [sharp_unit_denominator_norm, abs_of_nonpos hc']
    linarith only [hc]
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp, Complex.mul_re]
  have hDiff (m : ℕ) (hm : m ≤ M) : ‖D m - D 0‖ ≤ 2 * A := by
    have he : D m - D 0 = 2 * z * ((Real.cos (α 0) - Real.cos (α m) : ℝ) : ℂ) := by
      dsimp [D]
      push_cast
      ring
    rw [he, norm_mul, norm_mul, hz]
    simp only [Complex.norm_two, mul_one, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) zero_le_two
    constructor <;>
      linarith [hcosmode m hm, hcosmode 0 (Nat.zero_le _),
        Real.cos_le_one (α 0), Real.cos_le_one (α m)]
  have hne (m : ℕ) (hm : m ∈ Finset.range (M + 1)) : D m ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hD m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))))
  rw [sharpBoundarySeq_reciprocal_formula hM hL z hne]
  have hrec := sharp_reciprocal_sum_bound hM D hd (mul_nonneg zero_le_two hA)
    (hD 0 (Nat.zero_le _))
    (fun j hj => hD (j + 1) (Finset.mem_range.mp hj))
    (fun j hj => hDiff (j + 1) (Finset.mem_range.mp hj))
  have hnum : ‖(Real.sin (Real.pi / (n + 1 : ℕ)) : ℂ) * (1 + z ^ (n + 1))‖ ≤
      2 * (Real.pi / (n + 1 : ℕ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hs : |Real.sin (Real.pi / (n + 1 : ℕ))| ≤ Real.pi / (n + 1 : ℕ) :=
      Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
    have hu := norm_add_le (1 : ℂ) (z ^ (n + 1))
    rw [norm_one, norm_pow, hz, one_pow] at hu
    exact (mul_le_mul hs (hu.trans_eq (by norm_num)) (norm_nonneg _) (by positivity)).trans_eq
      (mul_comm _ _)
  rw [norm_mul]
  exact mul_le_mul hnum hrec (norm_nonneg _) (by positivity)

end
end X1

#print axioms X1.sharpBoundarySeq_arc_bound


namespace X1

lemma sharpBoundaryCounterterm_energy {L M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (hL : 2 * m + 1 < L) :
    let α := ((2 * m + 1 : ℕ) * Real.pi / L : ℝ)
    sharpBoundaryWeights L M m ^ 2 * (2 - 2 * Real.cos α) =
      Real.sin (Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α / 2) ^ 2) := by
  dsimp only
  let α : ℝ := (2 * m + 1 : ℕ) * Real.pi / L
  change sharpBoundaryWeights L M m ^ 2 * (2 - 2 * Real.cos α) =
    Real.sin (Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α / 2) ^ 2)
  have hm₀ : m ≠ 0 := hm.ne'
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hαpos : 0 < α := by
    have hL' : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hL
    unfold α
    positivity
  have hαpi : α < Real.pi := by
    have hL' : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hL
    unfold α
    rw [div_lt_iff₀ hL']
    simpa [mul_comm] using
      mul_lt_mul_of_pos_right (show (↑(2 * m + 1) : ℝ) < L by exact_mod_cast hL) Real.pi_pos
  have hsin := (Real.sin_pos_of_pos_of_lt_pi (show 0 < α / 2 by linarith)
    (show α / 2 < Real.pi by linarith [Real.pi_pos])).ne'
  have hcos := (Real.cos_pos_of_mem_Ioo (show α / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], by linarith⟩)).ne'
  have hdouble : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    conv_lhs => rw [show α = 2 * (α / 2) by ring]
    exact Real.sin_two_mul _
  have hchord : 2 - 2 * Real.cos α = 4 * Real.sin (α / 2) ^ 2 := by
    linarith [sharp_cos_half_angle α]
  simp only [sharpBoundaryWeights, hm₀, ite_false]
  change (-Real.sin (Real.pi / L) / ((M : ℝ) * Real.sin α)) ^ 2 *
      (2 - 2 * Real.cos α) = _
  rw [hchord, hdouble]
  field_simp
  ring

end X1


namespace X1

/-- The ratio of squared angle to squared chord has limiting upper constant one. -/
lemma sharp_local_chord {R : ℝ} (hR : 1 < R) :
    ∃ η > 0, ∀ x : ℝ, |x| < η → x ^ 2 ≤ R * (2 * (1 - Real.cos x)) := by
  let f := fun x : ℝ => R * Real.sinc (x / 2) ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hf₀ : f 0 = R := by simp [f]
  have he₀ : Ioi (1 : ℝ) ∈ 𝓝 (f 0) := by rw [hf₀]; exact Ioi_mem_nhds hR
  have he : ∀ᶠ x in 𝓝 (0 : ℝ), 1 < f x := hf.continuousAt.eventually he₀
  obtain ⟨η, hη, he⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨η, hη, fun x hx => ?_⟩
  have hx' : 1 ≤ R * Real.sinc (x / 2) ^ 2 :=
    (he (by simpa [Real.dist_eq] using hx)).le
  have hs : Real.sin (x / 2) = (x / 2) * Real.sinc (x / 2) := by
    by_cases h : x / 2 = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h]
      have hx₀ : x ≠ 0 := by intro e; exact h (by simp [e])
      field_simp
  rw [sharp_cos_half_angle, hs]
  calc
    x ^ 2 = x ^ 2 * 1 := by ring
    _ ≤ x ^ 2 * (R * Real.sinc (x / 2) ^ 2) := mul_le_mul_of_nonneg_left hx' (sq_nonneg _)
    _ = _ := by ring

end X1


namespace X1

/-- The leading Dirichlet energy estimate for the boundary-cancelled sequence. -/
lemma sharpBoundarySeq_energy_upper {L M : ℕ} (hM : 0 < M) (hL : 2 * M + 1 < L) :
    let α := ((2 * M + 1 : ℕ) * Real.pi / L : ℝ)
    (∑ j ∈ Finset.range L,
      (sharpBoundarySeq L M (j + 1) - sharpBoundarySeq L M j) ^ 2) ≤
      ((L : ℝ) / 2) * (Real.pi / L) ^ 2 *
        (1 + 1 / ((M : ℝ) * Real.cos (α / 2) ^ 2)) := by
  dsimp only
  let α (m : ℕ) : ℝ := (2 * m + 1 : ℕ) * Real.pi / L
  have hLr : (0 : ℝ) < L := by exact_mod_cast Nat.zero_lt_of_lt hL
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hαpos (m : ℕ) : 0 < α m := by unfold α; positivity
  have hαle (m : ℕ) (hm : m ≤ M) : α m ≤ α M := by
    unfold α
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * m + 1 ≤ 2 * M + 1 by omega))
        Real.pi_pos.le) hLr.le
  have hαpi : α M < Real.pi := by
    unfold α
    rw [div_lt_iff₀ hLr]
    simpa [mul_comm] using
      mul_lt_mul_of_pos_right (show (↑(2 * M + 1) : ℝ) < L by exact_mod_cast hL) Real.pi_pos
  have hcosM : 0 < Real.cos (α M / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαpos M, Real.pi_pos], by linarith⟩
  have hα0 : α 0 = Real.pi / L := by simp [α]
  have hfund : 2 - 2 * Real.cos (α 0) ≤ (Real.pi / L) ^ 2 := by
    rw [← hα0]
    linarith [sharp_one_sub_cos_upper (α 0)]
  have hterm (m : ℕ) (hm₀ : 0 < m) (hm : m ≤ M) :
      sharpBoundaryWeights L M m ^ 2 * (2 - 2 * Real.cos (α m)) ≤
        (Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α M / 2) ^ 2) := by
    have hmode := sharpBoundaryCounterterm_energy hM hm₀
      (show 2 * m + 1 < L by omega)
    change sharpBoundaryWeights L M m ^ 2 * (2 - 2 * Real.cos (α m)) = _ at hmode
    rw [hmode]
    change Real.sin (Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α m / 2) ^ 2) ≤ _
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ α m / 2 by linarith [hαpos m])
      (show α M / 2 ≤ Real.pi by linarith [Real.pi_pos])
      (by linarith [hαle m hm])
    exact div_le_div₀ (sq_nonneg _) Real.sin_sq_le_sq (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcosM.le hcos 2) (sq_nonneg _))
  rw [sharpBoundarySeq_energy hL]
  simp_rw [show ∀ m, sharpBoundaryWeights L M m ^ 2 *
      ((L : ℝ) / 2 * (2 - 2 * Real.cos ((2 * m + 1 : ℕ) * Real.pi / L))) =
      ((L : ℝ) / 2) * (sharpBoundaryWeights L M m ^ 2 * (2 - 2 * Real.cos (α m))) from
        fun m => by dsimp [α]; ring]
  rw [← Finset.mul_sum, Finset.sum_range_succ']
  simp only [sharpBoundaryWeights, ite_true, one_pow, one_mul]
  have hsum : (∑ m ∈ Finset.range M,
      sharpBoundaryWeights L M (m + 1) ^ 2 * (2 - 2 * Real.cos (α (m + 1)))) ≤
      (M : ℝ) * ((Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α M / 2) ^ 2)) := by
    calc
      _ ≤ ∑ _m ∈ Finset.range M,
          (Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α M / 2) ^ 2) :=
        Finset.sum_le_sum fun m hm => hterm (m + 1) (Nat.zero_lt_succ m) (Finset.mem_range.mp hm)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  change ((L : ℝ) / 2) *
      ((∑ m ∈ Finset.range M,
        sharpBoundaryWeights L M (m + 1) ^ 2 * (2 - 2 * Real.cos (α (m + 1)))) +
        (2 - 2 * Real.cos (α 0))) ≤ _
  calc
    _ ≤ ((L : ℝ) / 2) *
        ((M : ℝ) * ((Real.pi / L) ^ 2 / ((M : ℝ) ^ 2 * Real.cos (α M / 2) ^ 2)) +
          (Real.pi / L) ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum hfund) (by positivity)
    _ = _ := by
      change _ = ((L : ℝ) / 2) * (Real.pi / L) ^ 2 *
        (1 + 1 / ((M : ℝ) * Real.cos (α M / 2) ^ 2))
      field_simp [hMpos.ne', hcosM.ne']
      ring

end X1

#print axioms X1.sharp_local_chord
#print axioms X1.sharpBoundarySeq_energy_upper


namespace X1
noncomputable section

/-- Power cutoff used for the boundary-cancelled witnesses. -/
def sharpCutoff (L : ℕ) : ℝ := (L : ℝ) ^ (-(1 / 8 : ℝ))

/-- Tilt for which the one-period survival multiplier is `L⁻³`. -/
def sharpTilt (L : ℕ) : ℝ := 3 * Real.log L / (2 * Real.pi)

lemma sharpCutoff_tendsto : Tendsto sharpCutoff atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < (1 / 8 : ℝ) by norm_num)).comp
    tendsto_natCast_atTop_atTop

lemma sharpTilt_cutoff_tendsto : Tendsto (fun L => sharpTilt L * sharpCutoff L) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 8 : ℝ))).tendsto_div_nhds_zero
  have ht' := (ht.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop)).const_mul (3 / (2 * Real.pi))
  rw [mul_zero] at ht'
  refine ht'.congr fun L => ?_
  dsimp [sharpTilt, sharpCutoff, Function.comp_def]
  rw [Real.rpow_neg (Nat.cast_nonneg L), div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

lemma sharpTilt_multiplier {L : ℕ} (hL : 0 < L) :
    Real.exp (-sharpTilt L * (2 * Real.pi)) = ((L : ℝ) ^ 3)⁻¹ := by
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have he : -sharpTilt L * (2 * Real.pi) = -(3 * Real.log L) := by
    rw [sharpTilt, neg_mul, div_mul_cancel₀ _ hπ]
  rw [he, Real.exp_neg, ← Nat.cast_three, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hL)]

lemma sharpCutoff_pow_eight (L : ℕ) :
    sharpCutoff L ^ 8 = (L : ℝ)⁻¹ := by
  rw [sharpCutoff, ← Real.rpow_mul_natCast (Nat.cast_nonneg L),
    show -(1 / 8 : ℝ) * (↑(8 : ℕ) : ℝ) = -1 by norm_num,
    Real.rpow_neg (Nat.cast_nonneg L), Real.rpow_one]

end
end X1

#print axioms X1.sharpTilt_cutoff_tendsto


namespace X1
noncomputable section

/-- For a fixed number of modes the denominator separation eventually holds. -/
lemma sharpCutoff_separates (M : ℕ) :
    ∀ᶠ L : ℕ in atTop,
      (((2 * M + 1 : ℕ) * Real.pi / L) ^ 2 / 2 : ℝ) ≤
        sharpCutoff L ^ 2 / Real.pi ^ 2 := by
  have h := (tendsto_rpow_atTop (show 0 < (7 / 4 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop)
  filter_upwards [(tendsto_atTop.mp h) (((2 * M + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 4 / 2),
    eventually_gt_atTop (0 : ℕ)] with L hb hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hpow : (L : ℝ) ^ (7 / 4 : ℝ) = (L : ℝ) ^ 2 * sharpCutoff L ^ 2 := by
    rw [sharpCutoff, ← Real.rpow_mul_natCast hLr.le, ← Real.rpow_natCast (n := 2) (x := (L : ℝ)),
      ← Real.rpow_add hLr]
    congr 1
    norm_num
  change ((↑(2 * M + 1) : ℝ) ^ 2 * Real.pi ^ 4 / 2) ≤ (L : ℝ) ^ (7 / 4 : ℝ) at hb
  rw [hpow] at hb
  calc
    _ = ((↑(2 * M + 1) : ℝ) ^ 2 * Real.pi ^ 4 / 2) / ((L : ℝ) ^ 2 * Real.pi ^ 2) := by
      field_simp [hLr.ne', Real.pi_pos.ne']
    _ ≤ ((L : ℝ) ^ 2 * sharpCutoff L ^ 2) / ((L : ℝ) ^ 2 * Real.pi ^ 2) :=
      div_le_div_of_nonneg_right hb (by positivity)
    _ = _ := by field_simp [hLr.ne', Real.pi_pos.ne']

/-- At the power cutoff, the squared Fourier tail decays as `L⁻⁵`. -/
lemma sharpBoundarySeq_power_tail (M : ℕ) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ θ : ℝ,
      sharpCutoff (n + 1) ≤ θ → θ ≤ 2 * Real.pi - sharpCutoff (n + 1) →
      Complex.normSq (∑ j ∈ Finset.range n, (sharpBoundarySeq (n + 1) M (j + 1) : ℂ) *
        Complex.exp ((θ : ℂ) * Complex.I) ^ j) ≤
        (((2 * M + 1 : ℕ) : ℝ) ^ 4 * Real.pi ^ 14 / 4) / ((n + 1 : ℕ) : ℝ) ^ 5 := by
  have hs := (tendsto_add_atTop_nat 1).eventually (sharpCutoff_separates M)
  filter_upwards [hs, eventually_gt_atTop (2 * M + 1)] with n hn hnL θ hθ₁ hθ₂
  let L : ℕ := n + 1
  let δ := sharpCutoff L
  have hL : 0 < (L : ℝ) := by unfold L; positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL _
  have h := sharpBoundarySeq_arc_bound hM (show 2 * M + 1 < n + 1 by omega) hδ hθ₁ hθ₂ hn
  dsimp only at h
  rw [Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
  change ((2 * (Real.pi / L)) *
      (2 * ((((2 * M + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 / 2) /
        (2 * δ ^ 2 / Real.pi ^ 2) ^ 2)) ^ 2 =
    (((2 * M + 1 : ℕ) : ℝ) ^ 4 * Real.pi ^ 14 / 4) / (L : ℝ) ^ 5
  calc
    _ = (((2 * M + 1 : ℕ) : ℝ) ^ 4 * Real.pi ^ 14 / 4) / ((L : ℝ) ^ 6 * δ ^ 8) := by
      field_simp [hL.ne', hδ.ne', Real.pi_pos.ne']
      ring
    _ = _ := by
      rw [show δ ^ 8 = (L : ℝ)⁻¹ from sharpCutoff_pow_eight L]
      field_simp [hL.ne']

end
end X1

#print axioms X1.sharpBoundarySeq_power_tail


namespace X1
noncomputable section

/-- The undamped boundary-cancelled envelope at order budget `2*n+1`. -/
def sharpEnvelope (n M : ℕ) (x : ℝ) : ℝ :=
  Complex.normSq (∑ j ∈ Finset.range (n + 1), (sharpBoundarySeq (n + 2) M (j + 1) : ℂ) *
    Complex.exp ((x : ℂ) * Complex.I) ^ j)

lemma sharpEnvelope_periodic (n M : ℕ) : Function.Periodic (sharpEnvelope n M) (2 * Real.pi) := by
  intro x
  unfold sharpEnvelope
  have he : Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [he]

lemma sharpEnvelope_continuous (n M : ℕ) : Continuous (sharpEnvelope n M) := by
  apply Complex.continuous_normSq.comp
  fun_prop

lemma sharpBoundaryDensity_envelope (n M : ℕ) (β d K x : ℝ) (hK : 0 ≤ K) :
    (sharpBoundaryDensity (n + 2) M β d K x : ℝ) =
      K * Real.exp (-β * x) * sharpEnvelope n M (x - d) := by
  unfold sharpBoundaryDensity
  rw [sharpFourierDensity_coe _ _ _ _ _ _ hK]
  congr 1
  unfold sharpEnvelope sharpFourierSum
  congr 1
  simp only [Nat.add_sub_cancel]
  have he : Finset.Icc (0 : ℤ) (n : ℤ) = (Finset.range (n + 1)).map Nat.castEmbedding := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · intro hj
      exact ⟨j.toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [he, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast, ← Complex.exp_nat_mul]
  congr 2
  ring

lemma sharpEnvelope_mass (n M : ℕ) (d : ℝ) :
    (∫ x in d..d + 2 * Real.pi, sharpEnvelope n M x) =
      2 * Real.pi * ∑ j ∈ Finset.range (n + 2), sharpBoundarySeq (n + 2) M j ^ 2 := by
  unfold sharpEnvelope
  rw [sharp_parseval_powers]
  have he : sharpBoundarySeq (n + 2) M 0 = 0 := by simp [sharpBoundarySeq, sharpSineMode_zero]
  rw [Finset.sum_range_succ' (fun j => sharpBoundarySeq (n + 2) M j ^ 2) (n + 1)]
  simp [Complex.normSq_ofReal, ← pow_two, he]

lemma sharpEnvelope_energy (n M : ℕ) (d : ℝ) :
    (∫ x in d..d + 2 * Real.pi, 2 * (1 - Real.cos x) * sharpEnvelope n M x) =
      2 * Real.pi * ∑ j ∈ Finset.range (n + 2),
        (sharpBoundarySeq (n + 2) M (j + 1) - sharpBoundarySeq (n + 2) M j) ^ 2 := by
  have h₀ : sharpBoundarySeq (n + 2) M 0 = 0 := by simp [sharpBoundarySeq, sharpSineMode_zero]
  have h₁ : sharpBoundarySeq (n + 2) M (n + 2) = 0 := by
    simp [sharpBoundarySeq, sharpSineMode_end (by omega : n + 2 ≠ 0)]
  unfold sharpEnvelope
  rw [sharp_parseval_energy (n + 1) (fun j => sharpBoundarySeq (n + 2) M j)
    (by simp [h₀]) (by simpa only [Complex.ofReal_eq_zero] using h₁)]
  simp only [Complex.normSq_eq_norm_sq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

end
end X1


namespace X1
noncomputable section

/-- The tilted first-period estimates for the concrete boundary-cancelled family. -/
theorem sharpEnvelope_first_period_bounds (M : ℕ) (hM : 0 < M) {R : ℝ} (hR : 1 < R) :
    ∀ᶠ n : ℕ in atTop,
      let L := n + 2
      let T := 2 * Real.pi
      let δ := sharpCutoff L
      let β := sharpTilt L
      let a := T - 2 * δ
      let c := T - δ
      let B := (((2 * M + 1 : ℕ) : ℝ) ^ 4 * Real.pi ^ 14 / 4) / (L : ℝ) ^ 5
      let G := fun x : ℝ => Real.exp (-β * x) * sharpEnvelope n M (x - c)
      let E := Real.pi ^ 3 / L *
        (1 + 1 / ((M : ℝ) * Real.cos (((2 * M + 1 : ℕ) : ℝ) * Real.pi / L / 2) ^ 2))
      Real.exp (-β * T) * (Real.pi * L - a * B) ≤ ∫ x in Ioc 0 T, G x ∧
        (∫ x in Ioc 0 T, G x * (x - c) ^ 2) ≤ Real.exp (-β * a) * R * E + T ^ 2 * (a * B) := by
  obtain ⟨η, hη, hcentral⟩ := sharp_local_chord hR
  have hδlim := sharpCutoff_tendsto.comp (tendsto_add_atTop_nat 2)
  have hcut₁ := hδlim.eventually (gt_mem_nhds hη)
  have hcut₂ := hδlim.eventually (gt_mem_nhds Real.pi_pos)
  have ht := (tendsto_add_atTop_nat 1).eventually (sharpBoundarySeq_power_tail M hM)
  filter_upwards [hcut₁, hcut₂, ht, eventually_gt_atTop (2 * M + 1)] with n hcut₁ hcut₂ ht hn
  dsimp only at hcut₁ hcut₂ ⊢
  let L := n + 2
  let T := 2 * Real.pi
  let δ := sharpCutoff L
  let β := sharpTilt L
  let a := T - 2 * δ
  let c := T - δ
  let B := (((2 * M + 1 : ℕ) : ℝ) ^ 4 * Real.pi ^ 14 / 4) / (L : ℝ) ^ 5
  let f := fun x : ℝ => sharpEnvelope n M (x - c)
  let E := Real.pi ^ 3 / L *
    (1 + 1 / ((M : ℝ) * Real.cos (((2 * M + 1 : ℕ) : ℝ) * Real.pi / L / 2) ^ 2))
  change δ < η at hcut₁
  change δ < Real.pi at hcut₂
  have hLp : (0 : ℝ) < L := by unfold L; positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hLp _
  have hβ : 0 ≤ β := by
    unfold β sharpTilt
    have hlog : 0 ≤ Real.log L :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by dsimp [L]; omega))
    positivity
  have ha : 0 ≤ a := by dsimp [a, T]; linarith
  have haT : a ≤ T := by dsimp [a]; linarith
  have hc : c ∈ Icc 0 T := by
    dsimp [c, T]
    constructor <;> linarith
  have hf : Continuous f :=
    (sharpEnvelope_continuous n M).comp (continuous_id.sub continuous_const)
  have hfn : ∀ x, 0 ≤ f x := fun _ => Complex.normSq_nonneg _
  have hftail : ∀ x ∈ Ioc 0 a, f x ≤ B := by
    intro x hx
    have hx₁ : δ ≤ x + δ := by linarith [hx.1]
    have hx₂ : x + δ ≤ 2 * Real.pi - δ := by
      have := hx.2
      dsimp [a, T] at this
      linarith
    have harg : x - c + T = x + δ := by dsimp [c]; ring
    change sharpEnvelope n M (x - c) ≤ B
    rw [← sharpEnvelope_periodic n M (x - c), harg]
    exact ht (x + δ) hx₁ hx₂
  have hcwindow : ∀ x ∈ Ioc a T, (x - c) ^ 2 ≤ R * (2 * (1 - Real.cos (x - c))) := by
    intro x hx
    have hlow := hx.1
    have hupp := hx.2
    dsimp [a] at hlow
    apply hcentral
    rw [abs_lt]
    dsimp [c]
    constructor <;> linarith
  have hmass : Real.pi * L ≤ ∫ x in Ioc 0 T, f x := by
    have hbase : (∫ x in Ioc 0 T, f x) =
        T * ∑ j ∈ Finset.range L, sharpBoundarySeq L M j ^ 2 := by
      rw [← intervalIntegral.integral_of_le (ha.trans haT)]
      unfold f
      rw [intervalIntegral.integral_comp_sub_right]
      simpa [T, L, sub_eq_add_neg, add_comm] using sharpEnvelope_mass n M (-c)
    rw [hbase]
    calc
      _ = T * ((L : ℝ) / 2) := by unfold T; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sharpBoundarySeq_mass_lower (show 2 * M + 1 < L by dsimp [L]; omega)) (ha.trans haT)
  have henergy : (∫ x in Ioc 0 T, 2 * (1 - Real.cos (x - c)) * f x) ≤ E := by
    have hbase : (∫ x in Ioc 0 T, 2 * (1 - Real.cos (x - c)) * f x) =
        T * ∑ j ∈ Finset.range L, (sharpBoundarySeq L M (j + 1) - sharpBoundarySeq L M j) ^ 2 := by
      rw [← intervalIntegral.integral_of_le (ha.trans haT)]
      unfold f
      rw [intervalIntegral.integral_comp_sub_right
        (f := fun x => 2 * (1 - Real.cos x) * sharpEnvelope n M x)]
      simpa [T, L, sub_eq_add_neg, add_comm] using sharpEnvelope_energy n M (-c)
    rw [hbase]
    refine (mul_le_mul_of_nonneg_left
      (sharpBoundarySeq_energy_upper hM (show 2 * M + 1 < L by dsimp [L]; omega))
      (ha.trans haT)).trans_eq ?_
    dsimp [E, T]
    field_simp [hLp.ne']
  obtain ⟨h₀, h₂⟩ := sharp_tilted_window_bounds hf hfn hβ ha haT hc
    (by unfold B; positivity) (le_of_lt (zero_lt_one.trans hR)) hftail hcwindow
  change _ ≤ _ ∧ _ ≤ Real.exp (-β * a) * R * E + T ^ 2 * (a * B)
  refine ⟨?_, h₂.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hmass _) (Real.exp_pos _).le).trans h₀
  · exact add_le_add (mul_le_mul_of_nonneg_left henergy
      (show 0 ≤ Real.exp (-β * a) * R by positivity)) le_rfl

end
end X1

#print axioms X1.sharpEnvelope_first_period_bounds


namespace X1

lemma sharp_centered_integral {g : ℝ → ℝ} (hg : Continuous g) {T : ℝ} (c : ℝ) :
    (∫ x in Ioc 0 T, g x * (x - c) ^ 2) =
      (∫ x in Ioc 0 T, g x * x ^ 2) - (2 * c) * (∫ x in Ioc 0 T, g x * x) +
        c ^ 2 * (∫ x in Ioc 0 T, g x) := by
  have h₀ := (hg.intervalIntegrable (μ := volume) 0 T).1
  have hc₁ : Continuous (fun x : ℝ => g x * x) := by fun_prop
  have hc₂ : Continuous (fun x : ℝ => g x * x ^ 2) := by fun_prop
  have h₁ := (hc₁.intervalIntegrable (μ := volume) 0 T).1
  have h₂ := (hc₂.intervalIntegrable (μ := volume) 0 T).1
  calc
    _ = ∫ x in Ioc 0 T, g x * x ^ 2 - (2 * c) * (g x * x) + c ^ 2 * g x := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x _
      dsimp only
      ring
    _ = _ := by
      have hs : IntegrableOn (fun x => g x * x ^ 2 - (2 * c) * (g x * x)) (Ioc 0 T) :=
        h₂.sub (h₁.const_mul (2 * c))
      rw [integral_add hs (h₀.const_mul (c ^ 2)), integral_sub h₂ (h₁.const_mul (2 * c)),
        integral_const_mul, integral_const_mul]

/-- The first-period centered second moment controls both the conditional mean
and the conditional variance. -/
lemma sharp_first_period_centered {g : ℝ → ℝ} (hg : Continuous g) (hgn : ∀ x, 0 ≤ g x)
    {T : ℝ} (h₀ : 0 < ∫ x in Ioc 0 T, g x) (c : ℝ) :
    let I₀ := ∫ x in Ioc 0 T, g x
    let I₁ := ∫ x in Ioc 0 T, g x * x
    let I₂ := ∫ x in Ioc 0 T, g x * x ^ 2
    let J := ∫ x in Ioc 0 T, g x * (x - c) ^ 2
    (I₁ / I₀ - c) ^ 2 ≤ J / I₀ ∧ I₂ / I₀ - (I₁ / I₀) ^ 2 ≤ J / I₀ := by
  dsimp only
  set I₀ := ∫ x in Ioc 0 T, g x with hI₀
  set I₁ := ∫ x in Ioc 0 T, g x * x with hI₁
  set I₂ := ∫ x in Ioc 0 T, g x * x ^ 2 with hI₂
  have hJ : (∫ x in Ioc 0 T, g x * (x - c) ^ 2) = I₂ - 2 * c * I₁ + c ^ 2 * I₀ :=
    sharp_centered_integral hg c
  have hmean : 0 ≤ ∫ x in Ioc 0 T, g x * (x - I₁ / I₀) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => mul_nonneg (hgn x) (sq_nonneg _)
  rw [sharp_centered_integral hg] at hmean
  change 0 ≤ I₂ - 2 * (I₁ / I₀) * I₁ + (I₁ / I₀) ^ 2 * I₀ at hmean
  have hvar : 0 ≤ I₂ / I₀ - (I₁ / I₀) ^ 2 := by
    have he : (I₂ - 2 * (I₁ / I₀) * I₁ + (I₁ / I₀) ^ 2 * I₀) / I₀ =
        I₂ / I₀ - (I₁ / I₀) ^ 2 := by
      field_simp
      ring
    exact he ▸ div_nonneg hmean h₀.le
  rw [hJ]
  refine ⟨?_, sharp_period_variance_le_centered h₀ c⟩
  have he : (I₂ - 2 * c * I₁ + c ^ 2 * I₀) / I₀ - (I₁ / I₀ - c) ^ 2 =
      I₂ / I₀ - (I₁ / I₀) ^ 2 := by
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ hvar)

end X1


namespace X1
noncomputable section

def sharpTailConstant (M : ℕ) : ℝ :=
  ((2 * M + 1 : ℕ) : ℝ) ^ 4 * Real.pi ^ 14 / 4

def sharpMassDenominator (M L : ℕ) : ℝ :=
  Real.pi - (2 * Real.pi) * sharpTailConstant M / (L : ℝ) ^ 6

def sharpEnergyFactor (M L : ℕ) : ℝ :=
  1 + 1 / ((M : ℝ) * Real.cos (((2 * M + 1 : ℕ) : ℝ) * Real.pi / L / 2) ^ 2)

def sharpCenteredBound (M L : ℕ) (R : ℝ) : ℝ :=
  (Real.exp (2 * (sharpTilt L * sharpCutoff L)) * R * Real.pi ^ 3 * sharpEnergyFactor M L +
    (2 * Real.pi) ^ 3 * sharpTailConstant M / L) / sharpMassDenominator M L

lemma sharp_nat_pow_inv_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun L : ℕ => ((L : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (show 0 < (k : ℝ) by exact_mod_cast hk)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun L : ℕ => (L : ℝ)) atTop atTop)
  convert h using 1
  funext L
  simp

lemma sharpMassDenominator_tendsto (M : ℕ) :
    Tendsto (sharpMassDenominator M) atTop (𝓝 Real.pi) := by
  have ht := (tendsto_const_nhds (x := Real.pi)).sub
    ((sharp_nat_pow_inv_tendsto 6 (by decide)).const_mul ((2 * Real.pi) * sharpTailConstant M))
  rw [mul_zero, sub_zero] at ht
  exact ht.congr (fun L => by simp [sharpMassDenominator, div_eq_mul_inv])

lemma sharpEnergyFactor_tendsto {M : ℕ} (hM : 0 < M) :
    Tendsto (sharpEnergyFactor M) atTop (𝓝 (1 + (M : ℝ)⁻¹)) := by
  have ht := ((sharp_nat_pow_inv_tendsto 1 (by decide)).const_mul
    (((2 * M + 1 : ℕ) : ℝ) * Real.pi)).div_const 2
  rw [mul_zero, zero_div] at ht
  simp only [pow_one, ← div_eq_mul_inv] at ht
  have hcos := (Real.continuous_cos.tendsto 0).comp ht
  rw [Real.cos_zero] at hcos
  have hd := (hcos.pow 2).const_mul (M : ℝ)
  rw [one_pow, mul_one] at hd
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  exact ((tendsto_const_nhds (x := (1 : ℝ))).add (hd.inv₀ hM')).congr
    (fun L => by simp [sharpEnergyFactor])

lemma sharpCenteredBound_tendsto {M : ℕ} (hM : 0 < M) (R : ℝ) :
    Tendsto (fun L : ℕ => sharpCenteredBound M L R) atTop
      (𝓝 (R * Real.pi ^ 2 * (1 + (M : ℝ)⁻¹))) := by
  have ht := sharpTilt_cutoff_tendsto.const_mul 2
  rw [mul_zero] at ht
  have he := (Real.continuous_exp.tendsto 0).comp ht
  rw [Real.exp_zero] at he
  have htail := (sharp_nat_pow_inv_tendsto 1 (by decide)).const_mul
    ((2 * Real.pi) ^ 3 * sharpTailConstant M)
  rw [mul_zero] at htail
  have hn := (((he.mul_const R).mul_const (Real.pi ^ 3)).mul
    (sharpEnergyFactor_tendsto hM)).add htail
  have h := hn.div (sharpMassDenominator_tendsto M) Real.pi_pos.ne'
  convert h using 1
  · funext L
    simp [sharpCenteredBound, div_eq_mul_inv]
  · congr 1
    field_simp [Real.pi_pos.ne']
    ring

end
end X1


namespace X1
noncomputable section

/-- The unnormalized first-period density at the selected tilt and peak. -/
def sharpPeriodWeight (n M : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-sharpTilt (n + 2) * x) *
    sharpEnvelope n M (x - (2 * Real.pi - sharpCutoff (n + 2)))

lemma sharpPeriodWeight_continuous (n M : ℕ) : Continuous (sharpPeriodWeight n M) := by
  have he := sharpEnvelope_continuous n M
  unfold sharpPeriodWeight
  exact (by fun_prop : Continuous fun x : ℝ => Real.exp (-sharpTilt (n + 2) * x)).mul
    (he.comp (continuous_id.sub continuous_const))

lemma sharpPeriodWeight_nonneg (n M : ℕ) (x : ℝ) : 0 ≤ sharpPeriodWeight n M x :=
  mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)

/-- Divide the explicit first-period estimates by their lower bound on mass. -/
theorem sharpEnvelope_centered_rate (M : ℕ) (hM : 0 < M) {R : ℝ} (hR : 1 < R) :
    ∀ᶠ n : ℕ in atTop,
      let L := n + 2
      let T := 2 * Real.pi
      let c := T - sharpCutoff L
      let g := sharpPeriodWeight n M
      0 < (∫ x in Ioc 0 T, g x) ∧
      (∫ x in Ioc 0 T, g x * (x - c) ^ 2) / (∫ x in Ioc 0 T, g x) ≤
        sharpCenteredBound M L R / (L : ℝ) ^ 2 := by
  filter_upwards [sharpEnvelope_first_period_bounds M hM hR,
    ((sharpMassDenominator_tendsto M).comp (tendsto_add_atTop_nat 2)).eventually
      (lt_mem_nhds Real.pi_pos)] with n hwin hden
  dsimp only at hwin hden ⊢
  let L := n + 2
  let T := 2 * Real.pi
  let δ := sharpCutoff L
  let β := sharpTilt L
  let c := T - δ
  let a := T - 2 * δ
  let B := sharpTailConstant M / (L : ℝ) ^ 5
  let D := sharpMassDenominator M L
  let E := Real.pi ^ 3 / L * sharpEnergyFactor M L
  let J := ∫ x in Ioc 0 T, sharpPeriodWeight n M x * (x - c) ^ 2
  let I₀ := ∫ x in Ioc 0 T, sharpPeriodWeight n M x
  change 0 < D at hden
  change Real.exp (-β * T) * (Real.pi * L - a * B) ≤ I₀ ∧
    J ≤ Real.exp (-β * a) * R * E + T ^ 2 * (a * B) at hwin
  change 0 < I₀ ∧ J / I₀ ≤ sharpCenteredBound M L R / (L : ℝ) ^ 2
  have hL : (0 : ℝ) < L := by unfold L; positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL _
  have hT : 0 ≤ T := by unfold T; positivity
  have haT : a ≤ T := by dsimp [a]; linarith
  have hB : 0 ≤ B := by unfold B sharpTailConstant; positivity
  have hr : Real.exp (-β * T) = ((L : ℝ) ^ 3)⁻¹ :=
    sharpTilt_multiplier (by dsimp [L]; omega)
  have hmass : D / (L : ℝ) ^ 2 ≤ I₀ := by
    calc
      _ = Real.exp (-β * T) * (Real.pi * L - T * B) := by
        rw [hr]
        dsimp [D, sharpMassDenominator, B, T]
        field_simp [hL.ne']
      _ ≤ Real.exp (-β * T) * (Real.pi * L - a * B) :=
        mul_le_mul_of_nonneg_left
          (sub_le_sub_left (mul_le_mul_of_nonneg_right haT hB) _) (Real.exp_pos _).le
      _ ≤ _ := hwin.1
  have hI₀ : 0 < I₀ := (div_pos hden (sq_pos_of_pos hL)).trans_le hmass
  refine ⟨hI₀, ?_⟩
  have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Ioc fun x _ =>
    mul_nonneg (sharpPeriodWeight_nonneg n M x) (sq_nonneg _)
  have hnum : (L : ℝ) ^ 4 * J ≤
      Real.exp (2 * (β * δ)) * R * Real.pi ^ 3 * sharpEnergyFactor M L +
        T ^ 3 * sharpTailConstant M / L := by
    calc
      _ ≤ (L : ℝ) ^ 4 * (Real.exp (-β * a) * R * E + T ^ 2 * (T * B)) :=
        mul_le_mul_of_nonneg_left (hwin.2.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right haT hB) (sq_nonneg _)))) (by positivity)
      _ = _ := by
        have hexp : Real.exp (-β * a) = Real.exp (2 * (β * δ)) * Real.exp (-β * T) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [a]
          ring
        rw [hexp, hr]
        dsimp [E, B]
        field_simp [hL.ne']
  calc
    _ ≤ J / (D / (L : ℝ) ^ 2) := div_le_div_of_nonneg_left hJ (div_pos hden (by positivity)) hmass
    _ = ((L : ℝ) ^ 4 * J / D) / (L : ℝ) ^ 2 := by field_simp [hL.ne', hden.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hnum hden.le)
      (sq_nonneg _)

end
end X1


namespace X1
noncomputable section

def sharpVarianceBound (M L : ℕ) (R : ℝ) : ℝ :=
  sharpCenteredBound M L R +
    (2 * Real.pi) ^ 2 / ((L : ℝ) * (1 - ((L : ℝ) ^ 3)⁻¹) ^ 2)

lemma sharpVarianceBound_tendsto {M : ℕ} (hM : 0 < M) (R : ℝ) :
    Tendsto (fun L => sharpVarianceBound M L R) atTop
      (𝓝 (R * Real.pi ^ 2 * (1 + (M : ℝ)⁻¹))) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (sharp_nat_pow_inv_tendsto 3 (by decide))
  rw [sub_zero] at h
  have h' := ((h.pow 2).inv₀ (by norm_num : (1 : ℝ) ^ 2 ≠ 0)).mul
    (sharp_nat_pow_inv_tendsto 1 (by decide))
  rw [mul_zero] at h'
  have hsum := (sharpCenteredBound_tendsto hM R).add
    (h'.const_mul ((2 * Real.pi) ^ 2))
  simpa [sharpVarianceBound, div_eq_mul_inv, mul_comm, mul_assoc] using hsum

/-- Large-budget normalized witnesses have mean at least any fixed value below
the period, and scaled variance bounded by the displayed convergent majorant. -/
theorem sharpBoundaryDensity_asymptotic_witnesses (M : ℕ) (hM : 0 < M)
    {R : ℝ} (hR : 1 < R) {S : ℝ} (hS : S < 2 * Real.pi) :
    ∀ᶠ n : ℕ in atTop, ∃ K > 0,
      let L := n + 2
      let w := sharpBoundaryDensity L M (sharpTilt L) (2 * Real.pi - sharpCutoff L) K
      (∫ x in Ioi (0 : ℝ), (w x : ℝ)) = 1 ∧
        S ≤ (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) ∧
        (L : ℝ) ^ 2 * variance id (sharpHalfLine w) ≤ sharpVarianceBound M L R := by
  let T := 2 * Real.pi
  let ε := (T - S) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hS)
  have hC := (sharpCenteredBound_tendsto hM R).mul (sharp_nat_pow_inv_tendsto 2 (by decide))
  rw [mul_zero] at hC
  have hsmall := (hC.comp (tendsto_add_atTop_nat 2)).eventually (gt_mem_nhds (sq_pos_of_pos hε))
  have hp := (sharpCutoff_tendsto.comp (tendsto_add_atTop_nat 2)).eventually (gt_mem_nhds hε)
  filter_upwards [sharpEnvelope_centered_rate M hM hR, hsmall, hp,
    eventually_gt_atTop (2 * M + 1)] with n hperiod hsmall hp hn
  dsimp only at hperiod hsmall hp
  let L := n + 2
  let β := sharpTilt L
  let c := T - sharpCutoff L
  let g := sharpPeriodWeight n M
  let r := ((L : ℝ) ^ 3)⁻¹
  let A₀ := ∫ x in Ioc 0 T, g x
  let A₁ := ∫ x in Ioc 0 T, g x * x
  let A₂ := ∫ x in Ioc 0 T, g x * x ^ 2
  let J := ∫ x in Ioc 0 T, g x * (x - c) ^ 2
  change 0 < A₀ ∧ J / A₀ ≤ sharpCenteredBound M L R / (L : ℝ) ^ 2 at hperiod
  change sharpCenteredBound M L R * ((L : ℝ) ^ 2)⁻¹ < ε ^ 2 at hsmall
  change sharpCutoff L < ε at hp
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by dsimp [L]; omega)
  have hLp : (0 : ℝ) < L := zero_lt_one.trans hL
  have hβ : 0 < β := by
    unfold β sharpTilt
    exact div_pos (mul_pos (by norm_num) (Real.log_pos hL)) (by positivity)
  have hr : Real.exp (-β * T) = r := sharpTilt_multiplier (by dsimp [L]; omega)
  have hr' : r < 1 := by
    rw [← hr, Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) (by unfold T; positivity)
  obtain ⟨K, hK, hm⟩ := sharpBoundaryDensity_normalization
    (M := M) (show 2 * M + 1 < L by dsimp [L]; omega) hβ c
  let w := sharpBoundaryDensity L M β c K
  refine ⟨K, hK, hm, ?_⟩
  change S ≤ (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) ∧
    (L : ℝ) ^ 2 * variance id (sharpHalfLine w) ≤ sharpVarianceBound M L R
  have hscale (x : ℝ) : (w x : ℝ) = K * g x := by
    rw [sharpBoundaryDensity_envelope n M β c K x hK.le]
    unfold g sharpPeriodWeight β c T
    ring
  have hI (f : ℝ → ℝ) :
      (∫ x in Ioc 0 T, (w x : ℝ) * f x) = K * ∫ x in Ioc 0 T, g x * f x := by
    simp_rw [hscale, mul_assoc]
    exact integral_const_mul K _
  have hI₀ : (∫ x in Ioc 0 T, (w x : ℝ)) = K * A₀ := by
    simpa only [mul_one] using hI (fun _ => 1)
  have hI₁ : (∫ x in Ioc 0 T, (w x : ℝ) * x) = K * A₁ := hI id
  have hI₂ : (∫ x in Ioc 0 T, (w x : ℝ) * x ^ 2) = K * A₂ := hI (fun x => x ^ 2)
  have hfin := sharpFourierDensity_period_variance _ _ hβ c hK.le hm
  change (∫ x in Ioi (0 : ℝ), (w x : ℝ) * x) =
      (∫ x in Ioc 0 T, (w x : ℝ) * x) / (∫ x in Ioc 0 T, (w x : ℝ)) +
        T * Real.exp (-β * T) / (1 - Real.exp (-β * T)) ∧
      variance id (sharpHalfLine w) =
        (∫ x in Ioc 0 T, (w x : ℝ) * x ^ 2) / (∫ x in Ioc 0 T, (w x : ℝ)) -
          ((∫ x in Ioc 0 T, (w x : ℝ) * x) / (∫ x in Ioc 0 T, (w x : ℝ))) ^ 2 +
          T ^ 2 * Real.exp (-β * T) / (1 - Real.exp (-β * T)) ^ 2 at hfin
  rw [hI₀, hI₁, hI₂, hr, mul_div_mul_left _ _ hK.ne', mul_div_mul_left _ _ hK.ne'] at hfin
  obtain ⟨hc₁, hc₂⟩ := sharp_first_period_centered (sharpPeriodWeight_continuous n M)
    (sharpPeriodWeight_nonneg n M) hperiod.1 c
  change (A₁ / A₀ - c) ^ 2 ≤ J / A₀ at hc₁
  change A₂ / A₀ - (A₁ / A₀) ^ 2 ≤ J / A₀ at hc₂
  refine ⟨?_, ?_⟩
  · have hb : |A₁ / A₀ - c| ≤ ε := by
      rw [← abs_of_nonneg hε.le, ← sq_le_sq]
      exact hc₁.trans (hperiod.2.trans (by simpa only [div_eq_mul_inv] using hsmall.le))
    have hmean : S ≤ A₁ / A₀ := by
      have hleft := (abs_le.mp hb).1
      dsimp [c, ε] at hleft hp ⊢
      linarith
    rw [hfin.1]
    exact hmean.trans (le_add_of_nonneg_right
      (div_nonneg (by unfold T r; positivity) (sub_nonneg.mpr hr'.le)))
  · rw [hfin.2, sharpVarianceBound]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (hc₂.trans hperiod.2) le_rfl) (sq_nonneg _)).trans_eq ?_
    change _ * (_ + T ^ 2 * r / (1 - r) ^ 2) = _ + T ^ 2 / ((L : ℝ) * (1 - r) ^ 2)
    dsimp only [r]
    field_simp [hLp.ne', (sub_pos.mpr hr').ne']

end
end X1

#print axioms X1.sharpBoundaryDensity_asymptotic_witnesses


namespace X1
noncomputable section

/-- Enlarging the order budget can only lower the variance infimum. -/
lemma sharp_varianceInf_anti : Antitone (varianceInf RationalLaplaceLaw) := by
  intro m n hmn
  unfold varianceInf
  refine le_iInf fun μ => ?_
  have hLaw : RationalLaplaceLaw m μ.val := μ.property
  obtain ⟨h₂, hm, hs, P, Q, hP, hQ, hcop, hrat⟩ := hLaw
  have hν : RationalLaplaceLaw n μ.val :=
    ⟨h₂, hm, hs, P, Q, hP.trans hmn, hQ.trans hmn, hcop, hrat⟩
  let ν : {ν : ProbabilityMeasure ℝ // RationalLaplaceLaw n ν} := ⟨μ.val, hν⟩
  exact iInf_le (fun ν : {ν : ProbabilityMeasure ℝ // RationalLaplaceLaw n ν} =>
    ENNReal.ofReal (variance id (ν.val : Measure ℝ))) ν

/-- The limsup estimate at fixed counterterm count, chord comparison factor,
and lower bound for the mean. -/
lemma sharp_limsup_parameters (M : ℕ) (hM : 0 < M) {R : ℝ} (hR : 1 < R)
    {S : ℝ} (hS₀ : 0 < S) (hS : S < 2 * Real.pi) :
    limsup (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N) atTop ≤
      ENNReal.ofReal (4 * (R * Real.pi ^ 2 * (1 + (M : ℝ)⁻¹)) / S ^ 2) := by
  let n (N : ℕ) := (N - 1) / 2
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.mpr fun k => (eventually_ge_atTop (2 * k + 1)).mono fun N hN => ?_
    dsimp [n]
    omega
  have hL := (tendsto_add_atTop_nat 2).comp hn
  have ht' := ((sharpVarianceBound_tendsto hM R).const_mul 4).div_const (S ^ 2)
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp (ht'.comp hL)
  have hcompare : ∀ᶠ N : ℕ in atTop,
      (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N ≤
        ENNReal.ofReal (4 * sharpVarianceBound M (n N + 2) R / S ^ 2) := by
    filter_upwards [hn.eventually (sharpBoundaryDensity_asymptotic_witnesses M hM hR hS),
      eventually_gt_atTop (0 : ℕ)] with N hw hN
    obtain ⟨K, hK, hmass, hmean, hvar⟩ := hw
    let L := n N + 2
    let w := sharpBoundaryDensity L M (sharpTilt L) (2 * Real.pi - sharpCutoff L) K
    let m := ∫ x in Ioi (0 : ℝ), (w x : ℝ) * x
    let v := variance id (sharpHalfLine w)
    change S ≤ m at hmean
    change (L : ℝ) ^ 2 * v ≤ sharpVarianceBound M L R at hvar
    have hv : 0 ≤ v := variance_nonneg _ _
    have hNL : N ≤ 2 * L := by dsimp [L, n]; omega
    have hbudget : 2 * (L - 2) + 1 ≤ N := by dsimp [L, n]; omega
    have hLt : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by dsimp [L]; omega)
    have hβ : 0 < sharpTilt L := by
      unfold sharpTilt
      exact div_pos (mul_pos (by norm_num) (Real.log_pos hLt)) (by positivity)
    have hrw := sharpBoundaryDensity_witness L M hβ (2 * Real.pi - sharpCutoff L) hK.le hmass
    change varianceInf RationalLaplaceLaw (2 * (L - 2) + 1) ≤ ENNReal.ofReal (v / m ^ 2) at hrw
    have hvarinf := (sharp_varianceInf_anti hbudget).trans hrw
    calc
      _ ≤ (N : ℝ≥0∞)^2 * ENNReal.ofReal (v / m ^ 2) := by gcongr
      _ = ENNReal.ofReal ((N : ℝ)^2 * (v / m ^ 2)) := by
        rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _)]
        simp
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hN' : (N : ℝ) ≤ 2 * L := by exact_mod_cast hNL
        have hsN : (N : ℝ) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
          calc
            _ ≤ (2 * (L : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN' 2
            _ = _ := by ring
        have hS' : S ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hS₀.le hmean 2
        calc
          _ = ((N : ℝ) ^ 2 * v) / m ^ 2 := by ring
          _ ≤ (4 * ((L : ℝ) ^ 2 * v)) / S ^ 2 :=
            div_le_div₀ (by positivity)
              (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsN hv)
              (sq_pos_of_pos hS₀) hS'
          _ ≤ _ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvar (by norm_num)) (sq_nonneg _)
  apply le_of_not_gt
  intro hh
  obtain ⟨b, hcb, hbl⟩ := exists_between hh
  have hb := ht.eventually (gt_mem_nhds hcb)
  have hc : ∀ᶠ N : ℕ in atTop,
      (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N ≤ b :=
    (hcompare.and hb).mono fun _ hh' => hh'.1.trans hh'.2.le
  exact hbl.not_ge (limsup_le_of_le (by isBoundedDefault) hc)

/-- The sharp upper half of the asymptotic variance theorem. -/
theorem limsup_rationalLaplace_variance :
    limsup (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N) atTop ≤ 1 := by
  apply sharp_limsup_of_fixed_counterterms
  intro M hM
  let T := 2 * Real.pi
  have hT : 0 < T := by unfold T; positivity
  let u (j : ℕ) : ℝ := 1 + ((j + 1 : ℕ) : ℝ)⁻¹
  have hu (j : ℕ) : 1 < u j := by
    unfold u
    have hj : 0 < ((j + 1 : ℕ) : ℝ) := by positivity
    exact lt_add_of_pos_right _ (inv_pos.mpr hj)
  have hut : Tendsto u atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((sharp_nat_pow_inv_tendsto 1 (by decide)).comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at h
    simpa only [u, Function.comp_apply, pow_one] using h
  have hh (j : ℕ) := sharp_limsup_parameters M hM (hu j)
    (div_pos hT (zero_lt_one.trans (hu j))) (div_lt_self hT (hu j))
  have he (j : ℕ) :
      4 * (u j * Real.pi ^ 2 * (1 + (M : ℝ)⁻¹)) / (T / u j) ^ 2 =
        u j ^ 3 * (1 + (M : ℝ)⁻¹) := by
    dsimp [T]
    field_simp [(zero_lt_one.trans (hu j)).ne', Real.pi_pos.ne']
    ring
  simp_rw [he] at hh
  have ht := (ENNReal.continuous_ofReal.tendsto _).comp
    ((hut.pow 3).mul_const (1 + (M : ℝ)⁻¹))
  rw [one_pow, one_mul] at ht
  exact ge_of_tendsto ht (Eventually.of_forall hh)

/-- The rational Laplace variance infimum has sharp limiting constant one. -/
theorem tendsto_rationalLaplace_variance :
    Tendsto (fun N : ℕ => (N : ℝ≥0∞)^2 * varianceInf RationalLaplaceLaw N) atTop (𝓝 1) :=
  tendsto_of_le_liminf_of_limsup_le liminf_rationalLaplace_variance
    limsup_rationalLaplace_variance (by isBoundedDefault) (by isBoundedDefault)

end
end X1

#print axioms X1.limsup_rationalLaplace_variance
#print axioms X1.tendsto_rationalLaplace_variance

