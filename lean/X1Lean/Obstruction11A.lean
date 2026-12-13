import Mathlib

/-!
# Round 12 (Claude, 2026-12-13): exact certificate for the 11A six-node obstruction

Data (Gemini G12s item 5; replayed by Claude, see
`verification/13_obstruction_and_counterexamples/check_12s_obstruction.py`): `V = 1`, `k = 3`, `N = 6`, symmetric nodes `±√a_j` with
squared nodes `a = (1/2, 39/8, 21)` and pair masses `w = (1272/1435, 512/4515, 1/5289)`.

Formalised here (pure arithmetic plus one matrix fact):
* the measure is a probability measure whose even moments match the Gaussian `(2s-1)!!` through `x^6` but not `x^8`;
* the Jacobi parameters `η = (1, 2, 3, 53/16, 273/16)` reproduce all even moments through `x^10`
  (Dyck-path / continued-fraction moment formula), which determines `η₁ … η₅`;
* G12a condition (A) fails (`4(V+η₄) = 69/4 < 21 = r²` and `η₅ - η₄ > V`) and condition (B) fails (`c₄ < 0`);
* G12o: for every gauge value `t = θ₅` with `M_L(t) ⪰ 0`, the 2×2 matrix `M_S(t)` is NOT positive definite.
-/

namespace X1.Obstruction11A

open Matrix

/-- pair masses -/
def w : Fin 3 → ℚ := ![1272/1435, 512/4515, 1/5289]
/-- squared nodes -/
def a : Fin 3 → ℚ := ![1/2, 39/8, 21]
/-- even moments `μ_s = E[x^{2s}]` -/
def mu (s : ℕ) : ℚ := ∑ j, w j * a j ^ s

theorem mu_eq : mu 0 = 1 ∧ mu 1 = 1 ∧ mu 2 = 3 ∧ mu 3 = 15 ∧ mu 4 = 807/8 ∧ mu 5 = 69405/64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [mu, w, a, Fin.sum_univ_three] <;> norm_num

/-- Gaussian moments `(2s-1)!!` are matched for `s ≤ 3` and missed at `s = 4` (`807/8 ≠ 105`). -/
theorem gaussian_match : mu 1 = 1 ∧ mu 2 = 3 ∧ mu 3 = 15 ∧ mu 4 ≠ 105 := by
  obtain ⟨-, h1, h2, h3, h4, -⟩ := mu_eq
  exact ⟨h1, h2, h3, by rw [h4]; norm_num⟩

/-- Jacobi parameters (squared off-diagonals) -/
def eta : ℕ → ℚ
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 53/16 | 5 => 273/16 | _ => 0

/-- weighted Motzkin-free (Dyck) path counts: up-steps weight 1, a down-step from height `h` weight `η_h` -/
def paths : ℕ → ℕ → ℚ
  | 0, h => if h = 0 then 1 else 0
  | n + 1, h => (if h = 0 then 0 else paths n (h - 1)) + eta (h + 1) * paths n (h + 1)

/-- The Jacobi parameters reproduce every even moment through `x^10`; since `x^{2s}` moments for `s ≤ 5`
determine `η₁,…,η₅` (each `μ_s` is affine in `η_s` with coefficient `η₁⋯η_{s-1} ≠ 0`), these are the
Jacobi parameters of the measure. -/
theorem paths_eq_mu : paths 2 0 = mu 1 ∧ paths 4 0 = mu 2 ∧ paths 6 0 = mu 3 ∧ paths 8 0 = mu 4 ∧
    paths 10 0 = mu 5 := by
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := mu_eq
  rw [h1, h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [paths, eta] <;> norm_num

/-- G12a coefficients `c_s = (2s+1) V μ_s - μ_{s+1}` with `V = 1`. -/
def c (s : ℕ) : ℚ := (2 * s + 1) * mu s - mu (s + 1)

/-- G12a condition (B) fails: `c₃ > 0` but `c₄ < 0`. -/
theorem condB_fails : 0 < c 3 ∧ c 4 < 0 := by
  obtain ⟨-, -, -, h3, h4, h5⟩ := mu_eq
  simp only [c]; rw [h3, h4, h5]; norm_num

/-- G12a condition (A) fails: increments are `≤ V` only up to `m = 4`, and `4 (V + η₄) < r² = 21`;
the next increment `η₅ - η₄` exceeds `V`. -/
theorem condA_fails : eta 4 - eta 3 ≤ 1 ∧ 1 < eta 5 - eta 4 ∧ 4 * (1 + eta 4) < 21 := by
  simp [eta]; norm_num

/-- G12o 1×1 block `M_L(t) = d₅ = V + η₄ θ₄ - η₅ t` (with `θ₄ = 1`). -/
noncomputable def dL (t : ℝ) : ℝ := 1 + 53/16 - 273/16 * t

/-- G12o 2×2 block `M_S(t)` on `S = {4, 6}`: `d₄ = V + η₃ - η₄`, `d₆ = V + η₅ t`,
`e₄ = ½ √(η₄ η₅) (t - 1)` (gauge `θ₃ = θ₄ = 1`, `θ₅ = t`, `θ₆ = 0`). -/
noncomputable def MS (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + 3 - 53/16, 1/2 * Real.sqrt (53/16 * (273/16)) * (t - 1);
     1/2 * Real.sqrt (53/16 * (273/16)) * (t - 1), 1 + 273/16 * t]

theorem det_MS (t : ℝ) :
    (MS t).det = -14469/1024 * t^2 + 20475/512 * t - 13765/1024 := by
  have hs : Real.sqrt (53/16 * (273/16)) ^ 2 = 53/16 * (273/16) := Real.sq_sqrt (by norm_num)
  have e : ∀ x : ℝ, 1/2 * x * (t - 1) * (1/2 * x * (t - 1)) = 1/4 * x ^ 2 * (t - 1) ^ 2 := fun x => by ring
  rw [MS, Matrix.det_fin_two_of, e, hs]
  ring

/-- No G12o gauge certifies the obstruction: whenever `M_L(t) ⪰ 0`, `det M_S(t) < 0`. -/
theorem det_MS_neg (t : ℝ) (hL : 0 ≤ dL t) : (MS t).det < 0 := by
  rw [det_MS]
  have ht : t ≤ 23/91 := by unfold dL at hL; linarith
  have h1 : 0 ≤ 23/91 - t := by linarith
  have h2 : 0 ≤ 20475/512 - 14469/1024 * (t + 23/91) := by nlinarith
  nlinarith [mul_nonneg h1 h2]

theorem MS_not_posDef (t : ℝ) (hL : 0 ≤ dL t) : ¬ (MS t).PosDef := fun h =>
  absurd h.det_pos (not_lt.mpr (det_MS_neg t hL).le)

end X1.Obstruction11A
