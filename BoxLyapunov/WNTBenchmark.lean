/-
# BoxLyapunov.WNTBenchmark

**Formal Lyapunov certificate for the Weighted Near-Triangular (WNT) family
at parameter κ = 0.6103.**

Certificate data (all exact rationals):
  ξ = (0, 0)                     — fixed point
  r = (1, 1/20)                  — box half-widths = Lyapunov weight
  M = [[9603/10000, 6238/10000], — entrywise Jacobian bound
       [1/25,       1795/10000]]
  η = 99149/100000               — contraction rate (< 1)

Theorem: Any C¹ map F on the box [-1,1] × [-1/20, 1/20] with F(0) = 0
and |∂Fᵢ/∂xⱼ| ≤ Mᵢⱼ satisfies V_r(F(x)) ≤ 0.99149 · V_r(x).

The box [-1,1] × [-1/20, 1/20] is contained in the larger box
[-1,1] × [-0.5, 0.5] on which the WNT Jacobian bounds were computed,
so M is a valid upper bound.

Copyright 2026 Guilherme Silveira. Apache 2.0 license.
-/

import BoxLyapunov.TheoremA
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

open Set Finset

/-! ## Certificate data -/

/-- WNT entrywise Jacobian bound matrix.
    - M₀₀ = 9603/10000 (= α + κ = 0.35 + 0.6103, exact)
    - M₀₁ = 6238/10000 (upper bound on sup |∂F₁/∂x₂|)
    - M₁₀ = 1/25       (= γ = 0.04, exact)
    - M₁₁ = 1795/10000 (upper bound on sup |∂F₂/∂x₂|) -/
noncomputable def M_wnt (i j : Fin 2) : ℝ :=
  if i.val = 0 then
    if j.val = 0 then 9603 / 10000 else 6238 / 10000
  else
    if j.val = 0 then 1 / 25 else 1795 / 10000

/-- WNT fixed point: origin. -/
def ξ_wnt : Fin 2 → ℝ := fun _ => 0

/-- WNT box half-widths and Lyapunov weight: (1, 1/20).
    The box is [-1, 1] × [-1/20, 1/20]. -/
noncomputable def r_wnt (i : Fin 2) : ℝ :=
  if i.val = 0 then 1 else 1 / 20

/-- WNT contraction rate. -/
noncomputable def η_wnt : ℝ := 99149 / 100000

/-! ## Simp lemmas for concrete evaluation -/

@[simp] theorem M_wnt_00 : M_wnt 0 0 = 9603 / 10000 := by simp [M_wnt]
@[simp] theorem M_wnt_01 : M_wnt 0 1 = 6238 / 10000 := by simp [M_wnt]
@[simp] theorem M_wnt_10 : M_wnt 1 0 = 1 / 25 := by simp [M_wnt]
@[simp] theorem M_wnt_11 : M_wnt 1 1 = 1795 / 10000 := by simp [M_wnt]
@[simp] theorem r_wnt_0 : r_wnt 0 = 1 := by simp [r_wnt]
@[simp] theorem r_wnt_1 : r_wnt 1 = 1 / 20 := by simp [r_wnt]

/-! ## Verification of certificate conditions -/

/-- All box half-widths are positive. -/
theorem r_wnt_pos : ∀ i : Fin 2, 0 < r_wnt i := by
  intro i; fin_cases i <;> simp [r_wnt]

/-- All Jacobian bound entries are non-negative. -/
theorem M_wnt_nonneg : ∀ i j : Fin 2, 0 ≤ M_wnt i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [M_wnt] <;> norm_num

/-- Contraction rate is non-negative. -/
theorem η_wnt_nonneg : 0 ≤ η_wnt := by unfold η_wnt; norm_num

/-- Contraction rate is strictly less than 1. -/
theorem η_wnt_lt_one : η_wnt < 1 := by unfold η_wnt; norm_num

/-- Row-sum condition: ∑_j M_ij r_j ≤ η r_i for all i.
    Row 0: 9603/10000 · 1 + 6238/10000 · 1/20 = 99149/100000 (equality).
    Row 1: 1/25 · 1 + 1795/10000 · 1/20 = 9795/200000 ≤ 99149/2000000. -/
theorem wnt_row_sum : ∀ i : Fin 2,
    ∑ j : Fin 2, M_wnt i j * r_wnt j ≤ η_wnt * r_wnt i := by
  intro i
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [M_wnt, r_wnt, η_wnt] <;> norm_num

/-! ## Main certificate theorems -/

/-- **WNT Lyapunov certificate.** For any C¹ map F on the box [-1,1] × [-1/20, 1/20]
    with fixed point at the origin and entrywise Jacobian bounds ≤ M_wnt,
    the weighted ℓ_∞ norm contracts: V_r(F(x)) ≤ 0.99149 · V_r(x).

    This instantiates Theorem A with the WNT certificate data. -/
theorem wnt_lyapunov_certificate
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hFcomp : ∀ i : Fin 2, DifferentiableOn ℝ (fun x => F x i) (myBox ξ_wnt r_wnt))
    (hFix : F ξ_wnt = ξ_wnt)
    (hJac : ∀ i j : Fin 2, ∀ x ∈ myBox ξ_wnt r_wnt,
          |fderivWithin ℝ (fun y => F y i) (myBox ξ_wnt r_wnt) x (Pi.single j 1)|
            ≤ M_wnt i j)
    (x : Fin 2 → ℝ) (hx : x ∈ myBox ξ_wnt r_wnt) :
    weightedLinfNorm ξ_wnt r_wnt (F x) ≤ η_wnt * weightedLinfNorm ξ_wnt r_wnt x :=
  box_lyapunov_certificate F ξ_wnt r_wnt r_wnt_pos hFcomp hFix M_wnt hJac M_wnt_nonneg
    η_wnt wnt_row_sum x hx

/-- **WNT forward invariance.** The box [-1,1] × [-1/20, 1/20] is forward-invariant
    under any C¹ map satisfying the WNT Jacobian bounds. -/
theorem wnt_box_forward_invariant
    (F : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hFcomp : ∀ i : Fin 2, DifferentiableOn ℝ (fun x => F x i) (myBox ξ_wnt r_wnt))
    (hFix : F ξ_wnt = ξ_wnt)
    (hJac : ∀ i j : Fin 2, ∀ x ∈ myBox ξ_wnt r_wnt,
          |fderivWithin ℝ (fun y => F y i) (myBox ξ_wnt r_wnt) x (Pi.single j 1)|
            ≤ M_wnt i j)
    (x : Fin 2 → ℝ) (hx : x ∈ myBox ξ_wnt r_wnt) :
    F x ∈ myBox ξ_wnt r_wnt :=
  myBox_forward_invariant F ξ_wnt r_wnt r_wnt_pos hFcomp hFix M_wnt hJac M_wnt_nonneg
    η_wnt η_wnt_nonneg η_wnt_lt_one wnt_row_sum x hx

/-!
## Note on optimality

The weight r = (1, 1/20) is a rational approximation to the Perron eigenvector
of M_wnt (whose exact ratio r₂/r₁ ≈ 0.04929 is irrational). With the exact
Perron vector, Theorem C (collatz_wielandt_lower) would give optimality.
With our rational approximation, η = 99149/100000 is within 0.06% of the
optimal rate ρ(M) ≈ 0.99105.
-/
