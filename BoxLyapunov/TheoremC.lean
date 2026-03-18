/-
# BoxLyapunov.TheoremC

**Theorem C: Perron-Optimal Lyapunov Certificate**

For a non-negative matrix M with Perron eigenvector r* (i.e., M r* = ρ r*),
the weighted ℓ_∞ contraction rate η^B(r*) = ρ is optimal: no positive weight
vector s can achieve a strictly better (smaller) rate.

The proof uses an elementary min-ratio argument (Collatz-Wielandt lower bound),
requiring no Perron-Frobenius theory from Mathlib.

Copyright 2026 Guilherme Silveira. Apache 2.0 license.
-/

import BoxLyapunov.TheoremA

open Set Finset

/-! ## Collatz-Wielandt Lower Bound

The key optimality result: for any non-negative matrix M with eigenpair (ρ, r),
every positive weight vector s satisfies max_i (Ms)_i / s_i ≥ ρ.

Proof: let w_i = s_i / r_i and i* = argmin w. Then
  (Ms)_{i*} = ∑_j M_{i*,j} r_j w_j ≥ w_{i*} ∑_j M_{i*,j} r_j = ρ s_{i*}.
-/

/-- Auxiliary: weighted sum with w_j ≥ w_min and a_j ≥ 0 gives ∑ a_j w_j ≥ w_min ∑ a_j. -/
private theorem weighted_sum_ge_min_weight {n : ℕ}
    (a w : Fin n → ℝ) (w_min : ℝ)
    (ha : ∀ j, 0 ≤ a j)
    (hw : ∀ j, w_min ≤ w j) :
    w_min * ∑ j : Fin n, a j ≤ ∑ j : Fin n, a j * w j := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  calc w_min * a j = a j * w_min := by ring
    _ ≤ a j * w j := mul_le_mul_of_nonneg_left (hw j) (ha j)

/-- **Collatz-Wielandt lower bound.** If M ≥ 0, r > 0 with M r = ρ r, then
    for ANY vector s (not necessarily positive), there exists an index i such that
    ρ * s i ≤ (M s)_i = ∑ j, M i j * s j.

    In particular, for s > 0 this means max_i (Ms)_i / s_i ≥ ρ,
    showing the Perron weight r achieves the optimal contraction rate.

    Note: positivity of s is NOT required — the min-ratio argument works for all s. -/
theorem collatz_wielandt_lower
    {n : ℕ} [hn : NeZero n]
    (M : Fin n → Fin n → ℝ)
    (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (ρ : ℝ)
    (hMr : ∀ i, ∑ j : Fin n, M i j * r j = ρ * r i)
    (s : Fin n → ℝ) :
    ∃ i : Fin n, ρ * s i ≤ ∑ j : Fin n, M i j * s j := by
  -- Define w_i = s_i / r_i
  set w : Fin n → ℝ := fun i => s i / r i with hw_def
  -- Find i* = argmin w (using Finset.exists_min_image on Finset.univ)
  have hfin : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
  obtain ⟨i_star, _, hi_star_min⟩ := Finset.exists_min_image Finset.univ w hfin
  -- w_{i*} = min_i w_i, so w_j ≥ w_{i*} for all j
  have hw_ge : ∀ j, w i_star ≤ w j := fun j => hi_star_min j (Finset.mem_univ j)
  -- Rewrite s_j = r_j * w_j
  have hs_rw : ∀ j, s j = r j * w j := by
    intro j; simp only [hw_def]; rw [mul_div_cancel₀ (s j) (ne_of_gt (hr j))]
  -- Goal: ρ * s_{i*} ≤ ∑_j M_{i*,j} * s_j
  use i_star
  -- Rewrite s_j = r_j * w_j in the sum
  have hsum_rw : ∑ j : Fin n, M i_star j * s j =
      ∑ j : Fin n, M i_star j * r j * w j := by
    congr 1; ext j; rw [hs_rw j]; ring
  rw [hsum_rw]
  -- Now: ∑_j M_{i*,j} r_j w_j ≥ w_{i*} ∑_j M_{i*,j} r_j = w_{i*} ρ r_{i*} = ρ s_{i*}
  calc ρ * s i_star
      = ρ * (r i_star * w i_star) := by rw [hs_rw i_star]
    _ = w i_star * (ρ * r i_star) := by ring
    _ = w i_star * ∑ j : Fin n, M i_star j * r j := by rw [hMr i_star]
    _ ≤ ∑ j : Fin n, M i_star j * r j * w j := by
        apply weighted_sum_ge_min_weight (fun j => M i_star j * r j) w (w i_star)
        · intro j; exact mul_nonneg (hM_nonneg i_star j) (le_of_lt (hr j))
        · exact hw_ge

/-! ## Perron Lyapunov Certificate

Direct combination: eigenvalue equation gives the row-sum condition,
then Theorem A gives the Lyapunov bound V_r(F(x)) ≤ ρ * V_r(x).
-/

/-- **Perron Lyapunov certificate.** If M r = ρ r with r > 0 and
    |∂F_i/∂x_j| ≤ M_ij on the box, then V_r(F(x)) ≤ ρ * V_r(x). -/
theorem perron_lyapunov_certificate
    {n : ℕ} [hn : NeZero n] [DecidableEq (Fin n)]
    (F : (Fin n → ℝ) → (Fin n → ℝ))
    (ξ r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hFcomp : ∀ i : Fin n, DifferentiableOn ℝ (fun x => F x i) (myBox ξ r))
    (hFix : F ξ = ξ)
    (M : Fin n → Fin n → ℝ)
    (hM : ∀ i j : Fin n, ∀ x ∈ myBox ξ r,
          |fderivWithin ℝ (fun y => F y i) (myBox ξ r) x (Pi.single j 1)| ≤ M i j)
    (hM_nonneg : ∀ i j : Fin n, 0 ≤ M i j)
    (ρ : ℝ)
    (hMr : ∀ i, ∑ j : Fin n, M i j * r j = ρ * r i)
    (x : Fin n → ℝ) (hx : x ∈ myBox ξ r) :
    weightedLinfNorm ξ r (F x) ≤ ρ * weightedLinfNorm ξ r x :=
  box_lyapunov_certificate F ξ r hr hFcomp hFix M hM hM_nonneg ρ
    (fun i => le_of_eq (hMr i)) x hx

/-- **Theorem C: Optimality of the Perron weight.** The contraction rate ρ achieved
    by the Perron weight r is optimal: for any other positive weight s, there exists
    a component where the expansion rate is at least ρ.

    More precisely: for any s > 0, ∃ i, ρ * s_i ≤ ∑_j M_ij * s_j,
    meaning max_i (Ms)_i / s_i ≥ ρ, so no weight can achieve a rate better than ρ.

    Combined with `perron_lyapunov_certificate` (which achieves exactly ρ),
    this shows the Perron weight is optimal. -/
theorem perron_weight_optimal
    {n : ℕ} [hn : NeZero n]
    (M : Fin n → Fin n → ℝ)
    (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (ρ : ℝ)
    (hMr : ∀ i, ∑ j : Fin n, M i j * r j = ρ * r i)
    (s : Fin n → ℝ) :
    ∃ i : Fin n, ρ * s i ≤ ∑ j : Fin n, M i j * s j :=
  collatz_wielandt_lower M r hr hM_nonneg ρ hMr s

