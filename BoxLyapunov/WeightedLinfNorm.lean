/-
# BoxLyapunov.WeightedLinfNorm

Defines the weighted ℓ_∞ norm V_r : (Fin n → ℝ) → ℝ and proves key properties.

Copyright 2026 Guilherme Silveira. Apache 2.0 license.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Field.Basic

open Finset

variable {n : ℕ} [hn : NeZero n]

-- Nonemptiness witness for Fin n (used by Finset.sup')
private def fin0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩

private lemma fin0_mem : fin0 (n := n) ∈ Finset.univ := Finset.mem_univ _

/-- The weighted ℓ_∞ norm centered at ξ with weights r. V_r(x) = max_i |x_i - ξ_i| / r_i -/
noncomputable def weightedLinfNorm (ξ r : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨fin0, fin0_mem⟩
    (fun i => |x i - ξ i| / r i)

variable (ξ r : Fin n → ℝ)

/-- Component bound: |x_j - ξ_j| ≤ r_j * V_r(x) when r_j > 0. -/
theorem weightedLinfNorm_component_le (hr : ∀ i, 0 < r i)
    (x : Fin n → ℝ) (j : Fin n) :
    |x j - ξ j| ≤ r j * weightedLinfNorm ξ r x := by
  have h : |x j - ξ j| / r j ≤ weightedLinfNorm ξ r x :=
    Finset.le_sup' (fun i => |x i - ξ i| / r i) (Finset.mem_univ j)
  have hrj := (hr j)
  have hpos : 0 < r j := hrj
  nlinarith [mul_le_mul_of_nonneg_right h (le_of_lt hpos),
             div_mul_cancel₀ (|x j - ξ j|) (ne_of_gt hpos)]

/-- V_r is nonneg. -/
theorem weightedLinfNorm_nonneg (hr : ∀ i, 0 < r i)
    (x : Fin n → ℝ) :
    0 ≤ weightedLinfNorm ξ r x := by
  apply le_trans _ (Finset.le_sup' (fun i => |x i - ξ i| / r i) (Finset.mem_univ fin0))
  exact div_nonneg (abs_nonneg _) (le_of_lt (hr _))

/-- V_r(ξ) = 0. -/
@[simp]
theorem weightedLinfNorm_self (hr : ∀ i, 0 < r i) :
    weightedLinfNorm ξ r ξ = 0 := by
  apply le_antisymm _ (weightedLinfNorm_nonneg ξ r hr ξ)
  apply Finset.sup'_le
  intro i _
  simp

/-- V_r(x) ≤ 1 when |x_i - ξ_i| ≤ r_i for all i. -/
theorem weightedLinfNorm_le_one_of_bdd (hr : ∀ i, 0 < r i)
    (x : Fin n → ℝ) (hx : ∀ i, |x i - ξ i| ≤ r i) :
    weightedLinfNorm ξ r x ≤ 1 := by
  apply Finset.sup'_le
  intro i _
  have hpos := hr i
  have hxr := hx i
  rw [show (1 : ℝ) = r i / r i from (div_self (ne_of_gt hpos)).symm]
  apply div_le_div_of_nonneg_right hxr (le_of_lt hpos)

