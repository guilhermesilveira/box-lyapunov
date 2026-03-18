/-
# BoxLyapunov.TheoremA

**Theorem A: Box Lyapunov Certificate via MVT**

For F: ℝⁿ → ℝⁿ (C¹ on a convex box B centered at fixed point ξ), with entrywise
Jacobian bound M and row-sum condition ∑_j M i j * r j ≤ η r_i with η < 1,
the weighted ℓ_∞ norm V_r is a Lyapunov function: V_r(F(x)) ≤ η * V_r(x).

Proof uses domain_mvt from Mathlib (Lagrange MVT for scalar-valued functions on convex sets).

Copyright 2026 Guilherme Silveira. Apache 2.0 license.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.GroupWithZero.Unbundled.Basic
import Mathlib.LinearAlgebra.Pi
import BoxLyapunov.WeightedLinfNorm

open Set Finset

/-! ## Box definition -/

def myBox {n : ℕ} (ξ r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Set.Icc (ξ i - r i) (ξ i + r i))

theorem mem_myBox_iff {n : ℕ} (ξ r x : Fin n → ℝ) :
    x ∈ myBox ξ r ↔ ∀ i, |x i - ξ i| ≤ r i := by
  simp only [myBox, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc, abs_le]
  constructor
  · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩
  · intro h i; exact ⟨by linarith [(h i).1], by linarith [(h i).2]⟩

theorem myBox_convex {n : ℕ} (ξ r : Fin n → ℝ) : Convex ℝ (myBox ξ r) :=
  convex_pi (fun _ _ => convex_Icc _ _)

theorem self_mem_myBox {n : ℕ} (ξ r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) : ξ ∈ myBox ξ r := by
  rw [mem_myBox_iff]; intro i; simp [hr i]

theorem segment_subset_myBox {n : ℕ} (ξ r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (x : Fin n → ℝ) (hx : x ∈ myBox ξ r) : segment ℝ ξ x ⊆ myBox ξ r :=
  (myBox_convex ξ r).segment_subset (self_mem_myBox ξ r hr) hx

/-! ## Coordinate linear functional bound -/

theorem coord_bound_clm {n : ℕ} [DecidableEq (Fin n)]
    (L : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    |L v| ≤ ∑ j : Fin n, |L (Pi.single j 1)| * |v j| := by
  have hLv : L v = ∑ j : Fin n, v j * L (Pi.single j 1) := by
    -- Decompose v = ∑ j, Pi.single j (v j) then apply linearity
    have hv : v = ∑ j : Fin n, Pi.single j (v j) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply, Finset.mem_univ]
    conv_lhs => rw [hv, map_sum]
    congr 1; ext j
    have hpis : Pi.single j (v j) = v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
      funext k
      simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hpis, map_smul, smul_eq_mul]
  rw [hLv]
  calc |∑ j : Fin n, v j * L (Pi.single j 1)|
      ≤ ∑ j : Fin n, |v j * L (Pi.single j 1)| := abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |L (Pi.single j 1)| * |v j| := by
        congr 1; ext j; rw [abs_mul, mul_comm]

/-! ## Theorem A -/

theorem box_lyapunov_certificate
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
    (η : ℝ)
    (hη_row : ∀ i : Fin n, ∑ j : Fin n, M i j * r j ≤ η * r i)
    (x : Fin n → ℝ) (hx : x ∈ myBox ξ r) :
    weightedLinfNorm ξ r (F x) ≤ η * weightedLinfNorm ξ r x := by
  apply Finset.sup'_le
  intro i _
  -- Goal: |F x i - ξ i| / r i ≤ η * V_r(x)
  -- We prove |F x i - ξ i| ≤ η * r i * V_r(x) then divide by r i
  have hrpos := hr i
  have hkey : |F x i - ξ i| ≤ η * r i * weightedLinfNorm ξ r x := by
    -- Apply domain_mvt
    obtain ⟨z, hz_seg, hz_eq⟩ := domain_mvt
      (f := fun y => F y i)
      (f' := fun y => fderivWithin ℝ (fun w => F w i) (myBox ξ r) y)
      (s := myBox ξ r) (x := ξ) (y := x)
      (hf := fun y hy => (hFcomp i y hy).hasFDerivWithinAt)
      (hs := myBox_convex ξ r)
      (xs := self_mem_myBox ξ r (fun i => le_of_lt (hr i)))
      (ys := hx)
    rw [show F ξ i = ξ i from congr_fun hFix i] at hz_eq
    have hz_box : z ∈ myBox ξ r :=
      segment_subset_myBox ξ r (fun i => le_of_lt (hr i)) x hx hz_seg
    rw [show |F x i - ξ i| = |fderivWithin ℝ (fun w => F w i) (myBox ξ r) z (x - ξ)|
            from congrArg abs hz_eq]
    calc |fderivWithin ℝ (fun w => F w i) (myBox ξ r) z (x - ξ)|
        ≤ ∑ j : Fin n,
            |fderivWithin ℝ (fun w => F w i) (myBox ξ r) z (Pi.single j 1)| * |(x - ξ) j| :=
            coord_bound_clm _ _
      _ ≤ ∑ j : Fin n, M i j * |(x - ξ) j| :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hM i j z hz_box) (abs_nonneg _)
      _ ≤ ∑ j : Fin n, M i j * (r j * weightedLinfNorm ξ r x) := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul_of_nonneg_left _ (hM_nonneg i j)
            simp only [Pi.sub_apply]
            exact weightedLinfNorm_component_le ξ r hr x j
      _ = (∑ j : Fin n, M i j * r j) * weightedLinfNorm ξ r x := by
            simp [Finset.sum_mul, mul_assoc]
      _ ≤ (η * r i) * weightedLinfNorm ξ r x :=
            mul_le_mul_of_nonneg_right (hη_row i) (weightedLinfNorm_nonneg ξ r hr x)
      _ = η * r i * weightedLinfNorm ξ r x := by ring
  -- Divide by r i to get the / r i form
  calc |F x i - ξ i| / r i
      ≤ (η * r i * weightedLinfNorm ξ r x) / r i :=
          div_le_div_of_nonneg_right hkey (le_of_lt hrpos)
    _ = η * weightedLinfNorm ξ r x := by field_simp

/-- **Corollary: Forward invariance.** -/
theorem myBox_forward_invariant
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
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hη_row : ∀ i : Fin n, ∑ j : Fin n, M i j * r j ≤ η * r i)
    (x : Fin n → ℝ) (hx : x ∈ myBox ξ r) :
    F x ∈ myBox ξ r := by
  rw [mem_myBox_iff]
  intro i
  have hVr := box_lyapunov_certificate F ξ r hr hFcomp hFix M hM hM_nonneg η hη_row x hx
  have hVx1 := weightedLinfNorm_le_one_of_bdd ξ r hr x ((mem_myBox_iff ξ r x).mp hx)
  have hVFx : weightedLinfNorm ξ r (F x) ≤ η :=
    calc weightedLinfNorm ξ r (F x) ≤ η * weightedLinfNorm ξ r x := hVr
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left hVx1 hη0
      _ = η := mul_one _
  have hcomp : |F x i - ξ i| / r i ≤ η :=
    le_trans (Finset.le_sup' (fun k => |F x k - ξ k| / r k) (Finset.mem_univ i)) hVFx
  have h1 : |F x i - ξ i| ≤ η * r i := by
    have := mul_le_mul_of_nonneg_right hcomp (le_of_lt (hr i))
    rwa [div_mul_cancel₀ _ (ne_of_gt (hr i))] at this
  linarith [mul_le_of_le_one_left (le_of_lt (hr i)) (le_of_lt hη1)]

