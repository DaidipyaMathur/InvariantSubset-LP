/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

@[expose] public section

/-!
# Invariant Subset Problem on Reflexive `L^p(ℕ × [0, 1), 𝕜)` Spaces (Challenge)

What is claimed: the definitions of `Statement.lean` and the theorems of `Solution.lean`,
with `sorry` in place of their proofs, for standalone checking and Comparator.
This file imports `Mathlib` alone. Nothing imports this file.
-/

open MeasureTheory Set

namespace Statement

/-- The product measure `count × (volume.restrict [0, 1))` on `ℕ × ℝ`. -/
noncomputable abbrev μΩ : Measure (ℕ × ℝ) :=
  Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))

/-- Derive `1 ≤ ENNReal.ofReal p` from `1 < p` (mirrors `InvariantSubset.fact_one_le_ofReal`). -/
instance fact_one_le_ofReal {p : ℝ} [hp : Fact (1 < p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.out.le⟩

/-- The concrete reflexive Banach space `L^p(ℕ × [0, 1), 𝕜)`. -/
abbrev LpSpace (p : ℝ) (𝕜 : Type) [RCLike 𝕜] : Type :=
  Lp 𝕜 (ENNReal.ofReal p) μΩ

/-- Banach-space transpose `T^* : X^* →L[𝕜] X^*`, `(dualOp L ζ) x = ζ (L x)`. -/
noncomputable def dualOp {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (L : X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X X 𝕜).flip L

/-- Main statement over any `[RCLike 𝕜]` (`ℝ` or `ℂ`), `1 < p < ∞`, and `ε > 0`:
existence of a bounded linear operator `T` on `L^p(ℕ × [0, 1), μΩ; 𝕜)` with `‖T‖ < 1 + ε`
such that every non-zero vector is hypercyclic for both `T` and `dualOp T`, and the only
closed non-empty invariant subsets of `T` and `dualOp T` are `{0}` and `Set.univ`. -/
def MainLp (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] (ε : ℝ) : Prop :=
  0 < ε →
  ∃ T : LpSpace p 𝕜 →L[𝕜] LpSpace p 𝕜,
    ‖T‖ < 1 + ε ∧
    (∀ x : LpSpace p 𝕜, x ≠ 0 → DenseRange (fun k : ℕ => (T ^ k) x)) ∧
    (∀ ζ : StrongDual 𝕜 (LpSpace p 𝕜), ζ ≠ 0 →
      DenseRange (fun k : ℕ => (dualOp T ^ k) ζ)) ∧
    (∀ F : Set (LpSpace p 𝕜), IsClosed F → F.Nonempty →
      (∀ x ∈ F, T x ∈ F) → F = {0} ∨ F = Set.univ) ∧
    (∀ F : Set (StrongDual 𝕜 (LpSpace p 𝕜)), IsClosed F → F.Nonempty →
      (∀ ζ ∈ F, dualOp T ζ ∈ F) → F = {0} ∨ F = Set.univ)

/-- Specialization of `MainLp` to `ℂ`. -/
def ComplexLp (p : ℝ) [Fact (1 < p)] (ε : ℝ) : Prop := MainLp ℂ p ε

/-- Specialization of `MainLp` to `ℝ`. -/
def RealLp (p : ℝ) [Fact (1 < p)] (ε : ℝ) : Prop := MainLp ℝ p ε

end Statement

namespace Solution

open Statement

theorem main_Lp (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] (ε : ℝ) :
    MainLp 𝕜 p ε := by
  sorry

theorem complex_Lp (p : ℝ) [Fact (1 < p)] (ε : ℝ) :
    ComplexLp p ε := by
  sorry

theorem real_Lp (p : ℝ) [Fact (1 < p)] (ε : ℝ) :
    RealLp p ε := by
  sorry

theorem LpSpace_not_finiteDimensional (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] :
    ¬ FiniteDimensional 𝕜 (LpSpace p 𝕜) := by
  sorry

theorem id_has_nontrivial_closed_invariant_subset (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] :
    ¬ (∀ F : Set (LpSpace p 𝕜), IsClosed F → F.Nonempty →
      (∀ x ∈ F, (ContinuousLinearMap.id 𝕜 (LpSpace p 𝕜)) x ∈ F) → F = {0} ∨ F = Set.univ) := by
  sorry

end Solution
