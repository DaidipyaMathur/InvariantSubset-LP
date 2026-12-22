/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.LpEmbedding

@[expose] public section

/-!
# Invariant Subset Problem on Reflexive `L^p(ℕ × [0, 1), 𝕜)` Spaces

Top-level public theorems for every `1 < p < ∞`, `𝕜 ∈ {ℝ, ℂ}` (parameterized via `[RCLike 𝕜]`),
and `ε > 0`: existence of a bounded linear operator `T` on `L^p(ℕ × [0, 1), μΩ; 𝕜)` with
`‖T‖ < 1 + ε` such that every non-zero vector is hypercyclic for both `T` and `dualOp T`,
and consequently the only closed non-empty invariant subsets of `T` and `dualOp T` are
`{0}` and `Set.univ`.
-/

open MeasureTheory Set

noncomputable section

namespace InvariantSubset

private theorem closed_invariant_subset_eq_bot_or_univ
    {𝕜 : Type} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E)
    (hhc : ∀ x : E, x ≠ 0 → DenseRange (fun k : ℕ => (T ^ k) x))
    (F : Set E) (hF : IsClosed F) (hne : F.Nonempty) (hinv : ∀ x ∈ F, T x ∈ F) :
    F = {0} ∨ F = Set.univ := by
  by_cases h0 : F = {0}
  · exact Or.inl h0
  · right
    obtain ⟨x, hxF, hxne⟩ : ∃ x ∈ F, x ≠ 0 := by
      by_contra h
      push Not at h
      apply h0
      ext y
      simp only [Set.mem_singleton_iff]
      constructor
      · exact h y
      · rintro rfl
        obtain ⟨z, hz⟩ := hne
        rwa [h z hz] at hz
    have horbit : Set.range (fun k : ℕ => (T ^ k) x) ⊆ F := by
      rintro _ ⟨k, rfl⟩
      induction k with
      | zero => simpa using hxF
      | succ k ih =>
          dsimp only
          rw [pow_succ']
          exact hinv _ ih
    have hcl := closure_mono horbit
    rw [hF.closure_eq, (hhc x hxne).closure_eq] at hcl
    exact Set.eq_univ_of_univ_subset hcl

/-- **Main Theorem**: For every `1 < p < ∞`, `𝕜` with `[RCLike 𝕜]`, and `ε > 0`, there exists a
bounded linear operator `T` on `L^p(ℕ × [0, 1), μΩ; 𝕜)` with `‖T‖ < 1 + ε` such that every
non-zero vector is hypercyclic for both `T` and `dualOp T`, and the only closed non-empty
invariant subsets of `T` and `dualOp T` are `{0}` and `Set.univ`. -/
theorem InvariantSubset_Lp (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [hp : Fact (1 < p)]
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : LpSpace p 𝕜 →L[𝕜] LpSpace p 𝕜,
      ‖T‖ < 1 + ε ∧
      (∀ x : LpSpace p 𝕜, x ≠ 0 → DenseRange (fun k : ℕ => (T ^ k) x)) ∧
      (∀ ζ : StrongDual 𝕜 (LpSpace p 𝕜), ζ ≠ 0 →
        DenseRange (fun k : ℕ => (dualOp T ^ k) ζ)) ∧
      (∀ F : Set (LpSpace p 𝕜), IsClosed F → F.Nonempty →
        (∀ x ∈ F, T x ∈ F) → F = {0} ∨ F = Set.univ) ∧
      (∀ F : Set (StrongDual 𝕜 (LpSpace p 𝕜)), IsClosed F → F.Nonempty →
        (∀ ζ ∈ F, dualOp T ζ ∈ F) → F = {0} ∨ F = Set.univ) := by
  let α : ℝ := min 1 (ε / 3)
  have hα0 : 0 < α := lt_min one_pos (by linarith)
  have hα1 : α ≤ 1 := min_le_left _ _
  have hα_lt : 1 + 2 * α < 1 + ε := by
    have : α ≤ ε / 3 := min_le_right _ _
    linarith
  let q : ℝ := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp.out
  let Tw := buildTower p 𝕜 hα0 hα1
  obtain ⟨J, R, hJ⟩ := exists_embed Tw hpq
  obtain ⟨T, hT⟩ := Tw.exists_limit hα0 J R hJ
  have hrefl : ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 (LpSpace p 𝕜)),
      ∃ x : LpSpace p 𝕜, ∀ ζ : StrongDual 𝕜 (LpSpace p 𝕜), Φ ζ = ζ x :=
    lpSpace_reflexive hpq
  have ⟨hhc, hhc_dual⟩ := Tw.universal_hypercyclic hα0 hα1 J R hJ T hT hrefl
  exact ⟨T, hT.norm_le.trans_lt hα_lt, hhc, hhc_dual,
    closed_invariant_subset_eq_bot_or_univ T hhc,
    closed_invariant_subset_eq_bot_or_univ (dualOp T) hhc_dual⟩

/-- Specialization of `InvariantSubset_Lp` to complex `L^p(ℕ × [0, 1), ℂ)`. -/
theorem InvariantSubset_ComplexLp (p : ℝ) [Fact (1 < p)] (ε : ℝ) (hε : 0 < ε) :
    ∃ T : LpSpace p ℂ →L[ℂ] LpSpace p ℂ,
      ‖T‖ < 1 + ε ∧
      (∀ x : LpSpace p ℂ, x ≠ 0 → DenseRange (fun k : ℕ => (T ^ k) x)) ∧
      (∀ ζ : StrongDual ℂ (LpSpace p ℂ), ζ ≠ 0 →
        DenseRange (fun k : ℕ => (dualOp T ^ k) ζ)) ∧
      (∀ F : Set (LpSpace p ℂ), IsClosed F → F.Nonempty →
        (∀ x ∈ F, T x ∈ F) → F = {0} ∨ F = Set.univ) ∧
      (∀ F : Set (StrongDual ℂ (LpSpace p ℂ)), IsClosed F → F.Nonempty →
        (∀ ζ ∈ F, dualOp T ζ ∈ F) → F = {0} ∨ F = Set.univ) :=
  InvariantSubset_Lp ℂ p ε hε

/-- Specialization of `InvariantSubset_Lp` to real `L^p(ℕ × [0, 1), ℝ)`. -/
theorem InvariantSubset_RealLp (p : ℝ) [Fact (1 < p)] (ε : ℝ) (hε : 0 < ε) :
    ∃ T : LpSpace p ℝ →L[ℝ] LpSpace p ℝ,
      ‖T‖ < 1 + ε ∧
      (∀ x : LpSpace p ℝ, x ≠ 0 → DenseRange (fun k : ℕ => (T ^ k) x)) ∧
      (∀ ζ : StrongDual ℝ (LpSpace p ℝ), ζ ≠ 0 →
        DenseRange (fun k : ℕ => (dualOp T ^ k) ζ)) ∧
      (∀ F : Set (LpSpace p ℝ), IsClosed F → F.Nonempty →
        (∀ x ∈ F, T x ∈ F) → F = {0} ∨ F = Set.univ) ∧
      (∀ F : Set (StrongDual ℝ (LpSpace p ℝ)), IsClosed F → F.Nonempty →
        (∀ ζ ∈ F, dualOp T ζ ∈ F) → F = {0} ∨ F = Set.univ) :=
  InvariantSubset_Lp ℝ p ε hε

end InvariantSubset
