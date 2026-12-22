/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Statement
public import InvariantSubset.Statement

@[expose] public section

/-!
# Proofs of `Challenge.lean` from `InvariantSubset.Statement`
-/

open MeasureTheory Set

namespace Solution

open Statement

-- Avoid picking InvariantSubset.fact_one_le_ofReal (from LpGrid) over Statement.fact_one_le_ofReal
-- in theorem signatures checked by Comparator against Challenge.lean.
attribute [-instance] InvariantSubset.fact_one_le_ofReal

theorem main_Lp (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] (ε : ℝ) :
    MainLp 𝕜 p ε :=
  fun hε => InvariantSubset.InvariantSubset_Lp 𝕜 p ε hε

theorem complex_Lp (p : ℝ) [Fact (1 < p)] (ε : ℝ) :
    ComplexLp p ε :=
  fun hε => InvariantSubset.InvariantSubset_ComplexLp p ε hε

theorem real_Lp (p : ℝ) [Fact (1 < p)] (ε : ℝ) :
    RealLp p ε :=
  fun hε => InvariantSubset.InvariantSubset_RealLp p ε hε

private def rowSet (n : ℕ) : Set (ℕ × ℝ) :=
  {n} ×ˢ Ico (0 : ℝ) 1

private theorem rowSet_measurable (n : ℕ) : MeasurableSet (rowSet n) :=
  (MeasurableSet.singleton n).prod measurableSet_Ico

private theorem rowSet_measure (n : ℕ) : μΩ (rowSet n) = 1 := by
  rw [μΩ, rowSet, Measure.prod_prod, Measure.count_singleton, one_mul,
    Measure.restrict_apply measurableSet_Ico, inter_self, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one]

private theorem rowSet_measure_ne_top (n : ℕ) : μΩ (rowSet n) ≠ ⊤ := by
  rw [rowSet_measure n]
  exact ENNReal.one_ne_top

private noncomputable def rowInd (𝕜 : Type) [RCLike 𝕜] (p : ℝ) (n : ℕ) : LpSpace p 𝕜 :=
  indicatorConstLp (ENNReal.ofReal p) (rowSet_measurable n) (rowSet_measure_ne_top n) (1 : 𝕜)

private theorem rowInd_ne_zero (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [hp : Fact (1 < p)] (n : ℕ) :
    rowInd 𝕜 p n ≠ 0 := by
  intro h
  have hp_pos : (0 : ℝ) < p := by linarith [hp.out]
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_neT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hnorm : ‖rowInd 𝕜 p n‖ = 1 := by
    rw [rowInd, norm_indicatorConstLp hp_ne0 hp_neT, norm_one, one_mul,
      Measure.real_def, rowSet_measure n, ENNReal.toReal_one, Real.one_rpow]
  rw [h, norm_zero] at hnorm
  norm_num at hnorm

private theorem rowInd_linearIndependent (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] :
    LinearIndependent 𝕜 (rowInd 𝕜 p) := by
  have hsum_ae : ∀ (s : Finset ℕ) (c : ℕ → 𝕜),
      (fun ω => (∑ i ∈ s, c i • rowInd 𝕜 p i : LpSpace p 𝕜) ω) =ᵐ[μΩ]
        fun ω => ∑ i ∈ s, (rowSet i).indicator (fun _ => c i) ω := by
    intro s c
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ] with ω hω
      simpa using hω
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • rowInd 𝕜 p a) (∑ i ∈ s, c i • rowInd 𝕜 p i),
        Lp.coeFn_smul (c a) (rowInd 𝕜 p a),
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := rowSet_measurable a)
          (hμs := rowSet_measure_ne_top a) (c := (1 : 𝕜)),
        ih] with ω hadd hsmul hind hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, rowInd, hind, hih, Finset.sum_insert ha,
        smul_eq_mul]
      by_cases hω : ω ∈ rowSet a <;> simp [hω]
  rw [linearIndependent_iff']
  intro s c h0 i₀ hi₀
  by_contra hc
  have hsub : rowSet i₀ ⊆
      {ω | ¬ (∑ i ∈ s, c i • rowInd 𝕜 p i : LpSpace p 𝕜) ω = 0} ∪
      {ω | ¬ (∑ i ∈ s, c i • rowInd 𝕜 p i : LpSpace p 𝕜) ω =
        ∑ i ∈ s, (rowSet i).indicator (fun _ => c i) ω} := by
    intro ω hω
    by_cases h1 : (∑ i ∈ s, c i • rowInd 𝕜 p i : LpSpace p 𝕜) ω = 0
    · right
      intro h2
      rw [h1] at h2
      have hsum_val : ∑ i ∈ s, (rowSet i).indicator (fun _ => c i) ω = c i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp [hω]
        · intro j _ hji
          have hnot : ω ∉ rowSet j := fun hj => hji (hj.1.symm.trans hω.1)
          simp [hnot]
        · intro h; exact (h hi₀).elim
      exact hc (h2.trans hsum_val).symm
    · exact Or.inl h1
  have hnull1 : μΩ {ω | ¬ (∑ i ∈ s, c i • rowInd 𝕜 p i : LpSpace p 𝕜) ω = 0} = 0 := by
    rw [← ae_iff, h0]
    exact Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ
  have hnull2 : μΩ {ω | ¬ (∑ i ∈ s, c i • rowInd 𝕜 p i : LpSpace p 𝕜) ω =
      ∑ i ∈ s, (rowSet i).indicator (fun _ => c i) ω} = 0 :=
    ae_iff.mp (hsum_ae s c)
  have hzero : μΩ (rowSet i₀) = 0 :=
    measure_mono_null hsub (measure_union_null hnull1 hnull2)
  rw [rowSet_measure i₀] at hzero
  exact one_ne_zero hzero

theorem LpSpace_not_finiteDimensional (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] :
    ¬ FiniteDimensional 𝕜 (LpSpace p 𝕜) := by
  intro hfin
  have hli := (rowInd_linearIndependent 𝕜 p).comp
    (Fin.val : Fin (Module.finrank 𝕜 (LpSpace p 𝕜) + 1) → ℕ) Fin.val_injective
  have hcard := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

theorem id_has_nontrivial_closed_invariant_subset (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] :
    ¬ (∀ F : Set (LpSpace p 𝕜), IsClosed F → F.Nonempty →
      (∀ x ∈ F, (ContinuousLinearMap.id 𝕜 (LpSpace p 𝕜)) x ∈ F) → F = {0} ∨ F = Set.univ) := by
  intro hall
  rcases hall {rowInd 𝕜 p 0} isClosed_singleton (Set.singleton_nonempty _) (fun _ hx => hx) with
    h0 | huniv
  · have hmem : rowInd 𝕜 p 0 ∈ ({0} : Set (LpSpace p 𝕜)) := by rw [← h0]; exact rfl
    exact rowInd_ne_zero 𝕜 p 0 hmem
  · have hmem : (0 : LpSpace p 𝕜) ∈ ({rowInd 𝕜 p 0} : Set (LpSpace p 𝕜)) := by
      rw [huniv]; trivial
    exact rowInd_ne_zero 𝕜 p 0 hmem.symm

end Solution
