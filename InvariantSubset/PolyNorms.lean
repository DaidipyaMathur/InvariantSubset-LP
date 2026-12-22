/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib

@[expose] public section

/-!
# Polynomial `ℓ¹` norms and operator evaluation bounds

Generic over `[RCLike 𝕜]`, adapted from `Minimal/Blocks.lean`.
-/

open Polynomial

noncomputable section

namespace InvariantSubset

section PolyNorm

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The `ℓ¹` norm of a polynomial's coefficients: `|p|₁ = ∑ j, ‖p.coeff j‖`. -/
def polyL1Norm (p : 𝕜[X]) : ℝ :=
  ∑ j ∈ p.support, ‖p.coeff j‖

theorem polyL1Norm_nonneg (p : 𝕜[X]) : 0 ≤ polyL1Norm p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem polyL1Norm_eq_sum_of_subset (p : 𝕜[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    polyL1Norm p = ∑ j ∈ s, ‖p.coeff j‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.mp hj, norm_zero]

theorem polyL1Norm_eq_sum_range (p : 𝕜[X]) {n : ℕ} (hn : p.natDegree < n) :
    polyL1Norm p = ∑ j ∈ Finset.range n, ‖p.coeff j‖ := by
  refine polyL1Norm_eq_sum_of_subset p fun j hj => ?_
  rw [Finset.mem_range]
  exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp j hj) hn

@[simp]
theorem polyL1Norm_zero : polyL1Norm (0 : 𝕜[X]) = 0 := by
  simp [polyL1Norm]

@[simp]
theorem polyL1Norm_neg (p : 𝕜[X]) : polyL1Norm (-p) = polyL1Norm p := by
  simp [polyL1Norm, Polynomial.support_neg]

@[simp]
theorem polyL1Norm_C (a : 𝕜) : polyL1Norm (C a) = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [polyL1Norm, Polynomial.support_C ha]

@[simp]
theorem polyL1Norm_one : polyL1Norm (1 : 𝕜[X]) = 1 := by
  simpa [map_one] using polyL1Norm_C (1 : 𝕜)

@[simp]
theorem polyL1Norm_monomial (n : ℕ) (a : 𝕜) : polyL1Norm (monomial n a) = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [polyL1Norm, Polynomial.support_monomial n ha]

@[simp]
theorem polyL1Norm_X_pow (n : ℕ) : polyL1Norm ((X : 𝕜[X]) ^ n) = 1 := by
  rw [← monomial_one_right_eq_X_pow, polyL1Norm_monomial, norm_one]

@[simp]
theorem polyL1Norm_X : polyL1Norm (X : 𝕜[X]) = 1 := by
  simpa using polyL1Norm_X_pow (𝕜 := 𝕜) 1

theorem polyL1Norm_add_le (p q : 𝕜[X]) :
    polyL1Norm (p + q) ≤ polyL1Norm p + polyL1Norm q := by
  rw [polyL1Norm_eq_sum_of_subset (p + q) (s := p.support ∪ q.support) Polynomial.support_add,
    polyL1Norm_eq_sum_of_subset p (s := p.support ∪ q.support) Finset.subset_union_left,
    polyL1Norm_eq_sum_of_subset q (s := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Polynomial.coeff_add]
  exact norm_add_le _ _

theorem polyL1Norm_sub_le (p q : 𝕜[X]) :
    polyL1Norm (p - q) ≤ polyL1Norm p + polyL1Norm q := by
  rw [sub_eq_add_neg]
  exact (polyL1Norm_add_le p (-q)).trans_eq (by rw [polyL1Norm_neg])

theorem polyL1Norm_smul (a : 𝕜) (p : 𝕜[X]) :
    polyL1Norm (a • p) = ‖a‖ * polyL1Norm p := by
  rw [polyL1Norm_eq_sum_of_subset (a • p) (Polynomial.support_smul a p), polyL1Norm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_smul, norm_smul]

theorem polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → 𝕜[X]) :
    polyL1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyL1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (polyL1Norm_add_le _ _).trans (add_le_add_right ih _)

theorem polyL1Norm_X_pow_mul (k : ℕ) (p : 𝕜[X]) :
    polyL1Norm (X ^ k * p) = polyL1Norm p := by
  have hsupp : (X ^ k * p).support = p.support.map (addLeftEmbedding k) := by
    ext j
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul', Finset.mem_map,
      addLeftEmbedding_apply]
    constructor
    · intro hj
      split_ifs at hj with h
      · exact ⟨j - k, hj, by omega⟩
      · exact absurd rfl hj
    · rintro ⟨m, hm, rfl⟩
      simpa using hm
  rw [polyL1Norm, hsupp, Finset.sum_map, polyL1Norm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul']

/-- Submultiplicativity: `|p * q|₁ ≤ |p|₁ * |q|₁`. -/
theorem polyL1Norm_mul_le (p q : 𝕜[X]) :
    polyL1Norm (p * q) ≤ polyL1Norm p * polyL1Norm q := by
  have hp : p = ∑ i ∈ p.support, p.coeff i • (X : 𝕜[X]) ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support p]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
  calc polyL1Norm (p * q)
      = polyL1Norm (∑ i ∈ p.support, p.coeff i • (X ^ i * q)) := by
          congr 1
          conv_lhs => rw [hp]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    _ ≤ ∑ i ∈ p.support, polyL1Norm (p.coeff i • (X ^ i * q)) := polyL1Norm_sum_le _ _
    _ = ∑ i ∈ p.support, ‖p.coeff i‖ * polyL1Norm q := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [polyL1Norm_smul, polyL1Norm_X_pow_mul]
    _ = polyL1Norm p * polyL1Norm q := by
          rw [← Finset.sum_mul]; rfl

/-- Truncation of a polynomial modulo `X ^ N`, keeping only terms of degree `< N`. -/
def polyTrunc (N : ℕ) (p : 𝕜[X]) : 𝕜[X] :=
  ∑ j ∈ Finset.range N, monomial j (p.coeff j)

theorem coeff_polyTrunc (N : ℕ) (p : 𝕜[X]) (k : ℕ) :
    (polyTrunc N p).coeff k = if k < N then p.coeff k else 0 := by
  rw [polyTrunc, Polynomial.finsetSum_coeff]
  by_cases hk : k < N
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Polynomial.coeff_monomial, hjk]
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j ≠ k := by intro h; rw [h] at hj; exact hk (Finset.mem_range.mp hj)
    simp [Polynomial.coeff_monomial, hjk]

theorem natDegree_polyTrunc_lt {N : ℕ} (hN : 0 < N) (p : 𝕜[X]) :
    (polyTrunc N p).natDegree < N := by
  by_cases h0 : polyTrunc N p = 0
  · simpa [h0] using hN
  · have hle : (polyTrunc N p).natDegree ≤ N - 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
        rw [coeff_polyTrunc, ite_eq_right (by omega)]
    omega

theorem polyL1Norm_polyTrunc_le (N : ℕ) (p : 𝕜[X]) :
    polyL1Norm (polyTrunc N p) ≤ polyL1Norm p := by
  rw [polyL1Norm_eq_sum_of_subset (polyTrunc N p) (s := Finset.range N) (fun j hj => by
    rw [Finset.mem_range]
    by_contra h
    rw [Polynomial.mem_support_iff, coeff_polyTrunc, ite_eq_right h] at hj
    exact hj rfl)]
  rw [polyL1Norm_eq_sum_of_subset p (s := Finset.range N ∪ p.support) Finset.subset_union_right]
  refine (Finset.sum_le_sum fun j hj => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => norm_nonneg _)
  rw [coeff_polyTrunc, ite_eq_left (Finset.mem_range.mp hj)]

theorem X_pow_dvd_polyTrunc {k N : ℕ} {p : 𝕜[X]} (hp : X ^ k ∣ p) :
    X ^ k ∣ polyTrunc N p := by
  rw [Polynomial.X_pow_dvd_iff] at hp ⊢
  intro j hj
  rw [coeff_polyTrunc]
  split_ifs
  · exact hp j hj
  · rfl

theorem aeval_polyTrunc_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : E →L[𝕜] E} {N : ℕ} (hA : A ^ N = 0) (p : 𝕜[X]) :
    aeval A (polyTrunc N p) = aeval A p := by
  have h1 : aeval A p = ∑ j ∈ Finset.range (max (p.natDegree + 1) N), p.coeff j • A ^ j :=
    Polynomial.aeval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) A
  have h2 : ∑ j ∈ Finset.range N, p.coeff j • A ^ j =
      ∑ j ∈ Finset.range (max (p.natDegree + 1) N), p.coeff j • A ^ j := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    rw [pow_eq_zero_of_le hj hA, smul_zero]
  rw [h1, ← h2, polyTrunc, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.aeval_monomial, Algebra.smul_def]

theorem coeff_le_polyL1Norm (p : 𝕜[X]) (j : ℕ) :
    ‖p.coeff j‖ ≤ polyL1Norm p := by
  by_cases hj : j ∈ p.support
  · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) hj
  · rw [Polynomial.notMem_support_iff.mp hj, norm_zero]
    exact polyL1Norm_nonneg p

theorem norm_coeff_le_of_polyL1Norm_le {p : 𝕜[X]} {C : ℝ} (hp : polyL1Norm p ≤ C) (j : ℕ) :
    ‖p.coeff j‖ ≤ C :=
  (coeff_le_polyL1Norm p j).trans hp

end PolyNorm

section OperatorBounds

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem aeval_eq_sum_support (A : E →L[𝕜] E) (p : 𝕜[X]) :
    aeval A p = ∑ j ∈ p.support, p.coeff j • A ^ j := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm

/-- `aeval` norm bound: if `‖A ^ k‖ ≤ B` for all `k ≤ p.natDegree`, then
`‖aeval A p‖ ≤ B * polyL1Norm p`. -/
theorem norm_aeval_le_of_pow_le (A : E →L[𝕜] E) (p : 𝕜[X]) {B : ℝ}
    (hpow : ∀ k ≤ p.natDegree, ‖A ^ k‖ ≤ B) :
    ‖aeval A p‖ ≤ B * polyL1Norm p := by
  rw [aeval_eq_sum_support, polyL1Norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, mul_comm B]
  exact mul_le_mul_of_nonneg_left
    (hpow j (Polynomial.le_natDegree_of_mem_supp j hj)) (norm_nonneg _)

/-- `aeval` difference bound: if `‖A ^ k - B ^ k‖ ≤ η` for all `k ≤ p.natDegree`, then
`‖aeval A p - aeval B p‖ ≤ η * polyL1Norm p`. -/
theorem norm_aeval_sub_le_of_pow_sub_le (A B : E →L[𝕜] E) (p : 𝕜[X]) {η : ℝ}
    (hpow : ∀ k ≤ p.natDegree, ‖A ^ k - B ^ k‖ ≤ η) :
    ‖aeval A p - aeval B p‖ ≤ η * polyL1Norm p := by
  have heq : aeval A p - aeval B p = ∑ j ∈ p.support, p.coeff j • (A ^ j - B ^ j) := by
    rw [aeval_eq_sum_support, aeval_eq_sum_support, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_sub]
  rw [heq, polyL1Norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, mul_comm η]
  exact mul_le_mul_of_nonneg_left
    (hpow j (Polynomial.le_natDegree_of_mem_supp j hj)) (norm_nonneg _)

/-- Telescoping identity: `A ^ k - B ^ k = ∑ j < k, B ^ (k - 1 - j) * (A - B) * A ^ j`. -/
theorem pow_sub_pow_eq_sum (A B : E →L[𝕜] E) (k : ℕ) :
    A ^ k - B ^ k = ∑ j ∈ Finset.range k, B ^ (k - 1 - j) * (A - B) * A ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ j ∈ Finset.range k, B ^ (k - j) * (A - B) * A ^ j =
        B * (∑ j ∈ Finset.range k, B ^ (k - 1 - j) * (A - B) * A ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hsub : k - j = (k - 1 - j) + 1 := by omega
      rw [hsub, pow_succ']
      noncomm_ring
    rw [hsplit, ← ih]
    rw [pow_succ' B k, pow_succ' A k]
    noncomm_ring

/-- Perturbation bound via telescoping: if `‖B ^ k‖ ≤ M` for `k ≤ n`, `‖A - B‖ ≤ δ`,
and `2 * n * M ^ 2 * δ ≤ η ≤ M` (with `1 ≤ M`), then `‖A ^ k - B ^ k‖ ≤ η` and `‖A ^ k‖ ≤ 2 * M`
for all `k ≤ n`. -/
theorem norm_pow_sub_pow_le_of_telescoping (A B : E →L[𝕜] E) {n : ℕ} {M δ η : ℝ}
    (hM : 1 ≤ M) (hδ : 0 ≤ δ) (hηM : η ≤ M)
    (hBpow : ∀ k ≤ n, ‖B ^ k‖ ≤ M)
    (hAB : ‖A - B‖ ≤ δ)
    (hbound : 2 * (n : ℝ) * M ^ 2 * δ ≤ η) :
    ∀ k ≤ n, ‖A ^ k - B ^ k‖ ≤ η ∧ ‖A ^ k‖ ≤ 2 * M := by
  have hη0 : 0 ≤ η := le_trans (by positivity) hbound
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have hdiff : ‖A ^ k - B ^ k‖ ≤ η := by
      rw [pow_sub_pow_eq_sum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range k, ‖B ^ (k - 1 - j) * (A - B) * A ^ j‖
          ≤ ∑ _j ∈ Finset.range k, (M * δ * (2 * M)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              have h1 := hBpow (k - 1 - j) (by omega)
              have h2 := (ih j hj (by omega)).2
              calc ‖B ^ (k - 1 - j) * (A - B) * A ^ j‖
                  ≤ ‖B ^ (k - 1 - j) * (A - B)‖ * ‖A ^ j‖ := norm_mul_le _ _
                _ ≤ (‖B ^ (k - 1 - j)‖ * ‖A - B‖) * ‖A ^ j‖ :=
                      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
                _ ≤ (M * δ) * (2 * M) :=
                      mul_le_mul (mul_le_mul h1 hAB (norm_nonneg _) (by linarith)) h2
                        (norm_nonneg _) (by positivity)
        _ = (k : ℝ) * (M * δ * (2 * M)) := by simp
        _ = 2 * (k : ℝ) * M ^ 2 * δ := by ring
        _ ≤ 2 * (n : ℝ) * M ^ 2 * δ := by
              have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
              have : 0 ≤ M ^ 2 * δ := by positivity
              nlinarith
        _ ≤ η := hbound
    refine ⟨hdiff, ?_⟩
    have h1 := norm_le_norm_add_norm_sub' (A ^ k) (B ^ k)
    have h2 := hBpow k hk
    linarith

/-- Power intertwining bound: `‖A^k ∘L W - W ∘L B^k‖ ≤ k * max ‖A‖ ‖B‖ ^ (k-1) * ‖A ∘L W - W ∘L B‖`.
In the contraction case `‖A‖ ≤ 1, ‖B‖ ≤ 1`, this gives `k * ‖A ∘L W - W ∘L B‖`. -/
theorem norm_pow_intertwine_of_le (A : E →L[𝕜] E) (B : F →L[𝕜] F) (W : F →L[𝕜] E)
    {M : ℝ} (hM : 0 ≤ M) (hA : ‖A‖ ≤ M) (hB : ‖B‖ ≤ M) (k : ℕ) :
    ‖(A ^ k) ∘L W - W ∘L (B ^ k)‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖A ∘L W - W ∘L B‖ := by
  induction k with
  | zero =>
    have : (A ^ 0) ∘L W - W ∘L (B ^ 0) = 0 := by ext v; simp
    rw [this, norm_zero]; simp
  | succ k ih =>
    cases k with
    | zero =>
      simp
    | succ k =>
      have e : (A ^ (k + 2)) ∘L W - W ∘L (B ^ (k + 2)) =
          A ∘L ((A ^ (k + 1)) ∘L W - W ∘L (B ^ (k + 1))) + (A ∘L W - W ∘L B) ∘L (B ^ (k + 1)) := by
        ext v; simp [pow_succ']
      rw [e]
      have hBpow : ‖B ^ (k + 1)‖ ≤ M ^ (k + 1) := by
        calc ‖B ^ (k + 1)‖ ≤ ‖B‖ ^ (k + 1) := norm_pow_le' B (Nat.succ_pos k)
          _ ≤ M ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hB (k + 1)
      have h1 : ‖A ∘L ((A ^ (k + 1)) ∘L W - W ∘L (B ^ (k + 1)))‖ ≤
          M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖A ∘L W - W ∘L B‖) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul hA (by simpa using ih) (norm_nonneg _) hM
      have h2 : ‖(A ∘L W - W ∘L B) ∘L (B ^ (k + 1))‖ ≤
          ‖A ∘L W - W ∘L B‖ * M ^ (k + 1) := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        exact mul_le_mul_of_nonneg_left hBpow (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      have hrhs : M * (((k + 1 : ℕ) : ℝ) * M ^ k * ‖A ∘L W - W ∘L B‖) +
          ‖A ∘L W - W ∘L B‖ * M ^ (k + 1) =
          ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖A ∘L W - W ∘L B‖ := by
        push_cast; ring
      simpa only [Nat.add_sub_cancel] using (add_le_add h1 h2).trans_eq hrhs

/-- Polynomial intertwining bound using uniform power bound `‖A^j ∘L W - W ∘L B^j‖ ≤ C`. -/
theorem norm_aeval_intertwine_of_pow_le (A : E →L[𝕜] E) (B : F →L[𝕜] F) (W : F →L[𝕜] E)
    (p : 𝕜[X]) {C : ℝ} (hpow : ∀ j ≤ p.natDegree, ‖(A ^ j) ∘L W - W ∘L (B ^ j)‖ ≤ C) :
    ‖aeval A p ∘L W - W ∘L aeval B p‖ ≤ C * polyL1Norm p := by
  have heq : aeval A p ∘L W - W ∘L aeval B p =
      ∑ j ∈ p.support, p.coeff j • ((A ^ j) ∘L W - W ∘L (B ^ j)) := by
    rw [aeval_eq_sum_support, aeval_eq_sum_support]
    ext v
    simp [smul_sub, Finset.sum_sub_distrib]
  rw [heq, polyL1Norm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (hpow j (Polynomial.le_natDegree_of_mem_supp j hj)) (norm_nonneg _)

/-- Evaluation of `aeval` commutes with operator multiplication on the right:
`aeval A (p * q) = aeval A p * aeval A q`. -/
theorem aeval_comp_eq (A : E →L[𝕜] E) (p q : 𝕜[X]) :
    aeval A (p * q) = aeval A p ∘L aeval A q := by
  rw [map_mul]; rfl

/-- `aeval (p.comp q) A = aeval p (aeval q A)`. -/
theorem aeval_comp_poly (A : E →L[𝕜] E) (p q : 𝕜[X]) :
    aeval A (p.comp q) = aeval (aeval A q) p :=
  Polynomial.aeval_comp A

/-- Factor out `X ^ 2` from a polynomial divisible by `X ^ 2`. -/
theorem exists_X_sq_mul_of_dvd {p : 𝕜[X]} (hdvd : X ^ 2 ∣ p) :
    ∃ p' : 𝕜[X], p = X ^ 2 * p' ∧ polyL1Norm p' = polyL1Norm p := by
  obtain ⟨p', rfl⟩ := hdvd
  exact ⟨p', rfl, (polyL1Norm_X_pow_mul 2 p').symm⟩

/-- `X ^ 2 ∣ p` gives `p.natDegree - 2 = p'.natDegree` when `p' ≠ 0`. -/
theorem natDegree_lt_of_X_sq_mul_lt {p' : 𝕜[X]} {d : ℕ}
    (hdeg : (X ^ 2 * p' : 𝕜[X]).natDegree < d) : p'.natDegree < d := by
  by_cases hp : p' = 0
  · subst hp; simp at hdeg ⊢; exact hdeg
  · have hmul : (X ^ 2 * p' : 𝕜[X]).natDegree = 2 + p'.natDegree := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 X_ne_zero) hp, Polynomial.natDegree_X_pow]
    omega

/-- Rescaling an operator `G` to a contraction with controlled distance to any contraction `A`. -/
theorem norm_rescale_contraction_sub_le {A G : E →L[𝕜] E} (hA : ‖A‖ ≤ 1) :
    ‖(((max 1 ‖G‖)⁻¹ : ℝ) : 𝕜) • G - G‖ ≤ ‖G - A‖ ∧
      ‖(((max 1 ‖G‖)⁻¹ : ℝ) : 𝕜) • G‖ ≤ 1 := by
  have hmax_pos : 0 < max 1 ‖G‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm : ‖(((max 1 ‖G‖)⁻¹ : ℝ) : 𝕜) • G‖ ≤ 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hmax_pos)]
    exact (inv_mul_le_iff₀ hmax_pos).mpr (by rw [mul_one]; exact le_max_right _ _)
  refine ⟨?_, hnorm⟩
  have heq : (((max 1 ‖G‖)⁻¹ : ℝ) : 𝕜) • G - G = ((((max 1 ‖G‖)⁻¹ - 1 : ℝ) : 𝕜)) • G := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  rw [heq, norm_smul, RCLike.norm_ofReal]
  by_cases hG : ‖G‖ ≤ 1
  · rw [max_eq_left hG]; simp [norm_nonneg]
  · push Not at hG
    rw [max_eq_right hG.le]
    have hneg : (‖G‖⁻¹ - 1) ≤ 0 := by
      have : ‖G‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hG.le
      linarith
    rw [abs_of_nonpos hneg]
    have hval : -(‖G‖⁻¹ - 1) * ‖G‖ = ‖G‖ - 1 := by
      have hG0 : ‖G‖ ≠ 0 := (lt_trans zero_lt_one hG).ne'
      field_simp; ring
    rw [hval]
    have htri := norm_sub_norm_le G A
    linarith

end OperatorBounds

end InvariantSubset
