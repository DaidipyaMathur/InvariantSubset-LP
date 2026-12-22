/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.PolyNorms

@[expose] public section

/-!
# Blocks and Polynomial Tests

Refactored from `Minimal/Blocks.lean` and aligned with Section 2.a of
Badea–Calderaro–Noor–Reis (arXiv:2612.17942). Generic over `[RCLike 𝕜]` and `1 < p < ∞`.
-/

open Polynomial Module

noncomputable section

namespace InvariantSubset

/-- A block `(K, t, e)` of dimension `d ≥ 1` equipped with an explicit `ℓ^p` coordinate
isometry `e_coord : K ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin d => 𝕜)`. -/
structure Block (p : ENNReal) (𝕜 : Type) [RCLike 𝕜] [Fact (1 ≤ p)] where
  d : ℕ
  hd : 1 ≤ d
  K : Type
  [nacg : NormedAddCommGroup K]
  [ns : NormedSpace 𝕜 K]
  [fd : FiniteDimensional 𝕜 K]
  e_coord : K ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin d => 𝕜)
  t : K →L[𝕜] K
  pow_zero : t ^ d = 0
  e : K
  basis_cyclic : Basis (Fin d) 𝕜 K
  basis_cyclic_apply : ∀ i : Fin d, basis_cyclic i = (t ^ i.val) e

attribute [instance] Block.nacg Block.ns Block.fd

namespace Block

variable {p : ENNReal} {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ p)]

/-- CompleteSpace instance for a finite-dimensional block. -/
instance (b : Block p 𝕜) : CompleteSpace b.K := FiniteDimensional.complete 𝕜 _

/-- Coordinate functionals `ξ_i : K →L[𝕜] 𝕜` dual to the cyclic basis `{t^i e}`. -/
def xi (b : Block p 𝕜) (i : Fin b.d) : b.K →L[𝕜] 𝕜 :=
  (b.basis_cyclic.coord i).toContinuousLinearMap

/-- Representation of any vector `v ∈ K` in the cyclic basis: `v = ∑ i, ξ_i(v) • t^i e`. -/
theorem sum_xi_smul (b : Block p 𝕜) (v : b.K) :
    ∑ i : Fin b.d, b.xi i v • (b.t ^ i.val) b.e = v := by
  have h := b.basis_cyclic.sum_repr v
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [xi, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, b.basis_cyclic_apply]

/-- Block constant `κ := ∑ i, ‖ξ_i‖`. -/
def kappa (b : Block p 𝕜) : ℝ :=
  ∑ i : Fin b.d, ‖b.xi i‖

theorem kappa_nonneg (b : Block p 𝕜) : 0 ≤ b.kappa :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem kappa_pos (b : Block p 𝕜) : 0 < b.kappa := by
  have i0 : Fin b.d := ⟨0, b.hd⟩
  have hne : b.xi i0 ≠ 0 := by
    intro h0
    have hv := DFunLike.congr_fun h0 (b.basis_cyclic i0)
    simp [xi, Module.Basis.coord_apply, Module.Basis.repr_self] at hv
  exact lt_of_lt_of_le (norm_pos_iff.mpr hne)
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i0))

/-- Block constant `κ' := ∑ i, ‖t^i e‖`. -/
def kappa' (b : Block p 𝕜) : ℝ :=
  ∑ i : Fin b.d, ‖(b.t ^ i.val) b.e‖

theorem kappa'_nonneg (b : Block p 𝕜) : 0 ≤ b.kappa' :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- Block constant `B(τ) := max (1 + τ) (max_{k < d} ‖t^k‖)`. -/
def B (b : Block p 𝕜) (τ : ℝ) : ℝ :=
  max (1 + τ) (Finset.sup' Finset.univ (⟨⟨0, b.hd⟩, Finset.mem_univ _⟩)
    (fun k : Fin b.d => ‖b.t ^ k.val‖))

theorem one_add_le_B (b : Block p 𝕜) (τ : ℝ) : 1 + τ ≤ b.B τ :=
  le_max_left _ _

theorem one_le_B (b : Block p 𝕜) {τ : ℝ} (hτ : 0 ≤ τ) : 1 ≤ b.B τ := by
  linarith [b.one_add_le_B τ]

theorem norm_pow_le_B (b : Block p 𝕜) (τ : ℝ) (k : ℕ) :
    ‖b.t ^ k‖ ≤ b.B τ := by
  unfold B
  by_cases hk : k < b.d
  · exact le_trans
      (Finset.le_sup' (f := fun j : Fin b.d => ‖b.t ^ j.val‖) (Finset.mem_univ (⟨k, hk⟩ : Fin b.d)))
      (le_max_right _ _)
  · rw [pow_eq_zero_of_le (not_lt.mp hk) b.pow_zero, norm_zero]
    have h0 : ‖b.t ^ (⟨0, b.hd⟩ : Fin b.d).val‖ ≤
        Finset.sup' Finset.univ ⟨⟨0, b.hd⟩, Finset.mem_univ _⟩ (fun j : Fin b.d => ‖b.t ^ j.val‖) :=
      Finset.le_sup' (f := fun j : Fin b.d => ‖b.t ^ j.val‖) (Finset.mem_univ (⟨0, b.hd⟩ : Fin b.d))
    exact (norm_nonneg _).trans (h0.trans (le_max_right _ _))

/-- Cyclic-basis operator norm bound:
if `∀ i : Fin b.d, ‖A (t^i e)‖ ≤ C`, then `‖A‖ ≤ κ * C`. -/
theorem opNorm_le_kappa_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (b : Block p 𝕜) (A : b.K →L[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin b.d, ‖A ((b.t ^ i.val) b.e)‖ ≤ C) :
    ‖A‖ ≤ b.kappa * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg b.kappa_nonneg hC) fun v => ?_
  have hrep : A v = ∑ i : Fin b.d, b.xi i v • A ((b.t ^ i.val) b.e) := by
    conv_lhs => rw [← b.sum_xi_smul v]
    simp only [map_sum, map_smul]
  rw [hrep, kappa, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  calc ‖b.xi i v‖ * ‖A ((b.t ^ i.val) b.e)‖
      ≤ (‖b.xi i‖ * ‖v‖) * C :=
        mul_le_mul ((b.xi i).le_opNorm v) (h i) (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖b.xi i‖ * C * ‖v‖ := by ring

/-- Dual norm of `ξ_{d-1}` as a convenience abbreviation. -/
def lastXiNorm (b : Block p 𝕜) : ℝ :=
  ‖b.xi ⟨b.d - 1, Nat.sub_lt b.hd zero_lt_one⟩‖

theorem norm_xi_last_le_kappa (b : Block p 𝕜) : b.lastXiNorm ≤ b.kappa :=
  Finset.single_le_sum (f := fun i : Fin b.d => ‖b.xi i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (⟨b.d - 1, Nat.sub_lt b.hd zero_lt_one⟩ : Fin b.d))

/-- `v ∈ K` is completely determined by `aeval b.t p b.e`. -/
theorem cyclic_surj (b : Block p 𝕜) (v : b.K) :
    ∃ f : 𝕜[X], aeval b.t f b.e = v := by
  refine ⟨∑ i : Fin b.d, monomial i.val (b.xi i v), ?_⟩
  rw [map_sum, _root_.sum_apply]
  conv_rhs => rw [← b.sum_xi_smul v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
  rfl

/-- Annihilator of the cyclic vector `b.e` is generated by `X ^ b.d`. -/
theorem aeval_e_eq_zero_iff (b : Block p 𝕜) (f : 𝕜[X]) :
    aeval b.t f b.e = 0 ↔ X ^ b.d ∣ f := by
  have heq : aeval b.t f b.e = ∑ i : Fin b.d, f.coeff i.val • (b.t ^ i.val) b.e := by
    have h1 : aeval b.t f = ∑ j ∈ Finset.range (max (f.natDegree + 1) b.d), f.coeff j • b.t ^ j :=
      Polynomial.aeval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)) b.t
    have h2 : ∑ j ∈ Finset.range b.d, f.coeff j • b.t ^ j =
        ∑ j ∈ Finset.range (max (f.natDegree + 1) b.d), f.coeff j • b.t ^ j := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun j _ hj => ?_
      rw [Finset.mem_range, not_lt] at hj
      rw [pow_eq_zero_of_le hj b.pow_zero, smul_zero]
    rw [h1, ← h2, Finset.sum_range, _root_.sum_apply]
    rfl
  rw [heq, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h0 j hj
    have hlin := Fintype.linearIndependent_iff.mp b.basis_cyclic.linearIndependent
      (fun i : Fin b.d => f.coeff i.val)
    have h0' : ∑ i : Fin b.d, f.coeff i.val • b.basis_cyclic i = 0 := by
      simpa only [b.basis_cyclic_apply] using h0
    exact hlin h0' ⟨j, hj⟩
  · intro h
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [h i.val i.isLt, zero_smul]

/-- Base 1-dimensional block `(𝕜, 0, 1)`. -/
def base (p : ENNReal) (𝕜 : Type) [RCLike 𝕜] [Fact (1 ≤ p)] : Block p 𝕜 where
  d := 1
  hd := le_rfl
  K := 𝕜
  e_coord :=
    { toFun := fun a => WithLp.toLp p (fun _ : Fin 1 => a)
      invFun := fun v => v.ofLp 0
      left_inv := fun _ => rfl
      right_inv := fun v => by
        ext i; fin_cases i; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun a => by
        have hp : p ≠ 0 := by
          intro h0
          have := (Fact.out : 1 ≤ p)
          rw [h0] at this; simp at this
        by_cases hpt : p = ⊤
        · subst hpt
          rw [PiLp.norm_eq_ciSup]; simp
          rfl
        · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp hpt
          rw [PiLp.norm_eq_sum hp_pos]; simp
          change (‖a‖ ^ p.toReal) ^ p.toReal⁻¹ = ‖a‖
          exact Real.rpow_rpow_inv (norm_nonneg a) hp_pos.ne' }
  t := 0
  pow_zero := by simp
  e := 1
  basis_cyclic := Basis.singleton (Fin 1) 𝕜
  basis_cyclic_apply := fun i => by fin_cases i; simp

/-- The set of polynomial tests `𝒯_θ(b) = {g ∈ X^2 𝕜[X] : deg g < d, |g|₁ ≤ θ, ‖g(t)‖ ≤ 1}`. -/
def Tests (b : Block p 𝕜) (θ : ℝ) : Set 𝕜[X] :=
  {g : 𝕜[X] | X ^ 2 ∣ g ∧ g.natDegree < b.d ∧ polyL1Norm g ≤ θ ∧ ‖aeval b.t g‖ ≤ 1}

theorem zero_mem_Tests (b : Block p 𝕜) {θ : ℝ} (hθ : 0 ≤ θ) : (0 : 𝕜[X]) ∈ b.Tests θ :=
  ⟨dvd_zero _, by simpa using Nat.lt_of_lt_of_le zero_lt_one b.hd, by simpa using hθ, by simp⟩

theorem Tests_mono (b : Block p 𝕜) {θ₁ θ₂ : ℝ} (h : θ₁ ≤ θ₂) :
    b.Tests θ₁ ⊆ b.Tests θ₂ :=
  fun _ ⟨hdvd, hdeg, hl1, hn⟩ => ⟨hdvd, hdeg, hl1.trans h, hn⟩

/-- `p(t)` is a contraction for any `p ∈ b.Tests θ`. -/
theorem norm_aeval_le_one_of_mem_Tests (b : Block p 𝕜) {θ : ℝ} {g : 𝕜[X]} (hg : g ∈ b.Tests θ) :
    ‖aeval b.t g‖ ≤ 1 :=
  hg.2.2.2

/-- Construct a test by truncating modulo `X ^ b.d` and rescaling to norm `≤ 1`. -/
theorem exists_test_of_approx (b : Block p 𝕜) {θ : ℝ} {g₀ : 𝕜[X]}
    (hdvd : X ^ 2 ∣ g₀) (hl1 : polyL1Norm g₀ ≤ θ) :
    let g : 𝕜[X] := (((max 1 ‖aeval b.t g₀‖)⁻¹ : ℝ) : 𝕜) • polyTrunc b.d g₀
    g ∈ b.Tests θ ∧
      ‖aeval b.t g - aeval b.t g₀‖ ≤ max (‖aeval b.t g₀‖ - 1) 0 := by
  set c : ℝ := (max 1 ‖aeval b.t g₀‖)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hc_le : c ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
  set g : 𝕜[X] := (c : 𝕜) • polyTrunc b.d g₀
  have hmem_eq : aeval b.t g = (c : 𝕜) • aeval b.t g₀ := by
    rw [map_smul, aeval_polyTrunc_eq b.pow_zero]
  have hnorm_g : ‖aeval b.t g‖ ≤ 1 := by
    rw [hmem_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos]
    exact (inv_mul_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
      (by rw [mul_one]; exact le_max_right _ _)
  have hmem : g ∈ b.Tests θ := by
    refine ⟨?_, ?_, ?_, hnorm_g⟩
    · change X ^ 2 ∣ (c : 𝕜) • polyTrunc b.d g₀
      rw [Polynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right (X_pow_dvd_polyTrunc hdvd) _
    · exact lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) (natDegree_polyTrunc_lt b.hd g₀)
    · rw [polyL1Norm_smul, RCLike.norm_ofReal, abs_of_pos hc_pos]
      exact (mul_le_of_le_one_left (polyL1Norm_nonneg _) hc_le).trans
        ((polyL1Norm_polyTrunc_le b.d g₀).trans hl1)
  refine ⟨hmem, ?_⟩
  rw [hmem_eq]
  have heq : (c : 𝕜) • aeval b.t g₀ - aeval b.t g₀ = ((c - 1 : ℝ) : 𝕜) • aeval b.t g₀ := by
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_nonpos (by linarith)]
  by_cases h1 : ‖aeval b.t g₀‖ ≤ 1
  · have hc1 : c = 1 := by simp [c, max_eq_left h1]
    rw [hc1, sub_self, neg_zero, zero_mul]
    exact le_max_right _ _
  · push Not at h1
    have hcm : c = ‖aeval b.t g₀‖⁻¹ := by simp [c, max_eq_right h1.le]
    rw [hcm]
    have hne : ‖aeval b.t g₀‖ ≠ 0 := (lt_trans zero_lt_one h1).ne'
    have hval : -(‖aeval b.t g₀‖⁻¹ - 1) * ‖aeval b.t g₀‖ = ‖aeval b.t g₀‖ - 1 := by
      field_simp; ring
    rw [hval]
    exact le_max_left _ _

end Block

end InvariantSubset
