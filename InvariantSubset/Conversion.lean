/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.StepData

@[expose] public section

/-!
# Simplified Conversion Step (Proposition 4.1 + Lemma 5.1)

Uses `ϑ := polyL1Norm q + 1`, avoiding Hardy-space / Toeplitz theory and working generically
on `PiLp (ENNReal.ofReal p)` over `[RCLike 𝕜]` for `1 < p < ∞`.
-/

open Polynomial

noncomputable section

namespace InvariantSubset

section ConversionHelpers

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]

/-- Truncated shift `F` of weight 1 on `ℓ^p(Fin d', 𝕜)`: `F e_i = e_{i+1}`, `F e_{d'-1} = 0`. -/
def truncShift (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] (d' : ℕ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) →L[𝕜]
    PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) :=
  let L : PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) →ₗ[𝕜]
      PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) :=
    { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun i =>
        if h : 0 < i.val then x.ofLp ⟨i.val - 1, by omega⟩ else 0
      map_add' := fun x y => by
        ext i
        change (if h : 0 < i.val then (x + y).ofLp ⟨i.val - 1, by omega⟩ else (0 : 𝕜)) =
          (if h : 0 < i.val then x.ofLp ⟨i.val - 1, by omega⟩ else 0) +
          (if h : 0 < i.val then y.ofLp ⟨i.val - 1, by omega⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun a x => by
        ext i
        change (if h : 0 < i.val then (a • x).ofLp ⟨i.val - 1, by omega⟩ else (0 : 𝕜)) =
          a * (if h : 0 < i.val then x.ofLp ⟨i.val - 1, by omega⟩ else 0)
        split_ifs <;> simp }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      ?_ (by positivity : 0 ≤ 1 / (ENNReal.ofReal p).toReal)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d' => 0 < i.val)]
    have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin d' => ¬ 0 < i.val),
        ‖(L x).ofLp i‖ ^ (ENNReal.ofReal p).toReal = 0 :=
      Finset.sum_eq_zero fun i hi => by
        change ‖(if h : 0 < i.val then x.ofLp ⟨i.val - 1, by omega⟩ else (0 : 𝕜))‖ ^ _ = 0
        rw [dite_eq_right (Finset.mem_filter.mp hi).2, norm_zero, Real.zero_rpow hp_pos.ne']
    rw [hz, add_zero]
    let emb : Fin d' → Fin d' := fun i => if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else i
    have hinj : Set.InjOn emb {i : Fin d' | 0 < i.val} := by
      intro i₁ h1 i₂ h2 heq
      simp only [Set.mem_ofPred_eq] at h1 h2
      simp only [emb, dite_eq_left h1, dite_eq_left h2, Fin.ext_iff] at heq
      exact Fin.ext (by omega)
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin d' => 0 < i.val),
            ‖(L x).ofLp i‖ ^ (ENNReal.ofReal p).toReal
        = ∑ i ∈ Finset.univ.filter (fun i : Fin d' => 0 < i.val),
            ‖x.ofLp (emb i)‖ ^ (ENNReal.ofReal p).toReal :=
            Finset.sum_congr rfl fun i hi => by
              have h := (Finset.mem_filter.mp hi).2
              change ‖(if h : 0 < i.val then x.ofLp ⟨i.val - 1, by omega⟩ else (0 : 𝕜))‖ ^ _ = _
              simp [emb, h]
      _ = ∑ j ∈ (Finset.univ.filter (fun i : Fin d' => 0 < i.val)).image emb,
            ‖x.ofLp j‖ ^ (ENNReal.ofReal p).toReal := by
            symm
            exact Finset.sum_image fun a ha b hb h =>
              hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h
      _ ≤ ∑ j : Fin d', ‖x.ofLp j‖ ^ (ENNReal.ofReal p).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem norm_truncShift_le_one (d' : ℕ) : ‖truncShift p 𝕜 d'‖ ≤ 1 := by
  unfold truncShift
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Power of `truncShift` on standard basis vector `e_i`: equals `e_{i+k}` if `i + k < d'`, else `0`. -/
theorem truncShift_pow_single (d' k : ℕ) (i : Fin d') :
    ((truncShift p 𝕜 d') ^ k) (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
      if h : i.val + k < d' then
        WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val + k, h⟩ (1 : 𝕜))
      else 0 := by
  induction k generalizing i with
  | zero => simp [i.isLt]
  | succ k ih =>
      rw [pow_succ']
      change truncShift p 𝕜 d' (((truncShift p 𝕜 d') ^ k) _) = _
      rw [ih]
      by_cases h1 : i.val + k < d'
      · rw [dite_eq_left h1]
        by_cases h2 : i.val + (k + 1) < d'
        · rw [dite_eq_left h2]
          ext j
          change (if h : 0 < j.val then
            ((Pi.single (⟨i.val + k, h1⟩ : Fin d') (1 : 𝕜)) : Fin d' → 𝕜) ⟨j.val - 1, by omega⟩ else 0) =
            ((Pi.single (⟨i.val + (k + 1), h2⟩ : Fin d') (1 : 𝕜)) : Fin d' → 𝕜) j
          simp only [Pi.single_apply, Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        · rw [dite_eq_right h2]
          ext j
          change (if h : 0 < j.val then
            ((Pi.single (⟨i.val + k, h1⟩ : Fin d') (1 : 𝕜)) : Fin d' → 𝕜) ⟨j.val - 1, by omega⟩ else 0) = 0
          simp only [Pi.single_apply, Fin.ext_iff]
          split_ifs <;> first | rfl | omega
      · rw [dite_eq_right h1, dite_eq_right (by omega), map_zero]

/-- `‖q(truncShift)‖ ≤ polyL1Norm q`. -/
theorem norm_aeval_truncShift_le (d' : ℕ) (q : 𝕜[X]) :
    ‖aeval (truncShift p 𝕜 d') q‖ ≤ polyL1Norm q := by
  have h1 : ‖aeval (truncShift p 𝕜 d') q‖ ≤ 1 * polyL1Norm q :=
    norm_aeval_le_of_pow_le _ q fun k _ => by
      cases k with
      | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
      | succ k =>
          calc ‖(truncShift p 𝕜 d') ^ (k + 1)‖
              ≤ ‖truncShift p 𝕜 d'‖ ^ (k + 1) := norm_pow_le' _ (Nat.succ_pos k)
            _ ≤ 1 ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (norm_truncShift_le_one d') _
            _ = 1 := one_pow _
  linarith

/-- Projection `Π_d : ℓ^p(Fin d', 𝕜) →L[𝕜] ℓ^p(Fin d', 𝕜)` keeping coordinates `< d`. -/
def projHead (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] (d' d : ℕ) :
    PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) →L[𝕜]
    PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) :=
  let L : PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) →ₗ[𝕜]
      PiLp (ENNReal.ofReal p) (fun _ : Fin d' => 𝕜) :=
    { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun i =>
        if i.val < d then x.ofLp i else 0
      map_add' := fun x y => by
        ext i
        change (if i.val < d then (x + y).ofLp i else (0 : 𝕜)) =
          (if i.val < d then x.ofLp i else 0) + (if i.val < d then y.ofLp i else 0)
        split_ifs <;> simp
      map_smul' := fun a x => by
        ext i
        change (if i.val < d then (a • x).ofLp i else (0 : 𝕜)) =
          a * (if i.val < d then x.ofLp i else 0)
        split_ifs <;> simp }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ => ?_) (by positivity : 0 ≤ 1 / (ENNReal.ofReal p).toReal)
    change ‖if i.val < d then x.ofLp i else (0 : 𝕜)‖ ^ _ ≤ _
    split_ifs
    · exact le_rfl
    · rw [norm_zero, Real.zero_rpow hp_pos.ne']
      exact Real.rpow_nonneg (norm_nonneg _) _

theorem norm_projHead_le_one (d' d : ℕ) : ‖projHead p 𝕜 d' d‖ ≤ 1 := by
  unfold projHead
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Hölder inequality on `Fin n`: `∑ i : Fin n, a i ≤ n^(1/q) * (∑ i : Fin n, a i ^ p)^(1/p)`
for `a i ≥ 0` and `1 < p < ∞`. -/
theorem sum_le_card_rpow_inv_q_mul_lp (n : ℕ) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i : Fin n, a i ≤
      (n : ℝ) ^ (1 / Real.conjExponent p) * (∑ i : Fin n, a i ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  have h := Real.inner_le_Lp_mul_Lq Finset.univ a (fun _ => (1 : ℝ)) hpq
  have hlhs : ∑ i : Fin n, a i * 1 = ∑ i : Fin n, a i := by simp
  have hrhs1 : (∑ i : Fin n, |a i| ^ p) ^ (1 / p) = (∑ i : Fin n, a i ^ p) ^ (1 / p) := by
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (ha i)]
  have hrhs2 : (∑ _i : Fin n, |(1 : ℝ)| ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) =
      (n : ℝ) ^ (1 / Real.conjExponent p) := by
    simp
  rw [hlhs, hrhs1, hrhs2, mul_comm] at h
  exact h

/-- Build a conversion `GridSpec` with `m + 1` rows of length `c`, linear taper `w_r = (m - r)/(m - 1)`,
head scales `G_r = Γ * ϑ^(r - 1)`, and uniform gap scale `γ`. -/
def convGrid (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    (ρ Γ γ : ℝ) (hρ : 1 < ρ) (hΓ : 0 < Γ) (hγ : 0 < γ) : GridSpec p 𝕜 where
  b := b
  r_star := m + 1
  hr_star := by omega
  l := max 1 q.natDegree
  hl := le_max_left _ _
  c := c
  hc := hc
  ρ := ρ
  hρ := hρ
  rowKind := fun r =>
    if r.val = 0 then
      RowKind.copy 1 one_pos
    else
      let w : ℝ := ((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
      RowKind.recomp b.d b.hd le_rfl ((w : 𝕜) • q)
        ((Polynomial.natDegree_smul_le _ _).trans (le_max_right _ _))
        (Γ * (polyL1Norm q + 1) ^ (r.val - 1))
        (mul_pos hΓ (pow_pos (by linarith [polyL1Norm_nonneg q]) _))
  row0_copy := ⟨1, one_pos, by simp⟩
  γ := fun _ => γ
  hγ := fun _ => hγ

private lemma norm_sub_le_of_max_err {E : Type*} [NormedAddCommGroup E]
    {x y z : E} {M : ℝ}
    (hz : ‖z‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ max (‖y‖ - 1) 0)
    (hyz : ‖y - z‖ ≤ M) (hM : 0 ≤ M) :
    ‖x - z‖ ≤ 2 * M := by
  have hmax : max (‖y‖ - 1) 0 ≤ M := by
    refine max_le ?_ hM
    have htri := norm_sub_norm_le y z
    linarith only [htri, hyz, hz]
  have htri := norm_sub_le_norm_sub_add_norm_sub x y z
  linarith only [htri, hxy, hmax, hyz]

private lemma exists_test_of_approx_grid (G : GridSpec p 𝕜)
    {θ : ℝ} {g₀ : 𝕜[X]} (hdvd : X ^ 2 ∣ g₀) (hl1 : polyL1Norm g₀ ≤ θ) :
    let g : 𝕜[X] := (((max 1 ‖aeval G.S g₀‖)⁻¹ : ℝ) : 𝕜) • polyTrunc G.toBlock.d g₀
    g ∈ G.toBlock.Tests θ ∧
      ‖aeval G.S g - aeval G.S g₀‖ ≤ max (‖aeval G.S g₀‖ - 1) 0 :=
  G.toBlock.exists_test_of_approx hdvd hl1

private lemma convGrid_r0_lt (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    (ρ Γ γ : ℝ) (hρ : 1 < ρ) (hΓ : 0 < Γ) (hγ : 0 < γ) :
    0 < (convGrid b q m c hm hc ρ Γ γ hρ hΓ hγ).r_star :=
  (convGrid b q m c hm hc ρ Γ γ hρ hΓ hγ).hr_star

private theorem convGrid_props (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    (ρ Γ γ : ℝ) (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ) :
    let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
    let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
    let ϑ := polyL1Norm q + 1
    G.rowKind r0 = RowKind.copy 1 one_pos ∧
    (∀ r : Fin G.r_star, 0 < r.val →
      G.rowKind r =
        RowKind.recomp b.d b.hd le_rfl
          ((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) • q)
          ((Polynomial.natDegree_smul_le _ _).trans (le_max_right _ _))
          (Γ * ϑ ^ (r.val - 1))
          (mul_pos hΓ_pos (pow_pos (by linarith [polyL1Norm_nonneg q]) _))) ∧
    (∀ r : Fin G.r_star, G.IsCopy r ↔ r = r0) ∧
    (∀ T : b.K →L[𝕜] b.K,
      G.copySum T = (G.Jrow r0).toContinuousLinearMap ∘L T ∘L G.Prow r0) := by
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  have hr0_copy : G.rowKind r0 = RowKind.copy 1 one_pos := by simp [G, convGrid, r0]
  have hr_rec : ∀ r : Fin G.r_star, 0 < r.val →
      G.rowKind r =
        RowKind.recomp b.d b.hd le_rfl
          ((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) • q)
          ((Polynomial.natDegree_smul_le _ _).trans (le_max_right _ _))
          (Γ * (polyL1Norm q + 1) ^ (r.val - 1))
          (mul_pos hΓ_pos (pow_pos (by linarith [polyL1Norm_nonneg q]) _)) := by
    intro r hr
    simp [G, convGrid, hr.ne']
  have hcopy_unique : ∀ r : Fin G.r_star, G.IsCopy r ↔ r = r0 := by
    intro r
    constructor
    · rintro ⟨s, hs, hk⟩
      by_contra hne
      have hr : 0 < r.val := Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0)
      rw [hr_rec r hr] at hk; cases hk
    · rintro rfl; exact ⟨1, one_pos, hr0_copy⟩
  have hcopySum_eq : ∀ T : b.K →L[𝕜] b.K,
      G.copySum T = (G.Jrow r0).toContinuousLinearMap ∘L T ∘L G.Prow r0 := by
    intro T
    classical
    unfold GridSpec.copySum
    rw [Finset.sum_eq_single r0]
    · rfl
    · intro r hr hne
      exact absurd ((hcopy_unique r).mp (Finset.mem_filter.mp hr).2) hne
    · intro h
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcopy_unique r0).mpr rfl⟩) h
  exact ⟨hr0_copy, hr_rec, hcopy_unique, hcopySum_eq⟩

private abbrev convEd' (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)]
    (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X]) : Type :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin (b.d + max 1 q.natDegree) => 𝕜)

private def convLop (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X]) :
    convEd' p 𝕜 b q →L[𝕜] convEd' p 𝕜 b q :=
  aeval (truncShift p 𝕜 (b.d + max 1 q.natDegree)) q ∘L
    projHead p 𝕜 (b.d + max 1 q.natDegree) b.d

private lemma norm_convLop_le (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X]) :
    ‖convLop b q‖ ≤ polyL1Norm q := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_right
    (norm_aeval_truncShift_le (b.d + max 1 q.natDegree) q) (norm_nonneg _)).trans
    (mul_le_of_le_one_right (polyL1Norm_nonneg q)
      (norm_projHead_le_one (b.d + max 1 q.natDegree) b.d))

private def convΥ (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    (ρ Γ γ : ℝ) (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ)
    (r : Fin (m + 1)) :
    convEd' p 𝕜 b q →L[𝕜] (convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos).E :=
  let G := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let lin : convEd' p 𝕜 b q →ₗ[𝕜] G.E :=
    { toFun := fun x => ∑ i : Fin (b.d + max 1 q.natDegree),
        x.ofLp i • G.chainVec r.val ⟨i.val, by
          have : G.c = c := rfl; have := i.isLt; omega⟩
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
      map_smul' := fun a x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [PiLp.smul_apply, smul_eq_mul, mul_smul] }
  lin.toContinuousLinearMap

private lemma convΥ_single (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    (ρ Γ γ : ℝ) (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ)
    (r : Fin (m + 1)) (i : Fin (b.d + max 1 q.natDegree)) :
    convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos r
      (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
      (convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos).chainVec r.val
        ⟨i.val, by change i.val < c; have := i.isLt; omega⟩ := by
  change ∑ j : Fin (b.d + max 1 q.natDegree),
    ((Pi.single i (1 : 𝕜) : Fin (b.d + max 1 q.natDegree) → 𝕜) j) •
      (convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos).chainVec r.val
        ⟨j.val, by change j.val < c; have := j.isLt; omega⟩ = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 600000 in
private theorem conv_Υ_bound (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    {ρ Γ γ : ℝ} (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ)
    (hΓ_le_one : Γ ≤ 1) (hγ_le1 : γ * ρ ^ (b.d + max 1 q.natDegree) ≤ Γ) :
    let ϑ := polyL1Norm q + 1
    let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
    ∀ (r : Fin (m + 1)), 0 < r.val →
      ‖convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos r‖ ≤ K₁ * (Γ * ϑ ^ (r.val - 1)) := by
  let d := b.d
  let l := max 1 q.natDegree
  let d' := d + l
  let M := polyL1Norm q
  let ϑ := M + 1
  let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
  let ρd' := ρ ^ d'
  have hM0 : 0 ≤ M := polyL1Norm_nonneg q
  have hϑ1 : 1 ≤ ϑ := by linarith
  have hϑpos : 0 < ϑ := by linarith
  have hp_pos : 0 < p := GridSpec.p_pos
  have hm1_rpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hGr : G.r_star = m + 1 := rfl
  have hGc : G.c = c := rfl
  have hGl : G.l = l := rfl
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  obtain ⟨hr0_copy, hr_rec, _, _⟩ := convGrid_props b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let Ed' := convEd' p 𝕜 b q
  let L_op : Ed' →L[𝕜] Ed' := convLop b q
  have hL_norm : ‖L_op‖ ≤ M := norm_convLop_le b q
  let Υ : Fin (m + 1) → (Ed' →L[𝕜] G.E) := convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hΥ_single : ∀ (r : Fin (m + 1)) (i : Fin d'),
      Υ r (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
        G.chainVec r.val ⟨i.val, by omega⟩ :=
    convΥ_single b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  -- Recursion identity: Υ r = w_r • (Υ (r-1) ∘L L_op) + Δ_r
  have hΥ_rec : ∀ (r : Fin (m + 1)) (hr : 0 < r.val),
      ∃ Δ : Ed' →L[𝕜] G.E, ‖Δ‖ ≤ Γ * ϑ ^ (r.val - 1) ∧
        Υ r = ((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜)) •
          (Υ ⟨r.val - 1, by omega⟩ ∘L L_op) + Δ := by
    intro r hr
    classical
    let Gr : ℝ := Γ * ϑ ^ (r.val - 1)
    have hGr_pos : 0 < Gr := mul_pos hΓ_pos (pow_pos hϑpos _)
    have hΓ_le_Gr : Γ ≤ Gr := le_mul_of_one_le_right hΓ_pos.le (one_le_pow₀ hϑ1)
    let Δ_lin : Ed' →ₗ[𝕜] G.E :=
      { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun idx =>
          if h : idx.1 = r ∧ idx.2.val < d' then
            if idx.2.val < d then (Gr : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
            else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
          else 0
        map_add' := fun x y => by
          ext idx
          change (if h : idx.1 = r ∧ idx.2.val < d' then
              if idx.2.val < d then (Gr : 𝕜) * (x + y).ofLp ⟨idx.2.val, h.2⟩
              else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * (x + y).ofLp ⟨idx.2.val, h.2⟩
            else 0) =
            (if h : idx.1 = r ∧ idx.2.val < d' then
              if idx.2.val < d then (Gr : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
              else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
            else 0) +
            (if h : idx.1 = r ∧ idx.2.val < d' then
              if idx.2.val < d then (Gr : 𝕜) * y.ofLp ⟨idx.2.val, h.2⟩
              else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * y.ofLp ⟨idx.2.val, h.2⟩
            else 0)
          split_ifs <;> first | exact (add_zero 0).symm | exact mul_add _ _ _
        map_smul' := fun a x => by
          ext idx
          change (if h : idx.1 = r ∧ idx.2.val < d' then
              if idx.2.val < d then (Gr : 𝕜) * (a • x).ofLp ⟨idx.2.val, h.2⟩
              else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * (a • x).ofLp ⟨idx.2.val, h.2⟩
            else 0) =
            a * (if h : idx.1 = r ∧ idx.2.val < d' then
              if idx.2.val < d then (Gr : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
              else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
            else 0)
          split_ifs <;> first | exact (mul_zero a).symm | exact mul_left_comm _ _ _ }
    have hΔ_apply : ∀ (x : Ed') (idx : Fin G.r_star × Fin G.c),
        (Δ_lin x).ofLp idx =
          if h : idx.1 = r ∧ idx.2.val < d' then
            if idx.2.val < d then (Gr : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
            else ((γ * ρ ^ idx.2.val : ℝ) : 𝕜) * x.ofLp ⟨idx.2.val, h.2⟩
          else 0 := fun _ _ => rfl
    let Δ : Ed' →L[𝕜] G.E := Δ_lin.toContinuousLinearMap
    have hΔ_norm : ‖Δ‖ ≤ Gr := by
      have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
        rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
      refine ContinuousLinearMap.opNorm_le_bound _ hGr_pos.le fun x => ?_
      change ‖Δ_lin x‖ ≤ Gr * ‖x‖
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      have hsum : ∑ idx : Fin G.r_star × Fin G.c,
          ‖(Δ_lin x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
          Gr ^ (ENNReal.ofReal p).toReal *
            ∑ i : Fin d', ‖x.ofLp i‖ ^ (ENNReal.ofReal p).toReal := by
        let emb : Fin d' ↪ Fin G.r_star × Fin G.c :=
          ⟨fun i => (r, ⟨i.val, by omega⟩),
           fun i₁ i₂ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hΔ_apply]
          dsimp only [emb, Function.Embedding.coeFn_mk]
          rw [dite_eq_left ⟨rfl, i.isLt⟩]
          split_ifs
          · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hGr_pos,
              Real.mul_rpow hGr_pos.le (norm_nonneg _)]
            exact le_rfl
          · rw [norm_mul, RCLike.norm_ofReal,
              abs_of_pos (mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _)),
              Real.mul_rpow (mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _)).le (norm_nonneg _)]
            have hle : γ * ρ ^ i.val ≤ Gr :=
              calc γ * ρ ^ i.val
                  ≤ γ * ρd' := mul_le_mul_of_nonneg_left
                      (pow_le_pow_right₀ hρ.le i.isLt.le) hγ_pos.le
                _ ≤ Γ := hγ_le1
                _ ≤ Gr := hΓ_le_Gr
            exact mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) hle hp_pos.le)
              (Real.rpow_nonneg (norm_nonneg _) _)
        · intro idx _ hnot
          have hcond : ¬ (idx.1 = r ∧ idx.2.val < d') := by
            rintro ⟨h1, h2⟩
            apply hnot
            exact Finset.mem_map.mpr ⟨⟨idx.2.val, h2⟩, Finset.mem_univ _,
              Prod.ext h1.symm rfl⟩
          rw [hΔ_apply, dite_eq_right hcond, norm_zero, Real.zero_rpow hp_pos.ne']
      simp only [one_div]
      calc (∑ idx, ‖(Δ_lin x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹
          ≤ (Gr ^ (ENNReal.ofReal p).toReal *
              ∑ i, ‖x.ofLp i‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
              hsum (inv_nonneg.mpr hp_pos.le)
        _ = Gr * (∑ i, ‖x.ofLp i‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ := by
            rw [Real.mul_rpow (Real.rpow_nonneg hGr_pos.le _)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
              Real.rpow_rpow_inv hGr_pos.le hp_pos.ne']
    refine ⟨Δ, hΔ_norm, ?_⟩
    have hΔi : ∀ i : Fin d',
        Δ (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
          if i.val < d then (Gr : 𝕜) • G.phi r ⟨i.val, by omega⟩
          else G.gapVec r ⟨i.val, by omega⟩ := by
      have hphi_r : ∀ (a : Fin G.c) (r' : Fin G.r_star) (j : Fin G.c),
          (G.phi r a).ofLp (r', j) = if r' = r ∧ j = a then (1 : 𝕜) else 0 :=
        fun a r' j => by
          change (Pi.single ((r : Fin G.r_star), a) (1 : 𝕜) : (Fin G.r_star × Fin G.c) → 𝕜) (r', j) = _
          rw [Pi.single_apply]
          by_cases h : r' = r ∧ j = a
          · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left h]
          · rw [ite_eq_right (fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩), ite_eq_right h]
      have hgap_r : ∀ (a : Fin G.c) (r' : Fin G.r_star) (j : Fin G.c),
          (G.gapVec r a).ofLp (r', j) =
            ((γ * ρ ^ a.val : ℝ) : 𝕜) * (if r' = r ∧ j = a then (1 : 𝕜) else 0) :=
        fun a r' j => by
          change ((G.γ r * G.ρ ^ a.val : ℝ) : 𝕜) * (G.phi r a).ofLp (r', j) = _
          rw [hphi_r]; rfl
      intro i
      ext ⟨r', j⟩
      change (Δ_lin (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜)))).ofLp (r', j) = _
      rw [hΔ_apply]
      dsimp only
      by_cases h1 : r' = r ∧ j.val < d'
      · rw [dite_eq_left h1]
        by_cases h2 : j.val < d
        · rw [ite_eq_left h2]
          by_cases hi : i.val < d
          · rw [ite_eq_left hi, PiLp.smul_apply, smul_eq_mul, hphi_r]
            change (Gr : 𝕜) * (Pi.single i (1 : 𝕜) : Fin d' → 𝕜) ⟨j.val, h1.2⟩ = _
            by_cases hji : j.val = i.val
            · have hjeq : (⟨j.val, h1.2⟩ : Fin d') = i := Fin.ext hji
              have hjeq2 : j = ⟨i.val, by omega⟩ := Fin.ext hji
              rw [hjeq, Pi.single_eq_same, ite_eq_left ⟨h1.1, hjeq2⟩]
            · have hjne : (⟨j.val, h1.2⟩ : Fin d') ≠ i := fun h => hji (congrArg Fin.val h)
              have hjne2 : j ≠ ⟨i.val, by omega⟩ := fun h => hji (congrArg Fin.val h)
              rw [Pi.single_eq_of_ne hjne, ite_eq_right (fun h => hjne2 h.2)]
          · rw [ite_eq_right hi, hgap_r]
            change (Gr : 𝕜) * (Pi.single i (1 : 𝕜) : Fin d' → 𝕜) ⟨j.val, h1.2⟩ = _
            have hji : j.val ≠ i.val := by omega
            have hjne : (⟨j.val, h1.2⟩ : Fin d') ≠ i := fun h => hji (congrArg Fin.val h)
            have hjne2 : j ≠ ⟨i.val, by omega⟩ := fun h => hji (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne hjne, ite_eq_right (fun h => hjne2 h.2), mul_zero, mul_zero]
        · rw [ite_eq_right h2]
          by_cases hi : i.val < d
          · rw [ite_eq_left hi, PiLp.smul_apply, smul_eq_mul, hphi_r]
            change ((γ * ρ ^ j.val : ℝ) : 𝕜) * (Pi.single i (1 : 𝕜) : Fin d' → 𝕜) ⟨j.val, h1.2⟩ = _
            have hji : j.val ≠ i.val := by omega
            have hjne : (⟨j.val, h1.2⟩ : Fin d') ≠ i := fun h => hji (congrArg Fin.val h)
            have hjne2 : j ≠ ⟨i.val, by omega⟩ := fun h => hji (congrArg Fin.val h)
            rw [Pi.single_eq_of_ne hjne, ite_eq_right (fun h => hjne2 h.2), mul_zero, mul_zero]
          · rw [ite_eq_right hi, hgap_r]
            change ((γ * ρ ^ j.val : ℝ) : 𝕜) * (Pi.single i (1 : 𝕜) : Fin d' → 𝕜) ⟨j.val, h1.2⟩ = _
            by_cases hji : j.val = i.val
            · have hjeq : (⟨j.val, h1.2⟩ : Fin d') = i := Fin.ext hji
              have hjeq2 : j = ⟨i.val, by omega⟩ := Fin.ext hji
              rw [hjeq, Pi.single_eq_same, ite_eq_left ⟨h1.1, hjeq2⟩, mul_one, mul_one, hji]
            · have hjne : (⟨j.val, h1.2⟩ : Fin d') ≠ i := fun h => hji (congrArg Fin.val h)
              have hjne2 : j ≠ ⟨i.val, by omega⟩ := fun h => hji (congrArg Fin.val h)
              rw [Pi.single_eq_of_ne hjne, ite_eq_right (fun h => hjne2 h.2), mul_zero, mul_zero]
      · rw [dite_eq_right h1]
        by_cases hi : i.val < d
        · rw [ite_eq_left hi, PiLp.smul_apply, smul_eq_mul, hphi_r,
            ite_eq_right (fun h => h1 ⟨h.1, by have := congrArg Fin.val h.2; dsimp at this; omega⟩), mul_zero]
        · rw [ite_eq_right hi, hgap_r,
            ite_eq_right (fun h => h1 ⟨h.1, by have := congrArg Fin.val h.2; dsimp at this; omega⟩), mul_zero]
    have hbasis : ∀ i : Fin d',
        Υ r (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
          ((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜)) •
            (Υ ⟨r.val - 1, by omega⟩
              (L_op (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))))) +
          Δ (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) := by
      intro i
      rw [hΥ_single r i, hΔi i]
      by_cases hi : i.val < d
      · rw [ite_eq_left hi, G.chainVec_rec_head r (hr_rec r hr) hi]
        have hproj : projHead p 𝕜 d' d (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
            WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜)) := by
          ext j; change (if j.val < d then _ else 0) = _
          simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
        have hL_eval : L_op (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
            ∑ j : Fin (l + 1), q.coeff j.val •
              (if h : i.val + j.val < d' then
                WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val + j.val, h⟩ (1 : 𝕜))
              else 0) := by
          change aeval (truncShift p 𝕜 d') q
            (projHead p 𝕜 d' d (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜)))) = _
          rw [hproj, aeval_eq_sum_support, _root_.sum_apply]
          have hsub : q.support ⊆ Finset.range (l + 1) := fun k hk => by
            rw [Finset.mem_range]
            exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk)
              (Nat.lt_succ_of_le (le_max_right _ _))
          rw [Finset.sum_subset hsub fun k _ hk => by
            rw [Polynomial.notMem_support_iff.mp hk, zero_smul, _root_.zero_apply]]
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ => ?_
          change q.coeff j.val • (truncShift p 𝕜 d' ^ j.val)
            (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) = _
          rw [truncShift_pow_single]
        have hsum_f : ∀ (f : Ed' →L[𝕜] G.E) (g : Fin (l + 1) → Ed'),
            f (∑ j : Fin (l + 1), g j) = ∑ j : Fin (l + 1), f (g j) :=
          fun f g => map_sum f g Finset.univ
        have hsmul_f : ∀ (f : Ed' →L[𝕜] G.E) (c : 𝕜) (v : Ed'), f (c • v) = c • f v :=
          fun f c v => map_smul f c v
        rw [hL_eval, hsum_f, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : i.val + j.val < d' := by have := j.isLt; omega
        rw [dite_eq_left hlt, hsmul_f,
          hΥ_single ⟨r.val - 1, by omega⟩ ⟨i.val + j.val, hlt⟩,
          Polynomial.coeff_smul, smul_eq_mul, mul_smul]
      · rw [ite_eq_right hi, G.chainVec_rec_gap r (hr_rec r hr) (not_lt.mp hi)]
        have hproj : projHead p 𝕜 d' d (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) = 0 := by
          ext j; change (if j.val < d then _ else 0) = 0
          simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
        have hL0 : L_op (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) = 0 := by
          change aeval (truncShift p 𝕜 d') q
            (projHead p 𝕜 d' d (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜)))) = 0
          rw [hproj, map_zero]
        have hzero_f : ∀ (f : Ed' →L[𝕜] G.E), f 0 = 0 := fun f => map_zero f
        rw [hL0, hzero_f, smul_zero, zero_add]
    apply ContinuousLinearMap.ext; intro x
    have hx : x = ∑ i : Fin d', x.ofLp i • WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜)) := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hlin_sum : ∀ (T : Ed' →L[𝕜] G.E),
        T x = ∑ i : Fin d', x.ofLp i • T (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) := by
      intro T
      calc T x
          = T (∑ i : Fin d', x.ofLp i • WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) :=
            congrArg T hx
        _ = ∑ i : Fin d', x.ofLp i • T (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul T _ _
    rw [hlin_sum, hlin_sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (x.ofLp i • ·) (hbasis i)
  -- Bound ‖Υ 0‖ ≤ κ' + 1
  have hΥ0_norm : ‖Υ ⟨0, by omega⟩‖ ≤ b.kappa' + 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [b.kappa'_nonneg]) fun x => ?_
    have heq : Υ ⟨0, by omega⟩ x =
        (∑ i : Fin d, x.ofLp ⟨i.val, by omega⟩ • G.Jrow r0 ((b.t ^ i.val) b.e)) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin d' => d ≤ i.val),
          x.ofLp i • G.gapVec r0 ⟨i.val, by omega⟩) := by
      change ∑ i : Fin d', x.ofLp i • G.chainVec 0 ⟨i.val, by omega⟩ = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d' => i.val < d)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin d))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
          (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
          (fun i hi => ?_)
        have hlt : i.val < G.b.d := (Finset.mem_filter.mp hi).2
        rw [show (0 : ℕ) = r0.val from rfl,
          G.chainVec_copy_head r0 hr0_copy (i := ⟨i.val, by omega⟩) hlt,
          RCLike.ofReal_one, one_smul]
        rfl
      · refine Finset.sum_congr (by ext i; simp [not_lt]) fun i hi => ?_
        have hle : G.b.d ≤ i.val := (Finset.mem_filter.mp hi).2
        rw [show (0 : ℕ) = r0.val from rfl,
          G.chainVec_copy_gap r0 hr0_copy (i := ⟨i.val, by omega⟩) hle]
    rw [heq]
    have h1 : ‖∑ i : Fin d, x.ofLp ⟨i.val, by omega⟩ • G.Jrow r0 ((b.t ^ i.val) b.e)‖ ≤
        b.kappa' * ‖x‖ := by
      rw [Block.kappa', Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, show ‖(G.Jrow r0) ((b.t ^ i.val) b.e)‖ = ‖(b.t ^ i.val) b.e‖ from
        (G.Jrow r0).norm_map _]
      exact (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x ⟨i.val, by omega⟩)
        (norm_nonneg _)).trans_eq (mul_comm _ _)
    have h2 : ‖∑ i ∈ Finset.univ.filter (fun i : Fin d' => d ≤ i.val),
        x.ofLp i • G.gapVec r0 ⟨i.val, by omega⟩‖ ≤ ‖x‖ := by
      have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
        rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
      have hphi_r : ∀ (a : Fin G.c) (r' : Fin G.r_star) (j : Fin G.c),
          (G.phi r0 a).ofLp (r', j) = if r' = r0 ∧ j = a then (1 : 𝕜) else 0 :=
        fun a r' j => by
          change (Pi.single ((r0 : Fin G.r_star), a) (1 : 𝕜) : (Fin G.r_star × Fin G.c) → 𝕜) (r', j) = _
          rw [Pi.single_apply]
          by_cases h : r' = r0 ∧ j = a
          · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left h]
          · rw [ite_eq_right (fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩), ite_eq_right h]
      have hgap_r : ∀ (a : Fin G.c) (r' : Fin G.r_star) (j : Fin G.c),
          (G.gapVec r0 a).ofLp (r', j) =
            ((γ * ρ ^ a.val : ℝ) : 𝕜) * (if r' = r0 ∧ j = a then (1 : 𝕜) else 0) :=
        fun a r' j => by
          change ((G.γ r0 * G.ρ ^ a.val : ℝ) : 𝕜) * (G.phi r0 a).ofLp (r', j) = _
          rw [hphi_r]; rfl
      rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
      simp only [one_div]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        ?_ (inv_nonneg.mpr hp_pos.le)
      let emb : Fin d' ↪ Fin G.r_star × Fin G.c :=
        ⟨fun i => (r0, ⟨i.val, by omega⟩),
         fun _ _ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_le_sum fun i _ => ?_
        have hval : (∑ j ∈ Finset.univ.filter (fun j : Fin d' => d ≤ j.val),
            x.ofLp j • G.gapVec r0 ⟨j.val, by omega⟩).ofLp (emb i) =
            if d ≤ i.val then ((γ * ρ ^ i.val : ℝ) : 𝕜) * x.ofLp i else 0 := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          by_cases hdi : d ≤ i.val
          · rw [ite_eq_left hdi, Finset.sum_eq_single i]
            · rw [PiLp.smul_apply, smul_eq_mul, hgap_r, ite_eq_left ⟨rfl, rfl⟩, mul_one, mul_comm]
            · intro j _ hji
              rw [PiLp.smul_apply, smul_eq_mul, hgap_r,
                ite_eq_right (fun h => hji (Fin.ext (by
                  have := congrArg Fin.val h.2
                  dsimp only [emb, Function.Embedding.coeFn_mk] at this
                  exact this.symm))),
                mul_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩) h
          · rw [ite_eq_right hdi]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hdj := (Finset.mem_filter.mp hj).2
            rw [PiLp.smul_apply, smul_eq_mul, hgap_r,
              ite_eq_right (fun h => hdi (by
                have := congrArg Fin.val h.2
                dsimp only [emb, Function.Embedding.coeFn_mk] at this
                exact this ▸ hdj)),
              mul_zero, mul_zero]
        rw [hval]
        split_ifs
        · rw [norm_mul, RCLike.norm_ofReal,
            abs_of_pos (mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _))]
          have hle1 : γ * ρ ^ i.val ≤ 1 :=
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ.le i.isLt.le) hγ_pos.le).trans
              (hγ_le1.trans hΓ_le_one)
          exact Real.rpow_le_rpow
            (mul_nonneg (mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _)).le (norm_nonneg _))
            (mul_le_of_le_one_left (norm_nonneg (x.ofLp i)) hle1) hp_pos.le
        · rw [norm_zero, Real.zero_rpow hp_pos.ne']
          exact Real.rpow_nonneg (norm_nonneg _) _
      · intro idx _ hnot
        have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin d' => d ≤ j.val),
            x.ofLp j • G.gapVec r0 ⟨j.val, by omega⟩).ofLp idx = 0 := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [PiLp.smul_apply, smul_eq_mul, hgap_r]
          by_cases hcond : idx.1 = r0 ∧ idx.2 = ⟨j.val, by omega⟩
          · exfalso; apply hnot
            exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, Prod.ext hcond.1.symm hcond.2.symm⟩
          · rw [ite_eq_right hcond, mul_zero, mul_zero]
        rw [hz, norm_zero, Real.zero_rpow hp_pos.ne']
    exact (norm_add_le _ _).trans (by linarith)
  -- Bound ‖Υ r‖ / G_r ≤ K₁ for all 1 ≤ r ≤ m (eq. (4.4))
  have hΥ_bound : ∀ (r : Fin (m + 1)), 0 < r.val →
      ‖Υ r‖ ≤ K₁ * (Γ * ϑ ^ (r.val - 1)) := by
    have hiter : ∀ k : ℕ, (hk : k ≤ m) →
        ‖Υ ⟨k, by omega⟩‖ ≤
          M ^ k * (b.kappa' + 1) + ∑ j ∈ Finset.range k, (Γ * ϑ ^ j) * M ^ (k - 1 - j) := by
      intro k
      induction k with
      | zero =>
          intro _; simp; exact hΥ0_norm
      | succ k ih =>
          intro hk
          obtain ⟨Δ, hΔ, heq⟩ := hΥ_rec ⟨k + 1, by omega⟩ (Nat.succ_pos k)
          have hw_le : ‖(((m - (k + 1) : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜)‖ ≤ 1 := by
            rw [norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
            exact div_le_one_of_le₀ (by exact_mod_cast (by omega : m - (k + 1) ≤ m - 1)) hm1_rpos.le
          have h1 : ‖Υ ⟨k + 1, by omega⟩‖ ≤ ‖Υ ⟨k, by omega⟩‖ * M + Γ * ϑ ^ k := by
            rw [heq]
            refine (norm_add_le _ _).trans (add_le_add ?_ hΔ)
            rw [norm_smul]
            calc ‖(((m - (k + 1) : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜)‖ *
                    ‖Υ ⟨k, by omega⟩ ∘L L_op‖
                ≤ 1 * (‖Υ ⟨k, by omega⟩‖ * ‖L_op‖) :=
                  mul_le_mul hw_le (ContinuousLinearMap.opNorm_comp_le _ _)
                    (norm_nonneg _) zero_le_one
              _ ≤ ‖Υ ⟨k, by omega⟩‖ * M := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left hL_norm (norm_nonneg _)
          have hprev := ih (by omega)
          rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
          have hsum_mul : (∑ j ∈ Finset.range k, (Γ * ϑ ^ j) * M ^ (k - 1 - j)) * M =
              ∑ j ∈ Finset.range k, (Γ * ϑ ^ j) * M ^ (k - j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega]
          have hmul := mul_le_mul_of_nonneg_right hprev hM0
          rw [add_mul, hsum_mul, mul_right_comm (M ^ k), ← pow_succ] at hmul
          linarith
    intro r hr
    have h1 := hiter r.val (by omega)
    have hGr_pos : 0 < Γ * ϑ ^ (r.val - 1) := mul_pos hΓ_pos (pow_pos hϑpos _)
    have ht1 : M ^ r.val * (b.kappa' + 1) ≤ (ϑ * (b.kappa' + 1) / Γ) * (Γ * ϑ ^ (r.val - 1)) := by
      have hpow : M ^ r.val ≤ ϑ ^ r.val := pow_le_pow_left₀ hM0 (by linarith) _
      have heq : (ϑ * (b.kappa' + 1) / Γ) * (Γ * ϑ ^ (r.val - 1)) = ϑ ^ r.val * (b.kappa' + 1) := by
        have hϑeq : ϑ * ϑ ^ (r.val - 1) = ϑ ^ r.val := by
          rw [← pow_succ', Nat.sub_add_cancel hr]
        field_simp [hΓ_pos.ne']
        rw [← hϑeq]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right hpow (by linarith [b.kappa'_nonneg])
    have ht2 : ∑ j ∈ Finset.range r.val, (Γ * ϑ ^ j) * M ^ (r.val - 1 - j) ≤
        ϑ * (Γ * ϑ ^ (r.val - 1)) := by
      have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (M / ϑ) ^ j ≤ ϑ := by
        intro n
        have hlt : M / ϑ < 1 := (div_lt_one hϑpos).mpr (by linarith)
        have h0 : 0 ≤ M / ϑ := div_nonneg hM0 hϑpos.le
        have hsum_eq : (1 - M / ϑ) * ∑ j ∈ Finset.range n, (M / ϑ) ^ j = 1 - (M / ϑ) ^ n := by
          linarith [geom_sum_mul_neg (M / ϑ) n]
        have h1sub : 1 - M / ϑ = 1 / ϑ := by field_simp [hϑpos.ne']; ring
        rw [h1sub] at hsum_eq
        have hle1 : 1 - (M / ϑ) ^ n ≤ 1 := by linarith [pow_nonneg h0 n]
        have : 1 / ϑ * ∑ j ∈ Finset.range n, (M / ϑ) ^ j ≤ 1 := hsum_eq.le.trans hle1
        have := mul_le_mul_of_nonneg_left this hϑpos.le
        field_simp [hϑpos.ne'] at this
        linarith
      have heq_sum : ∑ j ∈ Finset.range r.val, (Γ * ϑ ^ j) * M ^ (r.val - 1 - j) =
          (Γ * ϑ ^ (r.val - 1)) * ∑ j ∈ Finset.range r.val, (M / ϑ) ^ j := by
        rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun j => Γ * ϑ ^ (r.val - 1) * (M / ϑ) ^ j) r.val]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hpow_ϑ : ϑ ^ j * ϑ ^ (r.val - 1 - j) = ϑ ^ (r.val - 1) := by
          rw [← pow_add, show j + (r.val - 1 - j) = r.val - 1 by omega]
        rw [div_pow]
        have hsub : ϑ ^ (r.val - 1 - j) ≠ 0 := (pow_pos hϑpos _).ne'
        calc (Γ * ϑ ^ j) * M ^ (r.val - 1 - j)
            = Γ * ϑ ^ j * ϑ ^ (r.val - 1 - j) * (M ^ (r.val - 1 - j) / ϑ ^ (r.val - 1 - j)) := by
                field_simp [hsub]
          _ = Γ * ϑ ^ (r.val - 1) * (M ^ (r.val - 1 - j) / ϑ ^ (r.val - 1 - j)) := by
                rw [mul_assoc Γ, hpow_ϑ]
      rw [heq_sum]
      calc (Γ * ϑ ^ (r.val - 1)) * ∑ j ∈ Finset.range r.val, (M / ϑ) ^ j
          ≤ (Γ * ϑ ^ (r.val - 1)) * ϑ := mul_le_mul_of_nonneg_left (hgeom r.val) hGr_pos.le
        _ = ϑ * (Γ * ϑ ^ (r.val - 1)) := mul_comm _ _
    have hK₁_eq : K₁ * (Γ * ϑ ^ (r.val - 1)) =
        (ϑ * (b.kappa' + 1) / Γ) * (Γ * ϑ ^ (r.val - 1)) + ϑ * (Γ * ϑ ^ (r.val - 1)) := by
      dsimp only [K₁]; ring
    linarith
  exact hΥ_bound

private theorem conv_beta_le (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    {ρ Γ γ δ : ℝ} (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ)
    (hγ_le3 : b.kappa * γ * ρ ^ (b.d + max 1 q.natDegree) +
      (m : ℝ) * (γ * ρ ^ (b.d + max 1 q.natDegree) * (1 + polyL1Norm q) / Γ) ≤ δ / 2)
    (hc_bound :
      let ϑ := polyL1Norm q + 1
      let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
      (m : ℝ) * (K₁ * (Γ * ϑ ^ (m - 1)) / (γ * ρ ^ (c - 1))) ≤ δ / 2)
    (hΥ_bound :
      let ϑ := polyL1Norm q + 1
      let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
      ∀ (r : Fin (m + 1)), 0 < r.val →
        ‖convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos r‖ ≤ K₁ * (Γ * ϑ ^ (r.val - 1))) :
    (convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos).beta ≤ δ := by
  let d := b.d
  let l := max 1 q.natDegree
  let d' := d + l
  let M := polyL1Norm q
  let ϑ := M + 1
  let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
  let ρd' := ρ ^ d'
  have hM0 : 0 ≤ M := polyL1Norm_nonneg q
  have hϑ1 : 1 ≤ ϑ := by linarith
  have hϑpos : 0 < ϑ := by linarith
  have hκ_pos : 0 < b.kappa := b.kappa_pos
  have hK₁_pos : 0 < K₁ := by have := b.kappa'_nonneg; positivity
  have hp_pos : 0 < p := GridSpec.p_pos
  have hm1_rpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hGr : G.r_star = m + 1 := rfl
  have hGc : G.c = c := rfl
  have hGl : G.l = l := rfl
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  obtain ⟨hr0_copy, hr_rec, _, _⟩ := convGrid_props b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let Υ : Fin (m + 1) → (convEd' p 𝕜 b q →L[𝕜] G.E) := convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hΥ_single : ∀ (r : Fin (m + 1)) (i : Fin d'),
      Υ r (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
        G.chainVec r.val ⟨i.val, by omega⟩ :=
    convΥ_single b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  -- Bound the boundary sum β ≤ δ
  have hcopy_bd : G.headBoundary r0 ≤ b.kappa * γ * ρd' := by
    unfold GridSpec.headBoundary
    rw [hr0_copy]
    simp only [div_one]
    have h1 : b.lastXiNorm ≤ b.kappa := b.norm_xi_last_le_kappa
    have h2 : ρ ^ d ≤ ρd' := pow_le_pow_right₀ hρ.le (by omega)
    have h3 : b.lastXiNorm * γ ≤ b.kappa * γ := mul_le_mul_of_nonneg_right h1 hγ_pos.le
    exact mul_le_mul h3 h2 (pow_nonneg (lt_trans zero_lt_one hρ).le _) (mul_nonneg hκ_pos.le hγ_pos.le)
  have hrec_bd : ∀ r : Fin G.r_star, 0 < r.val →
      G.headBoundary r ≤ γ * ρd' * (1 + M) / Γ := by
    intro r hr
    unfold GridSpec.headBoundary
    rw [hr_rec r hr]
    have hGr_pos : 0 < Γ * ϑ ^ (r.val - 1) := mul_pos hΓ_pos (pow_pos hϑpos _)
    have hΓ_le_Gr : Γ ≤ Γ * ϑ ^ (r.val - 1) := le_mul_of_one_le_right hΓ_pos.le (one_le_pow₀ hϑ1)
    have hnum : ‖G.gapVec r ⟨d, by omega⟩ -
        ∑ j : Fin (l + 1), ((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) • q).coeff j.val •
          G.chainVec (r.val - 1) ⟨d + j.val, by have := j.isLt; omega⟩‖ ≤
        γ * ρd' * (1 + M) := by
      refine (norm_sub_le _ _).trans ?_
      have hg_le : ‖G.gapVec r ⟨d, by omega⟩‖ ≤ γ * ρd' := by
        rw [G.norm_gapVec]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ.le (show d ≤ d' by change d ≤ d + l; omega)) hγ_pos.le
      have hsum_le : ‖∑ j : Fin (l + 1),
          ((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) • q).coeff j.val •
            G.chainVec (r.val - 1) ⟨d + j.val, by have := j.isLt; omega⟩‖ ≤
          γ * ρd' * M := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ j : Fin (l + 1),
            ‖((((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) • q).coeff j.val •
              G.chainVec (r.val - 1) ⟨d + j.val, by have := j.isLt; omega⟩‖ ≤
            ‖q.coeff j.val‖ * (γ * ρd') := by
          intro j
          rw [norm_smul, Polynomial.coeff_smul, norm_smul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
          have hw_le : ((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast (by omega : m - r.val ≤ m - 1)) hm1_rpos.le
          have hch_gap : G.chainVec (r.val - 1) ⟨d + j.val, by have := j.isLt; omega⟩ =
              G.gapVec ⟨r.val - 1, by omega⟩ ⟨d + j.val, by have := j.isLt; omega⟩ := by
            exact G.chainVec_gap ⟨r.val - 1, by omega⟩ (by
              unfold GridSpec.headLen
              dsimp only [G, convGrid]
              by_cases h0 : r.val - 1 = 0
              · rw [ite_eq_left h0]; dsimp only [d]; omega
              · rw [ite_eq_right h0]; dsimp only [d]; omega)
          rw [hch_gap, G.norm_gapVec]
          have hρ_le : ρ ^ (d + j.val) ≤ ρd' :=
            pow_le_pow_right₀ hρ.le (by have := j.isLt; change d + j.val ≤ d + l; omega)
          exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hw_le)
            (mul_le_mul_of_nonneg_left hρ_le hγ_pos.le)
            (mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _)).le (norm_nonneg _)
        refine (Finset.sum_le_sum fun j _ => hterm j).trans_eq ?_
        rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => ‖q.coeff k‖),
          ← polyL1Norm_eq_sum_range q (Nat.lt_succ_of_le (le_max_right _ _)), mul_comm]
      linarith
    exact (div_le_div_of_nonneg_right hnum hGr_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hΓ_pos hΓ_le_Gr)
  have hend_bd : ∀ r : Fin G.r_star,
      G.endBoundary r ≤
        if r.val + 1 < G.r_star then K₁ * (Γ * ϑ ^ (m - 1)) / (γ * ρ ^ (c - 1)) else 0 := by
    intro r
    unfold GridSpec.endBoundary
    by_cases hlt : r.val + 1 < G.r_star
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      have hnorm_ch : ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖ ≤ K₁ * (Γ * ϑ ^ (m - 1)) := by
        have heq := hΥ_single ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩
        have h1 : ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖ ≤ ‖Υ ⟨r.val + 1, by omega⟩‖ := by
          rw [← heq]
          refine ((Υ _).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
          have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
            rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
          rw [PiLp.norm_eq_sum hp_pos, Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [Real.one_rpow]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi, Real.zero_rpow hp_pos.ne']
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 := hΥ_bound ⟨r.val + 1, by omega⟩ (Nat.succ_pos _)
        have h3 : ϑ ^ r.val ≤ ϑ ^ (m - 1) := pow_le_pow_right₀ hϑ1 (by omega)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 hΓ_pos.le) hK₁_pos.le))
      exact div_le_div_of_nonneg_right hnorm_ch
        (mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _)).le
    · rw [ite_eq_right hlt, ite_eq_right hlt]
  have hhead_sum : ∑ r : Fin G.r_star, G.headBoundary r ≤
      b.kappa * γ * ρd' + (m : ℝ) * (γ * ρd' * (1 + M) / Γ) := by
    rw [← Finset.add_sum_erase Finset.univ G.headBoundary (Finset.mem_univ r0)]
    refine add_le_add hcopy_bd ?_
    have hcard : (Finset.univ.erase r0).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    refine (Finset.sum_le_sum fun r hr => hrec_bd r (Nat.pos_of_ne_zero fun h =>
      (Finset.mem_erase.mp hr).1 (Fin.ext h))).trans_eq ?_
    simp [hcard]
  have hend_sum : ∑ r : Fin G.r_star, G.endBoundary r ≤
      (m : ℝ) * (K₁ * (Γ * ϑ ^ (m - 1)) / (γ * ρ ^ (c - 1))) := by
    have hcard : (Finset.univ.filter (fun r : Fin G.r_star => r.val + 1 < G.r_star)).card = m := by
      rw [← Finset.card_range m]
      exact Finset.card_bij (fun r _ => r.val)
        (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
        (fun _ _ _ _ h => Fin.ext h)
        (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Finset.mem_range] at hk; change k + 1 < m + 1; omega⟩, rfl⟩)
    refine (Finset.sum_le_sum fun r _ => hend_bd r).trans_eq ?_
    rw [← Finset.sum_filter]
    simp [hcard]
  have hβ_le : G.beta ≤ δ := by
    unfold GridSpec.beta
    have hadd := add_le_add hhead_sum hend_sum
    linarith
  exact hβ_le

private def convIdealA (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    (ρ Γ γ : ℝ) (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ) :
    (convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos).E →L[𝕜]
      (convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos).E :=
  let d := b.d
  let ϑ := polyL1Norm q + 1
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  let P : G.E →L[𝕜] b.K := G.Prow r0
  let A_lin : G.E →ₗ[𝕜] G.E :=
    { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun idx =>
        if h0 : idx.1.val = 0 then
          if hi : idx.2.val < d then
            (b.e_coord (aeval b.t q (P x))).ofLp ⟨idx.2.val, hi⟩
          else 0
        else if hi : idx.2.val < d then
          if h1 : idx.1.val = 1 then 0
          else (ϑ : 𝕜) * x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)
        else
          x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)
      map_add' := fun x y => by
        ext idx
        conv_rhs => rw [PiLp.add_apply]
        dsimp only
        by_cases h0 : idx.1.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi,
              map_add, map_add, map_add, PiLp.add_apply]
          · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hi, add_zero]
        · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
            by_cases h1 : idx.1.val = 1
            · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h1, add_zero]
            · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1,
                PiLp.add_apply, mul_add]
          · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hi, PiLp.add_apply]
      map_smul' := fun a x => by
        ext idx
        rw [RingHom.id_apply]
        conv_rhs => rw [PiLp.smul_apply, smul_eq_mul]
        dsimp only
        by_cases h0 : idx.1.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi,
              map_smul, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
          · rw [dite_eq_right hi, dite_eq_right hi, mul_zero]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi]
            by_cases h1 : idx.1.val = 1
            · rw [dite_eq_left h1, dite_eq_left h1, mul_zero]
            · rw [dite_eq_right h1, dite_eq_right h1,
                PiLp.smul_apply, smul_eq_mul, mul_left_comm]
          · rw [dite_eq_right hi, dite_eq_right hi, PiLp.smul_apply, smul_eq_mul] }
  A_lin.toContinuousLinearMap

private theorem convIdealA_props (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    {ρ Γ γ : ℝ} (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ) :
    let d := b.d
    let ϑ := polyL1Norm q + 1
    let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
    let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
    let J : b.K →ₗᵢ[𝕜] G.E := G.Jrow r0
    let P : G.E →L[𝕜] b.K := G.Prow r0
    let A := convIdealA b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
    (∀ v : b.K, A (J v) = J (aeval b.t q v)) ∧
    (∀ x : G.E, P (A x) = aeval b.t q (P x)) ∧
    (∀ (r : Fin G.r_star), 0 < r.val → (hr2 : r.val < m) → ∀ (i : Fin G.c), i.val < d →
      A (G.phi r i) = (ϑ : 𝕜) • G.phi ⟨r.val + 1, by
        change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩ i) ∧
    (∀ (r : Fin G.r_star) (i : Fin G.c), d ≤ i.val →
      A (G.phi r i) = if h : r.val < m then G.phi ⟨r.val + 1, by
        change r.val + 1 < m + 1; exact Nat.add_lt_add_right h 1⟩ i else 0) ∧
    (∀ (i : Fin G.c), i.val < d →
      A (G.phi ⟨m, by change m < m + 1; omega⟩ i) = 0) ∧
    (‖A‖ ≤ max ‖aeval b.t q‖ ϑ) := by
  let d := b.d
  let M := polyL1Norm q
  let ϑ := M + 1
  have hM0 : 0 ≤ M := polyL1Norm_nonneg q
  have hϑ1 : 1 ≤ ϑ := by linarith
  have hϑpos : 0 < ϑ := by linarith
  have hp_pos : 0 < p := GridSpec.p_pos
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hGr : G.r_star = m + 1 := rfl
  have hGc : G.c = c := rfl
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  obtain ⟨hr0_copy, hr_rec, _, _⟩ := convGrid_props b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let J : b.K →ₗᵢ[𝕜] G.E := G.Jrow r0
  let P : G.E →L[𝕜] b.K := G.Prow r0
  let A_lin : G.E →ₗ[𝕜] G.E :=
    { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun idx =>
        if h0 : idx.1.val = 0 then
          if hi : idx.2.val < d then
            (b.e_coord (aeval b.t q (P x))).ofLp ⟨idx.2.val, hi⟩
          else 0
        else if hi : idx.2.val < d then
          if h1 : idx.1.val = 1 then 0
          else (ϑ : 𝕜) * x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)
        else
          x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)
      map_add' := fun x y => by
        ext idx
        conv_rhs => rw [PiLp.add_apply]
        dsimp only
        by_cases h0 : idx.1.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi,
              map_add, map_add, map_add, PiLp.add_apply]
          · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hi, add_zero]
        · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi, dite_eq_left hi]
            by_cases h1 : idx.1.val = 1
            · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h1, add_zero]
            · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1,
                PiLp.add_apply, mul_add]
          · rw [dite_eq_right hi, dite_eq_right hi, dite_eq_right hi, PiLp.add_apply]
      map_smul' := fun a x => by
        ext idx
        rw [RingHom.id_apply]
        conv_rhs => rw [PiLp.smul_apply, smul_eq_mul]
        dsimp only
        by_cases h0 : idx.1.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi,
              map_smul, map_smul, map_smul, PiLp.smul_apply, smul_eq_mul]
          · rw [dite_eq_right hi, dite_eq_right hi, mul_zero]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases hi : idx.2.val < d
          · rw [dite_eq_left hi, dite_eq_left hi]
            by_cases h1 : idx.1.val = 1
            · rw [dite_eq_left h1, dite_eq_left h1, mul_zero]
            · rw [dite_eq_right h1, dite_eq_right h1,
                PiLp.smul_apply, smul_eq_mul, mul_left_comm]
          · rw [dite_eq_right hi, dite_eq_right hi, PiLp.smul_apply, smul_eq_mul] }
  let A : G.E →L[𝕜] G.E := A_lin.toContinuousLinearMap
  change (∀ v : b.K, A (J v) = J (aeval b.t q v)) ∧
    (∀ x : G.E, P (A x) = aeval b.t q (P x)) ∧
    (∀ (r : Fin G.r_star), 0 < r.val → (hr2 : r.val < m) → ∀ (i : Fin G.c), i.val < d →
      A (G.phi r i) = (ϑ : 𝕜) • G.phi ⟨r.val + 1, by
        change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩ i) ∧
    (∀ (r : Fin G.r_star) (i : Fin G.c), d ≤ i.val →
      A (G.phi r i) = if h : r.val < m then G.phi ⟨r.val + 1, by
        change r.val + 1 < m + 1; exact Nat.add_lt_add_right h 1⟩ i else 0) ∧
    (∀ (i : Fin G.c), i.val < d → A (G.phi ⟨m, by rw [hGr]; omega⟩ i) = 0) ∧
    (‖A‖ ≤ max ‖aeval b.t q‖ ϑ)
  have hphi_val : ∀ (a : Fin G.r_star) (c₁ : Fin G.c) (a' : Fin G.r_star) (c₂ : Fin G.c),
      (G.phi a c₁).ofLp (a', c₂) = if a' = a ∧ c₂ = c₁ then (1 : 𝕜) else 0 :=
    fun a c₁ a' c₂ => by
      change (Pi.single (a, c₁) (1 : 𝕜) : (Fin G.r_star × Fin G.c) → 𝕜) (a', c₂) = _
      rw [Pi.single_apply]
      by_cases h : a' = a ∧ c₂ = c₁
      · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left h]
      · rw [ite_eq_right (fun heq => h ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩), ite_eq_right h]
  have hJ_app : ∀ (v : b.K) (a : Fin G.r_star) (c₁ : Fin G.c),
      (G.Jrow r0 v).ofLp (a, c₁) =
        if h : a = r0 ∧ c₁.val < d then (b.e_coord v).ofLp ⟨c₁.val, h.2⟩ else 0 :=
    fun _ _ _ => rfl
  have hA_J : ∀ v : b.K, A (J v) = J (aeval b.t q v) := by
    intro v; ext ⟨r, i⟩
    dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, J]
    by_cases hr0 : r.val = 0
    · have hr_eq : r = r0 := Fin.ext hr0
      rw [dite_eq_left hr0]
      change (if hi : i.val < d then (b.e_coord (aeval b.t q (P (G.Jrow r0 v)))).ofLp ⟨i.val, hi⟩ else 0) =
        if h : r = r0 ∧ i.val < d then (b.e_coord (aeval b.t q v)).ofLp ⟨i.val, h.2⟩ else 0
      by_cases hi : i.val < d
      · rw [dite_eq_left hi, dite_eq_left ⟨hr_eq, hi⟩]
        exact congrArg (fun u : b.K => (b.e_coord (aeval b.t q u)).ofLp ⟨i.val, hi⟩)
          (G.Prow_Jrow_self r0 v)
      · rw [dite_eq_right hi, dite_eq_right (fun h => hi h.2)]
    · have hr_ne : r ≠ r0 := fun h => hr0 (congrArg Fin.val h)
      rw [dite_eq_right hr0]
      change (if hi : i.val < d then if h1 : r.val = 1 then 0 else (ϑ : 𝕜) * (G.Jrow r0 v).ofLp (⟨r.val - 1, by omega⟩, i)
          else (G.Jrow r0 v).ofLp (⟨r.val - 1, by omega⟩, i)) =
        if h : r = r0 ∧ i.val < d then (b.e_coord (aeval b.t q v)).ofLp ⟨i.val, h.2⟩ else 0
      conv_rhs => rw [dite_eq_right (fun h => hr_ne h.1)]
      by_cases hi : i.val < d
      · rw [dite_eq_left hi]
        by_cases h1 : r.val = 1
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1, hJ_app v ⟨r.val - 1, by omega⟩ i,
            dite_eq_right (by rintro ⟨h, _⟩; have := congrArg Fin.val h; change r.val - 1 = 0 at this; omega),
            mul_zero]
      · rw [dite_eq_right hi, hJ_app v ⟨r.val - 1, by omega⟩ i,
          dite_eq_right (by rintro ⟨_, h⟩; exact hi h)]
  have hP_A : ∀ x : G.E, P (A x) = aeval b.t q (P x) := by
    intro x
    apply b.e_coord.injective
    ext i
    rw [show P (A x) = b.e_coord.symm (WithLp.toLp (ENNReal.ofReal p)
        (fun j : Fin b.d => (A x).ofLp (r0, ⟨j.val, by omega⟩))) from rfl,
      LinearIsometryEquiv.apply_symm_apply]
    change (A x).ofLp (r0, ⟨i.val, by omega⟩) = _
    dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [dite_eq_left (rfl : r0.val = 0), dite_eq_left i.isLt]
  have hA_phi_rec : ∀ (r : Fin G.r_star), 0 < r.val → (hr2 : r.val < m) →
      ∀ (i : Fin G.c), i.val < d →
      A (G.phi r i) = (ϑ : 𝕜) • G.phi ⟨r.val + 1, by
        change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩ i := by
    intro r hr1 hr2 i hi
    ext ⟨r', j⟩
    dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : r'.val = 0
    · rw [dite_eq_left h0, PiLp.smul_apply, smul_eq_mul, hphi_val,
        ite_eq_right (by rintro ⟨h, _⟩; have := congrArg Fin.val h; dsimp only at this; omega), mul_zero]
      by_cases hj : j.val < d
      · rw [dite_eq_left hj]
        have hP_ne : P (G.phi r i) = 0 :=
          G.Prow_phi_of_ne_row (r₁ := r0) (r₂ := r)
            (by intro h; have := congrArg Fin.val h; change 0 = r.val at this; omega) i
        rw [hP_ne, map_zero, map_zero]
        rfl
      · rw [dite_eq_right hj]
    · rw [dite_eq_right h0, PiLp.smul_apply, smul_eq_mul, hphi_val]
      by_cases hj : j.val < d
      · rw [dite_eq_left hj]
        by_cases h1 : r'.val = 1
        · rw [dite_eq_left h1, hphi_val]
          have hne : ¬ (r' = ⟨r.val + 1, by change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩ ∧ j = i) := by
            rintro ⟨h, _⟩; have := congrArg Fin.val h; change r'.val = r.val + 1 at this; omega
          rw [ite_eq_right hne, mul_zero]
        · rw [dite_eq_right h1, hphi_val]
          have hr'_pos : 0 < r'.val := Nat.pos_of_ne_zero h0
          by_cases heq : r' = ⟨r.val + 1, by change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩ ∧ j = i
          · rw [ite_eq_left heq, ite_eq_left ⟨Fin.ext (by
              have := congrArg Fin.val heq.1; change r'.val = r.val + 1 at this
              change r'.val - 1 = r.val; omega), heq.2⟩, mul_one]
          · rw [ite_eq_right heq, ite_eq_right (by
              rintro ⟨h1', h2'⟩
              exact heq ⟨Fin.ext (by
                have := congrArg Fin.val h1'; change r'.val - 1 = r.val at this
                change r'.val = r.val + 1; omega), h2'⟩), mul_zero]
      · rw [dite_eq_right hj, hphi_val,
          ite_eq_right (by rintro ⟨_, h2'⟩; exact hj (h2' ▸ hi)),
          ite_eq_right (by rintro ⟨_, h2'⟩; exact hj (h2' ▸ hi)), mul_zero]
  have hA_phi_gap : ∀ (r : Fin G.r_star) (i : Fin G.c), d ≤ i.val →
      A (G.phi r i) = if h : r.val < m then G.phi ⟨r.val + 1, by
        change r.val + 1 < m + 1; exact Nat.add_lt_add_right h 1⟩ i else 0 := by
    intro r i hi
    ext ⟨r', j⟩
    dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : r'.val = 0
    · rw [dite_eq_left h0]
      have hrhs : (if h : r.val < m then G.phi ⟨r.val + 1, by
          change r.val + 1 < m + 1; exact Nat.add_lt_add_right h 1⟩ i else 0).ofLp (r', j) = 0 := by
        by_cases hm : r.val < m
        · rw [dite_eq_left hm, hphi_val,
            ite_eq_right (by rintro ⟨h, _⟩; have := congrArg Fin.val h; dsimp only at this; omega)]
        · rw [dite_eq_right hm]; rfl
      rw [hrhs]
      by_cases hj : j.val < d
      · rw [dite_eq_left hj]
        by_cases hr_ne : r0 ≠ r
        · have hP_ne : P (G.phi r i) = 0 :=
            G.Prow_phi_of_ne_row (r₁ := r0) (r₂ := r) hr_ne i
          rw [hP_ne, map_zero, map_zero]; rfl
        · push Not at hr_ne
          have hP0 : P (G.phi r i) = 0 := by
            subst hr_ne
            apply b.e_coord.injective
            ext k
            rw [show P (G.phi r0 i) = b.e_coord.symm (WithLp.toLp (ENNReal.ofReal p)
                (fun l : Fin b.d => (G.phi r0 i).ofLp (r0, ⟨l.val, by omega⟩))) from rfl,
              LinearIsometryEquiv.apply_symm_apply, map_zero]
            change (G.phi r0 i).ofLp (r0, ⟨k.val, by omega⟩) = 0
            rw [hphi_val, ite_eq_right (by
              rintro ⟨_, hk⟩; have := congrArg Fin.val hk; dsimp only at this; have := k.isLt; omega)]
          rw [hP0, map_zero, map_zero]; rfl
      · rw [dite_eq_right hj]
    · rw [dite_eq_right h0]
      have hr'_pos : 0 < r'.val := Nat.pos_of_ne_zero h0
      by_cases hj : j.val < d
      · rw [dite_eq_left hj]
        have hrhs : (if h : r.val < m then G.phi ⟨r.val + 1, by
            change r.val + 1 < m + 1; exact Nat.add_lt_add_right h 1⟩ i else 0).ofLp (r', j) = 0 := by
          by_cases hm : r.val < m
          · rw [dite_eq_left hm, hphi_val, ite_eq_right (by rintro ⟨_, h2⟩; exact absurd (h2 ▸ hj) (not_lt.mpr hi))]
          · rw [dite_eq_right hm]; rfl
        rw [hrhs]
        by_cases h1 : r'.val = 1
        · rw [dite_eq_left h1]
        · rw [dite_eq_right h1, hphi_val,
            ite_eq_right (by rintro ⟨_, h2⟩; exact absurd (h2 ▸ hj) (not_lt.mpr hi)), mul_zero]
      · rw [dite_eq_right hj, hphi_val]
        by_cases hm : r.val < m
        · rw [dite_eq_left hm, hphi_val]
          by_cases heq : r' = ⟨r.val + 1, by change r.val + 1 < m + 1; exact Nat.add_lt_add_right hm 1⟩ ∧ j = i
          · rw [ite_eq_left heq, ite_eq_left ⟨Fin.ext (by
              have := congrArg Fin.val heq.1; change r'.val = r.val + 1 at this
              change r'.val - 1 = r.val; omega), heq.2⟩]
          · rw [ite_eq_right heq, ite_eq_right (by
              rintro ⟨h1', h2'⟩; exact heq ⟨Fin.ext (by
                have := congrArg Fin.val h1'; change r'.val - 1 = r.val at this
                change r'.val = r.val + 1; omega), h2'⟩)]
        · rw [dite_eq_right hm, ite_eq_right (by
            rintro ⟨h1', _⟩; have := congrArg Fin.val h1'; change r'.val - 1 = r.val at this
            have hr'_lt : r'.val < m + 1 := r'.isLt; omega)]
          rfl
  have hA_phi_last_head : ∀ (i : Fin G.c), i.val < d →
      A (G.phi ⟨m, by rw [hGr]; omega⟩ i) = 0 := by
    intro i hi
    ext ⟨r', j⟩
    dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h0 : r'.val = 0
    · rw [dite_eq_left h0]
      by_cases hj : j.val < d
      · rw [dite_eq_left hj]
        have hP_ne : P (G.phi ⟨m, by rw [hGr]; omega⟩ i) = 0 :=
          G.Prow_phi_of_ne_row (r₁ := r0) (r₂ := ⟨m, by rw [hGr]; omega⟩)
            (by intro h; have := congrArg Fin.val h; change 0 = m at this; omega) i
        rw [hP_ne, map_zero, map_zero]
        rfl
      · rw [dite_eq_right hj]; rfl
    · rw [dite_eq_right h0]
      by_cases hj : j.val < d
      · rw [dite_eq_left hj]
        by_cases h1 : r'.val = 1
        · rw [dite_eq_left h1]; rfl
        · rw [dite_eq_right h1, hphi_val, ite_eq_right (by
            rintro ⟨h1', _⟩; have := congrArg Fin.val h1'; dsimp only at this; have := r'.isLt; omega),
            mul_zero]
          rfl
      · rw [dite_eq_right hj, hphi_val, ite_eq_right (by
          rintro ⟨_, h2'⟩; exact hj (h2' ▸ hi))]
        rfl
  have hA_norm : ‖A‖ ≤ max ‖aeval b.t q‖ ϑ := by
    refine G.opNorm_le_max_of_copy_split A (aeval b.t q) hϑpos.le
      (fun r hr v => by
        have hr_eq : r = r0 := by
          obtain ⟨s, hs, hk⟩ := hr
          by_contra hne
          rw [hr_rec r (Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0))] at hk; cases hk
        subst hr_eq; exact hA_J v)
      (fun r hr x => by
        have hr_eq : r = r0 := by
          obtain ⟨s, hs, hk⟩ := hr
          by_contra hne
          rw [hr_rec r (Nat.pos_of_ne_zero fun h0 => hne (Fin.ext h0))] at hk; cases hk
        subst hr_eq; exact hP_A x)
      (fun x hx => by
        have hPx0 : P x = 0 := hx r0 ⟨1, one_pos, hr0_copy⟩
        have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
          rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
        rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
        have hsum : ∑ idx : Fin G.r_star × Fin G.c, ‖(A x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
            ϑ ^ (ENNReal.ofReal p).toReal *
              ∑ idx : Fin G.r_star × Fin G.c, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal := by
          let f : Fin G.r_star × Fin G.c → Fin G.r_star × Fin G.c := fun idx =>
            if h : 0 < idx.1.val then (⟨idx.1.val - 1, by omega⟩, idx.2) else idx
          have hinj : Set.InjOn f {idx : Fin G.r_star × Fin G.c | 0 < idx.1.val} := by
            rintro ⟨r₁, i₁⟩ h1 ⟨r₂, i₂⟩ h2 heq
            change 0 < r₁.val at h1
            change 0 < r₂.val at h2
            simp only [f, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq, Fin.ext_iff] at heq
            exact Prod.ext (Fin.ext (Nat.pred_inj h1 h2 heq.1)) (Fin.ext heq.2)
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val)]
          have hz0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => ¬ 0 < idx.1.val),
              ‖(A x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal = 0 := by
            refine Finset.sum_eq_zero fun idx hidx => ?_
            have h0 : idx.1.val = 0 := by have := (Finset.mem_filter.mp hidx).2; omega
            dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            rw [dite_eq_left h0, hPx0, map_zero]
            split_ifs <;> simp [Real.zero_rpow hp_pos.ne']
          rw [hz0, add_zero]
          calc ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val),
                  ‖(A x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal
              ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val),
                  ϑ ^ (ENNReal.ofReal p).toReal * ‖x.ofLp (f idx)‖ ^ (ENNReal.ofReal p).toReal := by
                  refine Finset.sum_le_sum fun idx hidx => ?_
                  have hpos : 0 < idx.1.val := (Finset.mem_filter.mp hidx).2
                  dsimp only [A, A_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
                  rw [dite_eq_right hpos.ne']
                  simp only [f, dif_pos hpos]
                  split_ifs
                  · rw [norm_zero, Real.zero_rpow hp_pos.ne']
                    exact mul_nonneg (Real.rpow_nonneg hϑpos.le _) (Real.rpow_nonneg (norm_nonneg _) _)
                  · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hϑpos,
                      Real.mul_rpow hϑpos.le (norm_nonneg _)]
                  · have h1le : (1 : ℝ) ≤ ϑ ^ (ENNReal.ofReal p).toReal :=
                      Real.one_le_rpow hϑ1 hp_pos.le
                    nlinarith [Real.rpow_nonneg (norm_nonneg (x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)))
                      (ENNReal.ofReal p).toReal]
            _ = ϑ ^ (ENNReal.ofReal p).toReal *
                  ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val),
                    ‖x.ofLp (f idx)‖ ^ (ENNReal.ofReal p).toReal := (Finset.mul_sum _ _ _).symm
            _ = ϑ ^ (ENNReal.ofReal p).toReal *
                  ∑ idx' ∈ (Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val)).image f,
                    ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal := by
                  congr 1
                  symm
                  exact Finset.sum_image (f := fun idx' => ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal)
                    (g := f) (fun a ha b hb hab =>
                      hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab)
            _ ≤ ϑ ^ (ENNReal.ofReal p).toReal *
                  ∑ idx' : Fin G.r_star × Fin G.c, ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
                    (Real.rpow_nonneg hϑpos.le _)
        simp only [one_div]
        calc (∑ idx, ‖(A x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹
            ≤ (ϑ ^ (ENNReal.ofReal p).toReal *
                ∑ idx, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
                hsum (inv_nonneg.mpr hp_pos.le)
          _ = ϑ * (∑ idx, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ := by
              rw [Real.mul_rpow (Real.rpow_nonneg hϑpos.le _)
                (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
                Real.rpow_rpow_inv hϑpos.le hp_pos.ne'])
  exact ⟨hA_J, hP_A, hA_phi_rec, hA_phi_gap, hA_phi_last_head, hA_norm⟩

set_option maxHeartbeats 600000 in
private theorem conv_Sc_err (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    {ρ Γ γ η : ℝ} (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ) (hη0 : 0 < η)
    (hκΓ : b.kappa * Γ ≤ η / 4)
    (hγ_le2 : b.kappa * γ * ρ ^ (b.d + max 1 q.natDegree) * polyL1Norm q ≤ η / 4)
    (hm_bound :
      let ϑ := polyL1Norm q + 1
      let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
      polyL1Norm q * K₁ / ((m - 1 : ℕ) : ℝ) ^ (1 / p) ≤ η / 2)
    (hΥ_bound :
      let ϑ := polyL1Norm q + 1
      let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
      ∀ (r : Fin (m + 1)), 0 < r.val →
        ‖convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos r‖ ≤ K₁ * (Γ * ϑ ^ (r.val - 1))) :
    let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
    let A := convIdealA b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
    ‖G.S ^ c - A‖ ≤ η := by
  let d := b.d
  let l := max 1 q.natDegree
  let d' := d + l
  let M := polyL1Norm q
  let ϑ := M + 1
  let K₁ := ϑ * (b.kappa' + 1) / Γ + ϑ
  let ρd' := ρ ^ d'
  have hM0 : 0 ≤ M := polyL1Norm_nonneg q
  have hϑ1 : 1 ≤ ϑ := by linarith
  have hϑpos : 0 < ϑ := by linarith
  have hρd'_pos : 0 < ρd' := pow_pos (lt_trans zero_lt_one hρ) _
  have hK₁_pos : 0 < K₁ := by have := b.kappa'_nonneg; positivity
  have hp_pos : 0 < p := GridSpec.p_pos
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  have hm1_rpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hGr : G.r_star = m + 1 := rfl
  have hGc : G.c = c := rfl
  have hGl : G.l = l := rfl
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  obtain ⟨hr0_copy, hr_rec, _, _⟩ := convGrid_props b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let J : b.K →ₗᵢ[𝕜] G.E := G.Jrow r0
  let P : G.E →L[𝕜] b.K := G.Prow r0
  let A := convIdealA b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  obtain ⟨hA_J, _, hA_phi_rec, hA_phi_gap, hA_phi_last_head, _⟩ :=
    convIdealA_props b q m c hm2 hc hρ hΓ_pos hγ_pos
  let Ed' := convEd' p 𝕜 b q
  let L_op : Ed' →L[𝕜] Ed' := convLop b q
  have hL_norm : ‖L_op‖ ≤ M := norm_convLop_le b q
  let Υ : Fin (m + 1) → (Ed' →L[𝕜] G.E) := convΥ b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hΥ_single : ∀ (r : Fin (m + 1)) (i : Fin d'),
      Υ r (WithLp.toLp (ENNReal.ofReal p) (Pi.single i (1 : 𝕜))) =
        G.chainVec r.val ⟨i.val, by omega⟩ :=
    convΥ_single b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  -- Exact error bound on row 0 head: ‖(S^c - A) ∘L J‖ ≤ κ * (Γ + γ * ρ^{d'} * M) ≤ η / 2
  have hSc_J_err : ‖(G.S ^ c - A) ∘L J.toContinuousLinearMap‖ ≤ η / 2 := by
    have hbasis_err : ∀ i : Fin d,
        ‖((G.S ^ c - A) ∘L J.toContinuousLinearMap) ((b.t ^ i.val) b.e)‖ ≤ Γ + γ * ρd' * M := by
      intro i
      change ‖(G.S ^ G.c) (G.Jrow r0 ((G.b.t ^ i.val) G.b.e)) - A (G.Jrow r0 ((b.t ^ i.val) b.e))‖ ≤ _
      rw [G.S_pow_c_Jrow_copy r0 hr0_copy i,
        show A (G.Jrow r0 ((b.t ^ i.val) b.e)) = J (aeval b.t q ((b.t ^ i.val) b.e)) from
          hA_J ((b.t ^ i.val) b.e)]
      simp only [inv_one, RCLike.ofReal_one, one_smul]
      rw [G.chainVec_rec_head ⟨1, by omega⟩ (hr_rec ⟨1, by change 1 < m + 1; omega⟩ one_pos) i.isLt]
      have hw1 : (((m - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) = 1 := by
        exact_mod_cast div_self hm1_rpos.ne'
      simp only [Nat.sub_self, one_mul, pow_zero, mul_one, Polynomial.coeff_smul, smul_eq_mul,
        show (((m - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) = 1 from hw1]
      have hqt_eq : aeval b.t q ((b.t ^ i.val) b.e) =
          ∑ j : Fin (l + 1), q.coeff j.val •
            (if h : i.val + j.val < d then (b.t ^ (i.val + j.val)) b.e else 0) := by
        rw [aeval_eq_sum_support, _root_.sum_apply]
        have hsub : q.support ⊆ Finset.range (l + 1) := fun k hk => by
          rw [Finset.mem_range]
          exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk)
            (Nat.lt_succ_of_le (le_max_right _ _))
        rw [Finset.sum_subset hsub fun k _ hk => by
          rw [Polynomial.notMem_support_iff.mp hk, zero_smul, _root_.zero_apply]]
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [_root_.smul_apply]
        congr 1
        have hpow : (b.t ^ j.val) ((b.t ^ i.val) b.e) = (b.t ^ (i.val + j.val)) b.e := by
          rw [add_comm i.val j.val, pow_add]; rfl
        rw [hpow]
        split_ifs with hlt
        · rfl
        · rw [pow_eq_zero_of_le (not_lt.mp hlt) b.pow_zero]; rfl
      rw [hqt_eq, map_sum]
      have hdiff_eq :
          (∑ j : Fin (l + 1), q.coeff j.val • G.chainVec 0 ⟨i.val + j.val, by have := j.isLt; omega⟩) +
          (Γ : 𝕜) • G.phi ⟨1, by omega⟩ ⟨i.val, by omega⟩ -
          ∑ j : Fin (l + 1), J (q.coeff j.val •
            if h : i.val + j.val < d then (b.t ^ (i.val + j.val)) b.e else 0) =
          (Γ : 𝕜) • G.phi ⟨1, by omega⟩ ⟨i.val, by omega⟩ +
          ∑ j : Fin (l + 1), q.coeff j.val •
            (if i.val + j.val < d then 0 else G.gapVec r0 ⟨i.val + j.val, by have := j.isLt; omega⟩) := by
        rw [add_sub_right_comm, ← Finset.sum_sub_distrib, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, ← smul_sub]
        congr 1
        by_cases hlt : i.val + j.val < d
        · rw [dite_eq_left hlt, ite_eq_left hlt, G.chainVec_copy_head r0 hr0_copy hlt]; simp [J]; exact sub_self _
        · rw [dite_eq_right hlt, ite_eq_right hlt, map_zero, sub_zero, G.chainVec_copy_gap r0 hr0_copy (not_lt.mp hlt)]
      erw [hdiff_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, G.norm_phi, mul_one, RCLike.norm_ofReal, abs_of_pos hΓ_pos]
      · refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin (l + 1),
                ‖q.coeff j.val • (if i.val + j.val < d then 0
                  else G.gapVec r0 ⟨i.val + j.val, by have := j.isLt; omega⟩)‖
            ≤ ∑ j : Fin (l + 1), ‖q.coeff j.val‖ * (γ * ρd') := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [norm_smul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              split_ifs
              · rw [norm_zero]; exact (mul_pos hγ_pos hρd'_pos).le
              · rw [G.norm_gapVec]
                exact mul_le_mul_of_nonneg_left
                  (pow_le_pow_right₀ hρ.le (by dsimp only; have := i.isLt; have := j.isLt; omega))
                  hγ_pos.le
          _ = M * (γ * ρd') := by
              rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => ‖q.coeff k‖),
                ← polyL1Norm_eq_sum_range q (Nat.lt_succ_of_le (le_max_right _ _))]
          _ = γ * ρd' * M := mul_comm _ _
    have hb := b.opNorm_le_kappa_mul ((G.S ^ c - A) ∘L J.toContinuousLinearMap)
      (by positivity) hbasis_err
    linarith [hκΓ, hγ_le2]
  -- Clean exact bound ‖S^c - A‖ ≤ η (eq (4.6))
  have hSc_err : ‖G.S ^ c - A‖ ≤ η := by
    refine ContinuousLinearMap.opNorm_le_bound _ hη0.le fun x => ?_
    let xr : Fin G.r_star → G.E := fun r =>
      WithLp.toLp (ENNReal.ofReal p) fun idx => if idx.1 = r then x.ofLp idx else 0
    have hx_decomp : x = ∑ r : Fin G.r_star, xr r := by
      ext ⟨r', j⟩
      simp only [xr, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single r']
      · simp
      · intro r _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hx_row_le : ∀ r : Fin G.r_star,
        ∑ i : Fin d, ‖x.ofLp (r, ⟨i.val, by omega⟩)‖ ^ p ≤ ‖xr r‖ ^ p := by
      intro r
      have hp_to : (ENNReal.ofReal p).toReal = p := GridSpec.ofReal_p_toReal
      rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp_pos.ne']
      let emb : Fin d ↪ Fin G.r_star × Fin G.c :=
        ⟨fun i => (r, ⟨i.val, by omega⟩),
         fun _ _ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
      calc ∑ i : Fin d, ‖x.ofLp (r, ⟨i.val, by omega⟩)‖ ^ p
          = ∑ idx ∈ Finset.univ.map emb, ‖(xr r).ofLp idx‖ ^ p := by
              rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hval : (xr r).ofLp (emb i) = x.ofLp (r, ⟨i.val, by omega⟩) := by
                change (if (r : Fin G.r_star) = r then x.ofLp (r, ⟨i.val, by omega⟩) else 0) = _
                exact ite_eq_left rfl
              rw [hval]
        _ ≤ ∑ idx : Fin G.r_star × Fin G.c, ‖(xr r).ofLp idx‖ ^ p :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hsum_xr_pow : ∑ r : Fin G.r_star, ‖xr r‖ ^ p = ‖x‖ ^ p := by
      have hp_to : (ENNReal.ofReal p).toReal = p := GridSpec.ofReal_p_toReal
      rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp_pos.ne',
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp_pos.ne',
        Fintype.sum_prod_type, Finset.sum_eq_single r]
      · simp [xr]
      · intro r' _ hne; exact Finset.sum_eq_zero fun i _ => by simp [xr, hne, Real.zero_rpow hp_pos.ne']
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Action of S^c - A on each row r
    have hrow_gap : ∀ (r : Fin G.r_star) (i : Fin G.c), d ≤ i.val →
        (G.S ^ c - A) (G.phi r i) = 0 := by
      intro r i hi
      change (G.S ^ G.c) (G.phi r i) - A (G.phi r i) = 0
      rw [G.S_pow_c_phi_gap r (by
        unfold GridSpec.headLen; dsimp only [G, convGrid]
        by_cases h0 : r.val = 0
        · rw [ite_eq_left h0]; dsimp only [d]; omega
        · rw [ite_eq_right h0]; dsimp only [d]; omega),
        hA_phi_gap r i hi]
      by_cases hm : r.val < m
      · rw [dite_eq_left hm]
        have hch : G.chainVec (r.val + 1) i = G.gapVec ⟨r.val + 1, by omega⟩ i :=
          G.chainVec_gap ⟨r.val + 1, by omega⟩ (by
            unfold GridSpec.headLen; dsimp only [G, convGrid]
            by_cases h0 : r.val + 1 = 0
            · rw [ite_eq_left h0]; dsimp only [d]; omega
            · rw [ite_eq_right h0]; dsimp only [d]; omega)
        rw [hch, GridSpec.gapVec, smul_smul]
        have hγ_eq : G.γ r = G.γ ⟨r.val + 1, by omega⟩ := rfl
        rw [hγ_eq]
        have hpos : 0 < G.γ ⟨r.val + 1, by omega⟩ * G.ρ ^ i.val :=
          mul_pos (G.hγ _) (pow_pos (lt_trans zero_lt_one G.hρ) _)
        rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one, one_smul]
        exact sub_self _
      · rw [dite_eq_right hm, G.chainVec_of_ge (by omega), smul_zero, sub_self]
    have hrow_m : ∀ (i : Fin G.c), i.val < d →
        (G.S ^ c - A) (G.phi ⟨m, by rw [hGr]; omega⟩ i) = 0 := by
      intro i hi
      change (G.S ^ G.c) (G.phi ⟨m, by rw [hGr]; omega⟩ i) -
        A (G.phi ⟨m, by rw [hGr]; omega⟩ i) = 0
      rw [G.S_pow_c_phi_rec ⟨m, by rw [hGr]; omega⟩
          (hr_rec ⟨m, by rw [hGr]; omega⟩ (by change 0 < m; omega)) (show i.val < G.b.d from hi),
        hA_phi_last_head i hi, sub_zero, G.chainVec_of_ge (show G.r_star ≤ m + 1 from le_of_eq hGr)]
      have hw0 : ((((m - m : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) : 𝕜) • q) = 0 := by simp
      simp [hw0]
    have hrow_mid : ∀ (r : Fin G.r_star), 0 < r.val → r.val < m →
        ‖(G.S ^ c - A) (xr r)‖ ≤ M * K₁ / ((m - 1 : ℕ) : ℝ) * ‖xr r‖ := by
      intro r hr1 hr2
      let head_x : Ed' := WithLp.toLp (ENNReal.ofReal p) fun i =>
        if i.val < d then x.ofLp (r, ⟨i.val, by omega⟩) else 0
      have hhead_norm : ‖head_x‖ ≤ ‖xr r‖ := by
        have hp_to : (ENNReal.ofReal p).toReal = p := GridSpec.ofReal_p_toReal
        have h1 : ‖head_x‖ ^ p ≤ ‖xr r‖ ^ p := by
          rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
            Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp_pos.ne']
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            Real.rpow_nonneg (norm_nonneg _) _).trans ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d' => i.val < d)]
          have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin d' => ¬ i.val < d),
              ‖(if i.val < d then x.ofLp (r, ⟨i.val, by omega⟩) else (0 : 𝕜))‖ ^ p = 0 :=
            Finset.sum_eq_zero fun i hi => by
              rw [if_neg (Finset.mem_filter.mp hi).2, norm_zero, Real.zero_rpow hp_pos.ne']
          rw [hz, add_zero]
          refine le_trans ?_ (hx_row_le r)
          refine le_of_eq (Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin d))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun i hi => by
              dsimp only [head_x]
              rw [ite_eq_left (Finset.mem_filter.mp hi).2]))
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).mp h1
      have hxr_eq : xr r = ∑ i : Fin G.c, x.ofLp (r, i) • G.phi r i := by
        ext ⟨r', j⟩
        simp only [xr, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, GridSpec.phi_apply]
        by_cases hrr' : r' = r
        · subst hrr'; rw [ite_eq_left rfl, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hrr']
          exact (Finset.sum_eq_zero fun i _ => by
            rw [ite_eq_right (fun h => hrr' h.1), smul_zero]).symm
      have hact : (G.S ^ c - A) (xr r) =
          ((-(((m - 1 : ℕ) : ℝ) * (Γ * ϑ ^ (r.val - 1)))⁻¹ : ℝ) : 𝕜) •
            Υ ⟨r.val, by omega⟩ (L_op head_x) := by
        rw [hxr_eq, map_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin G.c => i.val < d)]
        have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin G.c => ¬ i.val < d),
            (G.S ^ c - A) (x.ofLp (r, i) • G.phi r i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [map_smul, hrow_gap r i (not_lt.mp (Finset.mem_filter.mp hi).2), smul_zero]
        rw [hz, add_zero]
        have hhead_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin G.c => i.val < d),
            (G.S ^ c - A) (x.ofLp (r, i) • G.phi r i) =
            ∑ i : Fin d, x.ofLp (r, ⟨i.val, by omega⟩) •
              (G.S ^ c - A) (G.phi r ⟨i.val, by omega⟩) :=
          Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin d))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
            (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
            (fun i _ => by rw [map_smul])
        rw [hhead_sum]
        have hphi_eq : ∀ i : Fin d,
            (G.S ^ c - A) (G.phi r ⟨i.val, by omega⟩) =
              ((-(((m - 1 : ℕ) : ℝ) * (Γ * ϑ ^ (r.val - 1)))⁻¹ : ℝ) : 𝕜) •
                Υ ⟨r.val, by omega⟩ (L_op (WithLp.toLp (ENNReal.ofReal p)
                  (Pi.single ⟨i.val, by omega⟩ (1 : 𝕜)))) := by
          intro i
          change (G.S ^ G.c) (G.phi r ⟨i.val, by omega⟩) - A (G.phi r ⟨i.val, by omega⟩) = _
          have hi_c : i.val < G.c := by rw [hGc]; have := i.isLt; omega
          rw [G.S_pow_c_phi_rec r (hr_rec r hr1) (show i.val < G.b.d from i.isLt),
            hA_phi_rec r hr1 hr2 ⟨i.val, hi_c⟩ i.isLt,
            G.chainVec_rec_head ⟨r.val + 1, by change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩
              (hr_rec ⟨r.val + 1, by change r.val + 1 < m + 1; exact Nat.add_lt_add_right hr2 1⟩
                (Nat.succ_pos _))
              (show i.val < G.b.d from i.isLt)]
          have hG_step : (Γ * ϑ ^ r.val : ℝ) = (Γ * ϑ ^ (r.val - 1)) * ϑ := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hr1]
          have hGr_pos : 0 < Γ * ϑ ^ (r.val - 1) := mul_pos hΓ_pos (pow_pos hϑpos _)
          have hcancel : (((Γ * ϑ ^ (r.val - 1))⁻¹ : ℝ) : 𝕜) • ((Γ * ϑ ^ r.val : ℝ) : 𝕜) •
              G.phi ⟨r.val + 1, by omega⟩ ⟨i.val, by omega⟩ =
              (ϑ : 𝕜) • G.phi ⟨r.val + 1, by omega⟩ ⟨i.val, by omega⟩ := by
            rw [smul_smul, ← RCLike.ofReal_mul, hG_step]
            congr 1; exact_mod_cast (by field_simp [hGr_pos.ne'] :
              (Γ * ϑ ^ (r.val - 1))⁻¹ * (Γ * ϑ ^ (r.val - 1) * ϑ) = ϑ)
          simp only [Nat.add_sub_cancel, add_sub_assoc]
          rw [smul_add, smul_sub]
          erw [hcancel]
          rw [add_sub_right_comm]
          dsimp only [ϑ, M, G]
          rw [sub_add_sub_cancel]
          have hL_i : L_op (WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val, by omega⟩ (1 : 𝕜))) =
              ∑ j : Fin (l + 1), q.coeff j.val •
                WithLp.toLp (ENNReal.ofReal p)
                  (Pi.single ⟨i.val + j.val, by have := j.isLt; omega⟩ (1 : 𝕜)) := by
            change aeval (truncShift p 𝕜 d') q
              (projHead p 𝕜 d' d (WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val, by omega⟩ (1 : 𝕜)))) = _
            have hproj : projHead p 𝕜 d' d (WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val, by omega⟩ (1 : 𝕜))) =
                WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val, by omega⟩ (1 : 𝕜)) := by
              ext j; change (if j.val < d then _ else 0) = _
              simp only [Pi.single_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega
            rw [hproj, aeval_eq_sum_support, _root_.sum_apply]
            have hsub : q.support ⊆ Finset.range (l + 1) := fun k hk => by
              rw [Finset.mem_range]
              exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk)
                (Nat.lt_succ_of_le (le_max_right _ _))
            rw [Finset.sum_subset hsub fun k _ hk => by
              rw [Polynomial.notMem_support_iff.mp hk, zero_smul, _root_.zero_apply]]
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [_root_.smul_apply, truncShift_pow_single,
              dite_eq_left (by dsimp only; have := i.isLt; have := j.isLt; omega)]
          rw [hL_i, map_sum]
          simp only [map_smul, hΥ_single, Polynomial.coeff_smul, smul_eq_mul, mul_smul]
          rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← sub_smul, smul_smul]
          congr 1
          have hw_diff : ((m - (r.val + 1) : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) -
              ((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) = -(((m - 1 : ℕ) : ℝ)⁻¹) := by
            have : ((m - (r.val + 1) : ℕ) : ℝ) - ((m - r.val : ℕ) : ℝ) = -1 := by
              have hsub : (m - r.val : ℕ) = (m - (r.val + 1)) + 1 := by omega
              rw [hsub]; push_cast; ring
            field_simp [hm1_rpos.ne']; linarith
          have hreal : (Γ * ϑ ^ (r.val - 1))⁻¹ *
              (((m - (r.val + 1) : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) -
                ((m - r.val : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) =
              -((((m - 1 : ℕ) : ℝ) * (Γ * ϑ ^ (r.val - 1)))⁻¹) := by
            rw [hw_diff]; field_simp [hm1_rpos.ne', hGr_pos.ne']
          exact_mod_cast hreal
        have hhead_x_eq : head_x = ∑ i : Fin d, x.ofLp (r, ⟨i.val, by omega⟩) •
            WithLp.toLp (ENNReal.ofReal p) (Pi.single ⟨i.val, by omega⟩ (1 : 𝕜)) := by
          ext j
          simp only [head_x, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Pi.single_apply]
          by_cases hj : j.val < d
          · rw [if_pos hj, Finset.sum_eq_single ⟨j.val, hj⟩]
            · simp
            · intro i _ hi
              have : j ≠ ⟨i.val, by omega⟩ := fun h => hi (Fin.ext (congrArg Fin.val h).symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hj]
            symm
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : j ≠ ⟨i.val, by omega⟩ := fun h => hj (by
              have := congrArg Fin.val h; change j.val = i.val at this; have := i.isLt; omega)
            rw [if_neg hne, smul_zero]
        conv_rhs => rw [hhead_x_eq, map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hphi_eq i, map_smul, map_smul, smul_comm]
      rw [hact, norm_smul, RCLike.norm_ofReal, abs_neg,
        abs_of_pos (inv_pos.mpr (mul_pos hm1_rpos (mul_pos hΓ_pos (pow_pos hϑpos _))))]
      have hGr_pos : 0 < Γ * ϑ ^ (r.val - 1) := mul_pos hΓ_pos (pow_pos hϑpos _)
      calc (((m - 1 : ℕ) : ℝ) * (Γ * ϑ ^ (r.val - 1)))⁻¹ *
              ‖Υ ⟨r.val, by omega⟩ (L_op head_x)‖
          ≤ (((m - 1 : ℕ) : ℝ) * (Γ * ϑ ^ (r.val - 1)))⁻¹ *
              ((K₁ * (Γ * ϑ ^ (r.val - 1))) * (M * ‖head_x‖)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact ((Υ _).le_opNorm _).trans
                (mul_le_mul (hΥ_bound ⟨r.val, by omega⟩ hr1)
                  (L_op.le_of_opNorm_le hL_norm head_x)
                  (norm_nonneg _) (by positivity))
        _ = M * K₁ / ((m - 1 : ℕ) : ℝ) * ‖head_x‖ := by field_simp [hm1_rpos.ne', hGr_pos.ne']
        _ ≤ M * K₁ / ((m - 1 : ℕ) : ℝ) * ‖xr r‖ :=
              mul_le_mul_of_nonneg_left hhead_norm (by positivity)
    have hrow0 : ‖(G.S ^ c - A) (xr r0)‖ ≤ η / 2 * ‖x‖ := by
      have hxr0_eq : xr r0 = J (P x) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin G.c => d ≤ i.val), x.ofLp (r0, i) • G.phi r0 i := by
        ext ⟨r', j⟩
        simp only [xr, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
          GridSpec.phi_apply]
        have hJ_app : ∀ (v : b.K) (a : Fin G.r_star) (c₁ : Fin G.c),
            (J v).ofLp (a, c₁) =
              if h : a = r0 ∧ c₁.val < d then (b.e_coord v).ofLp ⟨c₁.val, h.2⟩ else 0 :=
          fun _ _ _ => rfl
        rw [hJ_app (P x) r' j]
        by_cases hrr' : r' = r0
        · subst hrr'; rw [ite_eq_left rfl]
          by_cases hj : j.val < d
          · rw [dite_eq_left (⟨rfl, hj⟩ : r0 = r0 ∧ j.val < d),
              Finset.sum_eq_zero (fun i hi => by
                have := (Finset.mem_filter.mp hi).2
                rw [ite_eq_right (fun h => by have := congrArg Fin.val h.2; omega), smul_zero]),
              add_zero]
            change x.ofLp (r0, j) = (b.e_coord (b.e_coord.symm _)).ofLp ⟨j.val, hj⟩
            erw [LinearIsometryEquiv.apply_symm_apply]
          · rw [dite_eq_right (by rintro ⟨_, h⟩; exact hj h), zero_add, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij.symm]
            · intro h; exact absurd (not_lt.mp hj) (by simpa using h)
        · rw [ite_eq_right hrr', dite_eq_right (by rintro ⟨h, _⟩; exact hrr' h), zero_add]
          exact (Finset.sum_eq_zero fun i _ => by
            rw [ite_eq_right (fun h => hrr' h.1), smul_zero]).symm
      rw [hxr0_eq, map_add, map_sum, Finset.sum_eq_zero (fun i hi => by
        rw [map_smul, hrow_gap r0 i (Finset.mem_filter.mp hi).2, smul_zero]), add_zero]
      exact (((G.S ^ c - A) ∘L J.toContinuousLinearMap).le_of_opNorm_le hSc_J_err (P x)).trans
        (mul_le_mul_of_nonneg_left
          (by simpa only [one_mul] using P.le_of_opNorm_le (G.norm_Prow_le_one r0) x) (by linarith))
    have hrowm : (G.S ^ c - A) (xr ⟨m, by rw [hGr]; omega⟩) = 0 := by
      have hxrm_eq : xr ⟨m, by rw [hGr]; omega⟩ =
          ∑ i : Fin G.c, x.ofLp (⟨m, by rw [hGr]; omega⟩, i) • G.phi ⟨m, by rw [hGr]; omega⟩ i := by
        ext ⟨r', j⟩
        simp only [xr, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, GridSpec.phi_apply]
        by_cases hrr' : r' = ⟨m, by rw [hGr]; omega⟩
        · subst hrr'; rw [ite_eq_left rfl, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [hij.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [ite_eq_right hrr']
          exact (Finset.sum_eq_zero fun i _ => by
            rw [ite_eq_right (fun h => hrr' h.1), smul_zero]).symm
      rw [hxrm_eq, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      by_cases hi : i.val < d
      · rw [hrow_m i hi, smul_zero]
      · rw [hrow_gap ⟨m, by rw [hGr]; omega⟩ i (not_lt.mp hi), smul_zero]
    have hmid_sum : ‖∑ k : Fin (m - 1), (G.S ^ c - A) (xr ⟨k.val + 1, by rw [hGr]; omega⟩)‖ ≤
        η / 2 * ‖x‖ := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ k : Fin (m - 1), ‖(G.S ^ c - A) (xr ⟨k.val + 1, by rw [hGr]; omega⟩)‖ ≤
          M * K₁ / ((m - 1 : ℕ) : ℝ) * ∑ k : Fin (m - 1), ‖xr ⟨k.val + 1, by rw [hGr]; omega⟩‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ =>
          hrow_mid ⟨k.val + 1, by change k.val + 1 < m + 1; have := k.isLt; omega⟩ (Nat.succ_pos _)
            (by change k.val + 1 < m; have := k.isLt; omega)
      have h2 := sum_le_card_rpow_inv_q_mul_lp (p := p) (m - 1)
        (fun k => ‖xr ⟨k.val + 1, by rw [hGr]; omega⟩‖) (fun _ => norm_nonneg _)
      have h3 : (∑ k : Fin (m - 1), ‖xr ⟨k.val + 1, by rw [hGr]; omega⟩‖ ^ p) ^ (1 / p) ≤ ‖x‖ := by
        have hle : ∑ k : Fin (m - 1), ‖xr ⟨k.val + 1, by rw [hGr]; omega⟩‖ ^ p ≤ ‖x‖ ^ p := by
          rw [← hsum_xr_pow]
          let emb : Fin (m - 1) ↪ Fin G.r_star :=
            ⟨fun k => ⟨k.val + 1, by rw [hGr]; have := k.isLt; omega⟩, fun _ _ h => Fin.ext (by
              have := congrArg Fin.val h; dsimp only at this; omega)⟩
          calc ∑ k : Fin (m - 1), ‖xr ⟨k.val + 1, by rw [hGr]; omega⟩‖ ^ p
              = ∑ r ∈ Finset.univ.map emb, ‖xr r‖ ^ p :=
                (Finset.sum_map Finset.univ emb (fun r => ‖xr r‖ ^ p)).symm
            _ ≤ ∑ r : Fin G.r_star, ‖xr r‖ ^ p :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
        have := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hle (one_div_nonneg.mpr hp_pos.le)
        rwa [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at this
      have hdiv_eq : ((m - 1 : ℕ) : ℝ) ^ (1 / Real.conjExponent p) / ((m - 1 : ℕ) : ℝ) =
          (((m - 1 : ℕ) : ℝ) ^ (1 / p))⁻¹ := by
        have hsum : 1 / p + 1 / Real.conjExponent p = 1 := by
          simpa [one_div] using hpq.inv_add_inv_eq_one
        rw [← Real.rpow_neg hm1_rpos.le, div_eq_mul_inv,
          show ((m - 1 : ℕ) : ℝ)⁻¹ = ((m - 1 : ℕ) : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
          ← Real.rpow_add hm1_rpos]
        congr 1; linarith
      calc ∑ k : Fin (m - 1), ‖(G.S ^ c - A) (xr ⟨k.val + 1, by rw [hGr]; omega⟩)‖
          ≤ M * K₁ / ((m - 1 : ℕ) : ℝ) *
              (((m - 1 : ℕ) : ℝ) ^ (1 / Real.conjExponent p) * ‖x‖) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hm1_rpos.le _)))
              (by positivity))
        _ = M * K₁ / ((m - 1 : ℕ) : ℝ) ^ (1 / p) * ‖x‖ := by
            have hring : M * K₁ / ((m - 1 : ℕ) : ℝ) *
                (((m - 1 : ℕ) : ℝ) ^ (1 / Real.conjExponent p) * ‖x‖) =
                M * K₁ * (((m - 1 : ℕ) : ℝ) ^ (1 / Real.conjExponent p) / ((m - 1 : ℕ) : ℝ)) * ‖x‖ := by
              ring
            rw [hring, hdiv_eq, ← div_eq_mul_inv]
        _ ≤ η / 2 * ‖x‖ := mul_le_mul_of_nonneg_right hm_bound (norm_nonneg x)
    conv_lhs => rw [hx_decomp, map_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
        ⟨by intro h; have := congrArg Fin.val h; change m = 0 at this; omega,
         Finset.mem_univ ⟨m, by rw [hGr]; omega⟩⟩),
      hrowm, zero_add]
    have hsum_mid_eq :
        ∑ r ∈ (Finset.univ.erase r0).erase ⟨m, by rw [hGr]; omega⟩, (G.S ^ c - A) (xr r) =
        ∑ k : Fin (m - 1), (G.S ^ c - A) (xr ⟨k.val + 1, by change k.val + 1 < m + 1; have := k.isLt; omega⟩) :=
      Finset.sum_bij (fun r hr => ⟨r.val - 1, by
          have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have h2 := (Finset.mem_erase.mp hr).1
          have : r.val ≠ 0 := fun h => h1 (Fin.ext h)
          have : r.val ≠ m := fun h => h2 (Fin.ext h)
          have hr_lt : r.val < m + 1 := r.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha0 : a.val ≠ 0 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h0)
          have hb0 : b.val ≠ 0 := fun h0 => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h0)
          have := congrArg Fin.val h; dsimp only at this
          exact Fin.ext (by omega))
        (fun k _ => ⟨⟨k.val + 1, by change k.val + 1 < m + 1; have := k.isLt; omega⟩, Finset.mem_erase.mpr
          ⟨by intro h; have := congrArg Fin.val h; change k.val + 1 = m at this; have := k.isLt; omega,
           Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; change k.val + 1 = 0 at this; omega,
             Finset.mem_univ _⟩⟩,
          by ext; simp⟩)
        (fun r hr => by
          have h1 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
          have hr_lt : r.val < m + 1 := r.isLt
          have heq : (⟨r.val - 1 + 1, by change r.val - 1 + 1 < m + 1; omega⟩ : Fin G.r_star) = r :=
            Fin.ext (by dsimp only; omega)
          rw [heq])
    rw [hsum_mid_eq]
    exact (norm_add_le _ _).trans (by linarith)
  exact hSc_err

private theorem conv_split_test (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    (m c : ℕ) (hm2 : 2 ≤ m) (hc : b.d + max 1 q.natDegree + 1 ≤ c)
    {τ η θ ρ Γ γ : ℝ} (hρ : 1 < ρ) (hΓ_pos : 0 < Γ) (hγ_pos : 0 < γ)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hθ0 : 0 < θ)
    (hcopySum_eq :
      let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
      let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
      ∀ T : b.K →L[𝕜] b.K,
        G.copySum T = (G.Jrow r0).toContinuousLinearMap ∘L T ∘L G.Prow r0)
    (h22_copy :
      let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
      ∀ g : 𝕜[X], g.natDegree ≤ G.b.d →
        ‖aeval G.S g - G.copySum (aeval G.b.t g)‖ ≤ (1 + τ + η) * polyL1Norm g) :
    let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
    let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
    let J : b.K →ₗᵢ[𝕜] G.E := G.Jrow r0
    let P : G.E →L[𝕜] b.K := G.Prow r0
    let sep_conv : (b.K →L[𝕜] b.K) → (b.K →L[𝕜] b.K) → (G.E →L[𝕜] G.E) :=
      fun Ap Am => ((1 / 2 : ℝ) : 𝕜) • (J.toContinuousLinearMap ∘L (Ap + Am) ∘L P)
    ∀ p_plus p_minus : 𝕜[X],
      p_plus ∈ b.Tests θ → p_minus ∈ b.Tests θ →
      ∃ g ∈ G.toBlock.Tests θ,
        ‖aeval G.S g - sep_conv (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤ 6 * θ := by
  let d := b.d
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  let J : b.K →ₗᵢ[𝕜] G.E := G.Jrow r0
  let P : G.E →L[𝕜] b.K := G.Prow r0
  let sep_conv : (b.K →L[𝕜] b.K) → (b.K →L[𝕜] b.K) → (G.E →L[𝕜] G.E) :=
    fun Ap Am => ((1 / 2 : ℝ) : 𝕜) • (J.toContinuousLinearMap ∘L (Ap + Am) ∘L P)
  change ∀ p_plus p_minus : 𝕜[X],
    p_plus ∈ b.Tests θ → p_minus ∈ b.Tests θ →
    ∃ g ∈ G.toBlock.Tests θ,
      ‖aeval G.S g - sep_conv (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤ 6 * θ
  intro p_plus p_minus hp_plus hp_minus
  let p_avg : 𝕜[X] := ((1 / 2 : ℝ) : 𝕜) • (p_plus + p_minus)
  have hdvd : X ^ 2 ∣ p_avg := by
    change X ^ 2 ∣ ((1 / 2 : ℝ) : 𝕜) • (p_plus + p_minus)
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (dvd_add hp_plus.1 hp_minus.1) _
  have hdeg_avg : p_avg.natDegree < d :=
    lt_of_le_of_lt ((Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_add_le _ _))
      (max_lt hp_plus.2.1 hp_minus.2.1)
  have hl1_avg : polyL1Norm p_avg ≤ θ := by
    rw [polyL1Norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := polyL1Norm_add_le p_plus p_minus
    linarith [hp_plus.2.2.1, hp_minus.2.2.1]
  have hnorm_t : ‖aeval b.t p_avg‖ ≤ 1 := by
    rw [map_smul, map_add, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := norm_add_le (aeval b.t p_plus) (aeval b.t p_minus)
    linarith [hp_plus.2.2.2, hp_minus.2.2.2]
  have hsep_eq : sep_conv (aeval b.t p_plus) (aeval b.t p_minus) =
      J.toContinuousLinearMap ∘L aeval b.t p_avg ∘L P := by
    ext v
    simp only [sep_conv, p_avg, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, map_smul, map_add, _root_.add_apply]
  have happrox : ‖aeval G.S p_avg - sep_conv (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤
      (1 + τ + η) * θ := by
    have hc_eq : G.copySum (aeval b.t p_avg) =
        J.toContinuousLinearMap ∘L aeval b.t p_avg ∘L P :=
      hcopySum_eq (aeval b.t p_avg)
    rw [hsep_eq, ← hc_eq]
    exact (h22_copy p_avg hdeg_avg.le).trans
      (mul_le_mul_of_nonneg_left hl1_avg (by linarith))
  have hcontr : ‖sep_conv (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤ 1 := by
    rw [hsep_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      J.norm_map, one_mul]
    exact ((aeval b.t p_avg).le_of_opNorm_le hnorm_t _).trans
      (by simpa using P.le_of_opNorm_le (G.norm_Prow_le_one r0) v)
  let g : 𝕜[X] := (((max 1 ‖aeval G.S p_avg‖)⁻¹ : ℝ) : 𝕜) • polyTrunc G.toBlock.d p_avg
  have ⟨hg_mem, hg_err⟩ := exists_test_of_approx_grid G hdvd hl1_avg
  refine ⟨g, hg_mem, ?_⟩
  have hmax_err : max (‖aeval G.S p_avg‖ - 1) 0 ≤ (1 + τ + η) * θ := by
    refine max_le ?_ (mul_nonneg (by linarith) hθ0.le)
    have htri := norm_sub_norm_le (aeval G.S p_avg) (sep_conv (aeval b.t p_plus) (aeval b.t p_minus))
    linarith
  calc ‖aeval G.S g - sep_conv (aeval b.t p_plus) (aeval b.t p_minus)‖
      = ‖(aeval G.S g - aeval G.S p_avg) +
          (aeval G.S p_avg - sep_conv (aeval b.t p_plus) (aeval b.t p_minus))‖ := by
          congr 1; abel
    _ ≤ ‖aeval G.S g - aeval G.S p_avg‖ +
          ‖aeval G.S p_avg - sep_conv (aeval b.t p_plus) (aeval b.t p_minus)‖ :=
          norm_add_le _ _
    _ ≤ (1 + τ + η) * θ + (1 + τ + η) * θ := add_le_add (hg_err.trans hmax_err) happrox
    _ ≤ 6 * θ := by nlinarith

/-- Existence of a conversion step (Proposition 4.1 simplified with `ϑ := polyL1Norm q + 1`,
plus Lemma 5.1) packaged directly into `StepData`. -/
theorem exists_conversion_step (b : Block (ENNReal.ofReal p) 𝕜) (q : 𝕜[X])
    {τ η θ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hdeg : q.natDegree < b.d) :
    ∃ (b_next : Block (ENNReal.ofReal p) 𝕜) (step : StepData p 𝕜 b b_next),
      step.τ_curr = τ ∧ step.η_next = η ∧ step.θ_curr = θ ∧ step.θ_next = θ ∧
      step.ν_next = 6 * θ ∧
      step.reach.isNone ∧
      ∃ cd : ConvData b b_next step.V step.V_dual step.η_next,
        step.conv = some cd ∧ cd.q = q := by
  let d := b.d
  set l := max 1 q.natDegree
  set d' := d + l
  set M := polyL1Norm q
  set ϑ := M + 1
  have hM0 : 0 ≤ M := polyL1Norm_nonneg q
  have hϑ1 : 1 ≤ ϑ := by linarith
  have hϑpos : 0 < ϑ := by linarith
  set ρ : ℝ := (1 + τ) ^ ((d : ℝ)⁻¹)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr b.hd
  have hρ : 1 < ρ := Real.one_lt_rpow (by linarith) (inv_pos.mpr hd_pos)
  have hρd : ρ ^ d = 1 + τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hκ_pos : 0 < b.kappa := b.kappa_pos
  have hκ'_nonneg : 0 ≤ b.kappa' := b.kappa'_nonneg
  -- Step 1: choose Γ := min 1 (η / (4 * κ))
  set Γ : ℝ := min 1 (η / (4 * b.kappa))
  have hΓ_pos : 0 < Γ := lt_min one_pos (by positivity)
  have hΓ_le_one : Γ ≤ 1 := min_le_left _ _
  have hκΓ : b.kappa * Γ ≤ η / 4 := by
    have h : Γ ≤ η / (4 * b.kappa) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * b.kappa)).mp h
    linarith
  -- Step 2: K₁ := ϑ * (κ' + 1) / Γ + ϑ
  set K₁ : ℝ := ϑ * (b.kappa' + 1) / Γ + ϑ
  have hK₁_pos : 0 < K₁ := by positivity
  -- Step 3: choose m ≥ 2 with M * K₁ / (m - 1)^(1/p) ≤ η / 2
  have hp_pos : 0 < p := GridSpec.p_pos
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  have hex_m : ∃ m : ℕ, 2 ≤ m ∧ M * K₁ / ((m - 1 : ℕ) : ℝ) ^ (1 / p) ≤ η / 2 := by
    have hbase : 0 ≤ 2 * M * K₁ / η := by positivity
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * M * K₁ / η) ^ p)
    refine ⟨max 2 (n + 1), le_max_left _ _, ?_⟩
    have hm1_pos : (0 : ℝ) < ((max 2 (n + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < max 2 (n + 1) - 1)
    have hge_n : (n : ℝ) ≤ ((max 2 (n + 1) - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ max 2 (n + 1) - 1)
    have hpow : 2 * M * K₁ / η ≤ ((max 2 (n + 1) - 1 : ℕ) : ℝ) ^ (1 / p) := by
      have h1 : (2 * M * K₁ / η) ^ p ≤ ((max 2 (n + 1) - 1 : ℕ) : ℝ) :=
        hn.le.trans hge_n
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hbase p) h1 (one_div_nonneg.mpr hp_pos.le)
      rw [← Real.rpow_mul hbase, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
      exact h2
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hm1_pos _)]
    have h3 := (div_le_iff₀ hη0).mp hpow
    linarith
  obtain ⟨m, hm2, hm_bound⟩ := hex_m
  have hm1_pos : 0 < m - 1 := by omega
  have hm1_rpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1_pos
  -- Step 4: δ := η / (2 * (d + 1) * B^2)
  set B := b.B τ
  have hB1 : 1 ≤ B := b.one_le_B hτ0.le
  set δ : ℝ := η / (2 * ((d : ℝ) + 1) * B ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδη : 2 * ((d : ℝ) + 1) * B ^ 2 * δ ≤ η := by
    dsimp only [δ]
    field_simp
    exact le_rfl
  -- Step 5: choose γ > 0
  set ρd' : ℝ := ρ ^ d'
  have hρd'_pos : 0 < ρd' := pow_pos (lt_trans zero_lt_one hρ) _
  set γ_bound1 : ℝ := Γ / ρd'
  set γ_bound2 : ℝ := η / (4 * (b.kappa * ρd' * (M + 1)))
  set γ_bound3 : ℝ := δ / (2 * ((b.kappa + (m : ℝ) * (1 + M) / Γ) * ρd'))
  set γ : ℝ := min (min γ_bound1 γ_bound2) γ_bound3
  have hγ_pos : 0 < γ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hγ_le1 : γ * ρd' ≤ Γ := by
    have h : γ ≤ γ_bound1 := (min_le_left _ _).trans (min_le_left _ _)
    exact (le_div_iff₀ hρd'_pos).mp h
  have hγ_le2 : b.kappa * γ * ρd' * M ≤ η / 4 := by
    have h : γ ≤ γ_bound2 := (min_le_left _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (b.kappa * ρd' * (M + 1)))).mp h
    nlinarith [mul_nonneg (mul_nonneg hκ_pos.le hγ_pos.le) hρd'_pos.le]
  have hγ_le3 : b.kappa * γ * ρd' + (m : ℝ) * (γ * ρd' * (1 + M) / Γ) ≤ δ / 2 := by
    have h : γ ≤ γ_bound3 := min_le_right _ _
    have hden : 0 < 2 * ((b.kappa + (m : ℝ) * (1 + M) / Γ) * ρd') := by positivity
    have h' := (le_div_iff₀ hden).mp h
    have heq : b.kappa * γ * ρd' + (m : ℝ) * (γ * ρd' * (1 + M) / Γ) =
        γ * ((b.kappa + (m : ℝ) * (1 + M) / Γ) * ρd') := by ring
    rw [heq]; linarith
  -- Step 6: choose c ≥ d + l + 1 large enough for the row-end boundary sum
  have hex_c : ∃ c : ℕ, d + l + 1 ≤ c ∧
      (m : ℝ) * (K₁ * (Γ * ϑ ^ (m - 1)) / (γ * ρ ^ (c - 1))) ≤ δ / 2 := by
    set targ : ℝ := 2 * (m : ℝ) * K₁ * Γ * ϑ ^ (m - 1) / (δ * γ)
    have hlog : ∃ k : ℕ, targ ≤ ρ ^ k := by
      have : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hρ
      exact (this.eventually_ge_atTop targ).exists
    obtain ⟨k, hk⟩ := hlog
    refine ⟨max (d + l + 1) (k + 1), le_max_left _ _, ?_⟩
    have hρc : targ ≤ ρ ^ (max (d + l + 1) (k + 1) - 1) :=
      hk.trans (pow_le_pow_right₀ hρ.le (by omega))
    have hden_pos : 0 < γ * ρ ^ (max (d + l + 1) (k + 1) - 1) :=
      mul_pos hγ_pos (pow_pos (lt_trans zero_lt_one hρ) _)
    rw [show (m : ℝ) * (K₁ * (Γ * ϑ ^ (m - 1)) / (γ * ρ ^ (max (d + l + 1) (k + 1) - 1))) =
        (m : ℝ) * K₁ * Γ * ϑ ^ (m - 1) / (γ * ρ ^ (max (d + l + 1) (k + 1) - 1)) by ring]
    rw [div_le_iff₀ hden_pos]
    have := (div_le_iff₀ (mul_pos hδ_pos hγ_pos)).mp hρc
    linarith
  obtain ⟨c, hc, hc_bound⟩ := hex_c
  -- Instantiate the conversion grid
  let G : GridSpec p 𝕜 := convGrid b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hGd : G.b = b := rfl
  have hGc : G.c = c := rfl
  have hGr : G.r_star = m + 1 := rfl
  have hGl : G.l = l := rfl
  have hc_lt_dim : c < G.toBlock.d := by
    change c < (m + 1) * c
    nlinarith
  let r0 : Fin G.r_star := ⟨0, convGrid_r0_lt b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos⟩
  obtain ⟨hr0_copy, hr_rec, hcopy_unique, hcopySum_eq⟩ :=
    convGrid_props b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  have hΥ_bound := conv_Υ_bound b q m c hm2 hc hρ hΓ_pos hγ_pos hΓ_le_one hγ_le1
  have hβ_le : G.beta ≤ δ := conv_beta_le b q m c hm2 hc hρ hΓ_pos hγ_pos hγ_le3 hc_bound hΥ_bound
  have h22 := G.lemma2_2 hτ0 hτ1 hρd.le hβ_le hδη hη1
  let J : b.K →ₗᵢ[𝕜] G.E := G.Jrow r0
  let P : G.E →L[𝕜] b.K := G.Prow r0
  let A := convIdealA b q m c hm2 hc ρ Γ γ hρ hΓ_pos hγ_pos
  obtain ⟨hA_J, hP_A, _, _, _, hA_norm⟩ :=
    convIdealA_props b q m c hm2 hc hρ hΓ_pos hγ_pos
  let V_dual : StrongDual 𝕜 b.K →ₗᵢ[𝕜] StrongDual 𝕜 G.E :=
    { toFun := fun β => β.comp P
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun β => by
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
          exact (β.le_opNorm (P x)).trans (mul_le_mul_of_nonneg_left
            (by simpa using P.le_of_opNorm_le (G.norm_Prow_le_one r0) x) (norm_nonneg _))
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          have hv := (β.comp P).le_opNorm (J v)
          change ‖β (P (J v))‖ ≤ ‖β.comp P‖ * ‖J v‖ at hv
          rw [show P (J v) = v from G.Prow_Jrow_self r0 v,
            show ‖J v‖ = ‖v‖ from J.norm_map v] at hv
          exact hv }
  let W_dual : StrongDual 𝕜 G.E →L[𝕜] StrongDual 𝕜 b.K :=
    (ContinuousLinearMap.compL 𝕜 b.K G.E 𝕜).flip J.toContinuousLinearMap
  have hSc_err : ‖G.S ^ c - A‖ ≤ η :=
    conv_Sc_err b q m c hm2 hc hρ hΓ_pos hγ_pos hη0 hκΓ hγ_le2 hm_bound hΥ_bound
  let sep_conv : (b.K →L[𝕜] b.K) → (b.K →L[𝕜] b.K) → (G.E →L[𝕜] G.E) :=
    fun Ap Am => ((1 / 2 : ℝ) : 𝕜) • (J.toContinuousLinearMap ∘L (Ap + Am) ∘L P)
  let cd : ConvData b G.toBlock J V_dual η :=
    { c := c
      q := q
      hc_pos := by omega
      hc_lt := hc_lt_dim
      hdeg := hdeg
      inter_primal := by
        change ‖(G.S ^ c) ∘L J.toContinuousLinearMap -
            J.toContinuousLinearMap ∘L aeval b.t q‖ ≤ η
        have heq : (G.S ^ c) ∘L J.toContinuousLinearMap -
            J.toContinuousLinearMap ∘L aeval b.t q =
            (G.S ^ c - A) ∘L J.toContinuousLinearMap := by
          apply ContinuousLinearMap.ext; intro v
          change (G.S ^ c) (J v) - J (aeval b.t q v) = (G.S ^ c) (J v) - A (J v)
          rw [show A (J v) = J (aeval b.t q v) from hA_J v]
        rw [heq]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hJn : ‖J.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
        exact (mul_le_of_le_one_right (norm_nonneg _) hJn).trans hSc_err
      inter_dual := fun β => by
        change ‖(V_dual β).comp (G.S ^ c) - V_dual (β.comp (aeval b.t q))‖ ≤ η * ‖β‖
        have heq : (V_dual β).comp (G.S ^ c) - V_dual (β.comp (aeval b.t q)) =
            β.comp (P ∘L (G.S ^ c - A)) := by
          apply ContinuousLinearMap.ext; intro x
          change β (P ((G.S ^ c) x)) - β (aeval b.t q (P x)) = β (P ((G.S ^ c) x - A x))
          rw [map_sub, map_sub, show P (A x) = aeval b.t q (P x) from hP_A x]
        rw [heq]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have hPerr : ‖P ∘L (G.S ^ c - A)‖ ≤ η :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) (G.norm_Prow_le_one r0)).trans hSc_err)
        have := mul_le_mul_of_nonneg_left hPerr (norm_nonneg β)
        linarith
      norm_pow_le := by
        change ‖G.S ^ c‖ ≤ max ‖aeval b.t q‖ ϑ + η
        calc ‖G.S ^ c‖
            ≤ ‖A‖ + ‖G.S ^ c - A‖ := norm_le_norm_add_norm_sub' _ _
          _ ≤ max ‖aeval b.t q‖ ϑ + η := add_le_add hA_norm hSc_err }
  refine ⟨G.toBlock,
    { V := J
      V_dual := V_dual
      W_plus := P
      W_minus := P
      W_dual_plus := W_dual
      W_dual_minus := W_dual
      W_plus_V := fun v => G.Prow_Jrow_self r0 v
      W_minus_V := fun v => G.Prow_Jrow_self r0 v
      W_dual_plus_Vdual := fun β => by
        apply ContinuousLinearMap.ext; intro v
        exact congrArg β (G.Prow_Jrow_self r0 v)
      W_dual_minus_Vdual := fun β => by
        apply ContinuousLinearMap.ext; intro v
        exact congrArg β (G.Prow_Jrow_self r0 v)
      pyth := fun v => by
        have h : ‖P v‖ ≤ ‖v‖ := by
          have h' := P.le_of_opNorm_le (G.norm_Prow_le_one r0) v
          rwa [one_mul] at h'
        have hr : ‖P v‖ ^ p ≤ ‖v‖ ^ p := Real.rpow_le_rpow (norm_nonneg _) h hp_pos.le
        change (‖P v‖ ^ p + ‖P v‖ ^ p) / 2 ≤ ‖v‖ ^ p
        linarith only [hr]
      pyth_dual := fun w => by
        have h : ‖W_dual w‖ ≤ ‖w‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
          exact (w.le_opNorm (J v)).trans_eq (congrArg (‖w‖ * ·) (J.norm_map v))
        have hr : ‖W_dual w‖ ^ Real.conjExponent p ≤ ‖w‖ ^ Real.conjExponent p :=
          Real.rpow_le_rpow (norm_nonneg _) h hpq.symm.pos.le
        change (‖W_dual w‖ ^ Real.conjExponent p + ‖W_dual w‖ ^ Real.conjExponent p) / 2 ≤
          ‖w‖ ^ Real.conjExponent p
        linarith only [hr]
      sep := sep_conv
      sep_sub := fun Ap Am Bp Bm => by
        apply ContinuousLinearMap.ext; intro v
        change ((1 / 2 : ℝ) : 𝕜) • J (Ap (P v) + Am (P v)) -
            ((1 / 2 : ℝ) : 𝕜) • J (Bp (P v) + Bm (P v)) =
          ((1 / 2 : ℝ) : 𝕜) • J ((Ap (P v) - Bp (P v)) + (Am (P v) - Bm (P v)))
        rw [← smul_sub, ← map_sub, add_sub_add_comm]
      norm_sep_le := fun Ap Am {M'} hAp hAm => by
        refine ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg _) hAp) fun v => ?_
        have hM'0 : 0 ≤ M' := le_trans (norm_nonneg _) hAp
        have h1 : ‖Ap (P v) + Am (P v)‖ ≤ (2 * M') * ‖P v‖ := by
          have ha := norm_add_le (Ap (P v)) (Am (P v))
          have hb := Ap.le_of_opNorm_le hAp (P v)
          have hc := Am.le_of_opNorm_le hAm (P v)
          linarith only [ha, hb, hc]
        have h2 : ‖P v‖ ≤ ‖v‖ := by
          simpa only [one_mul] using P.le_of_opNorm_le (G.norm_Prow_le_one r0) v
        change ‖((1 / 2 : ℝ) : 𝕜) • J (Ap (P v) + Am (P v))‖ ≤ M' * ‖v‖
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          show ‖J (Ap (P v) + Am (P v))‖ = ‖Ap (P v) + Am (P v)‖ from J.norm_map _]
        calc (1 / 2 : ℝ) * ‖Ap (P v) + Am (P v)‖
            ≤ (1 / 2 : ℝ) * ((2 * M') * ‖P v‖) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ = M' * ‖P v‖ := by ring
          _ ≤ M' * ‖v‖ := mul_le_mul_of_nonneg_left h2 hM'0
      eval_sep := fun Ap Am v w => by
        let v' : G.E := v
        let w' : StrongDual 𝕜 G.E := w
        change w' (((1 / 2 : ℝ) : 𝕜) • J (Ap (P v') + Am (P v'))) =
          (w' (J (Ap (P v'))) + w' (J (Am (P v')))) / 2
        rw [map_smul, map_add, map_add, smul_eq_mul,
          show ((1 / 2 : ℝ) : 𝕜) = (2 : 𝕜)⁻¹ by push_cast; ring, inv_mul_eq_div]
      τ_curr := τ
      η_next := η
      θ_curr := θ
      θ_next := θ
      ν_next := 6 * θ
      hτ_pos := hτ0
      hτ_le := hτ1
      hη_pos := hη0
      hη_le := hη1
      hθ_curr_pos := hθ0
      hθ_curr_le := hθ1
      hθ_next_pos := hθ0
      hθ_next_le := le_rfl
      hν_pos := by linarith
      inter_primal := fun g hg => h22.2.2.1 r0 ((hcopy_unique r0).mpr rfl) g hg
      inter_dual := fun g hg β => by
        change ‖(V_dual β).comp (aeval G.S g) - V_dual (β.comp (aeval b.t g))‖ ≤
          η * polyL1Norm g * ‖β‖
        have hcomp : (V_dual β).comp (aeval G.S g) - V_dual (β.comp (aeval b.t g)) =
            β.comp (P ∘L aeval G.S g - aeval b.t g ∘L P) := by
          apply ContinuousLinearMap.ext; intro x
          change β (P (aeval G.S g x)) - β (aeval b.t g (P x)) =
            β (P (aeval G.S g x) - aeval b.t g (P x))
          rw [map_sub]
        rw [hcomp]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        have h2 := h22.2.2.2.1 r0 ((hcopy_unique r0).mpr rfl) g hg
        exact (mul_le_mul_of_nonneg_left h2 (norm_nonneg β)).trans_eq (mul_comm _ _)
      aeval_norm := fun g hg => h22.2.1 g hg
      split_test := conv_split_test b q m c hm2 hc hρ hΓ_pos hγ_pos hτ0 hτ1 hη0 hη1 hθ0
        hcopySum_eq h22.2.2.2.2
      reach := none
      conv := some cd
      dim_ge_two_mul := by
        change 2 * d ≤ (m + 1) * c
        have h1 : 2 ≤ m + 1 := by omega
        have h2 : d ≤ c := by omega
        exact Nat.mul_le_mul h1 h2
      coord := StepCoord.conv G.r_star c G.hr_star (by omega)
        (LinearIsometryEquiv.refl 𝕜 G.E)
        rfl
        (fun _ _ => rfl)
        (fun v r i => by
          change (if h : r = r0 ∧ i.val < b.d then (b.e_coord v).ofLp ⟨i.val, h.2⟩ else 0) =
            if h : r.val = 0 ∧ i.val < b.d then (b.e_coord v).ofLp ⟨i.val, h.2⟩ else 0
          by_cases h : r.val = 0 ∧ i.val < b.d
          · rw [dite_eq_left ⟨Fin.ext h.1, h.2⟩, dite_eq_left h]
          · rw [dite_eq_right (fun h' => h ⟨congrArg Fin.val h'.1, h'.2⟩), dite_eq_right h])
        (fun β u => rfl) },
    rfl, rfl, rfl, rfl, rfl, rfl, cd, rfl, rfl⟩

end ConversionHelpers

end InvariantSubset
