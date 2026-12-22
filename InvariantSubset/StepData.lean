/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.LpGrid

@[expose] public section

/-!
# Unified Step Interface (`StepData`)

Bundles the transition data from `b_curr` to `b_next` across both separation (`n % 3 = 0, 1`)
and conversion (`n % 3 = 2`) steps, including Banach-space dual maps, averaging inequalities,
low-power bounds (T2), test splitting (T4), optional reach (T5), optional conversion (T6),
and coordinate descriptions for `LpEmbedding.lean`.
-/

open Polynomial

noncomputable section

namespace InvariantSubset

/-- Conversion-specific data attached to a `n ≡ 2 (mod 3)` step. -/
structure ConvData {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]
    (b_curr b_next : Block (ENNReal.ofReal p) 𝕜)
    (V : b_curr.K →ₗᵢ[𝕜] b_next.K)
    (V_dual : StrongDual 𝕜 b_curr.K →ₗᵢ[𝕜] StrongDual 𝕜 b_next.K)
    (η_next : ℝ) where
  c : ℕ
  q : 𝕜[X]
  hc_pos : 1 ≤ c
  hc_lt : c < b_next.d
  hdeg : q.natDegree < b_curr.d
  inter_primal :
    ‖(b_next.t ^ c) ∘L V.toContinuousLinearMap -
      V.toContinuousLinearMap ∘L aeval b_curr.t q‖ ≤ η_next
  inter_dual : ∀ β : StrongDual 𝕜 b_curr.K,
    ‖(V_dual β).comp (b_next.t ^ c) - V_dual (β.comp (aeval b_curr.t q))‖ ≤ η_next * ‖β‖
  norm_pow_le :
    ‖b_next.t ^ c‖ ≤ max ‖aeval b_curr.t q‖ (polyL1Norm q + 1) + η_next

/-- Coordinate-level description of `V` and `V_dual` for dyadic cell bisection in `LpEmbedding`. -/
inductive StepCoord (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)]
    (b_curr b_next : Block (ENNReal.ofReal p) 𝕜)
    (V : b_curr.K →ₗᵢ[𝕜] b_next.K)
    (V_dual : StrongDual 𝕜 b_curr.K →ₗᵢ[𝕜] StrongDual 𝕜 b_next.K) where
  | sep (r_star P : ℕ) (hr_star : r_star = 2 * b_curr.d) (hP : b_curr.d < P)
      (equiv : b_next.K ≃ₗᵢ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin P => 𝕜))
      (hd_eq : b_next.d = r_star * P)
      (e_coord_eq : ∀ (u : b_next.K) (k : Fin b_next.d),
        (b_next.e_coord u).ofLp k =
          (equiv u).ofLp (finProdFinEquiv.symm ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hd_eq⟩))
      (V_eq : ∀ (v : b_curr.K) (r : Fin r_star) (i : Fin P),
        (equiv (V v)).ofLp (r, i) =
          if h : (r.val = 0 ∨ r.val = b_curr.d) ∧ i.val < b_curr.d then
            ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) * (b_curr.e_coord v).ofLp ⟨i.val, h.2⟩
          else 0)
      (Vdual_eq : ∀ (β : StrongDual 𝕜 b_curr.K) (u : b_next.K),
        V_dual β u =
          ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
            (β (b_curr.e_coord.symm (WithLp.toLp (ENNReal.ofReal p) fun i =>
                (equiv u).ofLp (⟨0, by have := b_curr.hd; omega⟩, ⟨i.val, lt_trans i.isLt hP⟩))) +
             β (b_curr.e_coord.symm (WithLp.toLp (ENNReal.ofReal p) fun i =>
                (equiv u).ofLp (⟨b_curr.d, by have := b_curr.hd; omega⟩, ⟨i.val, lt_trans i.isLt hP⟩)))))
  | conv (r_star c : ℕ) (hr_star : 1 ≤ r_star) (hc : b_curr.d < c)
      (equiv : b_next.K ≃ₗᵢ[𝕜] PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin c => 𝕜))
      (hd_eq : b_next.d = r_star * c)
      (e_coord_eq : ∀ (u : b_next.K) (k : Fin b_next.d),
        (b_next.e_coord u).ofLp k =
          (equiv u).ofLp (finProdFinEquiv.symm ⟨k.val, Nat.lt_of_lt_of_eq k.isLt hd_eq⟩))
      (V_eq : ∀ (v : b_curr.K) (r : Fin r_star) (i : Fin c),
        (equiv (V v)).ofLp (r, i) =
          if h : r.val = 0 ∧ i.val < b_curr.d then
            (b_curr.e_coord v).ofLp ⟨i.val, h.2⟩
          else 0)
      (Vdual_eq : ∀ (β : StrongDual 𝕜 b_curr.K) (u : b_next.K),
        V_dual β u =
          β (b_curr.e_coord.symm (WithLp.toLp (ENNReal.ofReal p) fun i =>
            (equiv u).ofLp (⟨0, hr_star⟩, ⟨i.val, lt_trans i.isLt hc⟩))))

/-- Predicate: `StepCoord` comes from a separation step. -/
def StepCoord.isSep {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]
    {b_curr b_next : Block (ENNReal.ofReal p) 𝕜}
    {V : b_curr.K →ₗᵢ[𝕜] b_next.K}
    {V_dual : StrongDual 𝕜 b_curr.K →ₗᵢ[𝕜] StrongDual 𝕜 b_next.K} :
    StepCoord p 𝕜 b_curr b_next V V_dual → Prop
  | .sep .. => True
  | .conv .. => False

/-- Unified transition data from level `n` (`b_curr`) to level `n + 1` (`b_next`). -/
structure StepData (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)]
    (b_curr b_next : Block (ENNReal.ofReal p) 𝕜) where
  V : b_curr.K →ₗᵢ[𝕜] b_next.K
  V_dual : StrongDual 𝕜 b_curr.K →ₗᵢ[𝕜] StrongDual 𝕜 b_next.K
  W_plus : b_next.K →L[𝕜] b_curr.K
  W_minus : b_next.K →L[𝕜] b_curr.K
  W_dual_plus : StrongDual 𝕜 b_next.K →L[𝕜] StrongDual 𝕜 b_curr.K
  W_dual_minus : StrongDual 𝕜 b_next.K →L[𝕜] StrongDual 𝕜 b_curr.K
  W_plus_V : ∀ v : b_curr.K, W_plus (V v) = v
  W_minus_V : ∀ v : b_curr.K, W_minus (V v) = v
  W_dual_plus_Vdual : ∀ β : StrongDual 𝕜 b_curr.K, W_dual_plus (V_dual β) = β
  W_dual_minus_Vdual : ∀ β : StrongDual 𝕜 b_curr.K, W_dual_minus (V_dual β) = β
  pyth : ∀ v : b_next.K, (‖W_minus v‖ ^ p + ‖W_plus v‖ ^ p) / 2 ≤ ‖v‖ ^ p
  pyth_dual : ∀ w : StrongDual 𝕜 b_next.K,
    (‖W_dual_minus w‖ ^ Real.conjExponent p + ‖W_dual_plus w‖ ^ Real.conjExponent p) / 2 ≤
      ‖w‖ ^ Real.conjExponent p
  sep : (b_curr.K →L[𝕜] b_curr.K) → (b_curr.K →L[𝕜] b_curr.K) → (b_next.K →L[𝕜] b_next.K)
  sep_sub : ∀ Ap Am Bp Bm, sep Ap Am - sep Bp Bm = sep (Ap - Bp) (Am - Bm)
  norm_sep_le : ∀ Ap Am {M : ℝ}, ‖Ap‖ ≤ M → ‖Am‖ ≤ M → ‖sep Ap Am‖ ≤ M
  eval_sep : ∀ Ap Am (v : b_next.K) (w : StrongDual 𝕜 b_next.K),
    w (sep Ap Am v) = (W_dual_plus w (Ap (W_plus v)) + W_dual_minus w (Am (W_minus v))) / 2
  τ_curr : ℝ
  η_next : ℝ
  θ_curr : ℝ
  θ_next : ℝ
  ν_next : ℝ
  hτ_pos : 0 < τ_curr
  hτ_le : τ_curr ≤ 1
  hη_pos : 0 < η_next
  hη_le : η_next ≤ 1
  hθ_curr_pos : 0 < θ_curr
  hθ_curr_le : θ_curr ≤ 1
  hθ_next_pos : 0 < θ_next
  hθ_next_le : θ_next ≤ θ_curr
  hν_pos : 0 < ν_next
  /-- Low-power primal intertwining (T2). -/
  inter_primal : ∀ g : 𝕜[X], g.natDegree ≤ b_curr.d →
    ‖aeval b_next.t g ∘L V.toContinuousLinearMap -
      V.toContinuousLinearMap ∘L aeval b_curr.t g‖ ≤ η_next * polyL1Norm g
  /-- Low-power dual intertwining (T2). -/
  inter_dual : ∀ g : 𝕜[X], g.natDegree ≤ b_curr.d →
    ∀ β : StrongDual 𝕜 b_curr.K,
      ‖(V_dual β).comp (aeval b_next.t g) - V_dual (β.comp (aeval b_curr.t g))‖ ≤
        η_next * polyL1Norm g * ‖β‖
  /-- Low-power operator norm bound (T2). -/
  aeval_norm : ∀ g : 𝕜[X], g.natDegree ≤ b_curr.d →
    ‖aeval b_next.t g‖ ≤ max ‖aeval b_curr.t g‖ ((1 + τ_curr) * polyL1Norm g) + η_next * polyL1Norm g
  /-- Test splitting across one step (T4). -/
  split_test : ∀ p_plus p_minus : 𝕜[X],
    p_plus ∈ b_curr.Tests θ_curr → p_minus ∈ b_curr.Tests θ_curr →
    ∃ g ∈ b_next.Tests θ_next,
      ‖aeval b_next.t g - sep (aeval b_curr.t p_plus) (aeval b_curr.t p_minus)‖ ≤ ν_next
  /-- Optional reach constant `μ` (populated at `n % 3 = 0`). -/
  reach : Option {μ : ℝ // 0 < μ ∧ ∀ (v : b_next.K) (w : StrongDual 𝕜 b_next.K),
    ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖W_minus v‖ → 1 / 2 ≤ ‖W_dual_plus w‖ →
    ∃ g ∈ b_next.Tests θ_next, μ ≤ RCLike.re (w (aeval b_next.t g v))}
  /-- Optional conversion data (populated at `n % 3 = 2`). -/
  conv : Option (ConvData b_curr b_next V V_dual η_next)
  /-- Dimension doubling: `2 * d_curr ≤ d_next`. -/
  dim_ge_two_mul : 2 * b_curr.d ≤ b_next.d
  /-- Explicit coordinate description for dyadic cell bisection. -/
  coord : StepCoord p 𝕜 b_curr b_next V V_dual

/-! ### Reusable `ℓ^p` / `ℓ^q` pairing helpers for two disjoint copy heads -/

section TwoCopyHelpers

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]

theorem hp_conj_pos : 0 < Real.conjExponent p :=
  (Real.HolderConjugate.conjExponent (Fact.out : 1 < p)).symm.pos

theorem two_rpow_inv_p_mul_q :
    ((2 : ℝ) ^ (1 / p))⁻¹ * ((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ = (2 : ℝ)⁻¹ := by
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  rw [← mul_inv, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hsum : 1 / p + 1 / Real.conjExponent p = 1 := by
    simpa [one_div] using hpq.inv_add_inv_eq_one
  rw [hsum, Real.rpow_one]

theorem two_rpow_p_mul_q :
    (2 : ℝ) ^ (1 / p) * (2 : ℝ) ^ (1 / Real.conjExponent p) = 2 := by
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hsum : 1 / p + 1 / Real.conjExponent p = 1 := by
    simpa [one_div] using hpq.inv_add_inv_eq_one
  rw [hsum, Real.rpow_one]

/-- Disjointness inequality on a grid: `‖P_{r₁} v‖^p + ‖P_{r₂} v‖^p ≤ ‖v‖^p` for `r₁ ≠ r₂`. -/
theorem GridSpec.norm_Prow_pair_rpow_le (G : GridSpec p 𝕜)
    {r₁ r₂ : Fin G.r_star} (hne : r₁ ≠ r₂) (v : G.E) :
    ‖G.Prow r₁ v‖ ^ p + ‖G.Prow r₂ v‖ ^ p ≤ ‖v‖ ^ p := by
  have hp_pos : 0 < p := GridSpec.p_pos
  have hp_to : (ENNReal.ofReal p).toReal = p := GridSpec.ofReal_p_toReal
  let emb₁ : Fin G.b.d ↪ Fin G.r_star × Fin G.c :=
    ⟨fun i => (r₁, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
     fun _ _ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
  let emb₂ : Fin G.b.d ↪ Fin G.r_star × Fin G.c :=
    ⟨fun i => (r₂, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
     fun _ _ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
  let s₁ : Finset (Fin G.r_star × Fin G.c) := Finset.univ.map emb₁
  let s₂ : Finset (Fin G.r_star × Fin G.c) := Finset.univ.map emb₂
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp h2
    exact hne (congrArg Prod.fst heq).symm
  have hP_eq : ∀ (r : Fin G.r_star) (emb : Fin G.b.d ↪ Fin G.r_star × Fin G.c),
      (∀ i, emb i = (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩)) →
      ‖G.Prow r v‖ ^ p = ∑ idx ∈ Finset.univ.map emb, ‖v.ofLp idx‖ ^ p := by
    intro r emb hemb
    rw [← G.b.e_coord.norm_map (G.Prow r v), PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos),
      hp_to, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        hp_pos.ne', Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [hemb i]
    change (G.b.e_coord (G.b.e_coord.symm _)).ofLp i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hP_eq r₁ emb₁ (fun _ => rfl), hP_eq r₂ emb₂ (fun _ => rfl),
    ← Finset.sum_union hdisj,
    PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      hp_pos.ne']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _

/-- Exact `ℓ^p` norm of `a • J_{r₁} u₁ + b • J_{r₂} u₂` for `r₁ ≠ r₂`. -/
theorem GridSpec.norm_Jrow_pair_rpow_eq (G : GridSpec p 𝕜)
    {r₁ r₂ : Fin G.r_star} (hne : r₁ ≠ r₂) (u₁ u₂ : G.b.K) :
    ‖G.Jrow r₁ u₁ + G.Jrow r₂ u₂‖ ^ p = ‖u₁‖ ^ p + ‖u₂‖ ^ p := by
  have hp_pos : 0 < p := GridSpec.p_pos
  have hp_to : (ENNReal.ofReal p).toReal = p := GridSpec.ofReal_p_toReal
  let emb₁ : Fin G.b.d ↪ Fin G.r_star × Fin G.c :=
    ⟨fun i => (r₁, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
     fun _ _ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
  let emb₂ : Fin G.b.d ↪ Fin G.r_star × Fin G.c :=
    ⟨fun i => (r₂, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
     fun _ _ h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
  let s₁ := Finset.univ.map emb₁
  let s₂ := Finset.univ.map emb₂
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨i₂, _, heq⟩ := Finset.mem_map.mp h2
    exact hne (congrArg Prod.fst heq).symm
  rw [PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
    Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      hp_pos.ne']
  rw [← Finset.sum_subset (Finset.subset_univ (s₁ ∪ s₂))]
  · rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    congr 1
    · rw [← G.b.e_coord.norm_map u₁, PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hp_pos.ne']
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(G.Jrow r₁ u₁).ofLp (r₁, ⟨i.val, _⟩) + (G.Jrow r₂ u₂).ofLp (r₁, ⟨i.val, _⟩)‖ ^ p = _
      rw [GridSpec.Jrow_apply, GridSpec.Jrow_apply, dite_eq_left ⟨rfl, i.isLt⟩,
        dite_eq_right (fun h => hne h.1), add_zero]
    · rw [← G.b.e_coord.norm_map u₂, PiLp.norm_eq_sum (by rw [hp_to]; exact hp_pos), hp_to, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hp_pos.ne']
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖(G.Jrow r₁ u₁).ofLp (r₂, ⟨i.val, _⟩) + (G.Jrow r₂ u₂).ofLp (r₂, ⟨i.val, _⟩)‖ ^ p = _
      rw [GridSpec.Jrow_apply, GridSpec.Jrow_apply, dite_eq_right (fun h => hne.symm h.1),
        dite_eq_left ⟨rfl, i.isLt⟩, zero_add]
  · intro ⟨r, i⟩ _ hnot
    have h1 : ¬ (r = r₁ ∧ i.val < G.b.d) := by
      rintro ⟨rfl, hi⟩
      apply hnot
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)
    have h2 : ¬ (r = r₂ ∧ i.val < G.b.d) := by
      rintro ⟨rfl, hi⟩
      apply hnot
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩)
    change ‖(G.Jrow r₁ u₁).ofLp (r, i) + (G.Jrow r₂ u₂).ofLp (r, i)‖ ^ p = 0
    rw [GridSpec.Jrow_apply, GridSpec.Jrow_apply, dif_neg h1, dif_neg h2, add_zero, norm_zero,
      Real.zero_rpow hp_pos.ne']

/-- `ℓ^q` dual norm inequality for two disjoint copy heads:
`‖w ∘ J_{r₁}‖^q + ‖w ∘ J_{r₂}‖^q ≤ ‖w‖^q`. -/
theorem GridSpec.norm_dual_Jrow_pair_rpow_le (G : GridSpec p 𝕜)
    {r₁ r₂ : Fin G.r_star} (hne : r₁ ≠ r₂) (w : StrongDual 𝕜 G.E) :
    ‖w.comp (G.Jrow r₁).toContinuousLinearMap‖ ^ Real.conjExponent p +
    ‖w.comp (G.Jrow r₂).toContinuousLinearMap‖ ^ Real.conjExponent p ≤
    ‖w‖ ^ Real.conjExponent p := by
  set q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  set w₁ := w.comp (G.Jrow r₁).toContinuousLinearMap
  set w₂ := w.comp (G.Jrow r₂).toContinuousLinearMap
  have hunit : ∀ (φ : StrongDual 𝕜 G.b.K),
      ∃ u : G.b.K, ‖u‖ ≤ 1 ∧ φ u = (‖φ‖ : 𝕜) := by
    intro φ
    by_cases hφ : φ = 0
    · exact ⟨0, by simp, by simp [hφ]⟩
    · have : ProperSpace G.b.K := FiniteDimensional.proper 𝕜 G.b.K
      have hcomp : IsCompact (Metric.closedBall (0 : G.b.K) 1) := isCompact_closedBall 0 1
      have hne_ball : (Metric.closedBall (0 : G.b.K) 1).Nonempty := ⟨0, by simp⟩
      obtain ⟨u₀, hu₀, hmax⟩ := hcomp.exists_isMaxOn hne_ball (continuous_norm.comp φ.continuous).continuousOn
      have hφ_eq : ‖φ u₀‖ = ‖φ‖ := by
        apply le_antisymm
        · exact (φ.le_opNorm u₀).trans (mul_le_of_le_one_right (norm_nonneg _) (by simpa using hu₀))
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
          by_cases hx : x = 0
          · simp [hx]
          · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
            let y : G.b.K := (((‖x‖⁻¹ : ℝ) : 𝕜)) • x
            have hy : y ∈ Metric.closedBall (0 : G.b.K) 1 := by
              simp [y, norm_smul, inv_mul_cancel₀ hxn.ne']
            have hle : ‖φ y‖ ≤ ‖φ u₀‖ := hmax hy
            have hy_eq : ‖φ y‖ = ‖x‖⁻¹ * ‖φ x‖ := by
              simp [y, map_smul]
            rw [hy_eq] at hle
            exact ((inv_mul_le_iff₀ hxn).mp hle).trans_eq (mul_comm _ _)
      have hpos : 0 < ‖φ u₀‖ := by rw [hφ_eq]; exact norm_pos_iff.mpr hφ
      let phase : 𝕜 := ((‖φ u₀‖⁻¹ : ℝ) : 𝕜) * starRingEnd 𝕜 (φ u₀)
      have hphase_norm : ‖phase‖ = 1 := by
        simp [phase, norm_mul, inv_mul_cancel₀ hpos.ne']
      refine ⟨phase • u₀, ?_, ?_⟩
      · rw [norm_smul, hphase_norm, one_mul]; simpa using hu₀
      · rw [map_smul, smul_eq_mul, mul_assoc]
        have hconj : starRingEnd 𝕜 (φ u₀) * φ u₀ = ((‖φ u₀‖ ^ 2 : ℝ) : 𝕜) := by
          rw [mul_comm, RCLike.mul_conj]; push_cast; rfl
        rw [hconj, ← RCLike.ofReal_mul]
        congr 1
        rw [← hφ_eq]
        field_simp
  obtain ⟨u₁, hu₁, hwu₁⟩ := hunit w₁
  obtain ⟨u₂, hu₂, hwu₂⟩ := hunit w₂
  set c₁ : ℝ := ‖w₁‖ ^ (q - 1)
  set c₂ : ℝ := ‖w₂‖ ^ (q - 1)
  have hc₁ : 0 ≤ c₁ := Real.rpow_nonneg (norm_nonneg _) _
  have hc₂ : 0 ≤ c₂ := Real.rpow_nonneg (norm_nonneg _) _
  let x : G.E := G.Jrow r₁ ((c₁ : 𝕜) • u₁) + G.Jrow r₂ ((c₂ : 𝕜) • u₂)
  set S : ℝ := ‖w₁‖ ^ q + ‖w₂‖ ^ q
  have hS0 : 0 ≤ S := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hwx : w x = (S : 𝕜) := by
    change w (G.Jrow r₁ ((c₁ : 𝕜) • u₁) + G.Jrow r₂ ((c₂ : 𝕜) • u₂)) = (S : 𝕜)
    rw [map_add, map_smul, map_smul, map_smul, map_smul]
    change (c₁ : 𝕜) * w₁ u₁ + (c₂ : 𝕜) * w₂ u₂ = (S : 𝕜)
    rw [hwu₁, hwu₂, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    congr 1
    have hpow : ∀ a : ℝ, 0 ≤ a → a ^ (q - 1) * a = a ^ q := fun a ha => by
      by_cases h0 : a = 0
      · subst h0; rw [mul_zero, Real.zero_rpow hq_pos.ne']
      · rw [show a ^ (q - 1) * a = a ^ (q - 1) * a ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm h0))]
        simp
    rw [hpow ‖w₁‖ (norm_nonneg _), hpow ‖w₂‖ (norm_nonneg _)]
  have hx_pow : ‖x‖ ^ p ≤ S := by
    rw [G.norm_Jrow_pair_rpow_eq hne]
    have hpq_mul : (q - 1) * p = q := hpq.symm.sub_one_mul_conj
    have hterm : ∀ (a : ℝ) (u : G.b.K), 0 ≤ a → ‖u‖ ≤ 1 →
        ‖((a ^ (q - 1) : ℝ) : 𝕜) • u‖ ^ p ≤ a ^ q := by
      intro a u ha hu
      have h1 : ‖((a ^ (q - 1) : ℝ) : 𝕜) • u‖ ≤ a ^ (q - 1) := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg ha _)]
        exact mul_le_of_le_one_right (Real.rpow_nonneg ha _) hu
      calc ‖((a ^ (q - 1) : ℝ) : 𝕜) • u‖ ^ p
          ≤ (a ^ (q - 1)) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
        _ = a ^ ((q - 1) * p) := by rw [← Real.rpow_mul ha]
        _ = a ^ q := by rw [hpq_mul]
    exact add_le_add (hterm ‖w₁‖ u₁ (norm_nonneg _) hu₁) (hterm ‖w₂‖ u₂ (norm_nonneg _) hu₂)
  have hle : S ≤ ‖w‖ * S ^ (1 / p) := by
    have h1 := w.le_opNorm x
    rw [hwx, RCLike.norm_ofReal, abs_of_nonneg hS0] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg x) p) hx_pow (one_div_nonneg.mpr hp_pos.le)
    rw [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
    exact h2
  by_cases hS : S = 0
  · rw [hS]; exact Real.rpow_nonneg (norm_nonneg _) _
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    have hdiv : S ^ (1 / q) ≤ ‖w‖ := by
      have hpow_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hSpos _
      have h1 : S / S ^ (1 / p) ≤ ‖w‖ := (div_le_iff₀ hpow_pos).mpr hle
      have h2 : S / S ^ (1 / p) = S ^ (1 / q) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hSpos.le,
          show S * S ^ (-(1 / p)) = S ^ (1 : ℝ) * S ^ (-(1 / p)) by rw [Real.rpow_one],
          ← Real.rpow_add hSpos]
        congr 1
        have := hpq.inv_add_inv_eq_one
        simp only [one_div] at *
        linarith
      rwa [h2] at h1
    have := Real.rpow_le_rpow (Real.rpow_nonneg hS0 _) hdiv hq_pos.le
    rw [← Real.rpow_mul hS0, one_div_mul_cancel hq_pos.ne', Real.rpow_one] at this
    exact this

end TwoCopyHelpers

end InvariantSubset
