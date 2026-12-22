/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.Fibers

@[expose] public section

/-!
# Tower Embeddings, Limit Operator, Universal Cyclicity & Hypercyclicity

Adapts `Minimal/Limit.lean` and implements Sections 5.c–5.g of
Badea–Calderaro–Noor–Reis (arXiv:2612.17942) generically over `[RCLike 𝕜]` and `1 < p < ∞`.
-/

open Polynomial Filter Topology

noncomputable section

namespace InvariantSubset

/-- Banach-space transpose / continuous dual map `T^* : X^* →L[𝕜] X^*`, `(dualOp L ζ) x = ζ (L x)`. -/
def dualOp {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : X →L[𝕜] X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X X 𝕜).flip L

@[simp]
theorem dualOp_apply {𝕜 : Type} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (L : X →L[𝕜] X) (ζ : StrongDual 𝕜 X) (x : X) :
    dualOp L ζ x = ζ (L x) := rfl

/-! ### Abstract tower embedding interface -/

/-- Compatible isometric embeddings `J n : K_n →ₗᵢ[𝕜] X` with norm-1 retractions
`R n : X →L[𝕜] K_n` whose projections `P_n = J_n ∘ R_n` converge strongly on `X` and `X*`. -/
structure IsEmbed {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)] {α : ℝ}
    (T : InvSubTower p 𝕜 α)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X)
    (R : ∀ n, X →L[𝕜] (T.state n).block.K) : Prop where
  comp : ∀ n (v : (T.state n).block.K), J (n + 1) ((T.step n).V v) = J n v
  retract : ∀ n (v : (T.state n).block.K), R n (J n v) = v
  norm_R : ∀ n, ‖R n‖ ≤ 1
  proj_comp : ∀ n (x : X), R n (J (n + 1) (R (n + 1) x)) = R n x
  comp_dual : ∀ n (β : StrongDual 𝕜 (T.state n).block.K) (u : (T.state (n + 1)).block.K),
    β (R n (J (n + 1) u)) = (T.step n).V_dual β u
  dense : ∀ (x : X) (δ : ℝ), 0 < δ → ∃ N, ∀ n, N ≤ n → ∃ v : (T.state n).block.K, ‖x - J n v‖ ≤ δ
  dense_dual : ∀ ζ : StrongDual 𝕜 X,
    Tendsto (fun n => ‖ζ - ζ.comp ((J n).toContinuousLinearMap ∘L R n)‖) atTop (𝓝 0)

section Projections

variable {𝕜 : Type} [RCLike 𝕜]
  {X E : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

def proj (J : E →ₗᵢ[𝕜] X) (R : X →L[𝕜] E) : X →L[𝕜] X :=
  J.toContinuousLinearMap ∘L R

def projDual (J : E →ₗᵢ[𝕜] X) (R : X →L[𝕜] E) (ζ : StrongDual 𝕜 X) : StrongDual 𝕜 X :=
  ζ.comp (proj J R)

theorem norm_proj_eq (J : E →ₗᵢ[𝕜] X) (R : X →L[𝕜] E) (x : X) :
    ‖proj J R x‖ = ‖R x‖ := J.norm_map _

theorem norm_proj_le (J : E →ₗᵢ[𝕜] X) (R : X →L[𝕜] E) (hR : ‖R‖ ≤ 1) (x : X) :
    ‖proj J R x‖ ≤ ‖x‖ := by
  rw [norm_proj_eq]
  simpa using R.le_of_opNorm_le hR x

theorem norm_sub_proj_le (J : E →ₗᵢ[𝕜] X) (R : X →L[𝕜] E)
    (hret : ∀ v, R (J v) = v) (hR : ‖R‖ ≤ 1) (x : X) (u : E) :
    ‖x - proj J R x‖ ≤ 2 * ‖x - J u‖ := by
  have h : x - proj J R x = (x - J u) - proj J R (x - J u) := by
    simp only [map_sub, proj, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, hret]
    abel
  rw [h]
  linarith [norm_sub_le (x - J u) (proj J R (x - J u)), norm_proj_le J R hR (x - J u)]

end Projections

namespace InvSubTower

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)] {α : ℝ} (T : InvSubTower p 𝕜 α)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem J_up (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (n k : ℕ) (v : (T.state n).block.K) :
    J (n + k) (T.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

omit [CompleteSpace X] in
theorem R_J_up (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (n k : ℕ) (v : (T.state n).block.K) :
    R (n + k) (J n v) = T.up n k v := by
  rw [← T.J_up J R hJ n k v, hJ.retract]

omit [CompleteSpace X] in
theorem R_proj_ge (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (b k : ℕ) (x : X) :
    R b (J (b + k) (R (b + k) x)) = R b x := by
  induction k generalizing x with
  | zero => exact hJ.retract b (R b x)
  | succ k ih =>
      rw [show b + (k + 1) = (b + k) + 1 by ring]
      rw [← ih (J (b + k + 1) (R (b + k + 1) x)), hJ.proj_comp (b + k) x, ih x]

omit [CompleteSpace X] in
theorem projDual_comp_J (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X)
    (R : ∀ n, X →L[𝕜] (T.state n).block.K) (hJ : IsEmbed T J R)
    (ζ : StrongDual 𝕜 X) (b k : ℕ) :
    (projDual (J b) (R b) ζ).comp (J (b + 1 + k)).toContinuousLinearMap =
      T.upDual (b + 1) k ((T.step b).V_dual (ζ.comp (J b).toContinuousLinearMap)) := by
  induction k with
  | zero =>
      ext u; exact hJ.comp_dual b (ζ.comp (J b).toContinuousLinearMap) u
  | succ k ih =>
      ext u
      have h1 : R b (J (b + 1 + (k + 1)) u) =
          R b (J (b + 1 + k) (R (b + 1 + k) (J (b + 1 + (k + 1)) u))) := by
        set x := J (b + 1 + (k + 1)) u
        have := (T.R_proj_ge J R hJ b (1 + k) x).symm
        rwa [← add_assoc] at this
      change ζ (J b (R b (J (b + 1 + (k + 1)) u))) = _
      rw [h1]
      have h2 := DFunLike.congr_fun ih (R (b + 1 + k) (J (b + 1 + (k + 1)) u))
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at h2
      change (projDual (J b) (R b) ζ) (J (b + 1 + k) (R (b + 1 + k) (J (b + 1 + (k + 1)) u))) = _
      rw [h2]
      exact hJ.comp_dual (b + 1 + k) _ u

omit [CompleteSpace X] in
theorem beta_R_eq_upDual_R (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X)
    (R : ∀ n, X →L[𝕜] (T.state n).block.K) (hJ : IsEmbed T J R)
    (n k : ℕ) (β : StrongDual 𝕜 (T.state n).block.K) :
    β.comp (R n) = (T.upDual n k β).comp (R (n + k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext x
      change β (R n x) = (T.step (n + k)).V_dual (T.upDual n k β) (R (n + k + 1) x)
      rw [← hJ.comp_dual (n + k) (T.upDual n k β) (R (n + k + 1) x)]
      have h1 := DFunLike.congr_fun ih (J (n + k + 1) (R (n + k + 1) x))
      simp only [ContinuousLinearMap.comp_apply] at h1
      rw [← h1]
      have h2 := T.R_proj_ge J R hJ n (k + 1) x
      rw [show n + (k + 1) = n + k + 1 by omega] at h2
      rw [h2]

omit [CompleteSpace X] in
theorem proj_tendsto (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X)
    (R : ∀ n, X →L[𝕜] (T.state n).block.K) (hJ : IsEmbed T J R) (x : X) :
    Tendsto (fun N => ‖x - proj (J N) (R N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 4) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  linarith [norm_sub_proj_le (J n) (R n) (hJ.retract n) (hJ.norm_R n) x v]

/-! ### Finite-level polynomial intertwining and norm bounds -/

/-- Primal polynomial intertwining between levels `n` and `n + k`. -/
theorem aeval_up_inter_primal (n k : ℕ) (g : 𝕜[X]) (hg : g.natDegree ≤ (T.state n).block.d)
    (v : (T.state n).block.K) :
    ‖aeval (T.state (n + k)).block.t g (T.up n k v) -
      T.up n k (aeval (T.state n).block.t g v)‖ ≤
      etaTail α n * polyL1Norm g * ‖v‖ := by
  have hchain : ∀ m : ℕ,
      ‖aeval (T.state (n + m)).block.t g (T.up n m v) -
        T.up n m (aeval (T.state n).block.t g v)‖ ≤
      (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g * ‖v‖ := by
    intro m
    induction m with
    | zero =>
        rw [show T.up n 0 v = v from rfl,
          show T.up n 0 (aeval (T.state n).block.t g v) = aeval (T.state n).block.t g v from rfl]
        simp only [Nat.add_zero, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty,
          zero_mul, le_refl]
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, add_mul, up_succ, up_succ]
        have hdeg_m : g.natDegree ≤ (T.state (n + m)).block.d :=
          hg.trans (T.dim_mono (Nat.le_add_right n m))
        have hstep := ((aeval (T.state (n + m + 1)).block.t g ∘L (T.step (n + m)).V.toContinuousLinearMap -
            (T.step (n + m)).V.toContinuousLinearMap ∘L aeval (T.state (n + m)).block.t g).le_of_opNorm_le
            ((T.step (n + m)).inter_primal g hdeg_m) (T.up n m v))
        rw [T.norm_up] at hstep
        have hprev : ‖(T.step (n + m)).V (aeval (T.state (n + m)).block.t g (T.up n m v)) -
            (T.step (n + m)).V (T.up n m (aeval (T.state n).block.t g v))‖ ≤
            (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g * ‖v‖ := by
          rw [← map_sub, LinearIsometry.norm_map]; exact ih
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (aeval (T.state (n + m + 1)).block.t g ((T.step (n + m)).V (T.up n m v)))
          ((T.step (n + m)).V (aeval (T.state (n + m)).block.t g (T.up n m v)))
          ((T.step (n + m)).V (T.up n m (aeval (T.state n).block.t g v)))
        change ‖aeval (T.state (n + m + 1)).block.t g ((T.step (n + m)).V (T.up n m v)) -
          (T.step (n + m)).V (aeval (T.state (n + m)).block.t g (T.up n m v))‖ ≤ _ at hstep
        exact htri.trans ((add_le_add hstep hprev).trans_eq (add_comm _ _))
  have hsum := T.sum_eta_le n k
  have hα0 : 0 ≤ α := by
    by_cases h : α = 0
    · subst h; have := (T.step 0).hη_pos; linarith [T.η_le 0]
    · have := (T.step 0).hη_pos; have := T.η_le 0; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) 1]
  have htail : ∑ j ∈ Finset.range k, (T.step (n + j)).η_next ≤ etaTail α n := by
    unfold etaTail; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + k)]
  exact (hchain k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right htail (polyL1Norm_nonneg g)) (norm_nonneg v))

/-- Dual polynomial intertwining between levels `n` and `n + k`. -/
theorem aeval_upDual_inter (n k : ℕ) (g : 𝕜[X]) (hg : g.natDegree ≤ (T.state n).block.d)
    (β : StrongDual 𝕜 (T.state n).block.K) :
    ‖(T.upDual n k β).comp (aeval (T.state (n + k)).block.t g) -
      T.upDual n k (β.comp (aeval (T.state n).block.t g))‖ ≤
      etaTail α n * polyL1Norm g * ‖β‖ := by
  have hnorm_upDual : ∀ (m : ℕ) (β₀ : StrongDual 𝕜 (T.state n).block.K),
      ‖T.upDual n m β₀‖ = ‖β₀‖ := fun m β₀ => by
    induction m with
    | zero => rfl
    | succ m ihm => rw [upDual_succ, LinearIsometry.norm_map, ihm]
  have hchain : ∀ m : ℕ,
      ‖(T.upDual n m β).comp (aeval (T.state (n + m)).block.t g) -
        T.upDual n m (β.comp (aeval (T.state n).block.t g))‖ ≤
      (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g * ‖β‖ := by
    intro m
    induction m with
    | zero =>
        rw [show T.upDual n 0 β = β from rfl,
          show T.upDual n 0 (β.comp (aeval (T.state n).block.t g)) = β.comp (aeval (T.state n).block.t g) from rfl]
        simp only [Nat.add_zero, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty,
          zero_mul, le_refl]
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, add_mul, upDual_succ, upDual_succ]
        have hdeg_m : g.natDegree ≤ (T.state (n + m)).block.d :=
          hg.trans (T.dim_mono (Nat.le_add_right n m))
        have hstep := (T.step (n + m)).inter_dual g hdeg_m (T.upDual n m β)
        rw [hnorm_upDual m β] at hstep
        have hprev : ‖(T.step (n + m)).V_dual ((T.upDual n m β).comp (aeval (T.state (n + m)).block.t g)) -
            (T.step (n + m)).V_dual (T.upDual n m (β.comp (aeval (T.state n).block.t g)))‖ ≤
            (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g * ‖β‖ := by
          rw [← map_sub, LinearIsometry.norm_map]; exact ih
        have htri := norm_sub_le_norm_sub_add_norm_sub
          (((T.step (n + m)).V_dual (T.upDual n m β)).comp (aeval (T.state (n + m + 1)).block.t g))
          ((T.step (n + m)).V_dual ((T.upDual n m β).comp (aeval (T.state (n + m)).block.t g)))
          ((T.step (n + m)).V_dual (T.upDual n m (β.comp (aeval (T.state n).block.t g))))
        exact htri.trans (by linarith only [hstep, hprev])
  have hsum := T.sum_eta_le n k
  have hα0 : 0 ≤ α := by
    have := (T.step 0).hη_pos; have := T.η_le 0; linarith
  have htail : ∑ j ∈ Finset.range k, (T.step (n + j)).η_next ≤ etaTail α n := by
    unfold etaTail; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + k)]
  exact (hchain k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right htail (polyL1Norm_nonneg g)) (norm_nonneg β))

/-- Polynomial norm growth bound between levels `n` and `n + k`. -/
theorem aeval_norm_chain (n k : ℕ) (g : 𝕜[X]) (hg : g.natDegree ≤ (T.state n).block.d) :
    ‖aeval (T.state (n + k)).block.t g‖ ≤
      max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
        etaTail α n * polyL1Norm g := by
  have hchain : ∀ m : ℕ,
      ‖aeval (T.state (n + m)).block.t g‖ ≤
      max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
        (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, add_mul]
        have hdeg_m : g.natDegree ≤ (T.state (n + m)).block.d :=
          hg.trans (T.dim_mono (Nat.le_add_right n m))
        have hstep := (T.step (n + m)).aeval_norm g hdeg_m
        rw [T.τ_eq (n + m)] at hstep
        have hα0 : 0 ≤ α := by have := (T.step 0).hη_pos; have := T.η_le 0; linarith
        have htau_le : (1 + tauSeq α (n + m)) * polyL1Norm g ≤ (1 + tauSeq α n) * polyL1Norm g :=
          mul_le_mul_of_nonneg_right (by linarith [tauSeq_antitone hα0 (Nat.le_add_right n m)])
            (polyL1Norm_nonneg g)
        have hη_nonneg : 0 ≤ (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g :=
          mul_nonneg (Finset.sum_nonneg fun j _ => (T.step _).hη_pos.le) (polyL1Norm_nonneg g)
        have hmax : max ‖aeval (T.state (n + m)).block.t g‖
              ((1 + tauSeq α (n + m)) * polyL1Norm g) ≤
            max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
              (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g :=
          max_le ih (le_trans (htau_le.trans (le_max_right _ _)) (by linarith))
        rw [← add_mul 1 (tauSeq α n)]
        calc ‖aeval (T.state (n + (m + 1))).block.t g‖
            ≤ max ‖aeval (T.state (n + m)).block.t g‖ ((1 + tauSeq α (n + m)) * polyL1Norm g) +
                (T.step (n + m)).η_next * polyL1Norm g := hstep
          _ ≤ (max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
                (∑ j ∈ Finset.range m, (T.step (n + j)).η_next) * polyL1Norm g) +
                (T.step (n + m)).η_next * polyL1Norm g := add_le_add hmax le_rfl
          _ = max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
                (∑ j ∈ Finset.range m, (T.step (n + j)).η_next + (T.step (n + m)).η_next) *
                  polyL1Norm g := by ring
  have hsum := T.sum_eta_le n k
  have hα0 : 0 ≤ α := by have := (T.step 0).hη_pos; have := T.η_le 0; linarith
  have htail : ∑ j ∈ Finset.range k, (T.step (n + j)).η_next ≤ etaTail α n := by
    unfold etaTail; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + k)]
  exact (hchain k).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right htail (polyL1Norm_nonneg g)))

/-! ### Limit operator `T_lim` and polynomial transfer (Proposition 5.3) -/

/-- Properties satisfied by the strong limit operator `L : X →L[𝕜] X` of the tower. -/
structure IsLimit (hα0 : 0 ≤ α) (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X)
    (R : ∀ n, X →L[𝕜] (T.state n).block.K) (L : X →L[𝕜] X) : Prop where
  norm_le : ‖L‖ ≤ 1 + 2 * α
  aeval_tendsto : ∀ (g : 𝕜[X]) (x : X),
    Tendsto (fun m => aeval ((J m).toContinuousLinearMap ∘L (T.state m).block.t ∘L R m) g x)
      atTop (𝓝 (aeval L g x))
  aeval_inter_primal : ∀ (n : ℕ) (g : 𝕜[X]), g.natDegree ≤ (T.state n).block.d →
    ‖aeval L g ∘L (J n).toContinuousLinearMap -
      (J n).toContinuousLinearMap ∘L aeval (T.state n).block.t g‖ ≤ etaTail α n * polyL1Norm g
  aeval_inter_dual : ∀ (n : ℕ) (g : 𝕜[X]), g.natDegree ≤ (T.state n).block.d →
    ∀ (β : StrongDual 𝕜 (T.state n).block.K),
      ‖(β.comp (R n)).comp (aeval L g) - (β.comp (aeval (T.state n).block.t g)).comp (R n)‖ ≤
        etaTail α n * polyL1Norm g * ‖β‖
  aeval_norm : ∀ (n : ℕ) (g : 𝕜[X]), g.natDegree ≤ (T.state n).block.d →
    ‖aeval L g‖ ≤
      max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
        etaTail α n * polyL1Norm g

/-- Existence of the strong limit operator `L` and full polynomial transfer bounds (Prop. 5.3). -/
theorem exists_limit (hα0 : 0 < α) (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X)
    (R : ∀ n, X →L[𝕜] (T.state n).block.K) (hJ : IsEmbed T J R) :
    ∃ L : X →L[𝕜] X, T.IsLimit hα0.le J R L := by
  let A : ℕ → (X →L[𝕜] X) := fun m =>
    (J m).toContinuousLinearMap ∘L (T.state m).block.t ∘L R m
  have hA_norm : ∀ m, ‖A m‖ ≤ 1 + 2 * α := fun m => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
    simp only [A, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    exact ((T.state m).block.t.le_of_opNorm_le (T.norm_T_le_bound hα0.le m) (R m x)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (R m).le_of_opNorm_le (hJ.norm_R m) x) (by linarith))
  have hA_J : ∀ m (v : (T.state m).block.K), A m (J m v) = J m ((T.state m).block.t v) := by
    intro m v; simp [A, hJ.retract]
  have hA_cauchy_J : ∀ n (v : (T.state n).block.K) m, n ≤ m →
      ‖A m (J n v) - J n ((T.state n).block.t v)‖ ≤ etaTail α n * ‖v‖ := by
    intro n v m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [← T.J_up J R hJ n k v, hA_J, ← T.J_up J R hJ n k ((T.state n).block.t v),
      ← map_sub, LinearIsometry.norm_map]
    have h := T.aeval_up_inter_primal n k (Polynomial.X : 𝕜[X])
      (by simp [(T.state n).block.hd]) v
    simpa [polyL1Norm_X] using h
  -- Strong Cauchy on all of X
  have hC : ∀ x : X, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set C := 1 + 2 * α
    have hC_pos : 0 < C := by linarith
    obtain ⟨N₁, hN₁⟩ := hJ.dense x (ε / (6 * C)) (by positivity)
    have hlim := ((etaTail_tendsto (α := α)).mul_const (‖x‖ + ε / (6 * C)))
    simp only [zero_mul] at hlim
    obtain ⟨n, hn1, hn2⟩ :=
      ((hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 6 by linarith))).and
        (eventually_ge_atTop N₁)).exists
    obtain ⟨v, hv⟩ := hN₁ n hn2
    have hvn : ‖v‖ ≤ ‖x‖ + ε / (6 * C) := by
      rw [← (J n).norm_map v]; linarith [norm_sub_norm_le (J n v) x, norm_sub_rev (J n v) x]
    refine ⟨n, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hdecomp : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n ((T.state n).block.t v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hA_J]; abel
    rw [hdecomp]
    have h1 := ((A m).le_of_opNorm_le (hA_norm m) (x - J n v)).trans
      (mul_le_mul_of_nonneg_left hv hC_pos.le)
    have h2 := ((A n).le_of_opNorm_le (hA_norm n) (x - J n v)).trans
      (mul_le_mul_of_nonneg_left hv hC_pos.le)
    have h3 := (hA_cauchy_J n v m hm).trans
      (mul_le_mul_of_nonneg_left hvn (etaTail_pos hα0 n).le)
    have htri1 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n ((T.state n).block.t v)))
      (A n (x - J n v))
    have htri2 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n ((T.state n).block.t v))
    have hC6 : C * (ε / (6 * C)) = ε / 6 := by field_simp [hC_pos.ne']
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L_lin : X →ₗ[𝕜] X :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf (x + y))
        (by simpa only [map_add] using (hf x).add (hf y))
      map_smul' := fun a x => tendsto_nhds_unique (hf (a • x))
        (by simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a) }
  have hL_bound : ∀ x : X, ‖L_lin x‖ ≤ (1 + 2 * α) * ‖x‖ := fun x =>
    le_of_tendsto' (hf x).norm fun m => (A m).le_of_opNorm_le (hA_norm m) x
  let L : X →L[𝕜] X := L_lin.mkContinuous (1 + 2 * α) hL_bound
  have hL_norm : ‖L‖ ≤ 1 + 2 * α := L_lin.mkContinuous_norm_le (by linarith) hL_bound
  -- Strong convergence of powers and polynomials
  have hpow_tendsto : ∀ k : ℕ, ∀ x : X, Tendsto (fun m => (A m ^ k) x) atTop (𝓝 ((L ^ k) x)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
        intro x
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hC_pos : 0 < 1 + 2 * α := by linarith
        have h1 := (ih x).eventually (Metric.ball_mem_nhds _ (show 0 < ε / (2 * (1 + 2 * α)) by positivity))
        have h2 := (hf ((L ^ k) x)).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 by linarith))
        obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.and h2)
        refine ⟨N, fun m hm => ?_⟩
        obtain ⟨hm1, hm2⟩ := hN m hm
        rw [dist_eq_norm] at hm1 hm2
        rw [dist_eq_norm, pow_succ', pow_succ']
        change ‖A m ((A m ^ k) x) - L ((L ^ k) x)‖ < ε
        have hdecomp : A m ((A m ^ k) x) - L ((L ^ k) x) =
            A m ((A m ^ k) x - (L ^ k) x) + (A m ((L ^ k) x) - f ((L ^ k) x)) := by
          rw [map_sub]; abel
        rw [hdecomp]
        have ha : ‖A m ((A m ^ k) x - (L ^ k) x)‖ < ε / 2 := by
          refine ((A m).le_of_opNorm_le (hA_norm m) _).trans_lt ?_
          have := mul_lt_mul_of_pos_left hm1 hC_pos
          rwa [show (1 + 2 * α) * (ε / (2 * (1 + 2 * α))) = ε / 2 by field_simp [hC_pos.ne']] at this
        exact (norm_add_le _ _).trans_lt (by linarith)
  have haeval_tendsto : ∀ (g : 𝕜[X]) (x : X),
      Tendsto (fun m => aeval (A m) g x) atTop (𝓝 (aeval L g x)) := by
    intro g x
    simp_rw [aeval_eq_sum_support, _root_.sum_apply, _root_.smul_apply]
    refine tendsto_finsetSum g.support fun j _ => ?_
    exact (hpow_tendsto j x).const_smul (g.coeff j)
  -- Action of A_m^k and aeval A_m on J_m v
  have hA_pow_J : ∀ m k (v : (T.state m).block.K),
      (A m ^ k) (J m v) = J m (((T.state m).block.t ^ k) v) := by
    intro m k v
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', pow_succ']
        change A m ((A m ^ k) (J m v)) = _
        rw [ih, hA_J]; rfl
  have hA_aeval_J : ∀ m (g : 𝕜[X]) (v : (T.state m).block.K),
      aeval (A m) g (J m v) = J m (aeval (T.state m).block.t g v) := by
    intro m g v
    rw [aeval_eq_sum_support, aeval_eq_sum_support]
    simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, hA_pow_J]
  have hA_aeval_R : ∀ m (g : 𝕜[X]) (x : X),
      R m (aeval (A m) g x) = aeval (T.state m).block.t g (R m x) := by
    intro m g x
    have hpow_R : ∀ k : ℕ, R m ((A m ^ k) x) = ((T.state m).block.t ^ k) (R m x) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          cases k with
          | zero => simp [A, hJ.retract]
          | succ k =>
              rw [pow_succ' (A m) (k + 1), pow_succ' (T.state m).block.t (k + 1)]
              change R m (A m ((A m ^ (k + 1)) x)) = (T.state m).block.t (((T.state m).block.t ^ (k + 1)) (R m x))
              have hAm : A m ((A m ^ (k + 1)) x) =
                  J m ((T.state m).block.t (R m ((A m ^ (k + 1)) x))) := rfl
              rw [hAm, hJ.retract, ih]
    rw [aeval_eq_sum_support, aeval_eq_sum_support]
    simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, hpow_R]
  -- Transfer bounds
  have hprimal : ∀ (n : ℕ) (g : 𝕜[X]), g.natDegree ≤ (T.state n).block.d →
      ‖aeval L g ∘L (J n).toContinuousLinearMap -
        (J n).toContinuousLinearMap ∘L aeval (T.state n).block.t g‖ ≤
        etaTail α n * polyL1Norm g := by
    intro n g hg
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (etaTail_pos hα0 n).le (polyL1Norm_nonneg g)) fun v => ?_
    refine le_of_tendsto ((haeval_tendsto g (J n v)).sub_const (J n (aeval (T.state n).block.t g v))).norm ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [← T.J_up J R hJ n k v, hA_aeval_J,
      ← T.J_up J R hJ n k (aeval (T.state n).block.t g v), ← map_sub, LinearIsometry.norm_map]
    exact T.aeval_up_inter_primal n k g hg v
  have hdual : ∀ (n : ℕ) (g : 𝕜[X]), g.natDegree ≤ (T.state n).block.d →
      ∀ (β : StrongDual 𝕜 (T.state n).block.K),
        ‖(β.comp (R n)).comp (aeval L g) - (β.comp (aeval (T.state n).block.t g)).comp (R n)‖ ≤
          etaTail α n * polyL1Norm g * ‖β‖ := by
    intro n g hg β
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (etaTail_pos hα0 n).le (polyL1Norm_nonneg g)) (norm_nonneg β)) fun x => ?_
    have htend : Tendsto (fun m => ‖β (R n (aeval (A m) g x)) - β (aeval (T.state n).block.t g (R n x))‖)
        atTop (𝓝 ‖β (R n (aeval L g x)) - β (aeval (T.state n).block.t g (R n x))‖) :=
      (((β.comp (R n)).continuous.tendsto _).comp (haeval_tendsto g x) |>.sub_const _).norm
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 := DFunLike.congr_fun (T.beta_R_eq_upDual_R J R hJ n k β) (aeval (A (n + k)) g x)
    have h2 := DFunLike.congr_fun
      (T.beta_R_eq_upDual_R J R hJ n k (β.comp (aeval (T.state n).block.t g))) x
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2, hA_aeval_R]
    exact (((T.upDual n k β).comp (aeval (T.state (n + k)).block.t g) -
        T.upDual n k (β.comp (aeval (T.state n).block.t g))).le_of_opNorm_le
        (T.aeval_upDual_inter n k g hg β) (R (n + k) x)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa using (R (n + k)).le_of_opNorm_le (hJ.norm_R (n + k)) x)
        (mul_nonneg (mul_nonneg (etaTail_pos hα0 n).le (polyL1Norm_nonneg g)) (norm_nonneg β)))
  have hnorm_clean : ∀ (n : ℕ) (g : 𝕜[X]), g.natDegree ≤ (T.state n).block.d →
      ‖aeval L g‖ ≤
        max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
          etaTail α n * polyL1Norm g := by
    intro n g hg
    set M := max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) +
      etaTail α n * polyL1Norm g
    have hM0 : 0 ≤ M := by
      have : 0 ≤ max ‖aeval (T.state n).block.t g‖ ((1 + tauSeq α n) * polyL1Norm g) :=
        le_trans (norm_nonneg _) (le_max_left _ _)
      have : 0 ≤ etaTail α n * polyL1Norm g :=
        mul_nonneg (etaTail_pos hα0 n).le (polyL1Norm_nonneg g)
      linarith
    refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => ?_
    have hbound : ∀ m, n ≤ m → ‖aeval (A m) g x‖ ≤
        M * ‖x‖ + ‖g.coeff 0‖ * ‖x - proj (J m) (R m) x‖ := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      have heq : aeval (A (n + k)) g x =
          J (n + k) (aeval (T.state (n + k)).block.t g (R (n + k) x)) +
          g.coeff 0 • (x - proj (J (n + k)) (R (n + k)) x) := by
        rw [aeval_eq_sum_support, aeval_eq_sum_support]
        simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul]
        have hsub : ∀ i ∈ g.support, i ≠ 0 →
            (A (n + k) ^ i) x = J (n + k) (((T.state (n + k)).block.t ^ i) (R (n + k) x)) := by
          intro i _ hi
          cases i with
          | zero => exact absurd rfl hi
          | succ i =>
              rw [pow_succ, pow_succ]
              change (A (n + k) ^ i) (J (n + k) ((T.state (n + k)).block.t (R (n + k) x))) = _
              rw [hA_pow_J]; rfl
        by_cases h0 : 0 ∈ g.support
        · rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
          simp only [pow_zero, one_apply_eq_self, smul_sub, proj,
            ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
          rw [Finset.sum_congr rfl fun i hi => by
            rw [hsub i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1]]
          abel
        · rw [Polynomial.notMem_support_iff.mp h0, zero_smul, add_zero]
          exact Finset.sum_congr rfl fun i hi => by
            rw [hsub i hi (fun h => h0 (h ▸ hi))]
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul]))
      rw [LinearIsometry.norm_map]
      have hch := T.aeval_norm_chain n k g hg
      have hRx : ‖R (n + k) x‖ ≤ ‖x‖ := by
        simpa using (R (n + k)).le_of_opNorm_le (hJ.norm_R (n + k)) x
      exact ((aeval (T.state (n + k)).block.t g).le_of_opNorm_le hch _).trans
        (mul_le_mul_of_nonneg_left hRx hM0)
    have hrhs_tend : Tendsto (fun m => M * ‖x‖ + ‖g.coeff 0‖ * ‖x - proj (J m) (R m) x‖)
        atTop (𝓝 (M * ‖x‖)) := by
      simpa using (tendsto_const_nhds.add ((T.proj_tendsto J R hJ x).const_mul ‖g.coeff 0‖))
    exact le_of_tendsto_of_tendsto (haeval_tendsto g x).norm hrhs_tend
      (eventually_atTop.mpr ⟨n, hbound⟩)
  exact ⟨L, ⟨hL_norm, haeval_tendsto, hprimal, hdual, hnorm_clean⟩⟩

/-! ### Universal Cyclicity (Proposition 5.5) -/

omit [CompleteSpace X] in
/-- For every unit `ξ ∈ X` and unit `ζ ∈ X*`, there exists a polynomial `g` with
`RCLike.re (ζ (aeval L g ξ)) > 0`. -/
theorem exists_pos_pairing (hα0 : 0 < α) (hα1 : α ≤ 1)
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (L : X →L[𝕜] X) (hL : T.IsLimit hα0.le J R L)
    (ξ : X) (ζ : StrongDual 𝕜 X) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) :
    ∃ g : 𝕜[X], 0 < RCLike.re (ζ (aeval L g ξ)) := by
  have h1 := T.proj_tendsto J R hJ ξ
  have h2 := hJ.dense_dual ζ
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))).and
     (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32))))
  let n₀ : ℕ := 3 * M
  have hn₀_mod : n₀ % 3 = 0 := by omega
  have hM_le : M ≤ n₀ := by omega
  have hb1 : ‖ξ - proj (J n₀) (R n₀) ξ‖ ≤ 1 / 32 := (hM n₀ hM_le).1.le
  have hb2 : ‖ζ - projDual (J n₀) (R n₀) ζ‖ ≤ 1 / 32 := (hM n₀ hM_le).2.le
  have hμ_pos : 0 < T.reachConst n₀ hn₀_mod := T.reachConst_pos n₀ hn₀_mod
  have hshift : Tendsto (fun k : ℕ => n₀ + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have htail_lim : Tendsto (fun k : ℕ =>
      etaTail α (n₀ + 1 + k) +
        3 * (‖ξ - proj (J (n₀ + 1 + k)) (R (n₀ + 1 + k)) ξ‖ +
             ‖ζ - projDual (J (n₀ + 1 + k)) (R (n₀ + 1 + k)) ζ‖)) atTop (𝓝 0) := by
    have ht1 := (etaTail_tendsto (α := α)).comp hshift
    have ht2 := h1.comp hshift
    have ht3 := h2.comp hshift
    simpa [Function.comp_def, projDual, proj] using ht1.add ((ht2.add ht3).const_mul 3)
  obtain ⟨k, hk⟩ := (htail_lim.eventually (gt_mem_nhds (by linarith : 0 < T.reachConst n₀ hn₀_mod / 4))).exists
  set N := n₀ + 1 + k
  let a0 := R n₀ ξ
  let b0 := ζ.comp (J n₀).toContinuousLinearMap
  let v := R N ξ
  let w := ζ.comp (J N).toContinuousLinearMap
  have hR_le : ∀ n x, ‖R n x‖ ≤ ‖x‖ := fun n x => by
    simpa using (R n).le_of_opNorm_le (hJ.norm_R n) x
  have hcomp_le : ∀ n (φ : StrongDual 𝕜 X), ‖φ.comp (J n).toContinuousLinearMap‖ ≤ ‖φ‖ :=
    fun n φ => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => by
      simpa [(J n).norm_map] using φ.le_opNorm (J n u)
  have ha1 : ‖a0‖ ≤ 1 := (hR_le n₀ ξ).trans hξ.le
  have hb1' : ‖b0‖ ≤ 1 := (hcomp_le n₀ ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖a0‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J n₀) (R n₀) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this; linarith
  have hb2' : 7 / 8 ≤ ‖b0‖ := by
    have hpd : ‖projDual (J n₀) (R n₀) ζ‖ ≤ ‖b0‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
        (b0.le_opNorm (R n₀ x)).trans (mul_le_mul_of_nonneg_left (hR_le n₀ x) (norm_nonneg _))
    have := norm_sub_norm_le ζ (ζ - projDual (J n₀) (R n₀) ζ)
    rw [sub_sub_cancel, hζ] at this; linarith
  have hv1 : ‖v‖ ≤ 1 := (hR_le N ξ).trans hξ.le
  have hw1 : ‖w‖ ≤ 1 := (hcomp_le N ζ).trans hζ.le
  have hva : ‖v - T.up (n₀ + 1) k ((T.step n₀).V a0)‖ ≤ 1 / 32 := by
    have hup : R N (proj (J n₀) (R n₀) ξ) = T.up (n₀ + 1) k ((T.step n₀).V a0) := by
      change R (n₀ + 1 + k) (J n₀ a0) = _
      rw [← hJ.comp n₀, T.R_J_up J R hJ (n₀ + 1) k]
    rw [← hup, ← map_sub]; exact (hR_le N _).trans hb1
  have hwb : ‖w - T.upDual (n₀ + 1) k ((T.step n₀).V_dual b0)‖ ≤ 1 / 32 := by
    rw [← T.projDual_comp_J J R hJ ζ n₀ k, ← ContinuousLinearMap.sub_comp]
    exact (hcomp_le N _).trans hb2
  obtain ⟨p_fam, hp_fam, hC⟩ := T.fibers n₀ k hn₀_mod a0 b0 ha1 ha2 hb1' hb2' v w hva hwb
  obtain ⟨g, hg, hAC⟩ := T.splitting (n₀ + 1) k p_fam hp_fam
  have hdeg : g.natDegree ≤ (T.state N).block.d := hg.2.1.le
  have hl1 : polyL1Norm g ≤ 1 := hg.2.2.1.trans (T.state N).hθ_le
  have hgn : ‖aeval (T.state N).block.t g‖ ≤ 1 := hg.2.2.2
  have hQ_norm : ‖aeval L g‖ ≤ 3 := by
    have h := hL.aeval_norm N g hdeg
    have htau : (1 + tauSeq α N) * polyL1Norm g ≤ 2 := by
      have := tauSeq_le_one hα1 N; nlinarith [polyL1Norm_nonneg g]
    have heta : etaTail α N * polyL1Norm g ≤ 1 := by
      have h1 : etaTail α N ≤ 1 := (etaTail_le_pow hα1 N).trans
        (pow_le_one₀ (by norm_num) (by norm_num))
      nlinarith [polyL1Norm_nonneg g]
    linarith [max_le (hgn.trans (by norm_num)) htau]
  have hinter : ‖aeval L g (J N v) - J N (aeval (T.state N).block.t g v)‖ ≤ etaTail α N := by
    have h := (aeval L g ∘L (J N).toContinuousLinearMap -
      (J N).toContinuousLinearMap ∘L aeval (T.state N).block.t g).le_of_opNorm_le
      (hL.aeval_inter_primal N g hdeg) v
    have h1 : etaTail α N * polyL1Norm g ≤ etaTail α N :=
      mul_le_of_le_one_right (etaTail_pos hα0 N).le hl1
    have h2 : etaTail α N * polyL1Norm g * ‖v‖ ≤ etaTail α N * polyL1Norm g :=
      mul_le_of_le_one_right (mul_nonneg (etaTail_pos hα0 N).le (polyL1Norm_nonneg g)) hv1
    exact h.trans (h2.trans h1)
  set Q := aeval L g
  set C := T.Cop (n₀ + 1) k (fun s => aeval (T.state (n₀ + 1)).block.t (p_fam s))
  have hid : ζ (Q ξ) =
      (ζ - projDual (J N) (R N) ζ) (Q ξ) +
      (projDual (J N) (R N) ζ) (Q (ξ - proj (J N) (R N) ξ)) +
      (projDual (J N) (R N) ζ) (Q (J N v) - J N (aeval (T.state N).block.t g v)) +
      w ((aeval (T.state N).block.t g - C) v) +
      w (C v) := by
    have hpdA : (projDual (J N) (R N) ζ) (J N (aeval (T.state N).block.t g v)) =
        w (aeval (T.state N).block.t g v) := by
      simp [projDual, proj, w, hJ.retract]
    simp only [_root_.sub_apply, map_sub, hpdA]
    change ζ (Q ξ) = (ζ (Q ξ) - (projDual (J N) (R N) ζ) (Q ξ)) +
      ((projDual (J N) (R N) ζ) (Q ξ) - (projDual (J N) (R N) ζ) (Q (J N v))) +
      ((projDual (J N) (R N) ζ) (Q (J N v)) - w (aeval (T.state N).block.t g v)) +
      (w (aeval (T.state N).block.t g v) - w (C v)) + w (C v)
    ring
  have hpd_norm : ‖projDual (J N) (R N) ζ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      change ‖ζ (proj (J N) (R N) x)‖ ≤ 1 * ‖x‖
      linarith [ζ.le_of_opNorm_le hζ.le (proj (J N) (R N) x),
        norm_proj_le (J N) (R N) (hJ.norm_R N) x]
  have e1 : ‖(ζ - projDual (J N) (R N) ζ) (Q ξ)‖ ≤ 3 * ‖ζ - projDual (J N) (R N) ζ‖ := by
    refine ((ζ - projDual (J N) (R N) ζ).le_opNorm _).trans ?_
    have hQξ : ‖Q ξ‖ ≤ 3 := by simpa only [hξ, mul_one] using Q.le_of_opNorm_le hQ_norm ξ
    exact (mul_le_mul_of_nonneg_left hQξ (norm_nonneg _)).trans_eq (mul_comm _ _)
  have e2 : ‖(projDual (J N) (R N) ζ) (Q (ξ - proj (J N) (R N) ξ))‖ ≤
      3 * ‖ξ - proj (J N) (R N) ξ‖ := by
    refine ((projDual (J N) (R N) ζ).le_of_opNorm_le hpd_norm _).trans ?_
    rw [one_mul]
    exact Q.le_of_opNorm_le hQ_norm (ξ - proj (J N) (R N) ξ)
  have e3 : ‖(projDual (J N) (R N) ζ) (Q (J N v) - J N (aeval (T.state N).block.t g v))‖ ≤
      etaTail α N := by
    refine ((projDual (J N) (R N) ζ).le_of_opNorm_le hpd_norm _).trans ?_
    simpa using hinter
  have e4 : ‖w ((aeval (T.state N).block.t g - C) v)‖ ≤ T.nuSum (n₀ + 1) k :=
    (w.le_of_opNorm_le hw1 _).trans (by
      simpa using ((aeval (T.state N).block.t g - C).le_of_opNorm_le hAC v).trans
        (mul_le_mul_of_nonneg_left hv1 (Finset.sum_nonneg fun _ _ => (T.step _).hν_pos.le)))
  have hnu : T.nuSum (n₀ + 1) k ≤ T.reachConst n₀ hn₀_mod / 4 := by
    have h := T.sum_nu_le n₀ hn₀_mod k
    unfold nuSum
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 2)]
  refine ⟨g, ?_⟩
  have hre := congrArg RCLike.re hid
  simp only [map_add] at hre
  have r1 := abs_le.mp (RCLike.abs_re_le_norm ((ζ - projDual (J N) (R N) ζ) (Q ξ)))
  have r2 := abs_le.mp (RCLike.abs_re_le_norm ((projDual (J N) (R N) ζ) (Q (ξ - proj (J N) (R N) ξ))))
  have r3 := abs_le.mp (RCLike.abs_re_le_norm ((projDual (J N) (R N) ζ) (Q (J N v) - J N (aeval (T.state N).block.t g v))))
  have r4 := abs_le.mp (RCLike.abs_re_le_norm (w ((aeval (T.state N).block.t g - C) v)))
  linarith

omit [CompleteSpace X] in
/-- **Universal Cyclicity for `L`**: every non-zero vector is cyclic. -/
theorem universal_cyclic (hα0 : 0 < α) (hα1 : α ≤ 1)
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (L : X →L[𝕜] X) (hL : T.IsLimit hα0.le J R L)
    (x : X) (hx : x ≠ 0) :
    DenseRange (fun g : 𝕜[X] => aeval L g x) := by
  let ev : 𝕜[X] →ₗ[𝕜] X :=
    { toFun := fun g => aeval L g x
      map_add' := fun g₁ g₂ => by simp [map_add]
      map_smul' := fun a g => by simp [map_smul] }
  let M : Submodule 𝕜 X := (LinearMap.range ev).topologicalClosure
  have hM_top : M = ⊤ := by
    by_contra htop
    have hM_closed : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
    obtain ⟨y, hy⟩ : ∃ y : X, y ∉ M := by
      by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun z _ => h z)
    have hyq : (Submodule.Quotient.mk y : X ⧸ M) ≠ 0 := by
      rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
    obtain ⟨φ, _, hφy⟩ := exists_dual_vector 𝕜 (Submodule.Quotient.mk y : X ⧸ M)
      (norm_ne_zero_iff.mpr hyq)
    let qmap : X →L[𝕜] X ⧸ M := ⟨M.mkQ, continuous_quotient_mk'⟩
    let ζ₀ : StrongDual 𝕜 X := φ.comp qmap
    have hζ₀_ne : ζ₀ ≠ 0 := fun h0 => by
      have := DFunLike.congr_fun h0 y
      simp only [ζ₀, ContinuousLinearMap.comp_apply, qmap, zero_apply] at this
      change φ (Submodule.Quotient.mk y) = 0 at this
      rw [hφy] at this
      exact norm_ne_zero_iff.mpr hyq (RCLike.ofReal_eq_zero.mp this)
    have hζ₀_pos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ₀_ne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let ξu : X := (((‖x‖⁻¹ : ℝ) : 𝕜)) • x
    let ζu : StrongDual 𝕜 X := (((‖ζ₀‖⁻¹ : ℝ) : 𝕜)) • ζ₀
    have hξu : ‖ξu‖ = 1 := by
      simp [ξu, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hζu : ‖ζu‖ = 1 := by
      simp [ζu, norm_smul, inv_mul_cancel₀ hζ₀_pos.ne']
    obtain ⟨g, hpos⟩ := T.exists_pos_pairing hα0 hα1 J R hJ L hL ξu ζu hξu hζu
    have hmem : aeval L g x ∈ M :=
      Submodule.le_topologicalClosure _ ⟨g, rfl⟩
    have hzero : ζ₀ (aeval L g x) = 0 := by
      simp only [ζ₀, ContinuousLinearMap.comp_apply, qmap]
      change φ (Submodule.Quotient.mk (aeval L g x)) = 0
      rw [(Submodule.Quotient.mk_eq_zero M).mpr hmem, map_zero]
    have : ζu (aeval L g ξu) = 0 := by
      simp [ζu, ξu, map_smul, hzero]
    rw [this, map_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [DenseRange, dense_iff_closure_eq]
  change (M : Set X) = Set.univ
  rw [hM_top]; rfl

private theorem exists_annihilating_dual {𝕜 : Type} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM_closed : IsClosed (M : Set E)) (y : E) (hy : y ∉ M) :
    ∃ Φ : StrongDual 𝕜 E, Φ y ≠ 0 ∧ ∀ z ∈ M, Φ z = 0 := by
  have hM_closed : IsClosed (M : Set E) := hM_closed
  have hyq : (Submodule.Quotient.mk y : E ⧸ M) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, _, hφy⟩ := exists_dual_vector 𝕜 (Submodule.Quotient.mk y : E ⧸ M)
    (norm_ne_zero_iff.mpr hyq)
  let qmap : E →L[𝕜] E ⧸ M := ⟨M.mkQ, continuous_quotient_mk'⟩
  refine ⟨φ.comp qmap, ?_, ?_⟩
  · intro h0
    change φ (Submodule.Quotient.mk y) = 0 at h0
    rw [hφy] at h0
    exact norm_ne_zero_iff.mpr hyq (RCLike.ofReal_eq_zero.mp h0)
  · intro z hz
    change φ (Submodule.Quotient.mk z) = 0
    rw [(Submodule.Quotient.mk_eq_zero M).mpr hz, map_zero]

omit [CompleteSpace X] in
/-- **Universal Cyclicity for `dualOp L`** (given reflexivity of `X` in evaluation form). -/
theorem universal_cyclic_dual (hα0 : 0 < α) (hα1 : α ≤ 1)
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (L : X →L[𝕜] X) (hL : T.IsLimit hα0.le J R L)
    (hrefl : ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X), ∃ x : X, ∀ ζ : StrongDual 𝕜 X, Φ ζ = ζ x)
    (ζ : StrongDual 𝕜 X) (hζ : ζ ≠ 0) :
    DenseRange (fun g : 𝕜[X] => dualOp (aeval L g) ζ) := by
  let ev : 𝕜[X] →ₗ[𝕜] StrongDual 𝕜 X :=
    { toFun := fun g => dualOp (aeval L g) ζ
      map_add' := fun g₁ g₂ => by ext x; simp [map_add]
      map_smul' := fun a g => by ext x; simp [map_smul] }
  let M : Submodule 𝕜 (StrongDual 𝕜 X) := (LinearMap.range ev).topologicalClosure
  have hM_top : M = ⊤ := by
    by_contra htop
    have hM_closed : IsClosed (M : Set (StrongDual 𝕜 X)) := Submodule.isClosed_topologicalClosure _
    obtain ⟨ψ, hψ⟩ : ∃ ψ : StrongDual 𝕜 X, ψ ∉ M := by
      by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun z _ => h z)
    obtain ⟨Φ₀, hΦ₀_ne, hΦ₀_zero⟩ := exists_annihilating_dual M hM_closed ψ hψ
    obtain ⟨x₀, hx₀⟩ := hrefl Φ₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 => by
      have := hx₀ ψ
      rw [h0, map_zero] at this
      exact hΦ₀_ne this
    have hx_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
    have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
    let ξu : X := (((‖x₀‖⁻¹ : ℝ) : 𝕜)) • x₀
    let ζu : StrongDual 𝕜 X := (((‖ζ‖⁻¹ : ℝ) : 𝕜)) • ζ
    have hξu : ‖ξu‖ = 1 := by
      simp [ξu, norm_smul, inv_mul_cancel₀ hx_pos.ne']
    have hζu : ‖ζu‖ = 1 := by
      simp [ζu, norm_smul, inv_mul_cancel₀ hζ_pos.ne']
    obtain ⟨g, hpos⟩ := T.exists_pos_pairing hα0 hα1 J R hJ L hL ξu ζu hξu hζu
    have hmem : dualOp (aeval L g) ζ ∈ M :=
      Submodule.le_topologicalClosure _ ⟨g, rfl⟩
    have hzero : ζ (aeval L g x₀) = 0 := by
      change (dualOp (aeval L g) ζ) x₀ = 0
      rw [← hx₀]
      exact hΦ₀_zero _ hmem
    have : ζu (aeval L g ξu) = 0 := by
      simp [ζu, ξu, map_smul, hzero]
    rw [this, map_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [DenseRange, dense_iff_closure_eq]
  change (M : Set (StrongDual 𝕜 X)) = Set.univ
  rw [hM_top]; rfl

/-! ### Conversion Power Transfer (Proposition 5.6) & Universal Hypercyclicity -/

omit [CompleteSpace X] in
/-- **Proposition 5.6**: error and norm bounds for `L ^ c_n - q_n(L)` at a conversion level
`n ≡ 2 (mod 3)`. -/
theorem conv_power_transfer (hα0 : 0 < α) (hα1 : α ≤ 1)
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (L : X →L[𝕜] X) (hL : T.IsLimit hα0.le J R L)
    (n : ℕ) (hn : n % 3 = 2) :
    ∃ (c : ℕ), 1 ≤ c ∧
      let q := qTarget 𝕜 n
      let En := L ^ c - aeval L q
      ‖En ∘L (J n).toContinuousLinearMap‖ ≤ (1 + polyL1Norm q) * etaTail α n ∧
      (∀ β : StrongDual 𝕜 (T.state n).block.K,
        ‖(β.comp (R n)).comp En‖ ≤ (1 + polyL1Norm q) * etaTail α n * ‖β‖) ∧
      ‖L ^ c‖ ≤ max (max (‖aeval L q‖ + etaTail α n * polyL1Norm q) (polyL1Norm q + 1)) 2 +
        etaTail α n := by
  obtain ⟨cd, hcd, hcdq⟩ := T.conv_step n hn
  refine ⟨cd.c, cd.hc_pos, ?_, ?_, ?_⟩
  all_goals rw [← hcdq]
  · have hdeg_c : ((Polynomial.X : 𝕜[X]) ^ cd.c).natDegree ≤ (T.state (n + 1)).block.d := by
      simp [cd.hc_lt.le]
    have h1 := hL.aeval_inter_primal (n + 1) ((Polynomial.X : 𝕜[X]) ^ cd.c) hdeg_c
    simp only [map_pow, aeval_X, polyL1Norm_X_pow, mul_one] at h1
    have h2 := cd.inter_primal
    have h3 := hL.aeval_inter_primal n cd.q cd.hdeg.le
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by linarith [polyL1Norm_nonneg cd.q]) (etaTail_pos hα0 n).le) fun v => ?_
    have heq : (L ^ cd.c - aeval L cd.q) (J n v) =
        ((L ^ cd.c) (J (n + 1) ((T.step n).V v)) -
          J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v))) +
        J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v) -
          (T.step n).V (aeval (T.state n).block.t cd.q v)) -
        (aeval L cd.q (J n v) - J n (aeval (T.state n).block.t cd.q v)) := by
      rw [_root_.sub_apply, ← hJ.comp n v, map_sub, hJ.comp n (aeval (T.state n).block.t cd.q v)]; abel
    change ‖(L ^ cd.c - aeval L cd.q) (J n v)‖ ≤ _
    rw [heq]
    have hb1 := (((L ^ cd.c) ∘L (J (n + 1)).toContinuousLinearMap -
      (J (n + 1)).toContinuousLinearMap ∘L ((T.state (n + 1)).block.t ^ cd.c)).le_of_opNorm_le h1
      ((T.step n).V v))
    rw [(T.step n).V.norm_map] at hb1
    have hb2 := ((((T.state (n + 1)).block.t ^ cd.c) ∘L (T.step n).V.toContinuousLinearMap -
      (T.step n).V.toContinuousLinearMap ∘L aeval (T.state n).block.t cd.q).le_of_opNorm_le h2 v)
    have hb3 := ((aeval L cd.q ∘L (J n).toContinuousLinearMap -
      (J n).toContinuousLinearMap ∘L aeval (T.state n).block.t cd.q).le_of_opNorm_le h3 v)
    have hη_le : (T.step n).η_next ≤ α * (1 / 2 : ℝ) ^ (n + 1) := T.η_le n
    have htail_eq : α * (1 / 2 : ℝ) ^ (n + 1) + etaTail α (n + 1) = etaTail α n :=
      etaTail_eq_add α n
    have htri1 := norm_sub_le
      (((L ^ cd.c) (J (n + 1) ((T.step n).V v)) - J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v))) +
        J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v) - (T.step n).V (aeval (T.state n).block.t cd.q v)))
      (aeval L cd.q (J n v) - J n (aeval (T.state n).block.t cd.q v))
    have htri2 := norm_add_le
      ((L ^ cd.c) (J (n + 1) ((T.step n).V v)) - J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v)))
      (J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v) - (T.step n).V (aeval (T.state n).block.t cd.q v)))
    rw [LinearIsometry.norm_map] at htri2
    change ‖(L ^ cd.c) (J (n + 1) ((T.step n).V v)) -
      J (n + 1) (((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v))‖ ≤ _ at hb1
    change ‖((T.state (n + 1)).block.t ^ cd.c) ((T.step n).V v) -
      (T.step n).V (aeval (T.state n).block.t cd.q v)‖ ≤ _ at hb2
    change ‖aeval L cd.q (J n v) - J n (aeval (T.state n).block.t cd.q v)‖ ≤ _ at hb3
    nlinarith [norm_nonneg v]
  · intro β
    have hdeg_c : ((Polynomial.X : 𝕜[X]) ^ cd.c).natDegree ≤ (T.state (n + 1)).block.d := by
      simp [cd.hc_lt.le]
    have h1 := hL.aeval_inter_dual (n + 1) ((Polynomial.X : 𝕜[X]) ^ cd.c) hdeg_c ((T.step n).V_dual β)
    simp only [map_pow, aeval_X, polyL1Norm_X_pow, mul_one, LinearIsometry.norm_map] at h1
    have h2 := cd.inter_dual β
    have h3 := hL.aeval_inter_dual n cd.q cd.hdeg.le β
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg (by linarith [polyL1Norm_nonneg cd.q]) (etaTail_pos hα0 n).le) (norm_nonneg β))
      fun x => ?_
    have hβR : ∀ (β₀ : StrongDual 𝕜 (T.state n).block.K) (y : X),
        β₀ (R n y) = ((T.step n).V_dual β₀) (R (n + 1) y) := fun β₀ y => by
      rw [← hJ.proj_comp n y, hJ.comp_dual n β₀ (R (n + 1) y)]
    have heq : β (R n ((L ^ cd.c - aeval L cd.q) x)) =
        (((T.step n).V_dual β) (R (n + 1) ((L ^ cd.c) x)) -
          ((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x))) +
        (((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x)) -
          ((T.step n).V_dual (β.comp (aeval (T.state n).block.t cd.q))) (R (n + 1) x)) -
        (β (R n (aeval L cd.q x)) - β (aeval (T.state n).block.t cd.q (R n x))) := by
      rw [_root_.sub_apply, map_sub, map_sub, hβR β ((L ^ cd.c) x)]
      have hterm := hβR (β.comp (aeval (T.state n).block.t cd.q)) x
      change β (aeval (T.state n).block.t cd.q (R n x)) =
        ((T.step n).V_dual (β.comp (aeval (T.state n).block.t cd.q))) (R (n + 1) x) at hterm
      rw [hterm]; ring
    change ‖β (R n ((L ^ cd.c - aeval L cd.q) x))‖ ≤ _
    rw [heq]
    have hb1 := ((((T.step n).V_dual β).comp (R (n + 1))).comp (L ^ cd.c) -
      (((T.step n).V_dual β).comp ((T.state (n + 1)).block.t ^ cd.c)).comp (R (n + 1))).le_of_opNorm_le h1 x
    have hb2 := (((T.step n).V_dual β).comp ((T.state (n + 1)).block.t ^ cd.c) -
      (T.step n).V_dual (β.comp (aeval (T.state n).block.t cd.q))).le_of_opNorm_le h2 (R (n + 1) x)
    have hR1 : ‖R (n + 1) x‖ ≤ ‖x‖ := by
      simpa using (R (n + 1)).le_of_opNorm_le (hJ.norm_R (n + 1)) x
    have hb2' := hb2.trans (mul_le_mul_of_nonneg_left hR1
      (mul_nonneg (T.step n).hη_pos.le (norm_nonneg β)))
    have hb3 := ((β.comp (R n)).comp (aeval L cd.q) -
      (β.comp (aeval (T.state n).block.t cd.q)).comp (R n)).le_of_opNorm_le h3 x
    have hη_le : (T.step n).η_next ≤ α * (1 / 2 : ℝ) ^ (n + 1) := T.η_le n
    have htail_eq : α * (1 / 2 : ℝ) ^ (n + 1) + etaTail α (n + 1) = etaTail α n :=
      etaTail_eq_add α n
    have htri1 := norm_sub_le
      ((((T.step n).V_dual β) (R (n + 1) ((L ^ cd.c) x)) -
          ((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x))) +
        (((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x)) -
          ((T.step n).V_dual (β.comp (aeval (T.state n).block.t cd.q))) (R (n + 1) x)))
      (β (R n (aeval L cd.q x)) - β (aeval (T.state n).block.t cd.q (R n x)))
    have htri2 := norm_add_le
      (((T.step n).V_dual β) (R (n + 1) ((L ^ cd.c) x)) -
        ((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x)))
      (((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x)) -
        ((T.step n).V_dual (β.comp (aeval (T.state n).block.t cd.q))) (R (n + 1) x))
    change ‖((T.step n).V_dual β) (R (n + 1) ((L ^ cd.c) x)) -
      ((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x))‖ ≤ _ at hb1
    change ‖((T.step n).V_dual β) (((T.state (n + 1)).block.t ^ cd.c) (R (n + 1) x)) -
      ((T.step n).V_dual (β.comp (aeval (T.state n).block.t cd.q))) (R (n + 1) x)‖ ≤ _ at hb2'
    change ‖β (R n (aeval L cd.q x)) - β (aeval (T.state n).block.t cd.q (R n x))‖ ≤ _ at hb3
    calc _ ≤ _ := htri1
      _ ≤ _ := add_le_add htri2 le_rfl
      _ ≤ (etaTail α (n + 1) * ‖β‖ * ‖x‖ + (T.step n).η_next * ‖β‖ * ‖x‖) +
            etaTail α n * polyL1Norm cd.q * ‖β‖ * ‖x‖ :=
          add_le_add (add_le_add hb1 hb2') hb3
      _ ≤ (1 + polyL1Norm cd.q) * etaTail α n * ‖β‖ * ‖x‖ := by
          have hsum : etaTail α (n + 1) + (T.step n).η_next ≤ etaTail α n := by linarith only [hη_le, htail_eq]
          have hmul := mul_le_mul_of_nonneg_right hsum (mul_nonneg (norm_nonneg β) (norm_nonneg x))
          linarith only [hmul]
  · have hdeg_c : ((Polynomial.X : 𝕜[X]) ^ cd.c).natDegree ≤ (T.state (n + 1)).block.d := by
      simp [cd.hc_lt.le]
    have h1 := hL.aeval_norm (n + 1) ((Polynomial.X : 𝕜[X]) ^ cd.c) hdeg_c
    simp only [map_pow, aeval_X, polyL1Norm_X_pow, mul_one] at h1
    have h2 := cd.norm_pow_le
    have h3 : ‖aeval (T.state n).block.t cd.q‖ ≤
        ‖aeval L cd.q‖ + etaTail α n * polyL1Norm cd.q := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (add_nonneg (norm_nonneg _) (mul_nonneg (etaTail_pos hα0 n).le (polyL1Norm_nonneg cd.q)))
        fun v => ?_
      rw [← (J n).norm_map]
      have htri := norm_sub_norm_le (J n (aeval (T.state n).block.t cd.q v)) (aeval L cd.q (J n v))
      have hint := (aeval L cd.q ∘L (J n).toContinuousLinearMap -
        (J n).toContinuousLinearMap ∘L aeval (T.state n).block.t cd.q).le_of_opNorm_le
        (hL.aeval_inter_primal n cd.q cd.hdeg.le) v
      rw [norm_sub_rev] at htri
      have hLv := (aeval L cd.q).le_opNorm (J n v)
      rw [(J n).norm_map] at hLv
      change ‖aeval L cd.q (J n v) - J n (aeval (T.state n).block.t cd.q v)‖ ≤ _ at hint
      linarith
    have htau : 1 + tauSeq α (n + 1) ≤ 2 := by linarith [tauSeq_le_one hα1 (n + 1)]
    have hη_le : (T.step n).η_next ≤ α * (1 / 2 : ℝ) ^ (n + 1) := T.η_le n
    have htail_eq : α * (1 / 2 : ℝ) ^ (n + 1) + etaTail α (n + 1) = etaTail α n :=
      etaTail_eq_add α n
    have hmax1 : max ‖aeval (T.state n).block.t cd.q‖ (polyL1Norm cd.q + 1) ≤
        max (‖aeval L cd.q‖ + etaTail α n * polyL1Norm cd.q) (polyL1Norm cd.q + 1) :=
      max_le_max h3 le_rfl
    have hmax2 : max ‖(T.state (n + 1)).block.t ^ cd.c‖ (1 + tauSeq α (n + 1)) ≤
        max (max (‖aeval L cd.q‖ + etaTail α n * polyL1Norm cd.q) (polyL1Norm cd.q + 1)) 2 +
          (T.step n).η_next :=
      max_le (h2.trans (add_le_add (hmax1.trans (le_max_left _ _)) le_rfl))
        (by linarith [le_max_right (max (‖aeval L cd.q‖ + etaTail α n * polyL1Norm cd.q) (polyL1Norm cd.q + 1)) 2,
          (T.step n).hη_pos])
    linarith

omit [CompleteSpace X] in
/-- For every polynomial `q`, `aeval L q x` lies in the closure of the orbit `{L^k x : k ∈ ℕ}`
and `(aeval L q).dualMap ζ` lies in the closure of `{((L.dualMap)^k) ζ : k ∈ ℕ}`. -/
theorem aeval_mem_closure_orbit (hα0 : 0 < α) (hα1 : α ≤ 1)
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (L : X →L[𝕜] X) (hL : T.IsLimit hα0.le J R L)
    (q : 𝕜[X]) :
    (∀ x : X, aeval L q x ∈ closure (Set.range fun k : ℕ => (L ^ k) x)) ∧
    (∀ ζ : StrongDual 𝕜 X, dualOp (aeval L q) ζ ∈
      closure (Set.range fun k : ℕ => (dualOp L ^ k) ζ)) := by
  have hL_pow : ∀ k ≤ q.natDegree, ‖L ^ k‖ ≤ (1 + 2 * α) ^ q.natDegree := fun k hk => by
    cases k with
    | zero =>
        rw [pow_zero]; exact ContinuousLinearMap.norm_id_le.trans (one_le_pow₀ (by linarith))
    | succ k =>
        exact (norm_pow_le' L (Nat.succ_pos k)).trans
          ((pow_le_pow_left₀ (norm_nonneg _) hL.norm_le _).trans
            (pow_le_pow_right₀ (by linarith) hk))
  set B_q : ℝ := (1 + 2 * α) ^ q.natDegree
  have hB_q_pos : 0 < B_q := pow_pos (by linarith) _
  set C_pow : ℝ := max (max (‖aeval L q‖ + B_q + 2) (polyL1Norm q + 2)) 2 + 1
  have hC_pow_pos : 0 < C_pow := by positivity
  have hex_step : ∀ (M : ℕ) (δ : ℝ), 0 < δ →
      ∃ (n c : ℕ), M ≤ n ∧ 1 ≤ c ∧
        ‖L ^ c‖ ≤ C_pow ∧
        ‖aeval L (qTarget 𝕜 n) - aeval L q‖ ≤ δ ∧
        ‖(L ^ c - aeval L (qTarget 𝕜 n)) ∘L (J n).toContinuousLinearMap‖ ≤ δ ∧
        (∀ β : StrongDual 𝕜 (T.state n).block.K,
          ‖(β.comp (R n)).comp (L ^ c - aeval L (qTarget 𝕜 n))‖ ≤ δ * ‖β‖) := by
    intro M δ hδ
    set δ₁ : ℝ := min 1 (δ / B_q)
    have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos hδ hB_q_pos)
    have htend : Tendsto (fun m : ℕ => (2 + polyL1Norm q) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (2 + polyL1Norm q)
    obtain ⟨M', hM'1, hM'2, hM'3⟩ := ((eventually_ge_atTop M).and
      ((htend.eventually (gt_mem_nhds hδ)).and
       (htend.eventually (gt_mem_nhds one_pos)))).exists
    obtain ⟨n, hM'n, hn_mod, hqn_deg, hq_near⟩ := exists_qTarget_near 𝕜 q hδ₁_pos M'
    have hqn_l1 : polyL1Norm (qTarget 𝕜 n) ≤ polyL1Norm q + 1 := by
      have heq : qTarget 𝕜 n = q - (q - qTarget 𝕜 n) := by abel
      rw [heq]
      exact (polyL1Norm_sub_le _ _).trans (by linarith [hq_near.trans_le (min_le_left _ _)])
    have htail_le : etaTail α n ≤ (1 / 2 : ℝ) ^ M' :=
      (etaTail_le_pow hα1 n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM'n)
    have hprod_δ : (1 + polyL1Norm (qTarget 𝕜 n)) * etaTail α n ≤ δ :=
      (mul_le_mul (by linarith) htail_le (etaTail_pos hα0 n).le
        (by linarith [polyL1Norm_nonneg q])).trans hM'2.le
    have hprod_1 : (1 + polyL1Norm (qTarget 𝕜 n)) * etaTail α n ≤ 1 :=
      (mul_le_mul (by linarith) htail_le (etaTail_pos hα0 n).le
        (by linarith [polyL1Norm_nonneg q])).trans hM'3.le
    have hdiff_deg : (q - qTarget 𝕜 n).natDegree ≤ q.natDegree :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl hqn_deg)
    have haeval_diff : ‖aeval L (qTarget 𝕜 n) - aeval L q‖ ≤ min δ B_q := by
      have heq : aeval L (qTarget 𝕜 n) - aeval L q = -(aeval L (q - qTarget 𝕜 n)) := by
        rw [map_sub]; abel
      rw [heq, norm_neg]
      have h1 := norm_aeval_le_of_pow_le L (q - qTarget 𝕜 n)
        (fun k hk => hL_pow k (hk.trans hdiff_deg))
      refine le_min ?_ ?_
      · calc ‖aeval L (q - qTarget 𝕜 n)‖
            ≤ B_q * (δ / B_q) := h1.trans (mul_le_mul_of_nonneg_left
                (hq_near.le.trans (min_le_right _ _)) hB_q_pos.le)
          _ = δ := mul_div_cancel₀ δ hB_q_pos.ne'
      · exact h1.trans (mul_le_of_le_one_right hB_q_pos.le
          (hq_near.le.trans (min_le_left _ _)))
    obtain ⟨c, hc_pos, hip, hid, hnorm_c⟩ := T.conv_power_transfer hα0 hα1 J R hJ L hL n hn_mod
    have hLc_le : ‖L ^ c‖ ≤ C_pow := by
      have h1 : ‖aeval L (qTarget 𝕜 n)‖ ≤ ‖aeval L q‖ + B_q := by
        have := norm_le_norm_add_norm_sub' (aeval L (qTarget 𝕜 n)) (aeval L q)
        linarith [haeval_diff.trans (min_le_right _ _)]
      have h2 : etaTail α n * polyL1Norm (qTarget 𝕜 n) ≤ 1 := by
        nlinarith [etaTail_pos hα0 n]
      have h3 : etaTail α n ≤ 1 :=
        (etaTail_le_pow hα1 n).trans (pow_le_one₀ (by norm_num) (by norm_num))
      dsimp only [C_pow]
      have hm1 : ‖aeval L (qTarget 𝕜 n)‖ + etaTail α n * polyL1Norm (qTarget 𝕜 n) ≤
          ‖aeval L q‖ + B_q + 2 := by linarith
      have hm2 : polyL1Norm (qTarget 𝕜 n) + 1 ≤ polyL1Norm q + 2 := by linarith
      have hm := max_le_max (max_le_max hm1 hm2) (le_refl (2 : ℝ))
      linarith
    refine ⟨n, c, hM'1.trans hM'n, hc_pos, hLc_le, haeval_diff.trans (min_le_left _ _),
      hip.trans hprod_δ, fun β => (hid β).trans (mul_le_mul_of_nonneg_right hprod_δ (norm_nonneg β))⟩
  have hdual_pow : ∀ (c : ℕ) (ζ : StrongDual 𝕜 X) (x : X),
      ((dualOp L ^ c) ζ) x = ζ ((L ^ c) x) := by
    intro c
    induction c with
    | zero => intro ζ x; simp
    | succ c ih =>
        intro ζ x
        rw [pow_succ (dualOp L) c, pow_succ L c]
        change ((dualOp L ^ c) (dualOp L ζ)) x = ζ ((L ^ c) (L x))
        rw [ih, dualOp_apply]
        congr 1
        change (L * L ^ c) x = (L ^ c * L) x
        rw [← pow_succ', ← pow_succ]
  constructor
  · intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    set D := C_pow + ‖aeval L q‖ + 1
    have hD_pos : 0 < D := by positivity
    obtain ⟨m, hm⟩ := ((T.proj_tendsto J R hJ x).eventually
      (gt_mem_nhds (show 0 < ε / (3 * D) by positivity))).exists
    set δ : ℝ := ε / (3 * (‖x‖ + 1))
    obtain ⟨n, c, hmn, _, hLc, hdiff, hip, _⟩ := hex_step m δ (by positivity)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine ⟨(L ^ c) x, ⟨c, rfl⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hdecomp : (L ^ c) x - aeval L q x =
        (L ^ c - aeval L q) (x - proj (J m) (R m) x) +
        (L ^ c - aeval L (qTarget 𝕜 (m + k))) (J (m + k) (T.up m k (R m x))) +
        (aeval L (qTarget 𝕜 (m + k)) - aeval L q) (J m (R m x)) := by
      rw [T.J_up J R hJ m k (R m x)]
      simp only [_root_.sub_apply, proj, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, map_sub]; abel
    rw [hdecomp]
    have hb1 : ‖(L ^ c - aeval L q) (x - proj (J m) (R m) x)‖ < ε / 3 := by
      have hn : ‖L ^ c - aeval L q‖ ≤ D := (norm_sub_le _ _).trans (by dsimp only [D]; linarith)
      exact ((L ^ c - aeval L q).le_of_opNorm_le hn _).trans_lt
        (by have := mul_lt_mul_of_pos_left hm hD_pos
            rwa [show D * (ε / (3 * D)) = ε / 3 by field_simp [hD_pos.ne']] at this)
    have hRx : ‖R m x‖ ≤ ‖x‖ := by simpa using (R m).le_of_opNorm_le (hJ.norm_R m) x
    have hb2 : ‖(L ^ c - aeval L (qTarget 𝕜 (m + k))) (J (m + k) (T.up m k (R m x)))‖ < ε / 3 := by
      have h1 := ((L ^ c - aeval L (qTarget 𝕜 (m + k))) ∘L (J (m + k)).toContinuousLinearMap).le_of_opNorm_le
        hip (T.up m k (R m x))
      rw [T.norm_up] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hRx (by positivity))
      exact h2.trans_lt (by
        dsimp only [δ]
        have hx1 : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
        rw [show ε / (3 * (‖x‖ + 1)) * ‖x‖ = ε / 3 * (‖x‖ / (‖x‖ + 1)) by field_simp [hx1.ne']]
        exact mul_lt_of_lt_one_right (by linarith) ((div_lt_one hx1).mpr (by linarith)))
    have hb3 : ‖(aeval L (qTarget 𝕜 (m + k)) - aeval L q) (J m (R m x))‖ < ε / 3 := by
      have h1 := (aeval L (qTarget 𝕜 (m + k)) - aeval L q).le_of_opNorm_le hdiff (J m (R m x))
      rw [(J m).norm_map] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hRx (by positivity))
      exact h2.trans_lt (by
        dsimp only [δ]
        have hx1 : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
        rw [show ε / (3 * (‖x‖ + 1)) * ‖x‖ = ε / 3 * (‖x‖ / (‖x‖ + 1)) by field_simp [hx1.ne']]
        exact mul_lt_of_lt_one_right (by linarith) ((div_lt_one hx1).mpr (by linarith)))
    have := norm_add_le
      ((L ^ c - aeval L q) (x - proj (J m) (R m) x) +
        (L ^ c - aeval L (qTarget 𝕜 (m + k))) (J (m + k) (T.up m k (R m x))))
      ((aeval L (qTarget 𝕜 (m + k)) - aeval L q) (J m (R m x)))
    have := norm_add_le
      ((L ^ c - aeval L q) (x - proj (J m) (R m) x))
      ((L ^ c - aeval L (qTarget 𝕜 (m + k))) (J (m + k) (T.up m k (R m x))))
    linarith
  · intro ζ
    rw [Metric.mem_closure_iff]
    intro ε hε
    set D := C_pow + ‖aeval L q‖ + 1
    have hD_pos : 0 < D := by positivity
    obtain ⟨m, hm⟩ := ((hJ.dense_dual ζ).eventually
      (gt_mem_nhds (show 0 < ε / (3 * D) by positivity))).exists
    set δ : ℝ := ε / (3 * (‖ζ‖ + 1))
    obtain ⟨n, c, hmn, _, hLc, hdiff, _, hid⟩ := hex_step m δ (by positivity)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    refine ⟨(dualOp L ^ c) ζ, ⟨c, rfl⟩, ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    let β₀ : StrongDual 𝕜 (T.state m).block.K := ζ.comp (J m).toContinuousLinearMap
    have hβ₀_norm : ‖β₀‖ ≤ ‖ζ‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u =>
        (ζ.le_opNorm (J m u)).trans_eq (congrArg (‖ζ‖ * ·) ((J m).norm_map u))
    let β₁ : StrongDual 𝕜 (T.state (m + k)).block.K := T.upDual m k β₀
    have hβ₁_norm : ‖β₁‖ ≤ ‖ζ‖ := by
      have hnorm_up : ∀ (j : ℕ) (β : StrongDual 𝕜 (T.state m).block.K),
          ‖T.upDual m j β‖ = ‖β‖ := fun j β => by
        induction j with
        | zero => rfl
        | succ j ihj => rw [upDual_succ, LinearIsometry.norm_map, ihj]
      rw [show β₁ = T.upDual m k β₀ from rfl, hnorm_up k β₀]; exact hβ₀_norm
    have hβ_eq : β₁.comp (R (m + k)) = projDual (J m) (R m) ζ := by
      simpa [β₁, β₀, projDual, proj, ContinuousLinearMap.comp_assoc] using
        (T.beta_R_eq_upDual_R J R hJ m k β₀).symm
    have hEn_norm : ‖dualOp (L ^ c - aeval L q) (ζ - projDual (J m) (R m) ζ)‖ < ε / 3 := by
      have hn : ‖dualOp (L ^ c - aeval L q)‖ ≤ D := by
        refine ContinuousLinearMap.opNorm_le_bound _ hD_pos.le fun φ => ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        have hLc_sub : ‖L ^ c - aeval L q‖ ≤ D := (norm_sub_le _ _).trans (by dsimp only [D]; linarith)
        exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((L ^ c - aeval L q).le_of_opNorm_le hLc_sub x) (norm_nonneg φ) |>.trans_eq (by ring))
      exact ((dualOp (L ^ c - aeval L q)).le_of_opNorm_le hn _).trans_lt
        (by have := mul_lt_mul_of_pos_left hm hD_pos
            rwa [show D * (ε / (3 * D)) = ε / 3 by field_simp [hD_pos.ne']] at this)
    have hmid_norm : ‖(β₁.comp (R (m + k))).comp (L ^ c - aeval L (qTarget 𝕜 (m + k)))‖ < ε / 3 := by
      have h1 := (hid β₁).trans (mul_le_mul_of_nonneg_left hβ₁_norm (by positivity))
      exact h1.trans_lt (by
        dsimp only [δ]
        have hζ1 : 0 < ‖ζ‖ + 1 := by linarith [norm_nonneg ζ]
        rw [show ε / (3 * (‖ζ‖ + 1)) * ‖ζ‖ = ε / 3 * (‖ζ‖ / (‖ζ‖ + 1)) by field_simp [hζ1.ne']]
        exact mul_lt_of_lt_one_right (by linarith) ((div_lt_one hζ1).mpr (by linarith)))
    have hlast_norm : ‖(projDual (J m) (R m) ζ).comp (aeval L (qTarget 𝕜 (m + k)) - aeval L q)‖ < ε / 3 := by
      have hpd_norm : ‖projDual (J m) (R m) ζ‖ ≤ ‖ζ‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
          (ζ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_proj_le (J m) (R m) (hJ.norm_R m) x) (norm_nonneg _))
      have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hpd_norm hdiff (norm_nonneg _) (norm_nonneg _))
      exact h1.trans_lt (by
        dsimp only [δ]
        have hζ1 : 0 < ‖ζ‖ + 1 := by linarith [norm_nonneg ζ]
        rw [show ‖ζ‖ * (ε / (3 * (‖ζ‖ + 1))) = ε / 3 * (‖ζ‖ / (‖ζ‖ + 1)) by field_simp [hζ1.ne']]
        exact mul_lt_of_lt_one_right (by linarith) ((div_lt_one hζ1).mpr (by linarith)))
    have hdecomp : (dualOp L ^ c) ζ - dualOp (aeval L q) ζ =
        dualOp (L ^ c - aeval L q) (ζ - projDual (J m) (R m) ζ) +
        (β₁.comp (R (m + k))).comp (L ^ c - aeval L (qTarget 𝕜 (m + k))) +
        (projDual (J m) (R m) ζ).comp (aeval L (qTarget 𝕜 (m + k)) - aeval L q) := by
      ext x
      change ((dualOp L ^ c) ζ) x - ζ (aeval L q x) = _
      rw [hdual_pow, hβ_eq]
      change ζ ((L ^ c) x) - ζ (aeval L q x) =
        (ζ ((L ^ c - aeval L q) x) - (projDual (J m) (R m) ζ) ((L ^ c - aeval L q) x)) +
        (projDual (J m) (R m) ζ) ((L ^ c - aeval L (qTarget 𝕜 (m + k))) x) +
        (projDual (J m) (R m) ζ) ((aeval L (qTarget 𝕜 (m + k)) - aeval L q) x)
      simp only [_root_.sub_apply, map_sub]; ring
    rw [hdecomp]
    have := norm_add_le
      (dualOp (L ^ c - aeval L q) (ζ - projDual (J m) (R m) ζ) +
        (β₁.comp (R (m + k))).comp (L ^ c - aeval L (qTarget 𝕜 (m + k))))
      ((projDual (J m) (R m) ζ).comp (aeval L (qTarget 𝕜 (m + k)) - aeval L q))
    have := norm_add_le
      (dualOp (L ^ c - aeval L q) (ζ - projDual (J m) (R m) ζ))
      ((β₁.comp (R (m + k))).comp (L ^ c - aeval L (qTarget 𝕜 (m + k))))
    linarith

omit [CompleteSpace X] in
/-- **Universal Hypercyclicity for `L` and `dualOp L`**. -/
theorem universal_hypercyclic (hα0 : 0 < α) (hα1 : α ≤ 1)
    (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] X) (R : ∀ n, X →L[𝕜] (T.state n).block.K)
    (hJ : IsEmbed T J R) (L : X →L[𝕜] X) (hL : T.IsLimit hα0.le J R L)
    (hrefl : ∀ Φ : StrongDual 𝕜 (StrongDual 𝕜 X), ∃ x : X, ∀ ζ : StrongDual 𝕜 X, Φ ζ = ζ x) :
    (∀ x : X, x ≠ 0 → DenseRange (fun k : ℕ => (L ^ k) x)) ∧
    (∀ ζ : StrongDual 𝕜 X, ζ ≠ 0 → DenseRange (fun k : ℕ => (dualOp L ^ k) ζ)) := by
  constructor
  · intro x hx
    rw [DenseRange]
    have hsub : Set.range (fun q : 𝕜[X] => aeval L q x) ⊆
        closure (Set.range fun k : ℕ => (L ^ k) x) := by
      rintro _ ⟨q, rfl⟩
      exact (T.aeval_mem_closure_orbit hα0 hα1 J R hJ L hL q).1 x
    have hcl := closure_mono hsub
    rw [closure_closure, (T.universal_cyclic hα0 hα1 J R hJ L hL x hx).closure_eq] at hcl
    exact dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset hcl)
  · intro ζ hζ
    rw [DenseRange]
    have hsub : Set.range (fun q : 𝕜[X] => dualOp (aeval L q) ζ) ⊆
        closure (Set.range fun k : ℕ => (dualOp L ^ k) ζ) := by
      rintro _ ⟨q, rfl⟩
      exact (T.aeval_mem_closure_orbit hα0 hα1 J R hJ L hL q).2 ζ
    have hcl := closure_mono hsub
    rw [closure_closure,
      (T.universal_cyclic_dual hα0 hα1 J R hJ L hL hrefl ζ hζ).closure_eq] at hcl
    exact dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset hcl)

end InvSubTower

end InvariantSubset
