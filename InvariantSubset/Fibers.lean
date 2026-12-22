/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.Tower

@[expose] public section

/-!
# Fibers and Splitting

Adapted directly from `Minimal/Tower.lean` (Lemmas 6.1 and 6.2 of ISP-LP / Lemma 5.4 of
arXiv:2612.17942) to operate on polynomial tests `b.Tests θ` across any `InvSubTower`.
Works uniformly across both separation and conversion levels!
-/

open Polynomial

noncomputable section

namespace InvariantSubset

namespace InvSubTower

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)] {α : ℝ} (T : InvSubTower p 𝕜 α)

/-- Composite isometric embedding `up b k : K_b → K_{b + k}`. -/
def up (b : ℕ) : ∀ k : ℕ, (T.state b).block.K → (T.state (b + k)).block.K
  | 0 => id
  | k + 1 => fun a => (T.step (b + k)).V (up b k a)

theorem up_succ (b k : ℕ) (a : (T.state b).block.K) :
    T.up b (k + 1) a = (T.step (b + k)).V (T.up b k a) := rfl

theorem norm_up (b k : ℕ) (a : (T.state b).block.K) : ‖T.up b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, LinearIsometry.norm_map, ih]

/-- Composite dual isometric embedding `upDual b k : K_b* → K_{b + k}*`. -/
def upDual (b : ℕ) : ∀ k : ℕ,
    StrongDual 𝕜 (T.state b).block.K → StrongDual 𝕜 (T.state (b + k)).block.K
  | 0 => id
  | k + 1 => fun β => (T.step (b + k)).V_dual (upDual b k β)

theorem upDual_succ (b k : ℕ) (β : StrongDual 𝕜 (T.state b).block.K) :
    T.upDual b (k + 1) β = (T.step (b + k)).V_dual (T.upDual b k β) := rfl

/-- Sign-indexed extraction `W_n : Bool → K_{n+1} →L[𝕜] K_n`. -/
def Wsign (n : ℕ) : Bool → ((T.state (n + 1)).block.K →L[𝕜] (T.state n).block.K)
  | true => (T.step n).W_plus
  | false => (T.step n).W_minus

theorem Wsign_V (n : ℕ) (c : Bool) (a : (T.state n).block.K) :
    T.Wsign n c ((T.step n).V a) = a := by
  cases c
  · exact (T.step n).W_minus_V a
  · exact (T.step n).W_plus_V a

/-- Sign-indexed dual extraction `WdualSign n : Bool → K_{n+1}* →L[𝕜] K_n*`. -/
def WdualSign (n : ℕ) : Bool →
    (StrongDual 𝕜 (T.state (n + 1)).block.K →L[𝕜] StrongDual 𝕜 (T.state n).block.K)
  | true => (T.step n).W_dual_plus
  | false => (T.step n).W_dual_minus

theorem WdualSign_Vdual (n : ℕ) (c : Bool) (β : StrongDual 𝕜 (T.state n).block.K) :
    T.WdualSign n c ((T.step n).V_dual β) = β := by
  cases c
  · exact (T.step n).W_dual_minus_Vdual β
  · exact (T.step n).W_dual_plus_Vdual β

/-- Pull-back `Vs b k s : K_{b+k} →L[𝕜] K_b` along sign string `s : Fin k → Bool`. -/
def Vs (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) →
    ((T.state (b + k)).block.K →L[𝕜] (T.state b).block.K)
  | 0, _ => ContinuousLinearMap.id 𝕜 _
  | k + 1, s => Vs b k (Fin.tail s) ∘L T.Wsign (b + k) (s 0)

theorem Vs_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : (T.state (b + k + 1)).block.K) :
    T.Vs b (k + 1) s v = T.Vs b k (Fin.tail s) (T.Wsign (b + k) (s 0) v) := rfl

theorem Vs_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : (T.state (b + k + 1)).block.K) :
    T.Vs b (k + 1) (Fin.cons c s) v = T.Vs b k s (T.Wsign (b + k) c v) := by
  rw [Vs_succ_apply, Fin.tail_cons, Fin.cons_zero]

theorem Vs_up (b k : ℕ) (s : Fin k → Bool) (a : (T.state b).block.K) :
    T.Vs b k s (T.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Vs_succ_apply, up_succ, Wsign_V, ih]

/-- Dual pull-back `Ws b k s : K_{b+k}* →L[𝕜] K_b*`. -/
def Ws (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) →
    (StrongDual 𝕜 (T.state (b + k)).block.K →L[𝕜] StrongDual 𝕜 (T.state b).block.K)
  | 0, _ => ContinuousLinearMap.id 𝕜 _
  | k + 1, s => Ws b k (Fin.tail s) ∘L T.WdualSign (b + k) (s 0)

theorem Ws_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool)
    (w : StrongDual 𝕜 (T.state (b + k + 1)).block.K) :
    T.Ws b (k + 1) s w = T.Ws b k (Fin.tail s) (T.WdualSign (b + k) (s 0) w) := rfl

theorem Ws_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool)
    (w : StrongDual 𝕜 (T.state (b + k + 1)).block.K) :
    T.Ws b (k + 1) (Fin.cons c s) w = T.Ws b k s (T.WdualSign (b + k) c w) := by
  rw [Ws_succ_apply, Fin.tail_cons, Fin.cons_zero]

theorem Ws_upDual (b k : ℕ) (s : Fin k → Bool) (β : StrongDual 𝕜 (T.state b).block.K) :
    T.Ws b k s (T.upDual b k β) = β := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ws_succ_apply, upDual_succ, WdualSign_Vdual, ih]

private theorem sum_cons {M : Type*} [AddCommMonoid M] (k : ℕ)
    (f : (Fin (k + 1) → Bool) → M) :
    ∑ s, f s =
      ∑ s : Fin k → Bool, f (Fin.cons true s) + ∑ s : Fin k → Bool, f (Fin.cons false s) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]

/-- `∑_s ‖V^s u‖^p ≤ 2^k ‖u‖^p`. -/
theorem sum_norm_rpow_Vs_le (b k : ℕ) (u : (T.state (b + k)).block.K) :
    ∑ s : Fin k → Bool, ‖T.Vs b k s u‖ ^ p ≤ 2 ^ k * ‖u‖ ^ p := by
  induction k with
  | zero => simp [Vs]
  | succ k ih =>
      rw [sum_cons]
      simp only [Vs_cons_apply, Wsign]
      have h1 := ih ((T.step (b + k)).W_plus u)
      have h2 := ih ((T.step (b + k)).W_minus u)
      have h3 := (T.step (b + k)).pyth u
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [pow_succ]; linarith

/-- `∑_s ‖W^s w‖^q ≤ 2^k ‖w‖^q`. -/
theorem sum_norm_rpow_Ws_le (b k : ℕ) (w : StrongDual 𝕜 (T.state (b + k)).block.K) :
    ∑ s : Fin k → Bool, ‖T.Ws b k s w‖ ^ Real.conjExponent p ≤
      2 ^ k * ‖w‖ ^ Real.conjExponent p := by
  induction k with
  | zero => simp [Ws]
  | succ k ih =>
      rw [sum_cons]
      simp only [Ws_cons_apply, WdualSign]
      have h1 := ih ((T.step (b + k)).W_dual_plus w)
      have h2 := ih ((T.step (b + k)).W_dual_minus w)
      have h3 := (T.step (b + k)).pyth_dual w
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
      rw [pow_succ]; linarith

private theorem le_two_mul_of_rpow_le {r a b : ℝ} (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ r ≤ 2 * b ^ r) : a ≤ 2 * b := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr.le
  have hle : a ^ r ≤ (2 * b) ^ r := by
    rw [Real.mul_rpow (by norm_num) hb]
    exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hb r))
  exact (Real.rpow_le_rpow_iff ha (by positivity) (by linarith)).mp hle

theorem norm_W_minus_le (n : ℕ) (u : (T.state (n + 1)).block.K) :
    ‖(T.step n).W_minus u‖ ≤ 2 * ‖u‖ :=
  le_two_mul_of_rpow_le (Fact.out : 1 < p) (norm_nonneg _) (norm_nonneg _)
    (by linarith [(T.step n).pyth u, Real.rpow_nonneg (norm_nonneg ((T.step n).W_plus u)) p])

theorem norm_W_dual_plus_le (n : ℕ) (w : StrongDual 𝕜 (T.state (n + 1)).block.K) :
    ‖(T.step n).W_dual_plus w‖ ≤ 2 * ‖w‖ := by
  have hq : 1 < Real.conjExponent p :=
    (Real.HolderConjugate.conjExponent (Fact.out : 1 < p)).symm.lt
  exact le_two_mul_of_rpow_le hq (norm_nonneg _) (norm_nonneg _)
    (by linarith [(T.step n).pyth_dual w,
      Real.rpow_nonneg (norm_nonneg ((T.step n).W_dual_minus w)) (Real.conjExponent p)])

/-- Recursive fiber operator `Cop b k A : K_{b+k} →L[𝕜] K_{b+k}`. -/
def Cop (b : ℕ) : ∀ k : ℕ,
    ((Fin k → Bool) → ((T.state b).block.K →L[𝕜] (T.state b).block.K)) →
    ((T.state (b + k)).block.K →L[𝕜] (T.state (b + k)).block.K)
  | 0, A => A Fin.elim0
  | k + 1, A => (T.step (b + k)).sep (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

/-- Pairing identity: `w (Cop b k A v) = (∑_s (W^s w) (A_s (V^s v))) / 2^k`. -/
theorem eval_Cop (b k : ℕ)
    (A : (Fin k → Bool) → ((T.state b).block.K →L[𝕜] (T.state b).block.K))
    (v : (T.state (b + k)).block.K) (w : StrongDual 𝕜 (T.state (b + k)).block.K) :
    w (T.Cop b k A v) = (∑ s, T.Ws b k s w (A s (T.Vs b k s v))) / (2 : 𝕜) ^ k := by
  induction k with
  | zero =>
      simp only [Cop, Ws, Vs, pow_zero, div_one, ContinuousLinearMap.id_apply]
      rw [Fintype.sum_unique]; rfl
  | succ k ih =>
      simp only [Cop]
      refine ((T.step (b + k)).eval_sep _ _ v w).trans ?_
      rw [ih, ih, sum_cons]
      simp only [Ws_cons_apply, Vs_cons_apply, WdualSign, Wsign]
      rw [pow_succ]; field_simp

/-- Cumulative splitting error `ρ_{b, k} = ∑_{j < k} ν_{b + j + 1}`. -/
def nuSum (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (T.step (b + j)).ν_next

theorem nuSum_zero (b : ℕ) : T.nuSum b 0 = 0 := by simp [nuSum]

theorem nuSum_succ (b k : ℕ) :
    T.nuSum b (k + 1) = T.nuSum b k + (T.step (b + k)).ν_next := by
  rw [nuSum, Finset.sum_range_succ]; rfl

/-- **Splitting Lemma** (for polynomial tests across any `InvSubTower`). -/
theorem splitting (b k : ℕ) (p_fam : (Fin k → Bool) → 𝕜[X])
    (hp : ∀ s, p_fam s ∈ (T.state b).block.Tests (T.state b).θ) :
    ∃ g ∈ (T.state (b + k)).block.Tests (T.state (b + k)).θ,
      ‖aeval (T.state (b + k)).block.t g -
        T.Cop b k (fun s => aeval (T.state b).block.t (p_fam s))‖ ≤ T.nuSum b k := by
  induction k with
  | zero =>
      exact ⟨p_fam Fin.elim0, hp _, by simp [Cop, nuSum_zero]⟩
  | succ k ih =>
      obtain ⟨gp, hgp, hp_err⟩ := ih (fun s => p_fam (Fin.cons true s)) (fun s => hp _)
      obtain ⟨gm, hgm, hm_err⟩ := ih (fun s => p_fam (Fin.cons false s)) (fun s => hp _)
      have hgp' : gp ∈ (T.state (b + k)).block.Tests (T.step (b + k)).θ_curr := by
        rwa [T.θ_curr_eq]
      have hgm' : gm ∈ (T.state (b + k)).block.Tests (T.step (b + k)).θ_curr := by
        rwa [T.θ_curr_eq]
      obtain ⟨g, hg, hG_err⟩ := (T.step (b + k)).split_test gp gm hgp' hgm'
      rw [T.θ_next_eq] at hg
      refine ⟨g, hg, ?_⟩
      have h1 : ‖(T.step (b + k)).sep (aeval (T.state (b + k)).block.t gp)
            (aeval (T.state (b + k)).block.t gm) -
          T.Cop b (k + 1) (fun s => aeval (T.state b).block.t (p_fam s))‖ ≤ T.nuSum b k := by
        simp only [Cop]
        rw [(T.step (b + k)).sep_sub]
        exact (T.step (b + k)).norm_sep_le _ _ hp_err hm_err
      rw [nuSum_succ]
      calc ‖aeval (T.state (b + k + 1)).block.t g -
              T.Cop b (k + 1) (fun s => aeval (T.state b).block.t (p_fam s))‖
          = ‖(aeval (T.state (b + k + 1)).block.t g -
                (T.step (b + k)).sep (aeval (T.state (b + k)).block.t gp)
                  (aeval (T.state (b + k)).block.t gm)) +
              ((T.step (b + k)).sep (aeval (T.state (b + k)).block.t gp)
                  (aeval (T.state (b + k)).block.t gm) -
                T.Cop b (k + 1) (fun s => aeval (T.state b).block.t (p_fam s)))‖ := by
              congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)

private theorem mul_eight_rpow_le {r c S : ℝ} (hr : 1 < r) (hc : 0 ≤ c)
    (hS : S ≤ c * (1 / 32 : ℝ) ^ r) : 8 ^ r * S ≤ c * (1 / 4) := by
  have h1 : 8 ^ r * S ≤ c * (8 * (1 / 32 : ℝ)) ^ r := by
    calc 8 ^ r * S ≤ 8 ^ r * (c * (1 / 32 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hS (Real.rpow_nonneg (by norm_num) r)
      _ = c * (8 ^ r * (1 / 32 : ℝ) ^ r) := by ring
      _ = c * (8 * (1 / 32 : ℝ)) ^ r := by rw [← Real.mul_rpow (by norm_num) (by norm_num)]
  rw [show (8 : ℝ) * (1 / 32) = 1 / 4 by norm_num] at h1
  have h14 : (1 / 4 : ℝ) ^ r ≤ 1 / 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) hr.le
  exact h1.trans (mul_le_mul_of_nonneg_left h14 hc)

/-- **8^p / 8^q Fibers Lemma** at any reach level `n₀ ≡ 0 (mod 3)`. -/
theorem fibers (n₀ k : ℕ) (hn₀ : n₀ % 3 = 0)
    (a0 : (T.state n₀).block.K) (b0 : StrongDual 𝕜 (T.state n₀).block.K)
    (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖)
    (v : (T.state (n₀ + 1 + k)).block.K)
    (w : StrongDual 𝕜 (T.state (n₀ + 1 + k)).block.K)
    (hv : ‖v - T.up (n₀ + 1) k ((T.step n₀).V a0)‖ ≤ 1 / 32)
    (hw : ‖w - T.upDual (n₀ + 1) k ((T.step n₀).V_dual b0)‖ ≤ 1 / 32) :
    ∃ p_fam : (Fin k → Bool) → 𝕜[X],
      (∀ s, p_fam s ∈ (T.state (n₀ + 1)).block.Tests (T.state (n₀ + 1)).θ) ∧
      T.reachConst n₀ hn₀ / 2 ≤
        RCLike.re (w (T.Cop (n₀ + 1) k (fun s => aeval (T.state (n₀ + 1)).block.t (p_fam s)) v)) := by
  classical
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  set q := Real.conjExponent p
  set a := (T.step n₀).V a0
  set bb := (T.step n₀).V_dual b0
  set μ := T.reachConst n₀ hn₀
  have hμ : 0 < μ := T.reachConst_pos n₀ hn₀
  have hna : ‖a‖ = ‖a0‖ := (T.step n₀).V.norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (T.step n₀).V_dual.norm_map b0
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖T.Vs (n₀ + 1) k s v - a‖ < 1 / 8 ∧ ‖T.Ws (n₀ + 1) k s w - bb‖ < 1 / 8
  have hgood : ∀ s, good s → ∃ gs ∈ (T.state (n₀ + 1)).block.Tests (T.state (n₀ + 1)).θ,
      μ ≤ RCLike.re (T.Ws (n₀ + 1) k s w
        (aeval (T.state (n₀ + 1)).block.t gs (T.Vs (n₀ + 1) k s v))) := by
    rintro s ⟨h1, h2⟩
    refine T.reachConst_spec n₀ hn₀ _ _ ?_ ?_ ?_ ?_
    · have := norm_le_norm_add_norm_sub' (T.Vs (n₀ + 1) k s v) a; linarith
    · have := norm_le_norm_add_norm_sub' (T.Ws (n₀ + 1) k s w) bb; linarith
    · have e1 : (T.step n₀).W_minus (T.Vs (n₀ + 1) k s v) =
          a0 + (T.step n₀).W_minus (T.Vs (n₀ + 1) k s v - a) := by
        rw [map_sub, (T.step n₀).W_minus_V]; abel
      have e2 := T.norm_W_minus_le n₀ (T.Vs (n₀ + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-((T.step n₀).W_minus (T.Vs (n₀ + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3; linarith
    · have e1 : (T.step n₀).W_dual_plus (T.Ws (n₀ + 1) k s w) =
          b0 + (T.step n₀).W_dual_plus (T.Ws (n₀ + 1) k s w - bb) := by
        rw [map_sub, (T.step n₀).W_dual_plus_Vdual]; abel
      have e2 := T.norm_W_dual_plus_le n₀ (T.Ws (n₀ + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-((T.step n₀).W_dual_plus (T.Ws (n₀ + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3; linarith
  let p_fam : (Fin k → Bool) → 𝕜[X] := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hp_fam : ∀ s, p_fam s ∈ (T.state (n₀ + 1)).block.Tests (T.state (n₀ + 1)).θ := fun s => by
    by_cases h : good s
    · simp only [p_fam, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [p_fam, h, ↓reduceDIte]; exact (T.state (n₀ + 1)).block.zero_mem_Tests (T.state _).hθ_pos.le
  refine ⟨p_fam, hp_fam, ?_⟩
  have hpt : ∀ s, μ * (1 - 8 ^ p * ‖T.Vs (n₀ + 1) k s v - a‖ ^ p -
        8 ^ q * ‖T.Ws (n₀ + 1) k s w - bb‖ ^ q) ≤
      RCLike.re (T.Ws (n₀ + 1) k s w
        (aeval (T.state (n₀ + 1)).block.t (p_fam s) (T.Vs (n₀ + 1) k s v))) := by
    intro s
    have hp0 : 0 ≤ 8 ^ p * ‖T.Vs (n₀ + 1) k s v - a‖ ^ p :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hq0 : 0 ≤ 8 ^ q * ‖T.Ws (n₀ + 1) k s w - bb‖ ^ q :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases h : good s
    · simp only [p_fam, h, ↓reduceDIte]
      exact (le_trans (by nlinarith) (Classical.choose_spec (hgood s h)).2)
    · simp only [p_fam, h, ↓reduceDIte, map_zero, ContinuousLinearMap.zero_apply]
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have hle := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) h1 hpq.nonneg
        have h8 : (1 : ℝ) ≤ 8 ^ p * ‖T.Vs (n₀ + 1) k s v - a‖ ^ p := by
          have := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) p)
          rwa [← Real.mul_rpow (by norm_num) (by norm_num),
            show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.one_rpow] at this
        nlinarith
      · have hle := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) h1 hpq.symm.nonneg
        have h8 : (1 : ℝ) ≤ 8 ^ q * ‖T.Ws (n₀ + 1) k s w - bb‖ ^ q := by
          have := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) q)
          rwa [← Real.mul_rpow (by norm_num) (by norm_num),
            show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.one_rpow] at this
        nlinarith
  have hva : 8 ^ p * ∑ s : Fin k → Bool, ‖T.Vs (n₀ + 1) k s v - a‖ ^ p ≤ 2 ^ k * (1 / 4) := by
    have e : ∀ s, T.Vs (n₀ + 1) k s v - a =
        T.Vs (n₀ + 1) k s (v - T.up (n₀ + 1) k a) := fun s => by rw [map_sub, Vs_up]
    simp only [e]
    exact mul_eight_rpow_le (Fact.out : 1 < p) (by positivity)
      ((T.sum_norm_rpow_Vs_le (n₀ + 1) k _).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv hpq.nonneg) (by positivity)))
  have hwb : 8 ^ q * ∑ s : Fin k → Bool, ‖T.Ws (n₀ + 1) k s w - bb‖ ^ q ≤ 2 ^ k * (1 / 4) := by
    have e : ∀ s, T.Ws (n₀ + 1) k s w - bb =
        T.Ws (n₀ + 1) k s (w - T.upDual (n₀ + 1) k bb) := fun s => by rw [map_sub, Ws_upDual]
    simp only [e]
    exact mul_eight_rpow_le hpq.symm.lt (by positivity)
      ((T.sum_norm_rpow_Ws_le (n₀ + 1) k _).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hw hpq.symm.nonneg) (by positivity)))
  rw [T.eval_Cop]
  have h2k_re : RCLike.re ((∑ s, T.Ws (n₀ + 1) k s w
        (aeval (T.state (n₀ + 1)).block.t (p_fam s) (T.Vs (n₀ + 1) k s v))) / (2 : 𝕜) ^ k) =
      (∑ s, RCLike.re (T.Ws (n₀ + 1) k s w
        (aeval (T.state (n₀ + 1)).block.t (p_fam s) (T.Vs (n₀ + 1) k s v)))) / (2 : ℝ) ^ k := by
    have h2k : (2 : 𝕜) ^ k = (((2 : ℝ) ^ k : ℝ) : 𝕜) := by push_cast; rfl
    rw [h2k, div_eq_mul_inv, ← RCLike.ofReal_inv, mul_comm, RCLike.re_ofReal_mul,
      map_sum, div_eq_mul_inv, mul_comm]
  rw [h2k_re]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, RCLike.re (T.Ws (n₀ + 1) k s w
      (aeval (T.state (n₀ + 1)).block.t (p_fam s) (T.Vs (n₀ + 1) k s v))) := by linarith
  rw [le_div_iff₀ hpos]
  linarith

end InvSubTower

end InvariantSubset
