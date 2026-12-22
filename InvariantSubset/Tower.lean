/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.Conversion
public import InvariantSubset.Separation

@[expose] public section

/-!
# The Mod-3 Tower Construction

Enumerates polynomials with rational (or Gaussian-rational) coefficients over `[RCLike 𝕜]` so
every target appears infinitely often, then recursively builds the mod-3 tower of blocks
and `StepData` (Section 5.b of Badea–Calderaro–Noor–Reis, arXiv:2612.17942).
-/

open Polynomial

noncomputable section

namespace InvariantSubset

/-! ### Explicit dense enumeration of `𝕜[X]` -/

section Enumeration

variable (𝕜 : Type) [RCLike 𝕜]

/-- Embed `ℚ × ℚ` into `𝕜` as `a + b * I` (equals `a` when `𝕜 = ℝ`). -/
def ratPairToK (ab : ℚ × ℚ) : 𝕜 :=
  (ab.1 : 𝕜) + (ab.2 : 𝕜) * RCLike.I

theorem exists_ratPairToK_near (z : 𝕜) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ab : ℚ × ℚ, ‖z - ratPairToK 𝕜 ab‖ < δ := by
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show RCLike.re z - δ / 2 < RCLike.re z + δ / 2 by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show RCLike.im z - δ / 2 < RCLike.im z + δ / 2 by linarith)
  refine ⟨(a, b), ?_⟩
  have hre : ‖((RCLike.re z - (a : ℝ) : ℝ) : 𝕜)‖ < δ / 2 := by
    rw [RCLike.norm_ofReal, abs_lt]; constructor <;> linarith
  have him : ‖((RCLike.im z - (b : ℝ) : ℝ) : 𝕜) * RCLike.I‖ < δ / 2 := by
    rw [norm_mul, RCLike.norm_ofReal]
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
      rcases RCLike.I_mul_I_ax (K := 𝕜) with h0 | h1
      · simp [h0]
      · have hn := congrArg norm h1
        rw [norm_mul, norm_neg, norm_one] at hn
        nlinarith [norm_nonneg (RCLike.I : 𝕜)]
    have hlt : |RCLike.im z - (b : ℝ)| < δ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    calc |RCLike.im z - (b : ℝ)| * ‖(RCLike.I : 𝕜)‖
        ≤ |RCLike.im z - (b : ℝ)| * 1 := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ = |RCLike.im z - (b : ℝ)| := mul_one _
      _ < δ / 2 := hlt
  have hdecomp : z - ratPairToK 𝕜 (a, b) =
      ((RCLike.re z - (a : ℝ) : ℝ) : 𝕜) + ((RCLike.im z - (b : ℝ) : ℝ) : 𝕜) * RCLike.I := by
    have hz := RCLike.re_add_im z
    dsimp only [ratPairToK]
    rw [RCLike.ofReal_sub, RCLike.ofReal_sub, sub_mul]
    rw [show (a : 𝕜) = ((a : ℝ) : 𝕜) by push_cast; rfl,
      show (b : 𝕜) = ((b : ℝ) : 𝕜) by push_cast; rfl]
    linear_combination -hz
  rw [hdecomp]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Convert a list of `(ℚ × ℚ)` coefficients to a polynomial in `𝕜[X]`. -/
def listToPoly (l : List (ℚ × ℚ)) : 𝕜[X] :=
  ∑ i : Fin l.length, monomial i.val (ratPairToK 𝕜 (l.get i))

/-- Explicit enumeration of polynomials over `ℚ + ℚ·I` where every polynomial occurs infinitely often. -/
def qSeq (k : ℕ) : 𝕜[X] :=
  match Encodable.decode (α := List (ℚ × ℚ)) (Nat.unpair k).1 with
  | some l => listToPoly 𝕜 l
  | none => 0

/-- Target polynomial at level `n` (meaningful when `n % 3 = 2`). -/
def qTarget (n : ℕ) : 𝕜[X] :=
  qSeq 𝕜 (n / 3)

/-- Every `q : 𝕜[X]` can be approximated arbitrarily closely in `polyL1Norm` at arbitrarily
large conversion levels `n ≡ 2 (mod 3)` without increasing degree. -/
theorem exists_qTarget_near (q : 𝕜[X]) {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ n % 3 = 2 ∧
      (qTarget 𝕜 n).natDegree ≤ q.natDegree ∧
      polyL1Norm (q - qTarget 𝕜 n) < δ := by
  let N : ℕ := q.natDegree + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hcoeff : ∀ j : Fin N, ∃ ab : ℚ × ℚ, ‖q.coeff j.val - ratPairToK 𝕜 ab‖ < δ / N :=
    fun j => exists_ratPairToK_near 𝕜 (q.coeff j.val) (div_pos hδ hN_pos)
  choose f hf using hcoeff
  let l : List (ℚ × ℚ) := List.ofFn f
  have hlen : l.length = N := List.length_ofFn
  let c : ℕ := Encodable.encode l
  let k : ℕ := Nat.pair c M
  refine ⟨3 * k + 2, ?_, by omega, ?_, ?_⟩
  · have := Nat.right_le_pair c M; omega
  · have hk_div : (3 * k + 2) / 3 = k := by omega
    rw [qTarget, hk_div, qSeq, show (Nat.unpair k).1 = c by simp [k], Encodable.encodek]
    dsimp only
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    rw [listToPoly, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Polynomial.coeff_monomial, ite_eq_right (by have := i.isLt; omega)]
  · have hk_div : (3 * k + 2) / 3 = k := by omega
    rw [qTarget, hk_div, qSeq, show (Nat.unpair k).1 = c by simp [k],
      Encodable.encodek]
    dsimp only
    have hsupp : (q - listToPoly 𝕜 l).support ⊆ Finset.range N := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hge
      push Not at hge
      rw [Polynomial.mem_support_iff, Polynomial.coeff_sub] at hj
      apply hj
      have hq0 : q.coeff j = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hl0 : (listToPoly 𝕜 l).coeff j = 0 := by
        rw [listToPoly, Polynomial.finsetSum_coeff]
        exact Finset.sum_eq_zero fun i _ => by
          rw [Polynomial.coeff_monomial, ite_eq_right (by have := i.isLt; omega)]
      rw [hq0, hl0, sub_zero]
    rw [polyL1Norm_eq_sum_of_subset _ hsupp]
    have hterm : ∀ j ∈ Finset.range N, ‖(q - listToPoly 𝕜 l).coeff j‖ < δ / N := by
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      rw [Polynomial.coeff_sub, listToPoly, Polynomial.finsetSum_coeff,
        Finset.sum_eq_single ⟨j, hlen.symm ▸ hjN⟩]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte]
        have hget : l.get ⟨j, hlen.symm ▸ hjN⟩ = f ⟨j, hjN⟩ := by
          dsimp only [l]
          rw [List.get_eq_getElem, List.getElem_ofFn]
        rw [hget]
        exact hf ⟨j, hjN⟩
      · intro i _ hne
        rw [Polynomial.coeff_monomial, ite_eq_right (fun h => hne (Fin.ext h))]
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ∑ j ∈ Finset.range N, ‖(q - listToPoly 𝕜 l).coeff j‖
        < ∑ _j ∈ Finset.range N, (δ / N) :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hterm
      _ = δ := by simp; field_simp [hN_pos.ne']

end Enumeration

/-! ### Mod-3 Tower Recursion -/

section TowerConstruction

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]

/-- Decay schedule `τ_n = α / (n + 1)` with `0 < α ≤ 1`. -/
def tauSeq (α : ℝ) (n : ℕ) : ℝ := α / ((n : ℝ) + 1)

theorem tauSeq_pos {α : ℝ} (hα : 0 < α) (n : ℕ) : 0 < tauSeq α n := by
  unfold tauSeq; positivity

theorem tauSeq_le_one {α : ℝ} (hα : α ≤ 1) (n : ℕ) : tauSeq α n ≤ 1 := by
  unfold tauSeq
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem tauSeq_antitone {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (hnm : n ≤ m) :
    tauSeq α m ≤ tauSeq α n := by
  unfold tauSeq
  exact div_le_div_of_nonneg_left hα (by positivity) (by
    have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    linarith)

theorem tauSeq_zero (α : ℝ) : tauSeq α 0 = α := by
  simp [tauSeq]

theorem tauSeq_tendsto {α : ℝ} : Filter.Tendsto (tauSeq α) Filter.atTop (nhds 0) := by
  unfold tauSeq
  have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  simpa [div_eq_mul_inv] using h1.const_mul α

/-- State at level `n` of the mod-3 tower recursion. -/
structure TowerState (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] (α : ℝ) (n : ℕ) where
  block : Block (ENNReal.ofReal p) 𝕜
  θ : ℝ
  μ_bar : ℝ
  hθ_pos : 0 < θ
  hθ_le : θ ≤ 1
  hμ_bar_pos : 0 < μ_bar
  hμ_bar_le : μ_bar ≤ 1
  norm_T_le : ‖block.t‖ ≤ 1 + α + α * (1 - (1 / 2 : ℝ) ^ n)
  /-- Guaranteed by step `n - 1` when `n % 3 = 2`. -/
  d_gt_deg : n % 3 = 2 → (qTarget 𝕜 n).natDegree < block.d
  /-- Guaranteed by step `n - 1` when `n % 3 = 2`. -/
  conv_nu_le : n % 3 = 2 → 6 * θ ≤ (1 / 2 : ℝ) ^ (n + 3) * μ_bar

/-- Base state at level `n = 0`: `(𝕜, 0, 1)`, `θ_0 = 1`, `μ̄_0 = 1`. -/
def baseState (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] {α : ℝ} (hα : 0 < α) :
    TowerState p 𝕜 α 0 where
  block := Block.base (ENNReal.ofReal p) 𝕜
  θ := 1
  μ_bar := 1
  hθ_pos := one_pos
  hθ_le := le_rfl
  hμ_bar_pos := one_pos
  hμ_bar_le := le_rfl
  norm_T_le := by
    change ‖(0 : 𝕜 →L[𝕜] 𝕜)‖ ≤ 1 + α + α * (1 - (1 / 2 : ℝ) ^ 0)
    rw [norm_zero, pow_zero]
    linarith
  d_gt_deg := by omega
  conv_nu_le := by omega

/-- Helper: choose `λ ≥ 2` and `η ∈ (0, bound]` making both `ν` and (optionally) `6 θ_{n+1}` small. -/
private theorem exists_sep_params (B θ μ_bar η_max : ℝ) (n : ℕ)
    (hB : 1 ≤ B) (hθ : 0 < θ) (hμ : 0 < μ_bar) (hη_max : 0 < η_max) :
    ∃ lam η : ℝ, 2 ≤ lam ∧ 0 < η ∧ η ≤ η_max ∧ η ≤ 1 ∧
      4 * θ * ((B + 1) * ((3 * B + 2) / lam + η * B / 2) + η * B) ≤
        (1 / 2 : ℝ) ^ (n + 3) * μ_bar ∧
      6 * (2 * θ / lam) ≤ (1 / 2 : ℝ) ^ (n + 4) * μ_bar := by
  set targ1 : ℝ := (1 / 2 : ℝ) ^ (n + 3) * μ_bar
  set targ2 : ℝ := (1 / 2 : ℝ) ^ (n + 4) * μ_bar
  have ht1 : 0 < targ1 := by positivity
  have ht2 : 0 < targ2 := by positivity
  set lam : ℝ := max 2 (max (8 * θ * (B + 1) * (3 * B + 2) / targ1) (12 * θ / targ2))
  have hlam2 : 2 ≤ lam := le_max_left _ _
  have hlam_pos : 0 < lam := by linarith
  have hlam_t1 : 4 * θ * ((B + 1) * ((3 * B + 2) / lam)) ≤ targ1 / 2 := by
    have h : 8 * θ * (B + 1) * (3 * B + 2) / targ1 ≤ lam :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h' := (div_le_iff₀ ht1).mp h
    rw [show 4 * θ * ((B + 1) * ((3 * B + 2) / lam)) =
      (4 * θ * (B + 1) * (3 * B + 2)) / lam by ring, div_le_iff₀ hlam_pos]
    linarith
  have hlam_t2 : 6 * (2 * θ / lam) ≤ targ2 := by
    have h : 12 * θ / targ2 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    have h' := (div_le_iff₀ ht2).mp h
    rw [show 6 * (2 * θ / lam) = 12 * θ / lam by ring, div_le_iff₀ hlam_pos]
    linarith
  set coeff : ℝ := 4 * θ * ((B + 1) * (B / 2) + B)
  have hcoeff_pos : 0 < coeff := by positivity
  set η : ℝ := min (min η_max 1) (targ1 / (2 * coeff))
  have hη_pos : 0 < η := lt_min (lt_min hη_max one_pos) (by positivity)
  have hη_max' : η ≤ η_max := (min_le_left _ _).trans (min_le_left _ _)
  have hη_one : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_t1 : coeff * η ≤ targ1 / 2 := by
    have h : η ≤ targ1 / (2 * coeff) := min_le_right _ _
    have := (le_div_iff₀ (mul_pos (by norm_num) hcoeff_pos)).mp h
    linarith
  refine ⟨lam, η, hlam2, hη_pos, hη_max', hη_one, ?_, hlam_t2⟩
  have hlin : 4 * θ * ((B + 1) * ((3 * B + 2) / lam + η * B / 2) + η * B) =
      4 * θ * ((B + 1) * ((3 * B + 2) / lam)) + coeff * η := by
    dsimp only [coeff]; ring
  linarith

/-- One step of the mod-3 tower recursion: `n → n + 1`. -/
theorem TowerState.exists_next {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {n : ℕ} (st : TowerState p 𝕜 α n) :
    Nonempty (Σ' (st' : TowerState p 𝕜 α (n + 1)) (step : StepData p 𝕜 st.block st'.block),
      step.τ_curr = tauSeq α n ∧
      step.η_next ≤ α * (1 / 2 : ℝ) ^ (n + 1) ∧
      step.θ_curr = st.θ ∧
      step.θ_next = st'.θ ∧
      step.ν_next ≤ (1 / 2 : ℝ) ^ (n + 3) * st.μ_bar ∧
      (n % 3 = 0 → ∃ r, step.reach = some r ∧ st'.μ_bar = min st.μ_bar r.val) ∧
      (n % 3 ≠ 0 → st'.μ_bar = st.μ_bar) ∧
      (n % 3 ≠ 2 → step.coord.isSep) ∧
      (n % 3 = 2 → ∃ cd, step.conv = some cd ∧ cd.q = qTarget 𝕜 n)) := by
  have hτ0 : 0 < tauSeq α n := tauSeq_pos hα0 n
  have hτ1 : tauSeq α n ≤ 1 := tauSeq_le_one hα1 n
  have hη_max_pos : 0 < α * (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hnorm_next : ∀ (b' : Block (ENNReal.ofReal p) 𝕜) (step : StepData p 𝕜 st.block b'),
      step.τ_curr = tauSeq α n → step.η_next ≤ α * (1 / 2 : ℝ) ^ (n + 1) →
      ‖b'.t‖ ≤ 1 + α + α * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
    intro b' step hτeq hηle
    have h := step.aeval_norm X (by simp [st.block.hd])
    simp only [aeval_X, polyL1Norm_X, mul_one, hτeq] at h
    have hτ_le_α : 1 + tauSeq α n ≤ 1 + α := by
      linarith [tauSeq_antitone hα0.le (Nat.zero_le n), tauSeq_zero α]
    have hmax : max ‖st.block.t‖ (1 + tauSeq α n) ≤ 1 + α + α * (1 - (1 / 2 : ℝ) ^ n) :=
      max_le st.norm_T_le (by
        have : 0 ≤ α * (1 - (1 / 2 : ℝ) ^ n) :=
          mul_nonneg hα0.le (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)])
        linarith)
    have hpow : (1 / 2 : ℝ) ^ n = 2 * (1 / 2 : ℝ) ^ (n + 1) := by ring
    have heq : α * (1 - (1 / 2 : ℝ) ^ n) + α * (1 / 2 : ℝ) ^ (n + 1) =
        α * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by rw [hpow]; ring
    linarith
  by_cases hm0 : n % 3 = 0
  · -- Case 0: Separation step, record reach constant μ_{n+1}
    obtain ⟨lam, η, hlam2, hη0, hη_max, hη1, hν_le, _⟩ :=
      exists_sep_params (st.block.B (tauSeq α n)) st.θ st.μ_bar
        (α * (1 / 2 : ℝ) ^ (n + 1)) n (st.block.one_le_B hτ0.le) st.hθ_pos st.hμ_bar_pos hη_max_pos
    obtain ⟨b', step, hτeq, hηeq, hθc, hθn, hνeq, _, hreach_some, _, hsep⟩ :=
      exists_separation_step st.block hτ0 hτ1 hη0 hη1 hlam2 st.hθ_pos st.hθ_le 0 true
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hreach_some rfl)
    let st' : TowerState p 𝕜 α (n + 1) :=
      { block := b'
        θ := 2 * st.θ / lam
        μ_bar := min st.μ_bar r.val
        hθ_pos := div_pos (mul_pos two_pos st.hθ_pos) (by linarith)
        hθ_le := ((div_le_iff₀ (by linarith)).mpr (by nlinarith [st.hθ_pos])).trans st.hθ_le
        hμ_bar_pos := lt_min st.hμ_bar_pos r.property.1
        hμ_bar_le := (min_le_left _ _).trans st.hμ_bar_le
        norm_T_le := hnorm_next b' step hτeq (by rwa [hηeq])
        d_gt_deg := by omega
        conv_nu_le := by omega }
    exact ⟨⟨st', step, hτeq, by rwa [hηeq], hθc, hθn, by rwa [hνeq],
      fun _ => ⟨r, hr, rfl⟩, fun h => absurd hm0 h, fun _ => hsep, fun h => by omega⟩⟩
  · by_cases hm1 : n % 3 = 1
    · -- Case 1: Separation step, enforce d_{n+1} > deg q_{n+1} and 6 θ_{n+1} ≤ 2^{-(n+4)} μ̄_n
      obtain ⟨lam, η, hlam2, hη0, hη_max, hη1, hν_le, h6θ_le⟩ :=
        exists_sep_params (st.block.B (tauSeq α n)) st.θ st.μ_bar
          (α * (1 / 2 : ℝ) ^ (n + 1)) n (st.block.one_le_B hτ0.le) st.hθ_pos st.hμ_bar_pos hη_max_pos
      obtain ⟨b', step, hτeq, hηeq, hθc, hθn, hνeq, hdim_ge, _, _, hsep⟩ :=
        exists_separation_step st.block hτ0 hτ1 hη0 hη1 hlam2 st.hθ_pos st.hθ_le
          ((qTarget 𝕜 (n + 1)).natDegree + 1) false
      let st' : TowerState p 𝕜 α (n + 1) :=
        { block := b'
          θ := 2 * st.θ / lam
          μ_bar := st.μ_bar
          hθ_pos := div_pos (mul_pos two_pos st.hθ_pos) (by linarith)
          hθ_le := ((div_le_iff₀ (by linarith)).mpr (by nlinarith [st.hθ_pos])).trans st.hθ_le
          hμ_bar_pos := st.hμ_bar_pos
          hμ_bar_le := st.hμ_bar_le
          norm_T_le := hnorm_next b' step hτeq (by rwa [hηeq])
          d_gt_deg := fun _ => by omega
          conv_nu_le := fun _ => h6θ_le }
      exact ⟨⟨st', step, hτeq, by rwa [hηeq], hθc, hθn, by rwa [hνeq],
        fun h => absurd h hm0, fun _ => rfl, fun _ => hsep, fun h => by omega⟩⟩
    · -- Case 2: Conversion step with target qTarget 𝕜 n
      have hm2 : n % 3 = 2 := by omega
      set η : ℝ := α * (1 / 2 : ℝ) ^ (n + 1)
      have hη1 : η ≤ 1 :=
        (mul_le_of_le_one_right hα0.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hα1
      obtain ⟨b', step, hτeq, hηeq, hθc, hθn, hνeq, _, cd, hcd, hcdq⟩ :=
        exists_conversion_step st.block (qTarget 𝕜 n) hτ0 hτ1 hη_max_pos hη1
          st.hθ_pos st.hθ_le (st.d_gt_deg hm2)
      let st' : TowerState p 𝕜 α (n + 1) :=
        { block := b'
          θ := st.θ
          μ_bar := st.μ_bar
          hθ_pos := st.hθ_pos
          hθ_le := st.hθ_le
          hμ_bar_pos := st.hμ_bar_pos
          hμ_bar_le := st.hμ_bar_le
          norm_T_le := hnorm_next b' step hτeq (by rw [hηeq])
          d_gt_deg := by omega
          conv_nu_le := by omega }
      exact ⟨⟨st', step, hτeq, by rw [hηeq], hθc, hθn,
        by rw [hνeq]; exact st.conv_nu_le hm2,
        fun h => absurd h hm0, fun _ => rfl, fun h => absurd hm2 h, fun _ => ⟨cd, hcd, hcdq⟩⟩⟩

/-- Bundled mod-3 tower sequence for fixed `p, 𝕜, α`. -/
structure InvSubTower (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] (α : ℝ) where
  state : ∀ n : ℕ, TowerState p 𝕜 α n
  step : ∀ n : ℕ, StepData p 𝕜 (state n).block (state (n + 1)).block
  τ_eq : ∀ n, (step n).τ_curr = tauSeq α n
  η_le : ∀ n, (step n).η_next ≤ α * (1 / 2 : ℝ) ^ (n + 1)
  θ_curr_eq : ∀ n, (step n).θ_curr = (state n).θ
  θ_next_eq : ∀ n, (step n).θ_next = (state (n + 1)).θ
  ν_le : ∀ n, (step n).ν_next ≤ (1 / 2 : ℝ) ^ (n + 3) * (state n).μ_bar
  reach_step : ∀ n, n % 3 = 0 →
    ∃ r, (step n).reach = some r ∧ (state (n + 1)).μ_bar = min (state n).μ_bar r.val
  μ_bar_eq_of_ne : ∀ n, n % 3 ≠ 0 → (state (n + 1)).μ_bar = (state n).μ_bar
  isSep_of_ne : ∀ n, n % 3 ≠ 2 → (step n).coord.isSep
  conv_step : ∀ n, n % 3 = 2 →
    ∃ cd, (step n).conv = some cd ∧ cd.q = qTarget 𝕜 n

/-- Recursive construction of the mod-3 tower sequence via `Classical.choice`. -/
def buildTower (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) : InvSubTower p 𝕜 α :=
  let aux : ∀ n : ℕ, TowerState p 𝕜 α n :=
    Nat.rec (baseState p 𝕜 hα0) fun _ st => (Classical.choice (st.exists_next hα0 hα1)).1
  { state := aux
    step := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.1
    τ_eq := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.1
    η_le := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.1
    θ_curr_eq := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.1
    θ_next_eq := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.2.1
    ν_le := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.2.2.1
    reach_step := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.2.2.2.1
    μ_bar_eq_of_ne := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.2.2.2.2.1
    isSep_of_ne := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.2.2.2.2.2.1
    conv_step := fun n => (Classical.choice ((aux n).exists_next hα0 hα1)).2.2.2.2.2.2.2.2.2.2 }

namespace InvSubTower

variable {α : ℝ} (T : InvSubTower p 𝕜 α)

/-- `μ̄` is non-increasing along the tower. -/
theorem μ_bar_antitone {n m : ℕ} (hnm : n ≤ m) :
    (T.state m).μ_bar ≤ (T.state n).μ_bar := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
      refine le_trans ?_ ih
      by_cases hm : m % 3 = 0
      · obtain ⟨r, _, hmin⟩ := T.reach_step m hm
        rw [hmin]; exact min_le_left _ _
      · rw [T.μ_bar_eq_of_ne m hm]

/-- At any `n₀ ≡ 0 (mod 3)`, extract the reach constant `μ_{n₀ + 1} > 0`. -/
def reachConst (n₀ : ℕ) (h : n₀ % 3 = 0) : ℝ :=
  (Classical.choose (T.reach_step n₀ h)).val

theorem reachConst_pos (n₀ : ℕ) (h : n₀ % 3 = 0) : 0 < T.reachConst n₀ h :=
  (Classical.choose (T.reach_step n₀ h)).property.1

theorem reachConst_spec (n₀ : ℕ) (h : n₀ % 3 = 0)
    (v : (T.state (n₀ + 1)).block.K) (w : StrongDual 𝕜 (T.state (n₀ + 1)).block.K)
    (hv : ‖v‖ ≤ 2) (hw : ‖w‖ ≤ 2)
    (hWm : 1 / 2 ≤ ‖(T.step n₀).W_minus v‖)
    (hWp : 1 / 2 ≤ ‖(T.step n₀).W_dual_plus w‖) :
    ∃ g ∈ (T.state (n₀ + 1)).block.Tests (T.state (n₀ + 1)).θ,
      T.reachConst n₀ h ≤ RCLike.re (w (aeval (T.state (n₀ + 1)).block.t g v)) := by
  rw [← T.θ_next_eq n₀]
  exact (Classical.choose (T.reach_step n₀ h)).property.2 v w hv hw hWm hWp

theorem μ_bar_le_reachConst {n₀ n : ℕ} (h : n₀ % 3 = 0) (hlt : n₀ < n) :
    (T.state n).μ_bar ≤ T.reachConst n₀ h := by
  refine (T.μ_bar_antitone (Nat.succ_le_of_lt hlt)).trans ?_
  have hspec := (Classical.choose_spec (T.reach_step n₀ h)).2
  rw [hspec]; exact min_le_right _ _

/-- Geometric tail bound on test-splitting errors:
`∑_{j < k} ν_{n₀ + 2 + j} ≤ μ_{n₀ + 1} / 4` for every `n₀ ≡ 0 (mod 3)`. -/
theorem sum_nu_le (n₀ : ℕ) (h : n₀ % 3 = 0) (k : ℕ) :
    ∑ j ∈ Finset.range k, (T.step (n₀ + 1 + j)).ν_next ≤
      T.reachConst n₀ h * (1 / 4 - (1 / 2 : ℝ) ^ (k + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hν := T.ν_le (n₀ + 1 + k)
      have hμ := T.μ_bar_le_reachConst h (by omega : n₀ < n₀ + 1 + k)
      have hpow : (1 / 2 : ℝ) ^ (n₀ + 1 + k + 3) ≤ (1 / 2 : ℝ) ^ (k + 3) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hstep : (T.step (n₀ + 1 + k)).ν_next ≤
          (1 / 2 : ℝ) ^ (k + 3) * T.reachConst n₀ h :=
        hν.trans (mul_le_mul hpow hμ (T.state _).hμ_bar_pos.le (by positivity))
      have heq : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2 : ℝ) ^ (k + 3) := by ring
      rw [heq] at ih
      linarith

/-- Uniform operator norm bound: `‖T_n‖ ≤ 1 + 2 * α`. -/
theorem norm_T_le_bound (hα0 : 0 ≤ α) (n : ℕ) :
    ‖(T.state n).block.t‖ ≤ 1 + 2 * α := by
  have h1 := (T.state n).norm_T_le
  have h2 : 0 ≤ α * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Dimension growth: `d_n + n ≤ d_n`? Specifically `n + 1 ≤ d_n` and `2^n ≤ d_n`. -/
theorem two_pow_le_dim (n : ℕ) : 2 ^ n ≤ (T.state n).block.d := by
  induction n with
  | zero => simp; exact (T.state 0).block.hd
  | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (T.step n).dim_ge_two_mul

theorem dim_mono {n m : ℕ} (hnm : n ≤ m) :
    (T.state n).block.d ≤ (T.state m).block.d := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
      have := (T.step m).dim_ge_two_mul
      omega

/-- Tail bound for tolerances: `∑_{j ∈ range k} η_{n + 1 + j} ≤ α * (1 / 2)^n * (1 - (1 / 2)^k)`. -/
theorem sum_eta_le (n k : ℕ) :
    ∑ j ∈ Finset.range k, (T.step (n + j)).η_next ≤
      α * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hη := T.η_le (n + k)
      have heq : (1 / 2 : ℝ) ^ (n + k) = 2 * (1 / 2 : ℝ) ^ (n + k + 1) := by ring
      have hstep : α * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k)) + α * (1 / 2 : ℝ) ^ (n + k + 1) =
          α * ((1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + k + 1)) := by rw [heq]; ring
      rw [show n + (k + 1) = n + k + 1 by omega]
      linarith

/-- Finite-level tolerance tail `η_tilde n := α * (1 / 2)^n` dominates every finite partial sum. -/
def etaTail (α : ℝ) (n : ℕ) : ℝ := α * (1 / 2 : ℝ) ^ n

theorem etaTail_pos (hα0 : 0 < α) (n : ℕ) : 0 < etaTail α n := by
  unfold etaTail; positivity

theorem etaTail_eq_add (α : ℝ) (n : ℕ) :
    α * (1 / 2 : ℝ) ^ (n + 1) + etaTail α (n + 1) = etaTail α n := by
  unfold etaTail; ring

theorem etaTail_le_pow (hα1 : α ≤ 1) (n : ℕ) : etaTail α n ≤ (1 / 2 : ℝ) ^ n := by
  unfold etaTail
  exact mul_le_of_le_one_left (by positivity) hα1

theorem etaTail_tendsto : Filter.Tendsto (etaTail α) Filter.atTop (nhds 0) := by
  unfold etaTail
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul α

end InvSubTower

end TowerConstruction

end InvariantSubset
