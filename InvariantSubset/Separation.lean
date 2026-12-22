/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.StepData

@[expose] public section

/-!
# Two-Ended Separation Step (Proposition 3.1)

Formalizes Proposition 3.1 of Badea–Calderaro–Noor–Reis (arXiv:2612.17942) on
`PiLp (ENNReal.ofReal p)` over `[RCLike 𝕜]` for `1 < p < ∞`, using Banach-space duality
in place of Hilbert adjoints, packaged directly into `StepData`.
-/

open Polynomial

noncomputable section

namespace InvariantSubset

section SeparationHelpers

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]

/-- Construct the separation grid `GridSpec` of Section 3 (2d rows of length P, l = 1). -/
def sepGrid (b : Block (ENNReal.ofReal p) 𝕜) (P : ℕ) (hP : b.d + 2 ≤ P)
    (ρ lam u : ℝ) (hρ : 1 < ρ) (hu : 0 < u) : GridSpec p 𝕜 where
  b := b
  r_star := 2 * b.d
  hr_star := by have := b.hd; omega
  l := 1
  hl := le_rfl
  c := P
  hc := by omega
  ρ := ρ
  hρ := hρ
  rowKind := fun r =>
    if h0 : r.val = 0 then
      RowKind.copy 1 one_pos
    else if hlt : r.val < b.d then
      RowKind.recomp (b.d - r.val) (by omega) (by omega)
        ((-lam : 𝕜) • X)
        ((Polynomial.natDegree_smul_le _ _).trans (by simp))
        u hu
    else if heq : r.val = b.d then
      RowKind.copy (u ^ 3) (pow_pos hu 3)
    else
      RowKind.recomp (2 * b.d - r.val) (by have := r.isLt; omega) (by have := r.isLt; omega)
        ((lam : 𝕜) • X)
        ((Polynomial.natDegree_smul_le _ _).trans (by simp))
        (u ^ 4) (pow_pos hu 4)
  row0_copy := ⟨1, one_pos, by simp⟩
  γ := fun r => if r.val < b.d then u ^ 2 else u ^ 5
  hγ := fun r => by split_ifs <;> positivity

/-- Hölder inequality for two nonnegative reals: `a + b ≤ 2^(1/q) * (a^p + b^p)^(1/p)`. -/
theorem add_le_two_rpow_inv_q_mul_lp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a + b ≤ (2 : ℝ) ^ (1 / Real.conjExponent p) * (a ^ p + b ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) :=
    Real.HolderConjugate.conjExponent (Fact.out : 1 < p)
  have h := Real.inner_le_Lp_mul_Lq Finset.univ (![a, b] : Fin 2 → ℝ) (fun _ => (1 : ℝ)) hpq
  have hlhs : ∑ i : Fin 2, ![a, b] i * 1 = a + b := by simp [Fin.sum_univ_two]
  have hr1 : (∑ i : Fin 2, |![a, b] i| ^ p) ^ (1 / p) = (a ^ p + b ^ p) ^ (1 / p) := by
    simp [Fin.sum_univ_two, abs_of_nonneg ha, abs_of_nonneg hb]
  have hr2 : (∑ _i : Fin 2, |(1 : ℝ)| ^ Real.conjExponent p) ^ (1 / Real.conjExponent p) =
      (2 : ℝ) ^ (1 / Real.conjExponent p) := by
    simp
  rw [hlhs, hr1, hr2, mul_comm] at h
  exact h

/-- `V_dual` for separation: `β ↦ 2^(-1/q) • (β ∘ P_- + β ∘ P_+)`. -/
def sepVDual (G : GridSpec p 𝕜) (rm rp : Fin G.r_star) (hne : rm ≠ rp) :
    StrongDual 𝕜 G.b.K →ₗᵢ[𝕜] StrongDual 𝕜 G.E where
  toFun β := ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) •
    (β.comp (G.Prow rm) + β.comp (G.Prow rp))
  map_add' β₁ β₂ := by ext x; simp; ring
  map_smul' a β := by ext x; simp; ring
  norm_map' β := by
    have hp_pos : 0 < p := GridSpec.p_pos
    have h2q_pos : 0 < (2 : ℝ) ^ (1 / Real.conjExponent p) := Real.rpow_pos_of_pos (by norm_num) _
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
      change ‖((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
        (β (G.Prow rm x) + β (G.Prow rp x))‖ ≤ ‖β‖ * ‖x‖
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h2q_pos)]
      have h1 : ‖β (G.Prow rm x) + β (G.Prow rp x)‖ ≤
          ‖β‖ * (‖G.Prow rm x‖ + ‖G.Prow rp x‖) := by
        calc ‖β (G.Prow rm x) + β (G.Prow rp x)‖
            ≤ ‖β (G.Prow rm x)‖ + ‖β (G.Prow rp x)‖ := norm_add_le _ _
          _ ≤ ‖β‖ * ‖G.Prow rm x‖ + ‖β‖ * ‖G.Prow rp x‖ :=
                add_le_add (β.le_opNorm _) (β.le_opNorm _)
          _ = ‖β‖ * (‖G.Prow rm x‖ + ‖G.Prow rp x‖) := by ring
      have h2 := add_le_two_rpow_inv_q_mul_lp (p := p) (norm_nonneg (G.Prow rm x))
        (norm_nonneg (G.Prow rp x))
      have h3 : (‖G.Prow rm x‖ ^ p + ‖G.Prow rp x‖ ^ p) ^ (1 / p) ≤ ‖x‖ := by
        have hle := G.norm_Prow_pair_rpow_le hne x
        have hr := Real.rpow_le_rpow
          (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
          hle (one_div_nonneg.mpr hp_pos.le)
        rwa [← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr
      calc ((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ * ‖β (G.Prow rm x) + β (G.Prow rp x)‖
          ≤ ((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ *
              (‖β‖ * ((2 : ℝ) ^ (1 / Real.conjExponent p) * ‖x‖)) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left
                (h2.trans (mul_le_mul_of_nonneg_left h3 h2q_pos.le)) (norm_nonneg _)))
              (inv_nonneg.mpr h2q_pos.le)
        _ = ‖β‖ * ‖x‖ := by field_simp [h2q_pos.ne']
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
      let Vv : G.E := ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (G.Jrow rm v + G.Jrow rp v)
      have hVv_norm : ‖Vv‖ = ‖v‖ := by
        have h2p_pos : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h2p_pos)]
        have hsum : ‖G.Jrow rm v + G.Jrow rp v‖ = (2 : ℝ) ^ (1 / p) * ‖v‖ := by
          have hr := G.norm_Jrow_pair_rpow_eq hne v v
          rw [← two_mul] at hr
          have h := congrArg (fun z : ℝ => z ^ (1 / p)) hr
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h
          conv_rhs at h =>
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg (norm_nonneg v) p),
              ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          exact h
        rw [hsum]; field_simp [h2p_pos.ne']
      have heval : ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
          (β (G.Prow rm Vv) + β (G.Prow rp Vv)) = β v := by
        simp only [Vv, map_smul, map_add, G.Prow_Jrow_self, G.Prow_Jrow_of_ne hne,
          G.Prow_Jrow_of_ne hne.symm, add_zero, zero_add, ← two_smul 𝕜, smul_eq_mul]
        calc ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
                (2 * (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) * β v))
            = ((((2 : ℝ) ^ (1 / p))⁻¹ * ((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
                (2 : 𝕜) * β v := by
              push_cast; ring
          _ = (((2 : ℝ)⁻¹ : ℝ) : 𝕜) * (2 : 𝕜) * β v := by
              rw [two_rpow_inv_p_mul_q (p := p)]
          _ = β v := by
              rw [RCLike.ofReal_inv, RCLike.ofReal_ofNat]
              have h2 : (2 : 𝕜)⁻¹ * (2 : 𝕜) = 1 := by norm_num
              rw [h2, one_mul]
      have hle := (ContinuousLinearMap.le_opNorm
        (((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) •
          (β.comp (G.Prow rm) + β.comp (G.Prow rp)))) Vv
      change ‖((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
        (β (G.Prow rm Vv) + β (G.Prow rp Vv))‖ ≤ _ at hle
      rwa [heval, hVv_norm] at hle

/-- Compactness lemma for Reach (adapted from `Minimal/Lemma2Reach.lean` to `b.Tests θ'`). -/
theorem reach_of_qual_tests {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
    [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
    (b : Block (ENNReal.ofReal p) 𝕜)
    (Pm : b.K →L[𝕜] F₁) (Pp : StrongDual 𝕜 b.K →L[𝕜] F₂) {θ' : ℝ} (hθ' : 0 < θ')
    (hqual : ∀ (v : b.K) (w : StrongDual 𝕜 b.K), Pm v ≠ 0 → Pp w ≠ 0 →
      ∃ g₀ : 𝕜[X], X ^ 2 ∣ g₀ ∧ w (aeval b.t g₀ v) ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (v : b.K) (w : StrongDual 𝕜 b.K),
      ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Pm v‖ → 1 / 2 ≤ ‖Pp w‖ →
      ∃ g ∈ b.Tests θ', μ ≤ RCLike.re (w (aeval b.t g v)) := by
  have : ProperSpace b.K := FiniteDimensional.proper 𝕜 b.K
  have : ProperSpace (StrongDual 𝕜 b.K) := FiniteDimensional.proper 𝕜 (StrongDual 𝕜 b.K)
  let A : Set (b.K × StrongDual 𝕜 b.K) :=
    (Metric.closedBall (0 : b.K) 2 ×ˢ Metric.closedBall (0 : StrongDual 𝕜 b.K) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      ((isClosed_le continuous_const (by fun_prop)).inter
       (isClosed_le continuous_const (by fun_prop)))
  let U : ℕ → Set (b.K × StrongDual 𝕜 b.K) := fun n =>
    {z | ∃ g ∈ b.Tests θ', 1 / ((n : ℝ) + 1) < RCLike.re (z.2 (aeval b.t g z.1))}
  have hUo : ∀ n, IsOpen (U n) := fun n => by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨g, hg, hz⟩
    refine ⟨{y | 1 / ((n : ℝ) + 1) < RCLike.re (y.2 (aeval b.t g y.1))},
      fun y hy => ⟨g, hg, hy⟩, ?_, hz⟩
    have hcont : Continuous (fun y : b.K × StrongDual 𝕜 b.K =>
        RCLike.re (y.2 (aeval b.t g y.1))) :=
      RCLike.continuous_re.comp
        (isBoundedBilinearMap_apply.continuous.comp
          (continuous_snd.prodMk ((aeval b.t g).continuous.comp continuous_fst)))
    exact isOpen_lt continuous_const hcont
  have hmono : Monotone U := fun m n hmn z ⟨g, hg, hz⟩ =>
    ⟨g, hg, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := fun h0 => by
      have : (1 / 2 : ℝ) ≤ ‖Pm z.1‖ := h1; rw [h0, norm_zero] at this; linarith
    have h2' : Pp z.2 ≠ 0 := fun h0 => by
      have : (1 / 2 : ℝ) ≤ ‖Pp z.2‖ := h2; rw [h0, norm_zero] at this; linarith
    obtain ⟨g₀, hdvd, hw⟩ := hqual z.1 z.2 h1' h2'
    -- Truncate modulo X^b.d and rescale by phase / max(1, ‖g₁(t)‖, |g₁|₁ / θ')
    let g₁ : 𝕜[X] := polyTrunc b.d g₀
    have hg₁_eval : aeval b.t g₁ = aeval b.t g₀ := aeval_polyTrunc_eq b.pow_zero g₀
    have hw₁ : z.2 (aeval b.t g₁ z.1) ≠ 0 := by rwa [hg₁_eval]
    set val : 𝕜 := z.2 (aeval b.t g₁ z.1)
    have hval_pos : 0 < ‖val‖ := norm_pos_iff.mpr hw₁
    set s : ℝ := max 1 (max ‖aeval b.t g₁‖ (polyL1Norm g₁ / θ'))
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let α : 𝕜 := ((s * ‖val‖)⁻¹ : ℝ) * starRingEnd 𝕜 val
    let g : 𝕜[X] := α • g₁
    have hα_norm : ‖α‖ = s⁻¹ := by
      simp only [α, norm_mul, RCLike.norm_ofReal, RCLike.norm_conj,
        abs_of_pos (inv_pos.mpr (mul_pos hs_pos hval_pos))]
      field_simp [hs_pos.ne', hval_pos.ne']
    have hg_mem : g ∈ b.Tests θ' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change X ^ 2 ∣ α • g₁
        rw [Polynomial.smul_eq_C_mul]
        exact dvd_mul_of_dvd_right (X_pow_dvd_polyTrunc hdvd) _
      · exact lt_of_le_of_lt (Polynomial.natDegree_smul_le _ _) (natDegree_polyTrunc_lt b.hd g₀)
      · rw [polyL1Norm_smul, hα_norm]
        have hle : polyL1Norm g₁ / θ' ≤ s := (le_max_right _ _).trans (le_max_right _ _)
        have := (div_le_iff₀ hθ').mp hle
        exact (inv_mul_le_iff₀ hs_pos).mpr (by linarith)
      · rw [map_smul, norm_smul, hα_norm]
        have hle : ‖aeval b.t g₁‖ ≤ s := (le_max_left _ _).trans (le_max_right _ _)
        exact (inv_mul_le_iff₀ hs_pos).mpr (by linarith)
    have hre_pos : 0 < RCLike.re (z.2 (aeval b.t g z.1)) := by
      rw [map_smul, _root_.smul_apply, map_smul, smul_eq_mul]
      change 0 < RCLike.re ((((s * ‖val‖)⁻¹ : ℝ) : 𝕜) * starRingEnd 𝕜 val * val)
      rw [mul_assoc, mul_comm (starRingEnd 𝕜 val) val, RCLike.mul_conj, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_mul, RCLike.ofReal_re]
      positivity
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hre_pos
    exact Set.mem_iUnion.mpr ⟨n, g, hg_mem, hn⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun v w hv hw h1 h2 => ?_⟩
  obtain ⟨g, hg, hlt⟩ := hn (show (v, w) ∈ A from ⟨⟨by simpa using hv, by simpa using hw⟩, h1, h2⟩)
  exact ⟨g, hg, hlt.le⟩

private lemma aeval_mul_decomp {𝕜 E K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (S : E →L[𝕜] E) (t : K →L[𝕜] K) (J : K →L[𝕜] E) (P : E →L[𝕜] K)
    (p r : 𝕜[X]) :
    aeval S (p * r) - J ∘L aeval t (X ^ 2 * p) ∘L P =
    aeval S p ∘L (aeval S r - J ∘L (t ^ 2) ∘L P) +
    (aeval S p ∘L J - J ∘L aeval t p) ∘L ((t ^ 2) ∘L P) := by
  ext x
  have hcomm : aeval t (X ^ 2 * p) = aeval t p * t ^ 2 := by
    rw [mul_comm, map_mul, map_pow, aeval_X]
  simp only [map_mul, hcomm, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply, map_sub]
  abel

private lemma norm_comp_le_B {𝕜 E K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (T : K →L[𝕜] K) (P : E →L[𝕜] K) (B : ℝ)
    (hB0 : 0 ≤ B) (hT : ‖T‖ ≤ B) (hP : ‖P‖ ≤ 1) :
    ‖T ∘L P‖ ≤ B :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
      (mul_le_of_le_one_right hB0 hP))

private lemma norm_decomp_bound {𝕜 E K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (S_p : E →L[𝕜] E) (t_p : K →L[𝕜] K) (J : K →L[𝕜] E) (P : E →L[𝕜] K)
    (r_err : E →L[𝕜] E) (t2P : E →L[𝕜] K)
    {B θ varpi η : ℝ} (hB0 : 0 ≤ B) (hθ0 : 0 ≤ θ) (hη0 : 0 ≤ η)
    (hSp : ‖S_p‖ ≤ (B + 1) * θ) (hre : ‖r_err‖ ≤ varpi)
    (h2a : ‖S_p ∘L J - J ∘L t_p‖ ≤ η * θ) (h2b : ‖t2P‖ ≤ B) :
    ‖S_p ∘L r_err + (S_p ∘L J - J ∘L t_p) ∘L t2P‖ ≤ θ * ((B + 1) * varpi + η * B) := by
  have h1 : ‖S_p ∘L r_err‖ ≤ (B + 1) * θ * varpi :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hSp hre (norm_nonneg _) (by positivity))
  have h2 : ‖(S_p ∘L J - J ∘L t_p) ∘L t2P‖ ≤ (η * θ) * B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul h2a h2b (norm_nonneg _) (by positivity))
  calc ‖S_p ∘L r_err + (S_p ∘L J - J ∘L t_p) ∘L t2P‖
      ≤ ‖S_p ∘L r_err‖ + ‖(S_p ∘L J - J ∘L t_p) ∘L t2P‖ := norm_add_le _ _
    _ ≤ (B + 1) * θ * varpi + (η * θ) * B := add_le_add h1 h2
    _ = θ * ((B + 1) * varpi + η * B) := by ring

private lemma aeval_mul_inter_bound {𝕜 E K : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (S : E →L[𝕜] E) (t : K →L[𝕜] K) (J : K →L[𝕜] E) (P : E →L[𝕜] K)
    (pt r_poly : 𝕜[X]) {B τ θ varpi η : ℝ}
    (hB1 : 1 ≤ B) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hθ0 : 0 ≤ θ) (hl1 : polyL1Norm pt ≤ θ)
    (ht_pow : ∀ k : ℕ, ‖t ^ k‖ ≤ B) (h1τ : 1 + τ ≤ B)
    (hS_pt : ‖aeval S pt‖ ≤ max ‖aeval t pt‖ ((1 + τ) * polyL1Norm pt) + η * polyL1Norm pt)
    (hre : ‖aeval S r_poly - J ∘L (t ^ 2) ∘L P‖ ≤ varpi)
    (hinter : ‖aeval S pt ∘L J - J ∘L aeval t pt‖ ≤ η * polyL1Norm pt)
    (hP_norm : ‖P‖ ≤ 1) :
    ‖aeval S (pt * r_poly) - J ∘L aeval t (X ^ 2 * pt) ∘L P‖ ≤
      θ * ((B + 1) * varpi + η * B) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hpt_t : ‖aeval t pt‖ ≤ B * θ :=
    (norm_aeval_le_of_pow_le t pt (fun k _ => ht_pow k)).trans
      (mul_le_mul_of_nonneg_left hl1 hB0)
  have hpt_S : ‖aeval S pt‖ ≤ (B + 1) * θ := by
    have hmax : max ‖aeval t pt‖ ((1 + τ) * polyL1Norm pt) ≤ B * θ :=
      max_le hpt_t (mul_le_mul h1τ hl1 (polyL1Norm_nonneg _) hB0)
    calc ‖aeval S pt‖
        ≤ max ‖aeval t pt‖ ((1 + τ) * polyL1Norm pt) + η * polyL1Norm pt := hS_pt
      _ ≤ B * θ + 1 * θ :=
          add_le_add hmax (mul_le_mul hη1 hl1 (polyL1Norm_nonneg _) zero_le_one)
      _ = (B + 1) * θ := by ring
  rw [aeval_mul_decomp S t J P pt r_poly]
  have h2a : ‖aeval S pt ∘L J - J ∘L aeval t pt‖ ≤ η * θ :=
    hinter.trans (mul_le_mul_of_nonneg_left hl1 hη0)
  have h2b : ‖(t ^ 2) ∘L P‖ ≤ B :=
    norm_comp_le_B (t ^ 2) P B hB0 (ht_pow 2) hP_norm
  exact norm_decomp_bound (aeval S pt) (aeval t pt) J P
    (aeval S r_poly - J ∘L (t ^ 2) ∘L P) ((t ^ 2) ∘L P)
    hB0 hθ0 hη0 hpt_S hre h2a h2b

private lemma grid_aeval_mul_inter_bound (G : GridSpec p 𝕜)
    (r : Fin G.r_star) (hr : G.IsCopy r)
    (pt r_poly : 𝕜[X]) {τ θ varpi η : ℝ}
    (hτ0 : 0 ≤ τ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hθ0 : 0 ≤ θ)
    (hdeg : pt.natDegree ≤ G.b.d) (hl1 : polyL1Norm pt ≤ θ)
    (h22_norm : ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖aeval G.S q‖ ≤ max ‖aeval G.b.t q‖ ((1 + τ) * polyL1Norm q) + η * polyL1Norm q)
    (h22_inter : ∀ r : Fin G.r_star, G.IsCopy r → ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖aeval G.S q ∘L (G.Jrow r).toContinuousLinearMap -
        (G.Jrow r).toContinuousLinearMap ∘L aeval G.b.t q‖ ≤ η * polyL1Norm q)
    (hre : ‖aeval G.S r_poly -
      (G.Jrow r).toContinuousLinearMap ∘L (G.b.t ^ 2) ∘L G.Prow r‖ ≤ varpi) :
    ‖aeval G.S (pt * r_poly) -
      (G.Jrow r).toContinuousLinearMap ∘L aeval G.b.t (X ^ 2 * pt) ∘L G.Prow r‖ ≤
      θ * ((G.b.B τ + 1) * varpi + η * G.b.B τ) :=
  aeval_mul_inter_bound G.S G.b.t (G.Jrow r).toContinuousLinearMap (G.Prow r) pt r_poly
    (G.b.one_le_B hτ0) hη0 hη1 hθ0 hl1 (G.b.norm_pow_le_B τ) (G.b.one_add_le_B τ)
    (h22_norm pt hdeg) hre (h22_inter r hr pt hdeg) (G.norm_Prow_le_one r)

private lemma polyL1Norm_rp_le {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} {P : ℕ}
    (hlam : 2 ≤ lam) :
    polyL1Norm (((lam⁻¹ ^ 2 / 2 : ℝ) : 𝕜) • (X : 𝕜[X]) ^ (2 * P) +
      ((lam⁻¹ / 2 : ℝ) : 𝕜) • (X : 𝕜[X]) ^ (P + 1)) ≤ 1 / lam := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
  have hlam_inv_sq_le : lam⁻¹ ^ 2 ≤ lam⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_left hlam_inv_pos.le (inv_le_one_of_one_le₀ (by linarith))
  refine (polyL1Norm_add_le _ _).trans ?_
  rw [polyL1Norm_smul, polyL1Norm_smul, polyL1Norm_X_pow, polyL1Norm_X_pow,
    RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos (div_pos (pow_pos hlam_inv_pos 2) two_pos),
    abs_of_pos (div_pos hlam_inv_pos two_pos), mul_one, mul_one, one_div]
  linarith

private lemma polyL1Norm_rm_le {𝕜 : Type*} [RCLike 𝕜] {lam : ℝ} {P : ℕ}
    (hlam : 2 ≤ lam) :
    polyL1Norm (((lam⁻¹ ^ 2 / 2 : ℝ) : 𝕜) • (X : 𝕜[X]) ^ (2 * P) -
      ((lam⁻¹ / 2 : ℝ) : 𝕜) • (X : 𝕜[X]) ^ (P + 1)) ≤ 1 / lam := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
  have hlam_inv_sq_le : lam⁻¹ ^ 2 ≤ lam⁻¹ := by
    rw [sq]
    exact mul_le_of_le_one_left hlam_inv_pos.le (inv_le_one_of_one_le₀ (by linarith))
  refine (polyL1Norm_sub_le _ _).trans ?_
  rw [polyL1Norm_smul, polyL1Norm_smul, polyL1Norm_X_pow, polyL1Norm_X_pow,
    RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos (div_pos (pow_pos hlam_inv_pos 2) two_pos),
    abs_of_pos (div_pos hlam_inv_pos two_pos), mul_one, mul_one, one_div]
  linarith

private lemma sepGrid_d_lt (b : Block (ENNReal.ofReal p) 𝕜)
    (P : ℕ) (hP_d2 : b.d + 2 ≤ P) (ρ lam u : ℝ) (hρ : 1 < ρ) (hu_pos : 0 < u) :
    b.d < (sepGrid b P hP_d2 ρ lam u hρ hu_pos).r_star := by
  change b.d < 2 * b.d
  have := b.hd
  omega

private theorem sepGrid_props (b : Block (ENNReal.ofReal p) 𝕜)
    (P : ℕ) (hP_d2 : b.d + 2 ≤ P) {ρ lam u : ℝ} (hρ : 1 < ρ) (hu_pos : 0 < u) :
    let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
    let rm : Fin G.r_star := ⟨0, G.hr_star⟩
    let rp : Fin G.r_star := ⟨b.d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
    rm ≠ rp ∧
    G.rowKind rm = RowKind.copy 1 one_pos ∧
    G.rowKind rp = RowKind.copy (u ^ 3) (pow_pos hu_pos 3) ∧
    (∀ r : Fin G.r_star, G.IsCopy r ↔ r = rm ∨ r = rp) := by
  let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
  have hd_pos : 0 < b.d := b.hd
  let rm : Fin G.r_star := ⟨0, G.hr_star⟩
  let rp : Fin G.r_star := ⟨b.d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
  have hrm_ne_rp : rm ≠ rp := fun h => by have := congrArg Fin.val h; simp [rm, rp] at this; omega
  have hrm_copy : G.rowKind rm = RowKind.copy 1 one_pos := by simp [G, sepGrid, rm]
  have hrp_copy : G.rowKind rp = RowKind.copy (u ^ 3) (pow_pos hu_pos 3) := by
    dsimp only [G, sepGrid, rp]
    rw [dite_eq_right hd_pos.ne', dite_eq_right (lt_irrefl _), dite_eq_left rfl]
  have hcopy_iff : ∀ r : Fin G.r_star, G.IsCopy r ↔ r = rm ∨ r = rp := by
    intro r
    constructor
    · rintro ⟨s, hs, hk⟩
      by_cases h0 : r.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases hlt : r.val < b.d
        · dsimp only [G, sepGrid] at hk
          rw [dite_eq_right h0, dite_eq_left hlt] at hk; cases hk
        · by_cases heq : r.val = b.d
          · exact Or.inr (Fin.ext heq)
          · dsimp only [G, sepGrid] at hk
            rw [dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq] at hk; cases hk
    · rintro (rfl | rfl)
      · exact ⟨1, one_pos, hrm_copy⟩
      · exact ⟨u ^ 3, pow_pos hu_pos 3, hrp_copy⟩
  exact ⟨hrm_ne_rp, hrm_copy, hrp_copy, hcopy_iff⟩

private theorem sep_beta_le (b : Block (ENNReal.ofReal p) 𝕜)
    (P : ℕ) (hP_d2 : b.d + 2 ≤ P)
    {τ lam u δ ρ : ℝ} (hρ : 1 < ρ) (hu_pos : 0 < u) (hu_lt_one : u < 1)
    (hlam_pos : 0 < lam) (hρd : ρ ^ b.d = 1 + τ)
    (hu_β : (4 * (b.d : ℝ) - 1) * max ((1 + τ) * b.kappa) ((1 + τ) * (1 + lam)) * u ≤ δ)
    (hM₀_le : (1 + lam) ^ b.d * (b.kappa' + 1) ≤ u ^ 6 * ρ ^ (P - 1)) :
    (sepGrid b P hP_d2 ρ lam u hρ hu_pos).beta ≤ δ := by
  set d := b.d
  have hd_pos : 0 < d := b.hd
  set C₁ : ℝ := max ((1 + τ) * b.kappa) ((1 + τ) * (1 + lam))
  set M₀ : ℝ := (1 + lam) ^ d * (b.kappa' + 1)
  have hM₀_pos : 0 < M₀ := by have := b.kappa'_nonneg; positivity
  let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
  have hGd : G.b = b := rfl
  have hGr : G.r_star = 2 * d := rfl
  have hGl : G.l = 1 := rfl
  have hGc : G.c = P := rfl
  let rm : Fin G.r_star := ⟨0, G.hr_star⟩
  let rp : Fin G.r_star := ⟨d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
  have hγ_le_u2 : ∀ r : Fin G.r_star, u ^ 5 ≤ G.γ r := fun r => by
    change u ^ 5 ≤ if r.val < d then u ^ 2 else u ^ 5
    split_ifs
    · exact pow_le_pow_of_le_one hu_pos.le hu_lt_one.le (by omega)
    · exact le_rfl
  -- Bound ‖h_{r, 0}‖ ≤ M₀ for all r < 2d
  have hrm_copy' : G.rowKind rm = RowKind.copy 1 one_pos := by
    simp [G, sepGrid, rm]
  have hrp_copy' : G.rowKind rp = RowKind.copy (u ^ 3) (pow_pos hu_pos 3) := by
    dsimp only [G, sepGrid, rp, d]
    rw [dite_eq_right hd_pos.ne', dite_eq_right (lt_irrefl _), dite_eq_left rfl]
  have hrow0_bound : ∀ r : Fin G.r_star, ‖G.chainVec r.val ⟨0, G.c_pos⟩‖ ≤ M₀ := by
    have hgrp : ∀ (base : ℕ) (s Γ : ℝ) (cval : ℝ),
        (base = 0 ∧ s = 1 ∧ Γ = u ∧ cval = -lam ∨
         base = d ∧ s = u ^ 3 ∧ Γ = u ^ 4 ∧ cval = lam) →
        ∀ j : ℕ, (hj : j < d) →
        ‖G.chainVec (base + j) ⟨0, G.c_pos⟩‖ ≤ M₀ := by
      intro base s Γ cval hcase j hj
      have h0_le_s : 0 < s ∧ s ≤ 1 := by
        rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
        · exact ⟨one_pos, le_rfl⟩
        · exact ⟨pow_pos hu_pos 3, pow_le_one₀ hu_pos.le hu_lt_one.le⟩
      have h0_le_Γ : 0 < Γ ∧ Γ ≤ 1 := by
        rcases hcase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
        · exact ⟨hu_pos, hu_lt_one.le⟩
        · exact ⟨pow_pos hu_pos 4, pow_le_one₀ hu_pos.le hu_lt_one.le⟩
      have hcval_abs : |cval| = lam := by
        rcases hcase with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · rw [abs_neg, abs_of_pos hlam_pos]
        · rw [abs_of_pos hlam_pos]
      have hiter : ∀ k : ℕ, k < d → ∀ i : Fin G.c, i.val + k < d →
          ‖G.chainVec (base + k) i‖ ≤
            lam ^ k * (s * ‖(b.t ^ (i.val + k)) b.e‖) + Γ * ∑ m ∈ Finset.range k, lam ^ m := by
        intro k
        induction k with
        | zero =>
            intro _ i hi
            simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
              mul_zero, add_zero, Nat.add_zero]
            rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
            · have hch := G.chainVec_copy_head rm hrm_copy' (show i.val < G.b.d from hi)
              change G.chainVec 0 i = _ at hch
              rw [hch, RCLike.ofReal_one, one_smul]
              exact le_of_eq (by rw [(G.Jrow rm).norm_map, one_mul]; rfl)
            · have hch := G.chainVec_copy_head rp hrp_copy' (show i.val < G.b.d from hi)
              change G.chainVec d i = _ at hch
              rw [hch, norm_smul, RCLike.norm_ofReal, abs_of_pos (pow_pos hu_pos 3)]
              exact le_of_eq (by rw [(G.Jrow rp).norm_map]; rfl)
        | succ k ih =>
            intro hk i hi
            let rf : Fin G.r_star := ⟨base + (k + 1), by
              rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega⟩
            have hrec : G.rowKind rf =
                RowKind.recomp (d - (k + 1)) (by omega) (by have : G.b.d = d := rfl; omega)
                  ((cval : 𝕜) • X)
                  ((Polynomial.natDegree_smul_le (cval : 𝕜) (X : 𝕜[X])).trans (by simp [hGl]))
                  Γ h0_le_Γ.1 := by
              rcases hcase with ⟨hbase, hs, hΓ, hc⟩ | ⟨hbase, hs, hΓ, hc⟩
              · change (sepGrid b P hP_d2 ρ lam u hρ hu_pos).rowKind ⟨base + (k + 1), rf.isLt⟩ = _
                dsimp only [sepGrid]
                rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                simp only [hbase, hΓ, hc, d, RCLike.ofReal_neg, neg_smul, zero_add]; rfl
              · change (sepGrid b P hP_d2 ρ lam u hρ hu_pos).rowKind
                  ⟨base + (k + 1), by change base + (k + 1) < 2 * b.d; omega⟩ = _
                dsimp only [sepGrid]
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                simp [hbase, hΓ, hc, d]
                simp only [show 2 * b.d - (b.d + (k + 1)) = b.d - (k + 1) by omega]; rfl
            rw [G.chainVec_rec_head rf hrec (by omega : i.val < d - (k + 1))]
            have hsum_eq : ∑ j : Fin (G.l + 1),
                (((cval : 𝕜) • (X : 𝕜[X])).coeff j.val) •
                  G.chainVec (rf.val - 1) ⟨i.val + j.val, by have := j.isLt; have : G.c = P := rfl; omega⟩ =
                (cval : 𝕜) • G.chainVec (base + k) ⟨i.val + 1, by have : G.c = P := rfl; omega⟩ := by
              rw [Finset.sum_eq_single ⟨1, by rw [hGl]; omega⟩]
              · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one]; rfl
              · intro j _ hj
                have hj_ne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
                rw [Polynomial.coeff_smul, Polynomial.coeff_X,
                  ite_eq_right hj_ne1.symm, smul_eq_mul, mul_zero, zero_smul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_eq]
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, G.norm_phi, mul_one,
              RCLike.norm_ofReal, hcval_abs, RCLike.norm_ofReal, abs_of_pos h0_le_Γ.1]
            have hprev := ih (by omega) ⟨i.val + 1, by have : G.c = P := rfl; omega⟩ (by dsimp only; omega)
            rw [Finset.sum_range_succ']
            have hsum_mul : lam * (Γ * ∑ m ∈ Finset.range k, lam ^ m) + Γ =
                Γ * ((∑ m ∈ Finset.range k, lam ^ (m + 1)) + lam ^ 0) := by
              rw [pow_zero]
              calc lam * (Γ * ∑ m ∈ Finset.range k, lam ^ m) + Γ
                  = Γ * (lam * ∑ m ∈ Finset.range k, lam ^ m) + Γ := by ring
                _ = Γ * (∑ m ∈ Finset.range k, lam ^ (m + 1)) + Γ := by
                    rw [Finset.mul_sum]; congr 2
                    exact Finset.sum_congr rfl fun m _ => (pow_succ' lam m).symm
                _ = Γ * ((∑ m ∈ Finset.range k, lam ^ (m + 1)) + 1) := by ring
            have hmul := mul_le_mul_of_nonneg_left hprev hlam_pos.le
            rw [mul_add, ← mul_assoc, ← pow_succ'] at hmul
            have heq_idx : i.val + 1 + k = i.val + (k + 1) := by omega
            rw [heq_idx] at hmul
            linarith
      have h1 := hiter j hj ⟨0, G.c_pos⟩ (by dsimp; omega)
      have hnorm_e : ‖(b.t ^ j) b.e‖ ≤ b.kappa' :=
        Finset.single_le_sum (f := fun i : Fin b.d => ‖(b.t ^ i.val) b.e‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨j, hj⟩ : Fin b.d))
      have hlam_sum : ∑ m ∈ Finset.range j, lam ^ m ≤ (1 + lam) ^ d := by
        have h1 : ∀ k : ℕ, ∑ m ∈ Finset.range k, lam ^ m ≤ (1 + lam) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ', pow_zero, pow_succ']
            have hmul : ∑ m ∈ Finset.range k, lam ^ (m + 1) =
                lam * ∑ m ∈ Finset.range k, lam ^ m := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => pow_succ' lam m
            have h1_le : 1 ≤ (1 + lam) ^ k := one_le_pow₀ (by linarith)
            nlinarith
        exact (h1 j).trans (pow_le_pow_right₀ (by linarith) hj.le)
      have hlam_j : lam ^ j ≤ (1 + lam) ^ d :=
        (pow_le_pow_left₀ hlam_pos.le (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) hj.le)
      calc ‖G.chainVec (base + j) ⟨0, G.c_pos⟩‖
          ≤ lam ^ j * (s * ‖(b.t ^ (0 + j)) b.e‖) + Γ * ∑ m ∈ Finset.range j, lam ^ m := h1
        _ ≤ (1 + lam) ^ d * (1 * b.kappa') + 1 * (1 + lam) ^ d := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hlam_j
                (mul_le_mul h0_le_s.2 (by simpa using hnorm_e) (norm_nonneg _) zero_le_one)
                (mul_nonneg h0_le_s.1.le (norm_nonneg _)) (pow_nonneg (by linarith) _)
            · exact mul_le_mul h0_le_Γ.2 hlam_sum
                (Finset.sum_nonneg fun _ _ => pow_nonneg hlam_pos.le _) zero_le_one
        _ = M₀ := by dsimp only [M₀]; ring
    intro r
    by_cases hlt : r.val < d
    · simpa using hgrp 0 1 u (-lam) (Or.inl ⟨rfl, rfl, rfl, rfl⟩) r.val hlt
    · have := hgrp d (u ^ 3) (u ^ 4) lam (Or.inr ⟨rfl, rfl, rfl, rfl⟩) (r.val - d) (by omega)
      rwa [show d + (r.val - d) = r.val by omega] at this
  -- Estimate the boundary sum β ≤ (4d - 1) C₁ u ≤ δ
  have hβ_le : G.beta ≤ δ := by
    have h1τ : 0 ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
    have hcopy_bd : ∀ r : Fin G.r_star, G.IsCopy r → G.headBoundary r ≤ C₁ * u := by
      intro r hr
      unfold GridSpec.headBoundary
      by_cases h0 : r.val = 0
      · have : r = rm := Fin.ext h0
        subst this
        rw [hrm_copy']
        dsimp only
        have hγr : G.γ rm = u ^ 2 := by
          change (if 0 < d then u ^ 2 else u ^ 5) = u ^ 2
          exact ite_eq_left hd_pos
        rw [hγr, show G.ρ = ρ from rfl, show G.b = b from rfl, show b.d = d from rfl, hρd, div_one]
        have h1 : b.lastXiNorm * u ^ 2 * (1 + τ) ≤ (1 + τ) * b.kappa * u := by
          have hxi := b.norm_xi_last_le_kappa
          have hu2 : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu_pos.le hu_lt_one.le
          calc b.lastXiNorm * u ^ 2 * (1 + τ)
              = (1 + τ) * b.lastXiNorm * u ^ 2 := by ring
            _ ≤ (1 + τ) * b.kappa * u := mul_le_mul
                (mul_le_mul_of_nonneg_left hxi (by linarith)) hu2 (sq_nonneg u)
                (mul_nonneg (by linarith) b.kappa_pos.le)
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le)
      · by_cases heq : r.val = d
        · have : r = rp := Fin.ext heq
          subst this
          rw [hrp_copy']
          dsimp only
          have hγr : G.γ rp = u ^ 5 := by
            change (if d < d then u ^ 2 else u ^ 5) = u ^ 5
            exact ite_eq_right (lt_irrefl _)
          rw [hγr, show G.ρ = ρ from rfl, show G.b = b from rfl, show b.d = d from rfl, hρd]
          have hdiv : u ^ 5 / u ^ 3 = u ^ 2 := by field_simp [hu_pos.ne']
          have h1 : b.lastXiNorm * u ^ 5 * (1 + τ) / u ^ 3 = b.lastXiNorm * (1 + τ) * u ^ 2 := by
            calc b.lastXiNorm * u ^ 5 * (1 + τ) / u ^ 3
                = b.lastXiNorm * (1 + τ) * (u ^ 5 / u ^ 3) := by ring
              _ = b.lastXiNorm * (1 + τ) * u ^ 2 := by rw [hdiv]
          rw [h1]
          have h2 : b.lastXiNorm * (1 + τ) * u ^ 2 ≤ (1 + τ) * b.kappa * u := by
            have hxi := b.norm_xi_last_le_kappa
            have hu2 : u ^ 2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu_pos.le hu_lt_one.le
            calc b.lastXiNorm * (1 + τ) * u ^ 2
                = (1 + τ) * b.lastXiNorm * u ^ 2 := by ring
              _ ≤ (1 + τ) * b.kappa * u := mul_le_mul
                  (mul_le_mul_of_nonneg_left hxi (by linarith)) hu2 (sq_nonneg u)
                  (mul_nonneg (by linarith) b.kappa_pos.le)
          exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hu_pos.le)
        · exfalso
          rcases hr with ⟨s, hs, hk⟩
          by_cases hlt : r.val < d
          · dsimp only [G, sepGrid, d] at hk
            rw [dite_eq_right h0, dite_eq_left hlt] at hk; cases hk
          · dsimp only [G, sepGrid, d] at hk
            rw [dite_eq_right h0, dite_eq_right hlt, dite_eq_right heq] at hk; cases hk
    have hrec_bd : ∀ r : Fin G.r_star, ¬ G.IsCopy r → G.headBoundary r ≤ C₁ * u := by
      intro r hr
      have hne0 : r ≠ rm := fun h => hr ⟨1, one_pos, h ▸ hrm_copy'⟩
      have hneD : r ≠ rp := fun h => hr ⟨u ^ 3, pow_pos hu_pos 3, h ▸ hrp_copy'⟩
      have hr0 : r.val ≠ 0 := fun h => hne0 (Fin.ext h)
      have hrd : r.val ≠ d := fun h => hneD (Fin.ext h)
      unfold GridSpec.headBoundary
      by_cases hlt : r.val < d
      · have hkr : G.rowKind r = RowKind.recomp (d - r.val) (by omega) (by change d - r.val ≤ b.d; omega)
            ((-lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl])) u hu_pos := by
          dsimp only [G, sepGrid, d]
          rw [dite_eq_right hr0, dite_eq_left hlt]
        rw [hkr]; dsimp only
        have hγr : G.γ r = u ^ 2 := by
          change (if r.val < d then u ^ 2 else u ^ 5) = u ^ 2; exact ite_eq_left hlt
        have hsum_eq : ∑ j : Fin (G.l + 1), ((-lam : 𝕜) • (X : 𝕜[X])).coeff j.val •
            G.chainVec (r.val - 1) ⟨d - r.val + j.val, by have := j.isLt; omega⟩ =
            (-lam : 𝕜) • G.gapVec ⟨r.val - 1, by omega⟩ ⟨d - r.val + 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨1, by rw [hGl]; omega⟩]
          · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one]
            congr 1
            refine G.chainVec_gap ⟨r.val - 1, by omega⟩ ?_
            by_cases hprev0 : r.val - 1 = 0
            · have hrow : G.rowKind ⟨r.val - 1, by omega⟩ = G.rowKind rm := by
                congr 1; exact Fin.ext hprev0
              rw [GridSpec.headLen, hrow, hrm_copy']
              dsimp only
              rw [hGd]; change d ≤ d - r.val + 1; omega
            · have hlt_prev : r.val - 1 < d := by omega
              have hrow : G.rowKind ⟨r.val - 1, by omega⟩ =
                  RowKind.recomp (d - (r.val - 1)) (by omega) (by change d - (r.val - 1) ≤ b.d; omega)
                    ((-lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl])) u hu_pos := by
                dsimp only [G, sepGrid, d]
                rw [dite_eq_right hprev0, dite_eq_left hlt_prev]
              rw [GridSpec.headLen, hrow]; dsimp; omega
          · intro j _ hj
            have hj_ne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
            rw [Polynomial.coeff_smul, Polynomial.coeff_X,
              ite_eq_right hj_ne1.symm, smul_eq_mul, mul_zero, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_eq]
        have hγ_prev : G.γ ⟨r.val - 1, by omega⟩ = u ^ 2 := by
          change (if r.val - 1 < d then u ^ 2 else u ^ 5) = u ^ 2; exact ite_eq_left (by omega)
        have hnum : ‖G.gapVec r ⟨d - r.val, by omega⟩ -
            (-lam : 𝕜) • G.gapVec ⟨r.val - 1, by omega⟩ ⟨d - r.val + 1, by omega⟩‖ ≤
            (1 + τ) * (1 + lam) * u ^ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [G.norm_gapVec, norm_smul, G.norm_gapVec, hγr, hγ_prev,
            norm_neg, RCLike.norm_ofReal, abs_of_pos hlam_pos]
          have h1 : ρ ^ (d - r.val) ≤ 1 + τ :=
            (pow_le_pow_right₀ hρ.le (by omega : d - r.val ≤ d)).trans hρd.le
          have h2 : ρ ^ (d - r.val + 1) ≤ 1 + τ :=
            (pow_le_pow_right₀ hρ.le (by omega : d - r.val + 1 ≤ d)).trans hρd.le
          calc u ^ 2 * G.ρ ^ (d - r.val) + lam * (u ^ 2 * G.ρ ^ (d - r.val + 1))
              = u ^ 2 * ρ ^ (d - r.val) + lam * (u ^ 2 * ρ ^ (d - r.val + 1)) := by rfl
            _ ≤ u ^ 2 * (1 + τ) + lam * (u ^ 2 * (1 + τ)) := by
                have hu2 : 0 ≤ u ^ 2 := by positivity
                gcongr
            _ = (1 + τ) * (1 + lam) * u ^ 2 := by ring
        have hdiv : (1 + τ) * (1 + lam) * u ^ 2 / u = (1 + τ) * (1 + lam) * u := by
          field_simp [hu_pos.ne'];
        exact (div_le_div_of_nonneg_right hnum hu_pos.le).trans
          (hdiv.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu_pos.le))
      · have hkr : G.rowKind r = RowKind.recomp (2 * d - r.val) (by have := r.isLt; omega) (by change 2 * d - r.val ≤ b.d; omega)
            ((lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
            (u ^ 4) (pow_pos hu_pos 4) := by
          dsimp only [G, sepGrid, d]
          rw [dite_eq_right hr0, dite_eq_right hlt, dite_eq_right hrd]
        rw [hkr]; dsimp only
        have hγr : G.γ r = u ^ 5 := by
          change (if r.val < d then u ^ 2 else u ^ 5) = u ^ 5; exact ite_eq_right hlt
        have hsum_eq : ∑ j : Fin (G.l + 1), ((lam : 𝕜) • (X : 𝕜[X])).coeff j.val •
            G.chainVec (r.val - 1) ⟨2 * d - r.val + j.val, by have := j.isLt; omega⟩ =
            (lam : 𝕜) • G.gapVec ⟨r.val - 1, by omega⟩ ⟨2 * d - r.val + 1, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨1, by rw [hGl]; omega⟩]
          · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one]
            congr 1
            refine G.chainVec_gap ⟨r.val - 1, by omega⟩ ?_
            by_cases hprevD : r.val - 1 = d
            · have hrow : G.rowKind ⟨r.val - 1, by omega⟩ = G.rowKind rp := by
                congr 1; exact Fin.ext hprevD
              rw [GridSpec.headLen, hrow, hrp_copy'];
              dsimp only
              rw [hGd]; change d ≤ 2 * d - r.val + 1; omega
            · have hprev_lt : r.val - 1 < G.r_star := Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt
              have h1 : r.val - 1 ≠ 0 := Nat.ne_of_gt (by
                have : d < r.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hrd.symm
                exact Nat.lt_of_lt_of_le hd_pos (Nat.le_sub_one_of_lt this))
              have h2 : ¬ r.val - 1 < d := Nat.not_lt_of_ge (Nat.le_sub_one_of_lt
                (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hrd.symm))
              have hkr' : G.rowKind ⟨r.val - 1, hprev_lt⟩ =
                  RowKind.recomp (2 * d - (r.val - 1)) (by omega) (by change 2 * d - (r.val - 1) ≤ b.d; omega)
                    ((lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                    (u ^ 4) (pow_pos hu_pos 4) := by
                dsimp only [G, sepGrid, d]
                rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right hprevD]
              have hlen : G.headLen ⟨r.val - 1, hprev_lt⟩ = 2 * d - (r.val - 1) := by
                unfold GridSpec.headLen
                rw [hkr']
              rw [hlen]
              dsimp only; omega
          · intro j _ hj
            have hj_ne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
            rw [Polynomial.coeff_smul, Polynomial.coeff_X,
              ite_eq_right hj_ne1.symm, smul_eq_mul, mul_zero, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_eq]
        have hγ_prev : G.γ ⟨r.val - 1, by omega⟩ = u ^ 5 := by
          change (if r.val - 1 < d then u ^ 2 else u ^ 5) = u ^ 5
          exact ite_eq_right (by omega)
        have hnum : ‖G.gapVec r ⟨2 * d - r.val, by omega⟩ -
            (lam : 𝕜) • G.gapVec ⟨r.val - 1, by omega⟩ ⟨2 * d - r.val + 1, by omega⟩‖ ≤
            (1 + τ) * (1 + lam) * u ^ 5 := by
          refine (norm_sub_le _ _).trans ?_
          rw [G.norm_gapVec, norm_smul, G.norm_gapVec, hγr, hγ_prev,
            RCLike.norm_ofReal, abs_of_pos hlam_pos]
          have h1 : ρ ^ (2 * d - r.val) ≤ 1 + τ :=
            (pow_le_pow_right₀ hρ.le (by omega : 2 * d - r.val ≤ d)).trans hρd.le
          have h2 : ρ ^ (2 * d - r.val + 1) ≤ 1 + τ :=
            (pow_le_pow_right₀ hρ.le (by omega : 2 * d - r.val + 1 ≤ d)).trans hρd.le
          have hu5 : 0 ≤ u ^ 5 := (pow_pos hu_pos 5).le
          calc u ^ 5 * ρ ^ (2 * d - r.val) + lam * (u ^ 5 * ρ ^ (2 * d - r.val + 1))
              ≤ u ^ 5 * (1 + τ) + lam * (u ^ 5 * (1 + τ)) :=
                add_le_add (mul_le_mul_of_nonneg_left h1 hu5)
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hu5) hlam_pos.le)
            _ = (1 + τ) * (1 + lam) * u ^ 5 := by ring
        have hdiv : (1 + τ) * (1 + lam) * u ^ 5 / u ^ 4 = (1 + τ) * (1 + lam) * u := by
          field_simp [hu_pos.ne']
        exact (div_le_div_of_nonneg_right hnum (pow_pos hu_pos 4).le).trans
          (hdiv.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu_pos.le))
    have hend_bd : ∀ r : Fin G.r_star,
        G.endBoundary r ≤ if r.val + 1 < G.r_star then C₁ * u else 0 := by
      intro r
      unfold GridSpec.endBoundary
      split_ifs with hlt
      · have h1 := hrow0_bound ⟨r.val + 1, hlt⟩
        have h2 : u ^ 5 * ρ ^ (P - 1) ≤ G.γ r * ρ ^ (P - 1) :=
          mul_le_mul_of_nonneg_right (hγ_le_u2 r) (pow_pos (lt_trans zero_lt_one hρ) _).le
        have h3 : M₀ / (u ^ 5 * ρ ^ (P - 1)) ≤ u := by
          rw [div_le_iff₀ (mul_pos (pow_pos hu_pos 5) (pow_pos (lt_trans zero_lt_one hρ) _))]
          calc M₀ ≤ u ^ 6 * ρ ^ (P - 1) := hM₀_le
            _ = u * (u ^ 5 * ρ ^ (P - 1)) := by ring
        have h1_le_C₁ : 1 ≤ C₁ :=
          le_trans (one_le_mul_of_one_le_of_one_le
            (by rw [← hρd]; exact one_le_pow₀ hρ.le)
            (by linarith) :
            (1 : ℝ) ≤ (1 + τ) * (1 + lam)) (le_max_right _ _)
        calc ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖ / (G.γ r * ρ ^ (P - 1))
            ≤ M₀ / (u ^ 5 * ρ ^ (P - 1)) :=
              (div_le_div_of_nonneg_right h1
                  (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)).le).trans
                (div_le_div_of_nonneg_left hM₀_pos.le
                  (mul_pos (pow_pos hu_pos 5) (pow_pos (lt_trans zero_lt_one hρ) _)) h2)
          _ ≤ u := h3
          _ ≤ C₁ * u := le_mul_of_one_le_left hu_pos.le h1_le_C₁
      · exact le_rfl
    have hhead_sum : ∑ r : Fin G.r_star, G.headBoundary r ≤ (2 * (d : ℝ)) * (C₁ * u) := by
      calc ∑ r : Fin G.r_star, G.headBoundary r
          ≤ ∑ _r : Fin G.r_star, (C₁ * u) := Finset.sum_le_sum fun r _ => by
              by_cases hc : G.IsCopy r
              · exact hcopy_bd r hc
              · exact hrec_bd r hc
        _ = (2 * (d : ℝ)) * (C₁ * u) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hGr, nsmul_eq_mul]
            push_cast; ring
    have hend_sum : ∑ r : Fin G.r_star, G.endBoundary r ≤ (2 * (d : ℝ) - 1) * (C₁ * u) := by
      have hcard : (Finset.univ.filter (fun r : Fin G.r_star => r.val + 1 < G.r_star)).card = 2 * d - 1 := by
        rw [← Finset.card_range (2 * d - 1)]
        exact Finset.card_bij (fun r _ => r.val)
          (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun _ _ _ _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, by rw [Finset.mem_range] at hk; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [Finset.mem_range] at hk; omega⟩, rfl⟩)
      calc ∑ r : Fin G.r_star, G.endBoundary r
          ≤ ∑ r : Fin G.r_star, if r.val + 1 < G.r_star then C₁ * u else 0 :=
            Finset.sum_le_sum fun r _ => hend_bd r
        _ = (2 * d - 1 : ℕ) * (C₁ * u) := by
            rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
        _ = (2 * (d : ℝ) - 1) * (C₁ * u) := by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
    rw [GridSpec.beta]
    linarith [hu_β]
  exact hβ_le

set_option maxHeartbeats 800000 in
private theorem sep_long_power (b : Block (ENNReal.ofReal p) 𝕜)
    (P : ℕ) (hP_d2 : b.d + 2 ≤ P)
    {τ lam u ρ : ℝ} (hρ : 1 < ρ) (hu_pos : 0 < u) (hu_lt_one : u < 1)
    (hlam_pos : 0 < lam) (hτ1 : τ ≤ 1) (hρd : ρ ^ b.d = 1 + τ)
    (hu_C₂ : (2 * b.kappa * (3 + b.kappa') +
      2 * (b.d : ℝ) ^ 2 * ((1 + τ) * (1 + lam) + b.kappa')) * u ≤ 1) :
    let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
    let rm : Fin G.r_star := ⟨0, G.hr_star⟩
    let rp : Fin G.r_star := ⟨b.d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
    ‖G.S ^ P - (lam : 𝕜) •
      ((G.Jrow rp).toContinuousLinearMap ∘L b.t ∘L G.Prow rp -
       (G.Jrow rm).toContinuousLinearMap ∘L b.t ∘L G.Prow rm)‖ ≤ 2 := by
  set d := b.d
  have hd_pos : 0 < d := b.hd
  set C₂ : ℝ := 2 * b.kappa * (3 + b.kappa') + 2 * (d : ℝ) ^ 2 * ((1 + τ) * (1 + lam) + b.kappa')
  let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
  have hGc : G.c = P := rfl
  have hGr : G.r_star = 2 * d := rfl
  have hGl : G.l = 1 := rfl
  let rm : Fin G.r_star := ⟨0, G.hr_star⟩
  let rp : Fin G.r_star := ⟨d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
  obtain ⟨hrm_ne_rp, hrm_copy, hrp_copy, _⟩ := sepGrid_props b P hP_d2 hρ hu_pos
  let Jm : b.K →ₗᵢ[𝕜] G.E := G.Jrow rm
  let Jp : b.K →ₗᵢ[𝕜] G.E := G.Jrow rp
  let Pm : G.E →L[𝕜] b.K := G.Prow rm
  let Pp : G.E →L[𝕜] b.K := G.Prow rp
  let Z : G.E →L[𝕜] G.E :=
    Jp.toContinuousLinearMap ∘L b.t ∘L Pp - Jm.toContinuousLinearMap ∘L b.t ∘L Pm
  -- Y φ_{r,i} = φ_{r+1,i} for (j < d-1, i ≥ d-j) or (1 ≤ j < d-1, i < d-j-1),
  -- Y φ_{d-1,i} = u^3 φ_{d,i} for i ≥ d,
  -- Y φ_{r,i} = 0 otherwise.
  let Y_lin : G.E →ₗ[𝕜] G.E :=
    { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun idx =>
        if h0 : idx.1.val = 0 then 0
        else if hlt1 : idx.1.val < d then
          if d - (idx.1.val - 1) ≤ idx.2.val ∨
             (1 ≤ idx.1.val - 1 ∧ idx.2.val + 1 < d - (idx.1.val - 1)) then
            x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)
          else 0
        else if heq : idx.1.val = d then
          if d ≤ idx.2.val then ((u ^ 3 : ℝ) : 𝕜) * x.ofLp (⟨d - 1, by omega⟩, idx.2) else 0
        else
          if 2 * d - (idx.1.val - 1) ≤ idx.2.val ∨
             (d + 1 ≤ idx.1.val - 1 ∧ idx.2.val + 1 < 2 * d - (idx.1.val - 1)) then
            x.ofLp (⟨idx.1.val - 1, by omega⟩, idx.2)
          else 0
      map_add' := fun x y => by
        ext idx
        conv_rhs => rw [PiLp.add_apply]
        dsimp only
        by_cases h0 : idx.1.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, dite_eq_left h0, add_zero]
        · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h0]
          by_cases h1 : idx.1.val < d
          · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left h1]
            split_ifs <;> first | exact (add_zero 0).symm | rfl
          · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right h1]
            by_cases h2 : idx.1.val = d
            · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left h2]
              split_ifs <;> first | exact mul_add _ _ _ | exact (add_zero 0).symm
            · rw [dite_eq_right h2, dite_eq_right h2, dite_eq_right h2]
              split_ifs <;> first | exact (add_zero 0).symm | rfl
      map_smul' := fun a x => by
        ext idx
        rw [RingHom.id_apply]
        conv_rhs => rw [PiLp.smul_apply, smul_eq_mul]
        dsimp only
        by_cases h0 : idx.1.val = 0
        · rw [dite_eq_left h0, dite_eq_left h0, mul_zero]
        · rw [dite_eq_right h0, dite_eq_right h0]
          by_cases h1 : idx.1.val < d
          · rw [dite_eq_left h1, dite_eq_left h1]
            split_ifs <;> first | exact (mul_zero a).symm | rfl
          · rw [dite_eq_right h1, dite_eq_right h1]
            by_cases h2 : idx.1.val = d
            · rw [dite_eq_left h2, dite_eq_left h2]
              split_ifs <;> first | exact mul_left_comm _ _ _ | exact (mul_zero a).symm
            · rw [dite_eq_right h2, dite_eq_right h2]
              split_ifs <;> first | exact (mul_zero a).symm | rfl }
  let Y : G.E →L[𝕜] G.E := Y_lin.toContinuousLinearMap
  have hY_norm : ‖Y‖ ≤ 1 := by
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by
      rw [GridSpec.ofReal_p_toReal]; exact GridSpec.p_pos
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      ?_ (one_div_nonneg.mpr hp_pos.le)
    let f : Fin G.r_star × Fin G.c → Fin G.r_star × Fin G.c := fun idx =>
      if h : 0 < idx.1.val then (⟨idx.1.val - 1, by omega⟩, idx.2) else idx
    have hinj : Set.InjOn f {idx : Fin G.r_star × Fin G.c | 0 < idx.1.val} := by
      rintro ⟨r₁, i₁⟩ h1 ⟨r₂, i₂⟩ h2 heq
      simp only [Set.mem_ofPred_eq] at h1 h2
      simp only [f, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq, Fin.ext_iff] at heq
      have h1' : 0 < r₁.val := h1
      have h2' : 0 < r₂.val := h2
      have hreq : r₁.val - 1 = r₂.val - 1 := heq.1
      have hrr : r₁.val = r₂.val := by
        rw [← Nat.sub_add_cancel h1', hreq, Nat.sub_add_cancel h2']
      exact Prod.ext (Fin.ext hrr) (Fin.ext heq.2)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val)]
    have hz0 : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => ¬ 0 < idx.1.val),
        ‖(Y x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal = 0 :=
      Finset.sum_eq_zero fun idx hidx => by
        have h0 : idx.1.val = 0 := by have := (Finset.mem_filter.mp hidx).2; omega
        change ‖(if h : idx.1.val = 0 then (0 : 𝕜) else _)‖ ^ _ = 0
        rw [dite_eq_left h0, norm_zero, Real.zero_rpow hp_pos.ne']
    rw [hz0, add_zero]
    have hterm_le : ∀ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val),
        ‖(Y x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
          ‖x.ofLp (f idx)‖ ^ (ENNReal.ofReal p).toReal := by
      intro idx hidx
      have hpos : 0 < idx.1.val := (Finset.mem_filter.mp hidx).2
      have hfx : f idx = (⟨idx.1.val - 1, by omega⟩, idx.2) := dite_eq_left hpos
      rw [hfx]
      change ‖(if h0 : idx.1.val = 0 then _ else _)‖ ^ _ ≤ _
      rw [dite_eq_right hpos.ne']
      by_cases hlt1 : idx.1.val < d
      · rw [dite_eq_left hlt1]
        split_ifs
        · exact le_rfl
        · rw [norm_zero, Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (norm_nonneg _) _
      · rw [dite_eq_right hlt1]
        by_cases heq : idx.1.val = d
        · rw [dite_eq_left heq]
          split_ifs
          · rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (pow_pos hu_pos 3)]
            have heq_r : (⟨idx.1.val - 1, by omega⟩ : Fin G.r_star) = ⟨d - 1, by omega⟩ :=
              Fin.ext (by dsimp only; rw [heq])
            rw [heq_r]
            have hle : u ^ 3 * ‖x.ofLp (⟨d - 1, by omega⟩, idx.2)‖ ≤
                ‖x.ofLp (⟨d - 1, by omega⟩, idx.2)‖ :=
              mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hu_pos.le hu_lt_one.le)
            exact Real.rpow_le_rpow (mul_nonneg (pow_pos hu_pos 3).le (norm_nonneg _)) hle hp_pos.le
          · rw [norm_zero, Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (norm_nonneg _) _
        · rw [dite_eq_right heq]
          split_ifs
          · exact le_rfl
          · rw [norm_zero, Real.zero_rpow hp_pos.ne']; exact Real.rpow_nonneg (norm_nonneg _) _
    calc ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val),
            ‖(Y x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal
        ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val),
            ‖x.ofLp (f idx)‖ ^ (ENNReal.ofReal p).toReal := Finset.sum_le_sum hterm_le
      _ = ∑ idx' ∈ (Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val)).image f,
            ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal := by
            symm
            exact Finset.sum_image (s := Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => 0 < idx.1.val))
              (f := fun idx' => ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal)
              fun a ha b hb h =>
                hinj (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h
      _ ≤ ∑ idx' : Fin G.r_star × Fin G.c, ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
  have hX_norm : ‖G.S ^ P - (lam : 𝕜) • Z - Y‖ ≤ C₂ * u := by
    set Xop : G.E →L[𝕜] G.E := G.S ^ P - (lam : 𝕜) • Z - Y
    have hγ_lt : ∀ r : Fin G.r_star, r.val < d → G.γ r = u ^ 2 :=
      fun r h => by change (if r.val < d then u ^ 2 else u ^ 5) = u ^ 2; exact ite_eq_left h
    have hγ_ge : ∀ r : Fin G.r_star, ¬ r.val < d → G.γ r = u ^ 5 :=
      fun r h => by change (if r.val < d then u ^ 2 else u ^ 5) = u ^ 5; exact ite_eq_right h
    have hY_off : ∀ (r : Fin G.r_star) (i : Fin G.c) (r' : Fin G.r_star) (k : Fin G.c),
        (∀ h : 0 < r'.val, (⟨r'.val - 1, by omega⟩ : Fin G.r_star) ≠ r) →
        (Y (G.phi r i)).ofLp (r', k) = 0 := by
      intro r i r' k hne_prev
      have hphi_zero : ∀ (r₀ : Fin G.r_star), r₀ ≠ r → (G.phi r i).ofLp (r₀, k) = 0 :=
        fun r₀ hne => by rw [G.phi_apply, ite_eq_right (fun hc => hne hc.1)]
      dsimp only [Y, Y_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h0 : r'.val = 0
      · rw [dite_eq_left h0]
      · rw [dite_eq_right h0]
        have hpos : 0 < r'.val := Nat.pos_of_ne_zero h0
        by_cases hlt1 : r'.val < d
        · rw [dite_eq_left hlt1]
          split_ifs
          · exact hphi_zero _ (hne_prev hpos)
          · rfl
        · rw [dite_eq_right hlt1]
          by_cases heq : r'.val = d
          · rw [dite_eq_left heq]
            split_ifs
            · have heq_dm1 : (⟨d - 1, by omega⟩ : Fin G.r_star) = ⟨r'.val - 1, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [heq_dm1, hphi_zero _ (hne_prev hpos), mul_zero]
            · rfl
          · rw [dite_eq_right heq]
            split_ifs
            · exact hphi_zero _ (hne_prev hpos)
            · rfl
    have hY_phi : ∀ (r : Fin G.r_star) (i : Fin G.c),
        Y (G.phi r i) =
          if h : r.val + 1 < G.r_star then
            let j := if r.val < d then r.val else r.val - d
            if j < d - 1 ∧ d - j ≤ i.val then G.phi ⟨r.val + 1, h⟩ i
            else if 1 ≤ j ∧ j < d - 1 ∧ i.val + 1 < d - j then G.phi ⟨r.val + 1, h⟩ i
            else if r.val = d - 1 ∧ d ≤ i.val then ((u ^ 3 : ℝ) : 𝕜) • G.phi ⟨r.val + 1, h⟩ i
            else 0
          else 0 := by
      intro r i
      ext ⟨r', k⟩
      by_cases hlt : r.val + 1 < G.r_star
      · rw [dite_eq_left hlt]
        by_cases hr' : r'.val = r.val + 1
        · have hr'_pos : 0 < r'.val := by omega
          have hprev_eq : (⟨r'.val - 1, by omega⟩ : Fin G.r_star) = r := Fin.ext (by dsimp only; omega)
          have hr'_eq : r' = ⟨r.val + 1, hlt⟩ := Fin.ext hr'
          have hphi_k : (G.phi r i).ofLp (r, k) = if k = i then (1 : 𝕜) else 0 := by
            rw [G.phi_apply]
            by_cases hki : k = i
            · rw [ite_eq_left ⟨rfl, hki⟩, ite_eq_left hki]
            · rw [ite_eq_right (fun hc => hki hc.2), ite_eq_right hki]
          have hphi_rk : (G.phi ⟨r.val + 1, hlt⟩ i).ofLp (r', k) = if k = i then (1 : 𝕜) else 0 := by
            rw [G.phi_apply]
            by_cases hki : k = i
            · rw [ite_eq_left ⟨hr'_eq, hki⟩, ite_eq_left hki]
            · rw [ite_eq_right (fun hc => hki hc.2), ite_eq_right hki]
          dsimp only [Y, Y_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
          rw [dite_eq_right hr'_pos.ne']
          by_cases hr_grp : r.val < d
          · by_cases hr_last : r.val = d - 1
            · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              have hcond1 : ¬ ((if r.val < d then r.val else r.val - d) < d - 1 ∧
                  d - (if r.val < d then r.val else r.val - d) ≤ i.val) := by
                rw [ite_eq_left hr_grp]; omega
              have hcond2 : ¬ (1 ≤ (if r.val < d then r.val else r.val - d) ∧
                  (if r.val < d then r.val else r.val - d) < d - 1 ∧
                  i.val + 1 < d - (if r.val < d then r.val else r.val - d)) := by
                rw [ite_eq_left hr_grp]; omega
              conv_rhs => rw [ite_eq_right hcond1, ite_eq_right hcond2]
              have hdm1_eq : (⟨d - 1, by omega⟩ : Fin G.r_star) = r := Fin.ext (by dsimp only; omega)
              rw [hdm1_eq, hphi_k]
              by_cases hi : d ≤ i.val
              · conv_rhs => rw [ite_eq_left ⟨hr_last, hi⟩, PiLp.smul_apply, smul_eq_mul, hphi_rk]
                by_cases hki : k = i
                · rw [ite_eq_left (by rw [hki]; exact hi), ite_eq_left hki, mul_one]
                · rw [ite_eq_right hki, mul_zero]; split_ifs <;> rfl
              · conv_rhs => rw [ite_eq_right (fun hc => hi hc.2)]
                rw [show (0 : G.E).ofLp (r', k) = 0 from rfl]
                by_cases hki : k = i
                · rw [ite_eq_right (by rw [hki]; exact hi)]
                · rw [ite_eq_right hki]; split_ifs <;> simp
            · rw [dite_eq_left (by omega), hprev_eq, hphi_k]
              rw [ite_eq_left hr_grp]
              have hcond_eq : (d - (r'.val - 1) ≤ k.val ∨
                  (1 ≤ r'.val - 1 ∧ k.val + 1 < d - (r'.val - 1))) ↔
                  (d - r.val ≤ k.val ∨ (1 ≤ r.val ∧ k.val + 1 < d - r.val)) := by
                have : r'.val - 1 = r.val := by omega
                rw [this]
              by_cases h1 : d - r.val ≤ i.val
              · conv_rhs => rw [ite_eq_left ⟨by omega, h1⟩, hphi_rk]
                by_cases hki : k = i
                · rw [ite_eq_left (hcond_eq.mpr (Or.inl (by rw [hki]; exact h1))), ite_eq_left hki]
                · rw [ite_eq_right hki]; split_ifs <;> rfl
              · by_cases h2 : 1 ≤ r.val ∧ i.val + 1 < d - r.val
                · conv_rhs => rw [ite_eq_right (fun hc => h1 hc.2), ite_eq_left ⟨h2.1, by omega, h2.2⟩, hphi_rk]
                  by_cases hki : k = i
                  · rw [ite_eq_left (hcond_eq.mpr (Or.inr (by rw [hki]; exact h2))), ite_eq_left hki]
                  · rw [ite_eq_right hki]; split_ifs <;> rfl
                · conv_rhs => rw [ite_eq_right (fun hc => h1 hc.2), ite_eq_right (fun hc => h2 ⟨hc.1, hc.2.2⟩),
                    ite_eq_right (fun hc => hr_last hc.1)]
                  rw [show (0 : G.E).ofLp (r', k) = 0 from rfl]
                  by_cases hki : k = i
                  · rw [ite_eq_right (by rw [hcond_eq, hki]; rintro (ha | hb); exact h1 ha; exact h2 hb)]
                  · rw [ite_eq_right hki]; split_ifs <;> rfl
          · have hr_d : d ≤ r.val := not_lt.mp hr_grp
            rw [dite_eq_right (by omega), dite_eq_right (by omega),
              hprev_eq, hphi_k]
            rw [ite_eq_right hr_grp]
            have hcond_eq : (2 * d - (r'.val - 1) ≤ k.val ∨
                (d + 1 ≤ r'.val - 1 ∧ k.val + 1 < 2 * d - (r'.val - 1))) ↔
                (d - (r.val - d) ≤ k.val ∨ (1 ≤ r.val - d ∧ k.val + 1 < d - (r.val - d))) := by
              have hsub : r'.val - 1 = r.val := by omega
              have h2d : 2 * d - r.val = d - (r.val - d) := by omega
              rw [hsub, h2d]; omega
            by_cases h1 : d - (r.val - d) ≤ i.val
            · conv_rhs => rw [ite_eq_left ⟨by omega, h1⟩, hphi_rk]
              by_cases hki : k = i
              · rw [ite_eq_left (hcond_eq.mpr (Or.inl (by rw [hki]; exact h1))), ite_eq_left hki]
              · rw [ite_eq_right hki]; split_ifs <;> rfl
            · by_cases h2 : 1 ≤ r.val - d ∧ i.val + 1 < d - (r.val - d)
              · conv_rhs => rw [ite_eq_right (fun hc => h1 hc.2), ite_eq_left ⟨h2.1, by omega, h2.2⟩, hphi_rk]
                by_cases hki : k = i
                · rw [ite_eq_left (hcond_eq.mpr (Or.inr (by rw [hki]; exact h2))), ite_eq_left hki]
                · rw [ite_eq_right hki]; split_ifs <;> rfl
              · conv_rhs => rw [ite_eq_right (fun hc => h1 hc.2), ite_eq_right (fun hc => h2 ⟨hc.1, hc.2.2⟩),
                  ite_eq_right (fun hc => by omega)]
                rw [show (0 : G.E).ofLp (r', k) = 0 from rfl]
                by_cases hki : k = i
                · rw [ite_eq_right (by rw [hcond_eq, hki]; rintro (ha | hb); exact h1 ha; exact h2 hb)]
                · rw [ite_eq_right hki]; split_ifs <;> rfl
        · have hne_r : r' ≠ ⟨r.val + 1, hlt⟩ := fun h => hr' (congrArg Fin.val h)
          have hne_prev : ∀ h : 0 < r'.val, (⟨r'.val - 1, by omega⟩ : Fin G.r_star) ≠ r :=
            fun h heq => hr' (by have := congrArg Fin.val heq; dsimp only at this; omega)
          rw [hY_off r i r' k hne_prev]
          dsimp only
          have hphi0 : (G.phi ⟨r.val + 1, hlt⟩ i).ofLp (r', k) = 0 := by
            rw [G.phi_apply, ite_eq_right (fun hc => hne_r hc.1)]
          by_cases hc1 : (if r.val < d then r.val else r.val - d) < d - 1 ∧
              d - (if r.val < d then r.val else r.val - d) ≤ i.val
          · rw [ite_eq_left hc1, hphi0]
          · rw [ite_eq_right hc1]
            by_cases hc2 : 1 ≤ (if r.val < d then r.val else r.val - d) ∧
                (if r.val < d then r.val else r.val - d) < d - 1 ∧
                i.val + 1 < d - (if r.val < d then r.val else r.val - d)
            · rw [ite_eq_left hc2, hphi0]
            · rw [ite_eq_right hc2]
              by_cases hc3 : r.val = d - 1 ∧ d ≤ i.val
              · rw [ite_eq_left hc3, PiLp.smul_apply, smul_eq_mul, hphi0, mul_zero]
              · rw [ite_eq_right hc3]; rfl
      · rw [dite_eq_right hlt]
        have hne_prev : ∀ h : 0 < r'.val, (⟨r'.val - 1, by omega⟩ : Fin G.r_star) ≠ r :=
          fun h heq => hlt (by have := congrArg Fin.val heq; dsimp only at this; omega)
        exact hY_off r i r' k hne_prev
    -- Step 3a: bound X on copy heads (eq (3.2)): ‖X ∘ J_±‖ ≤ κ (3 + κ') u
    have hX_copy : ∀ (r : Fin G.r_star) (s cval : ℝ),
        ((r = rm ∧ s = 1 ∧ cval = -lam) ∨ (r = rp ∧ s = u ^ 3 ∧ cval = lam)) →
        ‖Xop ∘L (G.Jrow r).toContinuousLinearMap‖ ≤ b.kappa * (3 + b.kappa') * u := by
      intro r s cval hcase
      have hbasis : ∀ i : Fin d,
          ‖(Xop ∘L (G.Jrow r).toContinuousLinearMap) ((b.t ^ i.val) b.e)‖ ≤ (3 + b.kappa') * u := by
        intro i
        have hY_zero : Y (G.Jrow r ((b.t ^ i.val) b.e)) = 0 := by
          ext ⟨r', k⟩
          have hJ0 : ∀ (r₀ : Fin G.r_star), (r₀ ≠ r ∨ ¬ k.val < d) →
              (G.Jrow r ((b.t ^ i.val) b.e)).ofLp (r₀, k) = 0 := by
            intro r₀ hne
            change (if h : r₀ = r ∧ k.val < G.b.d then _ else (0 : 𝕜)) = 0
            exact dite_eq_right fun hc => hne.elim (fun h1 => h1 hc.1) (fun h2 => h2 hc.2)
          dsimp only [Y, Y_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
          rw [WithLp.ofLp_zero, Pi.zero_apply]
          by_cases h0 : r'.val = 0
          · rw [dite_eq_left h0]
          · rw [dite_eq_right h0]
            by_cases h1 : r'.val < d
            · rw [dite_eq_left h1]
              by_cases h2 : d - (r'.val - 1) ≤ k.val ∨
                  (1 ≤ r'.val - 1 ∧ k.val + 1 < d - (r'.val - 1))
              · rw [ite_eq_left h2]
                refine hJ0 _ ?_
                rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                · by_cases h2' : r'.val = 1
                  · rcases h2 with h2a | ⟨h2b, _⟩
                    · exact Or.inr (by omega)
                    · omega
                  · exact Or.inl (fun heq => by have := congrArg Fin.val heq; dsimp [rm] at this; omega)
                · exact Or.inl (fun heq => by have := congrArg Fin.val heq; dsimp [rp] at this; omega)
              · rw [ite_eq_right h2]
            · rw [dite_eq_right h1]
              by_cases h3 : r'.val = d
              · rw [dite_eq_left h3]
                by_cases h4 : d ≤ k.val
                · rw [ite_eq_left h4, hJ0 _ (Or.inr (by omega)), mul_zero]
                · rw [ite_eq_right h4]
              · rw [dite_eq_right h3]
                by_cases h5 : 2 * d - (r'.val - 1) ≤ k.val ∨
                    (d + 1 ≤ r'.val - 1 ∧ k.val + 1 < 2 * d - (r'.val - 1))
                · rw [ite_eq_left h5]
                  refine hJ0 _ ?_
                  rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
                  · exact Or.inl (fun heq => by have := congrArg Fin.val heq; dsimp [rm] at this; omega)
                  · by_cases h5' : r'.val = d + 1
                    · rcases h5 with h5a | ⟨h5b, _⟩
                      · exact Or.inr (by omega)
                      · omega
                    · exact Or.inl (fun heq => by have := congrArg Fin.val heq; dsimp [rp] at this; omega)
                · rw [ite_eq_right h5]
        have hZ_val : (lam : 𝕜) • Z (G.Jrow r ((b.t ^ i.val) b.e)) =
            (cval : 𝕜) • G.Jrow r (b.t ((b.t ^ i.val) b.e)) := by
          rcases hcase with ⟨rfl, _, hc_eq⟩ | ⟨rfl, _, hc_eq⟩
          · rw [hc_eq]
            change (lam : 𝕜) • (G.Jrow rp (b.t (G.Prow rp (G.Jrow rm ((b.t ^ i.val) b.e)))) -
              G.Jrow rm (b.t (G.Prow rm (G.Jrow rm ((b.t ^ i.val) b.e))))) = _
            rw [show (G.Prow rp) ((G.Jrow rm) ((b.t ^ i.val) b.e)) = (0 : b.K) from
                G.Prow_Jrow_of_ne hrm_ne_rp.symm _,
              show (G.Prow rm) ((G.Jrow rm) ((b.t ^ i.val) b.e)) = (b.t ^ i.val) b.e from
                G.Prow_Jrow_self rm _,
              map_zero]
            change (lam : 𝕜) • (G.Jrow rp (0 : G.b.K) - _) = _
            rw [(G.Jrow rp).map_zero, zero_sub, smul_neg, RCLike.ofReal_neg, neg_smul]
          · rw [hc_eq]
            change (lam : 𝕜) • (G.Jrow rp (b.t (G.Prow rp (G.Jrow rp ((b.t ^ i.val) b.e)))) -
              G.Jrow rm (b.t (G.Prow rm (G.Jrow rp ((b.t ^ i.val) b.e))))) = _
            rw [show (G.Prow rp) ((G.Jrow rp) ((b.t ^ i.val) b.e)) = (b.t ^ i.val) b.e from
                G.Prow_Jrow_self rp _,
              show (G.Prow rm) ((G.Jrow rp) ((b.t ^ i.val) b.e)) = (0 : b.K) from
                G.Prow_Jrow_of_ne hrm_ne_rp _,
              map_zero]
            change (lam : 𝕜) • (_ - G.Jrow rm (0 : G.b.K)) = _
            rw [(G.Jrow rm).map_zero, sub_zero]
        have hSP_val : (G.S ^ P) (G.Jrow r ((b.t ^ i.val) b.e)) =
            ((s⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) ⟨i.val, by omega⟩ := by
          rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · exact G.S_pow_c_Jrow_copy rm hrm_copy i
          · exact G.S_pow_c_Jrow_copy rp hrp_copy i
        change ‖(G.S ^ P) (G.Jrow r ((b.t ^ i.val) b.e)) -
          (lam : 𝕜) • Z (G.Jrow r ((b.t ^ i.val) b.e)) -
          Y (G.Jrow r ((b.t ^ i.val) b.e))‖ ≤ _
        rw [hSP_val, hZ_val, hY_zero, sub_zero]
        have hΓ_over_s : (if r = rm then u else u ^ 4) / s = u := by
          rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rw [ite_eq_left rfl, div_one]
          · rw [ite_eq_right hrm_ne_rp.symm]; field_simp [hu_pos.ne']
        have hγ_over_s : G.γ r / s = u ^ 2 := by
          rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · change (if (0 : ℕ) < d then u ^ 2 else u ^ 5) / 1 = u ^ 2
            rw [ite_eq_left hd_pos, div_one]
          · change (if d < b.d then u ^ 2 else u ^ 5) / u ^ 3 = u ^ 2
            rw [ite_eq_right (lt_irrefl d)]; field_simp [hu_pos.ne']
        have hs_pos : 0 < s := by
          rcases hcase with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
          · exact one_pos
          · exact pow_pos hu_pos 3
        have hJ_zero : ∀ x : b.K, x = 0 → (G.Jrow r) x = 0 := fun x hx => by
          rw [hx]; exact (G.Jrow r).map_zero
        by_cases hd1 : d = 1
        · have hi0 : i.val = 0 := by omega
          have ht0 : b.t ((b.t ^ i.val) b.e) = 0 := by
            change (b.t * b.t ^ i.val) b.e = 0
            rw [← pow_succ', hi0, zero_add, show 1 = b.d by exact hd1.symm, b.pow_zero]; rfl
          rw [hJ_zero _ ht0, smul_zero, sub_zero]
          rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · simp only [rm, inv_one, RCLike.ofReal_one, one_smul, zero_add]
            have hch : G.chainVec 1 ⟨i.val, by omega⟩ = G.chainVec d ⟨i.val, by omega⟩ :=
              congrArg (fun k => G.chainVec k ⟨i.val, by omega⟩) hd1.symm
            rw [hch, G.chainVec_copy_head rp hrp_copy i.isLt,
              norm_smul, (G.Jrow rp).norm_map, RCLike.norm_ofReal,
              abs_of_pos (pow_pos hu_pos 3)]
            have he_le : ‖(b.t ^ i.val) b.e‖ ≤ b.kappa' :=
              Finset.single_le_sum (f := fun k : Fin b.d => ‖(b.t ^ k.val) b.e‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
            have hu3 : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
            change u ^ 3 * ‖(b.t ^ i.val) b.e‖ ≤ (3 + b.kappa') * u
            calc u ^ 3 * ‖(b.t ^ i.val) b.e‖
                ≤ u ^ 3 * b.kappa' := mul_le_mul_of_nonneg_left he_le (pow_nonneg hu_pos.le 3)
              _ ≤ u * b.kappa' := mul_le_mul_of_nonneg_right hu3 b.kappa'_nonneg
              _ ≤ (3 + b.kappa') * u := by linarith
          · rw [G.chainVec_of_ge (by simp [rp, hGr]; omega), smul_zero, norm_zero]
            nlinarith [b.kappa'_nonneg]
        · have hrecomp_congr : ∀ {n₁ n₂ : ℕ} {h1a : 0 < n₁} {h1b : n₁ ≤ b.d}
              {h2a : 0 < n₂} {h2b : n₂ ≤ b.d} {q₁ q₂ : 𝕜[X]} {hq₁ : q₁.natDegree ≤ G.l}
              {hq₂ : q₂.natDegree ≤ G.l} {Γ₁ Γ₂ : ℝ} {hΓ₁ : 0 < Γ₁} {hΓ₂ : 0 < Γ₂},
              n₁ = n₂ → q₁ = q₂ → Γ₁ = Γ₂ →
              RowKind.recomp n₁ h1a h1b q₁ hq₁ Γ₁ hΓ₁ =
                RowKind.recomp n₂ h2a h2b q₂ hq₂ Γ₂ hΓ₂ := by
            intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hq hΓ
            subst hn; subst hq; subst hΓ; rfl
          have hrec1 : G.rowKind ⟨r.val + 1, by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> dsimp [rm, rp] <;> omega⟩ =
              RowKind.recomp (d - 1) (by omega) (by change d - 1 ≤ b.d; omega)
                ((cval : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                (if r = rm then u else u ^ 4) (by split_ifs <;> positivity) := by
            rcases hcase with ⟨rfl, _, hc_eq⟩ | ⟨rfl, _, hc_eq⟩
            · have h_lhs : G.rowKind ⟨rm.val + 1, by dsimp [rm]; omega⟩ =
                  RowKind.recomp (d - 1) (by omega) (by change d - 1 ≤ b.d; omega)
                    ((-lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                    u hu_pos := by
                dsimp only [G, sepGrid, d, rm]
                rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              exact h_lhs.trans (hrecomp_congr rfl (by rw [hc_eq, RCLike.ofReal_neg]) (ite_eq_left rfl).symm)
            · have h_lhs : G.rowKind ⟨rp.val + 1, by dsimp [rp]; omega⟩ =
                  RowKind.recomp (d - 1) (by omega) (by change d - 1 ≤ b.d; omega)
                    ((lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                    (u ^ 4) (pow_pos hu_pos 4) := by
                dsimp only [G, sepGrid, d, rp]
                rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                exact hrecomp_congr (by omega) rfl rfl
              exact h_lhs.trans (hrecomp_congr rfl (by rw [hc_eq]) (ite_eq_right hrm_ne_rp.symm).symm)
          by_cases hi_lt : i.val < d - 1
          · rw [G.chainVec_rec_head _ hrec1 hi_lt]
            simp only [Nat.add_sub_cancel]
            have hsum_eq : ∑ j : Fin (G.l + 1), (((cval : 𝕜) • (X : 𝕜[X])).coeff j.val) •
                G.chainVec r.val ⟨i.val + j.val, by have := j.isLt; omega⟩ =
                (cval : 𝕜) • G.chainVec r.val ⟨i.val + 1, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨1, by rw [hGl]; omega⟩]
              · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one]
              · intro j _ hj
                have hj_ne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
                rw [Polynomial.coeff_smul, Polynomial.coeff_X,
                  ite_eq_right hj_ne1.symm, smul_eq_mul, mul_zero, zero_smul]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum_eq, smul_add, smul_smul]
            have hch_next : G.chainVec r.val ⟨i.val + 1, by omega⟩ =
                (s : 𝕜) • G.Jrow r ((b.t ^ (i.val + 1)) b.e) := by
              rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
              · exact G.chainVec_copy_head rm hrm_copy (show i.val + 1 < G.b.d by change i.val + 1 < d; omega)
              · exact G.chainVec_copy_head rp hrp_copy (show i.val + 1 < G.b.d by change i.val + 1 < d; omega)
            rw [hch_next, smul_smul, show ((s⁻¹ : ℝ) : 𝕜) * (cval : 𝕜) * (s : 𝕜) = (cval : 𝕜) by
              have : s⁻¹ * cval * s = cval := by field_simp [hs_pos.ne']
              exact_mod_cast this]
            have hpow : b.t ((b.t ^ i.val) b.e) = (b.t ^ (i.val + 1)) b.e := by
              rw [pow_succ']; rfl
            rw [show (G.Jrow r) (b.t ((b.t ^ i.val) b.e)) = (G.Jrow r) ((b.t ^ (i.val + 1)) b.e)
                from congrArg (G.Jrow r) hpow,
              add_sub_cancel_left, norm_smul, norm_smul, G.norm_phi, mul_one,
              RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos),
              RCLike.norm_ofReal, abs_of_pos (by split_ifs <;> positivity)]
            rw [show s⁻¹ * (if r = rm then u else u ^ 4) =
              (if r = rm then u else u ^ 4) / s by ring, hΓ_over_s]
            nlinarith [b.kappa'_nonneg]
          · have hi_eq : i.val = d - 1 := by omega
            have ht0 : b.t ((b.t ^ i.val) b.e) = 0 := by
              change (b.t * b.t ^ i.val) b.e = 0
              rw [← pow_succ', show i.val + 1 = d by omega, b.pow_zero]; rfl
            rw [hJ_zero _ ht0, smul_zero, sub_zero]
            rw [G.chainVec_rec_gap _ hrec1 (by omega : d - 1 ≤ i.val),
              norm_smul, G.norm_gapVec, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos)]
            have hγ_next : G.γ ⟨r.val + 1, by rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> dsimp [rm, rp] <;> omega⟩ = G.γ r := by
              rcases hcase with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
              · rw [hγ_lt _ (by dsimp [rm]; omega), hγ_lt _ (by dsimp [rm]; omega)]
              · rw [hγ_ge _ (by dsimp [rp]; omega), hγ_ge _ (by dsimp [rp]; omega)]
            rw [hγ_next, show G.ρ = ρ from rfl, Fin.val_mk,
              show s⁻¹ * (G.γ r * ρ ^ i.val) = (G.γ r / s) * ρ ^ i.val by ring,
              hγ_over_s]
            have hρ_le : ρ ^ i.val ≤ 1 + τ :=
              (pow_le_pow_right₀ hρ.le (by omega : i.val ≤ d)).trans hρd.le
            have hu2 : u ^ 2 ≤ u := by nlinarith
            nlinarith [b.kappa'_nonneg, hτ1]
      have := b.opNorm_le_kappa_mul (Xop ∘L (G.Jrow r).toContinuousLinearMap)
        (by have := b.kappa'_nonneg; positivity) hbasis
      exact this.trans_eq (mul_assoc _ _ _).symm
    -- Step 3b: bound X on every single coordinate φ_{r, i}
    have hX_phi : ∀ (r : Fin G.r_star) (i : Fin G.c),
        ¬ ((r = rm ∨ r = rp) ∧ i.val < d) →
        ‖Xop (G.phi r i)‖ ≤
          if i.val < d then ((1 + τ) * (1 + lam) + b.kappa') * u else 0 := by
      intro r i hnc
      have hZ_zero : Z (G.phi r i) = 0 := by
        simp only [Z, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap]
        have hPm0 : Pm (G.phi r i) = 0 := by
          by_cases hr : r = rm
          · subst hr; exact G.Prow_phi_of_ge_d rm (by
              by_contra hlt; exact hnc ⟨Or.inl rfl, not_le.mp hlt⟩)
          · exact G.Prow_phi_of_ne_row (Ne.symm hr) i
        have hPp0 : Pp (G.phi r i) = 0 := by
          by_cases hr : r = rp
          · subst hr; exact G.Prow_phi_of_ge_d rp (by
              by_contra hlt; exact hnc ⟨Or.inr rfl, not_le.mp hlt⟩)
          · exact G.Prow_phi_of_ne_row (Ne.symm hr) i
        simp only [hPm0, hPp0, map_zero, sub_self]
      change ‖(G.S ^ P) (G.phi r i) - (lam : 𝕜) • Z (G.phi r i) - Y (G.phi r i)‖ ≤ _
      rw [hZ_zero, smul_zero, sub_zero, hY_phi r i]
      by_cases hi_ge : d ≤ i.val
      · rw [if_neg (not_lt.mpr hi_ge)]
        rw [← hGc, G.S_pow_c_phi_gap r ((G.headLen_le_d r).trans hi_ge)]
        by_cases hlt : r.val + 1 < G.r_star
        · rw [dif_pos hlt]
          have hgap_next : G.chainVec (r.val + 1) i = G.gapVec ⟨r.val + 1, hlt⟩ i :=
            G.chainVec_gap ⟨r.val + 1, hlt⟩ ((G.headLen_le_d _).trans hi_ge)
          rw [hgap_next, GridSpec.gapVec, smul_smul]
          have hpos : 0 < G.γ r * ρ ^ i.val :=
            mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one hρ) _)
          by_cases hrd : r.val = d - 1
          · have hcond1 : ¬ ((if r.val < d then r.val else r.val - d) < d - 1 ∧
                d - (if r.val < d then r.val else r.val - d) ≤ i.val) := by
              rw [ite_eq_left (by omega)]; omega
            have hcond2 : ¬ (1 ≤ (if r.val < d then r.val else r.val - d) ∧
                (if r.val < d then r.val else r.val - d) < d - 1 ∧
                i.val + 1 < d - (if r.val < d then r.val else r.val - d)) := by
              rw [ite_eq_left (by omega)]; omega
            rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_left ⟨hrd, hi_ge⟩]
            have hγ1 : G.γ r = u ^ 2 := hγ_lt r (by omega)
            have hγ2 : G.γ ⟨r.val + 1, hlt⟩ = u ^ 5 := hγ_ge _ (by dsimp only; omega)
            rw [hγ1, hγ2, show G.ρ = ρ from rfl, ← RCLike.ofReal_mul]
            have heq : (u ^ 2 * ρ ^ i.val)⁻¹ * (u ^ 5 * ρ ^ i.val) = u ^ 3 := by
              field_simp [hu_pos.ne', (pow_pos (lt_trans zero_lt_one hρ) i.val).ne']
            rw [heq, sub_self, norm_zero]
          · have hj_lt : (if r.val < d then r.val else r.val - d) < d - 1 := by
              split_ifs <;> omega
            have hdj_le : d - (if r.val < d then r.val else r.val - d) ≤ i.val := by omega
            rw [ite_eq_left ⟨hj_lt, hdj_le⟩]
            have hγ_eq : G.γ ⟨r.val + 1, hlt⟩ = G.γ r := by
              by_cases h1 : r.val < d
              · rw [hγ_lt _ (by dsimp; omega), hγ_lt _ h1]
              · rw [hγ_ge _ (by dsimp; omega), hγ_ge _ h1]
            rw [hγ_eq, show G.ρ = ρ from rfl, ← RCLike.ofReal_mul, inv_mul_cancel₀ hpos.ne',
              RCLike.ofReal_one, one_smul, sub_self, norm_zero]
        · rw [dite_eq_right hlt, G.chainVec_of_ge (not_lt.mp hlt), smul_zero, sub_self, norm_zero]
      · push Not at hi_ge
        rw [if_pos hi_ge]
        -- Either in a recursion head (i < d - j) or in gap of row d - 1 (1 ≤ i < d)
        let j := if r.val < d then r.val else r.val - d
        by_cases hgap : G.headLen r ≤ i.val
        · -- Must be row d - 1 (since within a group, headLen decreases by 1 so gap stays in gap)
          rw [← hGc, G.S_pow_c_phi_gap r hgap]
          by_cases hlast_all : r.val + 1 < G.r_star
          · rw [dif_pos hlast_all]
            by_cases hrd : r.val = d - 1
            · have hcond1 : ¬ ((if r.val < d then r.val else r.val - d) < d - 1 ∧
                  d - (if r.val < d then r.val else r.val - d) ≤ i.val) := by
                rw [ite_eq_left (by omega)]; omega
              have hcond2 : ¬ (1 ≤ (if r.val < d then r.val else r.val - d) ∧
                  (if r.val < d then r.val else r.val - d) < d - 1 ∧
                  i.val + 1 < d - (if r.val < d then r.val else r.val - d)) := by
                rw [ite_eq_left (by omega)]; omega
              have hcond3 : ¬ (r.val = d - 1 ∧ d ≤ i.val) := fun hc => not_le.mpr hi_ge hc.2
              rw [ite_eq_right hcond1, ite_eq_right hcond2, ite_eq_right hcond3, sub_zero]
              have hch : G.chainVec (r.val + 1) i = G.chainVec d i :=
                congrArg (fun k => G.chainVec k i) (by omega)
              rw [hch, G.chainVec_copy_head rp hrp_copy hi_ge,
                smul_smul, ← RCLike.ofReal_mul]
              have hγ1 : G.γ r = u ^ 2 := hγ_lt r (by omega)
              rw [hγ1, show G.ρ = ρ from rfl, norm_smul, (G.Jrow rp).norm_map, RCLike.norm_ofReal,
                abs_of_pos (mul_pos (inv_pos.mpr (mul_pos (pow_pos hu_pos 2)
                  (pow_pos (lt_trans zero_lt_one hρ) i.val))) (pow_pos hu_pos 3))]
              have heq : (u ^ 2 * ρ ^ i.val)⁻¹ * u ^ 3 = u * (ρ ^ i.val)⁻¹ := by
                field_simp [hu_pos.ne', (pow_pos (lt_trans zero_lt_one hρ) i.val).ne']
              rw [heq]
              have hρ_inv : (ρ ^ i.val)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
              have he_le : ‖(b.t ^ i.val) b.e‖ ≤ b.kappa' :=
                Finset.single_le_sum (f := fun k : Fin d => ‖(b.t ^ k.val) b.e‖)
                  (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨i.val, hi_ge⟩ : Fin d))
              have hu_prod : u * (ρ ^ i.val)⁻¹ ≤ u := mul_le_of_le_one_right hu_pos.le hρ_inv
              calc u * (ρ ^ i.val)⁻¹ * ‖(b.t ^ i.val) b.e‖
                ≤ u * b.kappa' := mul_le_mul hu_prod he_le (norm_nonneg _) hu_pos.le
              _ = b.kappa' * u := mul_comm _ _
              _ ≤ ((1 + τ) * (1 + lam) + b.kappa') * u :=
                  mul_le_mul_of_nonneg_right
                      (by
                      have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
                      have := mul_nonneg h1τ (by linarith : (0 : ℝ) ≤ 1 + lam)
                      linarith)
                    hu_pos.le
            · have hj_lt : j < d - 1 := by dsimp only [j]; split_ifs <;> omega
              have hdj_le : d - j ≤ i.val := by
                unfold GridSpec.headLen at hgap
                dsimp only [G, sepGrid, d] at hgap
                by_cases h1 : r.val < d
                · have hr0 : r.val ≠ 0 := fun h0 => hnc ⟨Or.inl (Fin.ext h0), hi_ge⟩
                  rw [dite_eq_right hr0, dite_eq_left h1] at hgap
                  dsimp only [j]; rw [ite_eq_left h1]; exact hgap
                · have hr0 : r.val ≠ 0 := by omega
                  have hrd' : r.val ≠ d := fun hd => hnc ⟨Or.inr (Fin.ext hd), hi_ge⟩
                  rw [dite_eq_right hr0, dite_eq_right h1, dite_eq_right hrd'] at hgap
                  dsimp only [j]; rw [ite_eq_right h1]; dsimp only at hgap; omega
              rw [ite_eq_left ⟨hj_lt, hdj_le⟩]
              have hgap_next : G.chainVec (r.val + 1) i = G.gapVec ⟨r.val + 1, hlast_all⟩ i :=
                G.chainVec_gap ⟨r.val + 1, hlast_all⟩ (by
                  unfold GridSpec.headLen
                  dsimp only [G, sepGrid, d]
                  by_cases h1 : r.val < d
                  · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                    dsimp only [j] at hdj_le; rw [ite_eq_left h1] at hdj_le; dsimp only; omega
                  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                    dsimp only [j] at hdj_le; rw [ite_eq_right h1] at hdj_le; dsimp only; omega)
              rw [hgap_next, GridSpec.gapVec, smul_smul]
              have hγ_eq : G.γ ⟨r.val + 1, hlast_all⟩ = G.γ r := by
                by_cases h1 : r.val < d
                · rw [hγ_lt _ (by dsimp; omega), hγ_lt _ h1]
                · rw [hγ_ge _ (by dsimp; omega), hγ_ge _ h1]
              rw [hγ_eq, show G.ρ = ρ from rfl, ← RCLike.ofReal_mul,
                inv_mul_cancel₀ (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one hρ) _)).ne',
                RCLike.ofReal_one, one_smul, sub_self, norm_zero]
              have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
              have := b.kappa'_nonneg
              positivity
          · rw [dif_neg hlast_all, G.chainVec_of_ge (not_lt.mp hlast_all), smul_zero, sub_self,
              norm_zero]
            have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
            have := b.kappa'_nonneg
            positivity
        · -- Inside a recursion head (j ≥ 1, i < d - j)
          push_neg at hgap
          have hr0 : r.val ≠ 0 := fun h0 => hnc ⟨Or.inl (Fin.ext h0), hi_ge⟩
          have hrd : r.val ≠ d := fun hd => hnc ⟨Or.inr (Fin.ext hd), hi_ge⟩
          have hj_pos : 1 ≤ j := by dsimp only [j]; split_ifs <;> omega
          have hnr : G.headLen r = d - j := by
            by_cases h1 : r.val < d
            · unfold GridSpec.headLen
              have hrow : G.rowKind r = RowKind.recomp (d - r.val) (by omega)
                  (by change d - r.val ≤ b.d; omega) ((-lam : 𝕜) • (X : 𝕜[X]))
                  ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl])) u hu_pos := by
                dsimp only [G, sepGrid, d]; rw [dite_eq_right hr0, dite_eq_left h1]
              rw [hrow]; dsimp only [j]; rw [ite_eq_left h1]
            · unfold GridSpec.headLen
              have hrow : G.rowKind r = RowKind.recomp (2 * d - r.val) (by have := r.isLt; omega)
                  (by change 2 * d - r.val ≤ b.d; omega) ((lam : 𝕜) • (X : 𝕜[X]))
                  ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                  (u ^ 4) (pow_pos hu_pos 4) := by
                dsimp only [G, sepGrid, d]; rw [dite_eq_right hr0, dite_eq_right h1, dite_eq_right hrd]
              rw [hrow]; dsimp only [j]; rw [ite_eq_right h1]; omega
          rw [hnr] at hgap
          let Γr : ℝ := if r.val < d then u else u ^ 4
          let cval : ℝ := if r.val < d then -lam else lam
          have hΓr_pos : 0 < Γr := by dsimp only [Γr]; split_ifs <;> positivity
          have hγr_eq : G.γ r = Γr * u := by
            dsimp only [Γr]; change (if r.val < d then u ^ 2 else u ^ 5) = _
            split_ifs <;> ring
          have hrecomp_congr : ∀ {n₁ n₂ : ℕ} {h1a : 0 < n₁} {h1b : n₁ ≤ b.d}
              {h2a : 0 < n₂} {h2b : n₂ ≤ b.d} {q₁ q₂ : 𝕜[X]} {hq₁ : q₁.natDegree ≤ G.l}
              {hq₂ : q₂.natDegree ≤ G.l} {Γ₁ Γ₂ : ℝ} {hΓ₁ : 0 < Γ₁} {hΓ₂ : 0 < Γ₂},
              n₁ = n₂ → q₁ = q₂ → Γ₁ = Γ₂ →
              RowKind.recomp n₁ h1a h1b q₁ hq₁ Γ₁ hΓ₁ =
                RowKind.recomp n₂ h2a h2b q₂ hq₂ Γ₂ hΓ₂ := by
            intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn hq hΓ
            subst hn; subst hq; subst hΓ; rfl
          have hrec : G.rowKind r = RowKind.recomp (d - j) (by omega) (by change d - j ≤ b.d; omega)
              ((cval : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
              Γr hΓr_pos := by
            by_cases h1 : r.val < d
            · have hc1 : cval = -lam := ite_eq_left h1
              have hg1 : Γr = u := ite_eq_left h1
              have hj1 : j = r.val := ite_eq_left h1
              have h_lhs : G.rowKind r = RowKind.recomp (d - r.val) (by omega)
                  (by change d - r.val ≤ b.d; omega) ((-lam : 𝕜) • (X : 𝕜[X]))
                  ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl])) u hu_pos := by
                dsimp only [G, sepGrid, d]; rw [dite_eq_right hr0, dite_eq_left h1]
              exact h_lhs.trans (hrecomp_congr (by rw [hj1]) (by rw [hc1, RCLike.ofReal_neg]) hg1.symm)
            · have hc1 : cval = lam := ite_eq_right h1
              have hg1 : Γr = u ^ 4 := ite_eq_right h1
              have hj1 : j = r.val - d := ite_eq_right h1
              have h_lhs : G.rowKind r = RowKind.recomp (2 * d - r.val) (by have := r.isLt; omega)
                  (by change 2 * d - r.val ≤ b.d; omega) ((lam : 𝕜) • (X : 𝕜[X]))
                  ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                  (u ^ 4) (pow_pos hu_pos 4) := by
                dsimp only [G, sepGrid, d]; rw [dite_eq_right hr0, dite_eq_right h1, dite_eq_right hrd]
              exact h_lhs.trans (hrecomp_congr (by rw [hj1]; omega) (by rw [hc1]) hg1.symm)
          rw [← hGc, G.S_pow_c_phi_rec r hrec hgap]
          have hsum_eq : ∑ k : Fin (G.l + 1), (((cval : 𝕜) • (X : 𝕜[X])).coeff k.val) •
              G.chainVec r.val ⟨i.val + k.val, by have := k.isLt; omega⟩ =
              (cval : 𝕜) • G.chainVec r.val ⟨i.val + 1, by omega⟩ := by
            rw [Finset.sum_eq_single ⟨1, by rw [hGl]; omega⟩]
            · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one]
            · intro k _ hk
              have hk_ne1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
              rw [Polynomial.coeff_smul, Polynomial.coeff_X,
                ite_eq_right hk_ne1.symm, smul_eq_mul, mul_zero, zero_smul]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_eq]
          by_cases hint : i.val + 1 < d - j
          · have hj_lt : j < d - 1 := by omega
            have hlt1 : r.val + 1 < G.r_star := by dsimp only [j] at hj_lt; split_ifs at hj_lt <;> omega
            rw [dite_eq_left hlt1, ite_eq_right (by omega), ite_eq_left ⟨hj_pos, hj_lt, hint⟩]
            have hrec_next : G.rowKind ⟨r.val + 1, hlt1⟩ =
                RowKind.recomp (d - (j + 1)) (by omega) (by change d - (j + 1) ≤ b.d; omega)
                  ((cval : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                  Γr hΓr_pos := by
              by_cases h1 : r.val < d
              · have hc1 : cval = -lam := ite_eq_left h1
                have hg1 : Γr = u := ite_eq_left h1
                have hj1 : j = r.val := ite_eq_left h1
                have h_lhs : G.rowKind ⟨r.val + 1, hlt1⟩ =
                    RowKind.recomp (d - (r.val + 1)) (by omega)
                      (by change d - (r.val + 1) ≤ b.d; omega)
                      ((-lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                      u hu_pos := by
                  dsimp only [G, sepGrid, d]
                  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                exact h_lhs.trans (hrecomp_congr (by rw [hj1]) (by rw [hc1, RCLike.ofReal_neg]) hg1.symm)
              · have hc1 : cval = lam := ite_eq_right h1
                have hg1 : Γr = u ^ 4 := ite_eq_right h1
                have hj1 : j = r.val - d := ite_eq_right h1
                have h_lhs : G.rowKind ⟨r.val + 1, hlt1⟩ =
                    RowKind.recomp (2 * d - (r.val + 1)) (by omega)
                      (by change 2 * d - (r.val + 1) ≤ b.d; omega)
                      ((lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                      (u ^ 4) (pow_pos hu_pos 4) := by
                  dsimp only [G, sepGrid, d]
                  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                exact h_lhs.trans (hrecomp_congr (by rw [hj1]; omega) (by rw [hc1]) hg1.symm)
            rw [G.chainVec_rec_head ⟨r.val + 1, hlt1⟩ hrec_next (by omega : i.val < d - (j + 1))]
            have hsum_next : ∑ k : Fin (G.l + 1), (((cval : 𝕜) • (X : 𝕜[X])).coeff k.val) •
                G.chainVec r.val ⟨i.val + k.val, by have := k.isLt; omega⟩ =
                (cval : 𝕜) • G.chainVec r.val ⟨i.val + 1, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨1, by rw [hGl]; omega⟩]
              · simp only [Polynomial.coeff_smul, Polynomial.coeff_X_one, smul_eq_mul, mul_one]
              · intro k _ hk
                have hk_ne1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
                rw [Polynomial.coeff_smul, Polynomial.coeff_X,
                  ite_eq_right hk_ne1.symm, smul_eq_mul, mul_zero, zero_smul]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp only [Nat.add_sub_cancel]
            rw [hsum_next, add_sub_cancel_left, smul_smul, ← RCLike.ofReal_mul,
              inv_mul_cancel₀ hΓr_pos.ne', RCLike.ofReal_one, one_smul, sub_self, norm_zero]
            have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
            have := b.kappa'_nonneg
            positivity
          · -- Last coord of recursion head: i + 1 = d - j
            have hieq : i.val + 1 = d - j := by omega
            have hY0 : (if h : r.val + 1 < G.r_star then
                if j < d - 1 ∧ d - j ≤ i.val then G.phi ⟨r.val + 1, h⟩ i
                else if 1 ≤ j ∧ j < d - 1 ∧ i.val + 1 < d - j then G.phi ⟨r.val + 1, h⟩ i
                else if r.val = d - 1 ∧ d ≤ i.val then ((u ^ 3 : ℝ) : 𝕜) • G.phi ⟨r.val + 1, h⟩ i
                else 0 else 0) = 0 := by
              split_ifs <;> first | rfl | omega
            rw [hY0, sub_zero]
            have hprev_gap : G.chainVec r.val ⟨i.val + 1, by omega⟩ =
                G.gapVec r ⟨i.val + 1, by omega⟩ := G.chainVec_gap r (by rw [hnr]; dsimp only; omega)
            rw [hprev_gap, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hΓr_pos)]
            have hterm2 : ‖(cval : 𝕜) • G.gapVec r ⟨i.val + 1, by omega⟩‖ ≤
                lam * (1 + τ) * (Γr * u) := by
              rw [norm_smul, G.norm_gapVec, hγr_eq, RCLike.norm_ofReal,
                show |cval| = lam by dsimp only [cval]; split_ifs <;> simp [abs_of_pos hlam_pos]]
              have hρ_le : ρ ^ (i.val + 1) ≤ 1 + τ :=
                (pow_le_pow_right₀ hρ.le (by omega : i.val + 1 ≤ d)).trans hρd.le
              calc lam * (Γr * u * ρ ^ (i.val + 1))
                  = lam * ρ ^ (i.val + 1) * (Γr * u) := by ring
                _ ≤ lam * (1 + τ) * (Γr * u) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hρ_le hlam_pos.le)
                      (mul_pos hΓr_pos hu_pos).le
            have hterm1 : ‖G.chainVec (r.val + 1) i‖ ≤ ((1 + τ) + b.kappa') * (Γr * u) := by
              by_cases h1 : r.val + 1 < G.r_star
              · by_cases hsame : r.val + 1 = d
                · have hγ_val : Γr = u := by dsimp only [Γr]; rw [ite_eq_left (by omega)]
                  rw [hsame, G.chainVec_copy_head rp hrp_copy hi_ge, norm_smul,
                    (G.Jrow rp).norm_map, RCLike.norm_ofReal, abs_of_pos (pow_pos hu_pos 3)]
                  have he_le : ‖(b.t ^ i.val) b.e‖ ≤ b.kappa' :=
                    Finset.single_le_sum (f := fun k : Fin d => ‖(b.t ^ k.val) b.e‖)
                      (fun _ _ => norm_nonneg _) (Finset.mem_univ (⟨i.val, hi_ge⟩ : Fin d))
                  rw [hγ_val]
                  have hu3 : u ^ 3 ≤ u * u := by nlinarith
                  calc u ^ 3 * ‖(b.t ^ i.val) b.e‖
                      ≤ (u * u) * b.kappa' := mul_le_mul hu3 he_le (norm_nonneg _) (by positivity)
                    _ = b.kappa' * (u * u) := by ring
                    _ ≤ ((1 + τ) + b.kappa') * (u * u) :=
                        mul_le_mul_of_nonneg_right
                          (by
                            have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
                            linarith)
                            (by positivity)
                · have hgap_next : G.chainVec (r.val + 1) i = G.gapVec ⟨r.val + 1, h1⟩ i :=
                    G.chainVec_gap ⟨r.val + 1, h1⟩ (by
                      unfold GridSpec.headLen
                      by_cases hg1 : r.val < d
                      · have hj1 : j = r.val := ite_eq_left hg1
                        have hrow_n : G.rowKind ⟨r.val + 1, h1⟩ =
                            RowKind.recomp (d - (r.val + 1)) (by omega)
                              (by change d - (r.val + 1) ≤ b.d; omega)
                              ((-lam : 𝕜) • (X : 𝕜[X]))
                              ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl])) u hu_pos := by
                          dsimp only [G, sepGrid, d]
                          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                        rw [hrow_n]; dsimp only; omega
                      · have hj1 : j = r.val - d := ite_eq_right hg1
                        have hrow_n : G.rowKind ⟨r.val + 1, h1⟩ =
                            RowKind.recomp (2 * d - (r.val + 1)) (by omega)
                              (by change 2 * d - (r.val + 1) ≤ b.d; omega)
                              ((lam : 𝕜) • (X : 𝕜[X]))
                              ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                              (u ^ 4) (pow_pos hu_pos 4) := by
                          dsimp only [G, sepGrid, d]
                          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right hsame]
                        rw [hrow_n]; dsimp only; omega)
                  rw [hgap_next, G.norm_gapVec]
                  have hγ_eq : G.γ ⟨r.val + 1, h1⟩ = Γr * u := by
                    rw [← hγr_eq]
                    by_cases hg1 : r.val < d
                    · rw [hγ_lt _ (by dsimp only; omega), hγ_lt _ hg1]
                    · rw [hγ_ge _ (by dsimp only; omega), hγ_ge _ (by omega)]
                  rw [hγ_eq]
                  have hρ_le : ρ ^ i.val ≤ 1 + τ :=
                    (pow_le_pow_right₀ hρ.le hi_ge.le).trans hρd.le
                  calc Γr * u * ρ ^ i.val
                      = ρ ^ i.val * (Γr * u) := by ring
                    _ ≤ ((1 + τ) + b.kappa') * (Γr * u) :=
                        mul_le_mul_of_nonneg_right (by linarith [b.kappa'_nonneg])
                          (mul_pos hΓr_pos hu_pos).le
              · rw [G.chainVec_of_ge (not_lt.mp h1), norm_zero]
                have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
                have := b.kappa'_nonneg
                positivity
            have hsub_norm := norm_sub_le (G.chainVec (r.val + 1) i)
              ((cval : 𝕜) • G.gapVec r ⟨i.val + 1, by omega⟩)
            have htot : ‖G.chainVec (r.val + 1) i - (cval : 𝕜) • G.gapVec r ⟨i.val + 1, by omega⟩‖ ≤
                ((1 + τ) * (1 + lam) + b.kappa') * (Γr * u) := by linarith
            calc Γr⁻¹ * ‖G.chainVec (r.val + 1) i - (cval : 𝕜) • G.gapVec r ⟨i.val + 1, by omega⟩‖
                ≤ Γr⁻¹ * (((1 + τ) * (1 + lam) + b.kappa') * (Γr * u)) :=
                  mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hΓr_pos.le)
              _ = ((1 + τ) * (1 + lam) + b.kappa') * u := by field_simp [hΓr_pos.ne']
    -- Sum copy heads + remaining coordinates with i < d
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
      have := b.kappa_pos
      have := b.kappa'_nonneg
      positivity) fun x => ?_
    have hx_eq : x = Jm (Pm x) + Jp (Pp x) +
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
          ¬ ((idx.1 = rm ∨ idx.1 = rp) ∧ idx.2.val < d)),
          x.ofLp idx • G.phi idx.1 idx.2 := by
      ext ⟨r, i⟩
      simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        GridSpec.phi_apply, Jm, Jp]
      by_cases hc : (r = rm ∨ r = rp) ∧ i.val < d
      · rw [Finset.sum_eq_zero (fun idx hidx => by
          have hnot := (Finset.mem_filter.mp hidx).2
          split_ifs with heq
          · exfalso; exact hnot (heq.1 ▸ heq.2 ▸ hc)
          · simp), add_zero]
        rcases hc.1 with rfl | rfl
        · change x.ofLp (rm, i) = ((G.Jrow rm) (G.Prow rm x)).ofLp (rm, i) + ((G.Jrow rp) (G.Prow rp x)).ofLp (rm, i)
          rw [show ((G.Jrow rm) (G.Prow rm x)).ofLp (rm, i) =
                if h : rm = rm ∧ i.val < b.d then (b.e_coord (Pm x)).ofLp ⟨i.val, h.2⟩ else 0 from rfl,
            show ((G.Jrow rp) (G.Prow rp x)).ofLp (rm, i) =
                if h : rm = rp ∧ i.val < b.d then (b.e_coord (Pp x)).ofLp ⟨i.val, h.2⟩ else 0 from rfl,
            dite_eq_left ⟨rfl, hc.2⟩,
            dite_eq_right (by rintro ⟨h, _⟩; exact hrm_ne_rp h), add_zero]
          change x.ofLp (rm, i) = (G.b.e_coord (G.b.e_coord.symm _)).ofLp ⟨i.val, hc.2⟩
          rw [LinearIsometryEquiv.apply_symm_apply]
        · change x.ofLp (rp, i) = ((G.Jrow rm) (G.Prow rm x)).ofLp (rp, i) + ((G.Jrow rp) (G.Prow rp x)).ofLp (rp, i)
          rw [show ((G.Jrow rm) (G.Prow rm x)).ofLp (rp, i) =
                if h : rp = rm ∧ i.val < b.d then (b.e_coord (Pm x)).ofLp ⟨i.val, h.2⟩ else 0 from rfl,
            show ((G.Jrow rp) (G.Prow rp x)).ofLp (rp, i) =
                if h : rp = rp ∧ i.val < b.d then (b.e_coord (Pp x)).ofLp ⟨i.val, h.2⟩ else 0 from rfl,
            dite_eq_right (by rintro ⟨h, _⟩; exact hrm_ne_rp.symm h),
            dite_eq_left ⟨rfl, hc.2⟩, zero_add]
          change x.ofLp (rp, i) = (G.b.e_coord (G.b.e_coord.symm _)).ofLp ⟨i.val, hc.2⟩
          rw [LinearIsometryEquiv.apply_symm_apply]
      · change x.ofLp (r, i) = ((G.Jrow rm) (G.Prow rm x)).ofLp (r, i) + ((G.Jrow rp) (G.Prow rp x)).ofLp (r, i) + _
        rw [show ((G.Jrow rm) (G.Prow rm x)).ofLp (r, i) =
              if h : r = rm ∧ i.val < b.d then (b.e_coord (Pm x)).ofLp ⟨i.val, h.2⟩ else 0 from rfl,
          show ((G.Jrow rp) (G.Prow rp x)).ofLp (r, i) =
              if h : r = rp ∧ i.val < b.d then (b.e_coord (Pp x)).ofLp ⟨i.val, h.2⟩ else 0 from rfl,
          dite_eq_right (by rintro ⟨h, hi⟩; exact hc ⟨Or.inl h, hi⟩),
          dite_eq_right (by rintro ⟨h, hi⟩; exact hc ⟨Or.inr h, hi⟩),
          add_zero, zero_add, Finset.sum_eq_single (r, i)]
        · simp
        · intro idx _ hne
          split_ifs with heq
          · exact absurd (Prod.ext heq.1.symm heq.2.symm) hne
          · simp
        · intro h; simp [hc] at h
    conv_lhs => rw [hx_eq, map_add, map_add, map_sum]
    have h1 : ‖Xop (Jm (Pm x))‖ ≤ b.kappa * (3 + b.kappa') * u * ‖x‖ :=
      ((Xop ∘L Jm.toContinuousLinearMap).le_of_opNorm_le
        (hX_copy rm 1 (-lam) (Or.inl ⟨rfl, rfl, rfl⟩)) (Pm x)).trans
        (mul_le_mul_of_nonneg_left
          (by simpa using Pm.le_of_opNorm_le (G.norm_Prow_le_one rm) x)
          (by have := b.kappa_pos; have := b.kappa'_nonneg; positivity))
    have h2 : ‖Xop (Jp (Pp x))‖ ≤ b.kappa * (3 + b.kappa') * u * ‖x‖ :=
      ((Xop ∘L Jp.toContinuousLinearMap).le_of_opNorm_le
        (hX_copy rp (u ^ 3) lam (Or.inr ⟨rfl, rfl, rfl⟩)) (Pp x)).trans
        (mul_le_mul_of_nonneg_left
          (by simpa using Pp.le_of_opNorm_le (G.norm_Prow_le_one rp) x)
          (by have := b.kappa_pos; have := b.kappa'_nonneg; positivity))
    have h3 : ‖∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
          ¬ ((idx.1 = rm ∨ idx.1 = rp) ∧ idx.2.val < d)),
        Xop (x.ofLp idx • G.phi idx.1 idx.2)‖ ≤
        2 * (d : ℝ) ^ 2 * ((1 + τ) * (1 + lam) + b.kappa') * u * ‖x‖ := by
      refine (norm_sum_le _ _).trans ?_
      have hcard : (Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
          idx.2.val < d)).card = 2 * d * d := by
        have hb : (Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
            idx.2.val < d)).card = (Finset.univ (α := Fin G.r_star × Fin d)).card :=
          Finset.card_bij
            (fun idx h => (idx.1, ⟨idx.2.val, (Finset.mem_filter.mp h).2⟩))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h =>
              Prod.ext (Prod.mk.inj h).1 (Fin.ext (congrArg (Fin.val : Fin d → ℕ) (Prod.mk.inj h).2)))
            (fun ⟨r, i⟩ _ => ⟨(r, ⟨i.val, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        rw [hb, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hGr]
      calc ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
              ¬ ((idx.1 = rm ∨ idx.1 = rp) ∧ idx.2.val < d)),
              ‖Xop (x.ofLp idx • G.phi idx.1 idx.2)‖
          ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
              ¬ ((idx.1 = rm ∨ idx.1 = rp) ∧ idx.2.val < d)),
              (if idx.2.val < d then ((1 + τ) * (1 + lam) + b.kappa') * u * ‖x‖ else 0) := by
              refine Finset.sum_le_sum fun idx hidx => ?_
              rw [map_smul, norm_smul]
              have hφ := hX_phi idx.1 idx.2 (Finset.mem_filter.mp hidx).2
              split_ifs with hi
              · rw [if_pos hi] at hφ
                calc ‖x.ofLp idx‖ * ‖Xop (G.phi idx.1 idx.2)‖
                    ≤ ‖x‖ * (((1 + τ) * (1 + lam) + b.kappa') * u) :=
                      mul_le_mul (G.norm_coord_le x idx.1 idx.2) hφ (norm_nonneg _) (norm_nonneg _)
                  _ = ((1 + τ) * (1 + lam) + b.kappa') * u * ‖x‖ := mul_comm _ _
              · rw [if_neg hi] at hφ
                rw [le_antisymm hφ (norm_nonneg _), mul_zero]
        _ ≤ ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => idx.2.val < d),
              (((1 + τ) * (1 + lam) + b.kappa') * u * ‖x‖) := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (fun idx hidx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
                (fun _ _ _ => by
                  have h1τ : (0 : ℝ) ≤ 1 + τ := by rw [← hρd]; exact pow_nonneg (by linarith) _
                  have := b.kappa'_nonneg
                  positivity)
        _ = (2 * d * d : ℕ) * (((1 + τ) * (1 + lam) + b.kappa') * u * ‖x‖) := by simp [hcard]
        _ = 2 * (d : ℝ) ^ 2 * ((1 + τ) * (1 + lam) + b.kappa') * u * ‖x‖ := by
              push_cast; ring
    have := norm_add_le (Xop (Jm (Pm x)) + Xop (Jp (Pp x)))
      (∑ idx with ¬((idx.1 = rm ∨ idx.1 = rp) ∧ idx.2.val < d), Xop (x.ofLp idx • G.phi idx.1 idx.2))
    have := norm_add_le (Xop (Jm (Pm x))) (Xop (Jp (Pp x)))
    dsimp only [C₂]; linarith
  calc ‖G.S ^ P - (lam : 𝕜) • Z‖
      = ‖Y + (G.S ^ P - (lam : 𝕜) • Z - Y)‖ := by congr 1; abel
    _ ≤ ‖Y‖ + ‖G.S ^ P - (lam : 𝕜) • Z - Y‖ := norm_add_le _ _
    _ ≤ 1 + C₂ * u := add_le_add hY_norm hX_norm
    _ ≤ 2 := by linarith [hu_C₂]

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
      ‖aeval G.S g - aeval G.S g₀‖ ≤ max (‖aeval G.S g₀‖ - 1) 0 := by
  exact G.toBlock.exists_test_of_approx hdvd hl1

set_option maxHeartbeats 800000 in
private theorem sep_split_test (b : Block (ENNReal.ofReal p) 𝕜)
    (P : ℕ) (hP_d2 : b.d + 2 ≤ P)
    {τ η lam θ u ρ : ℝ} (hρ : 1 < ρ) (hu_pos : 0 < u)
    (hτ0 : 0 < τ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hlam : 2 ≤ lam) (hθ0 : 0 < θ)
    (h22 :
      let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
      (∀ q : 𝕜[X], q.natDegree ≤ G.b.d → ‖aeval G.S q - aeval G.D q‖ ≤ η * polyL1Norm q) ∧
      (∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
        ‖aeval G.S q‖ ≤ max ‖aeval G.b.t q‖ ((1 + τ) * polyL1Norm q) + η * polyL1Norm q) ∧
      (∀ r : Fin G.r_star, G.IsCopy r → ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
        ‖aeval G.S q ∘L (G.Jrow r).toContinuousLinearMap -
          (G.Jrow r).toContinuousLinearMap ∘L aeval G.b.t q‖ ≤ η * polyL1Norm q) ∧
      (∀ r : Fin G.r_star, G.IsCopy r → ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
        ‖G.Prow r ∘L aeval G.S q - aeval G.b.t q ∘L G.Prow r‖ ≤ η * polyL1Norm q) ∧
      (∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
        ‖aeval G.S q - G.copySum (aeval G.b.t q)‖ ≤ (1 + τ + η) * polyL1Norm q))
    (hlong :
      let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
      let rm : Fin G.r_star := ⟨0, G.hr_star⟩
      let rp : Fin G.r_star := ⟨b.d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
      ‖G.S ^ P - (lam : 𝕜) •
        ((G.Jrow rp).toContinuousLinearMap ∘L b.t ∘L G.Prow rp -
         (G.Jrow rm).toContinuousLinearMap ∘L b.t ∘L G.Prow rm)‖ ≤ 2) :
    let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
    let rm : Fin G.r_star := ⟨0, G.hr_star⟩
    let rp : Fin G.r_star := ⟨b.d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
    let B := b.B τ
    let varpi := (3 * B + 2) / lam + η * B / 2
    let ν := 4 * θ * ((B + 1) * varpi + η * B)
    let sep_fn : (b.K →L[𝕜] b.K) → (b.K →L[𝕜] b.K) → (G.E →L[𝕜] G.E) :=
      fun Ap Am => (G.Jrow rp).toContinuousLinearMap ∘L Ap ∘L G.Prow rp +
        (G.Jrow rm).toContinuousLinearMap ∘L Am ∘L G.Prow rm
    ∀ p_plus p_minus : 𝕜[X],
      p_plus ∈ b.Tests θ → p_minus ∈ b.Tests θ →
      ∃ g ∈ G.toBlock.Tests (2 * θ / lam),
        ‖aeval G.S g - sep_fn (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤ ν := by
  let d := b.d
  let B := b.B τ
  let varpi := (3 * B + 2) / lam + η * B / 2
  let ν := 4 * θ * ((B + 1) * varpi + η * B)
  have hB1 : 1 ≤ B := b.one_le_B hτ0.le
  have hlam_pos : 0 < lam := by linarith
  have hθ_next_pos : 0 < 2 * θ / lam := by positivity
  have hϖ_pos : 0 < varpi := by dsimp only [varpi]; positivity
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
  let rm : Fin G.r_star := ⟨0, G.hr_star⟩
  let rp : Fin G.r_star := ⟨d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
  obtain ⟨hrm_ne_rp, hrm_copy, hrp_copy, hcopy_iff⟩ := sepGrid_props b P hP_d2 (lam := lam) hρ hu_pos
  let Jm : b.K →ₗᵢ[𝕜] G.E := G.Jrow rm
  let Jp : b.K →ₗᵢ[𝕜] G.E := G.Jrow rp
  let Pm : G.E →L[𝕜] b.K := G.Prow rm
  let Pp : G.E →L[𝕜] b.K := G.Prow rp
  let Z : G.E →L[𝕜] G.E :=
    Jp.toContinuousLinearMap ∘L b.t ∘L Pp - Jm.toContinuousLinearMap ∘L b.t ∘L Pm
  let sep_fn : (b.K →L[𝕜] b.K) → (b.K →L[𝕜] b.K) → (G.E →L[𝕜] G.E) :=
    fun Ap Am => Jp.toContinuousLinearMap ∘L Ap ∘L Pp + Jm.toContinuousLinearMap ∘L Am ∘L Pm
  change ∀ p_plus p_minus : 𝕜[X],
    p_plus ∈ b.Tests θ → p_minus ∈ b.Tests θ →
    ∃ g ∈ G.toBlock.Tests (2 * θ / lam),
      ‖aeval G.S g - sep_fn (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤ ν
  intro p_plus p_minus hp_plus hp_minus
  by_cases hd2 : d ≤ 2
  · -- Both p_plus and p_minus are 0 because X^2 ∣ p and deg p < d ≤ 2
    have hzero : ∀ q : 𝕜[X], X ^ 2 ∣ q → q.natDegree < d → q = 0 := by
      intro q hdvd hdeg
      by_contra hne
      have := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_X_pow] at this
      omega
    rw [hzero p_plus hp_plus.1 hp_plus.2.1, hzero p_minus hp_minus.1 hp_minus.2.1]
    refine ⟨0, G.toBlock.zero_mem_Tests hθ_next_pos.le, ?_⟩
    have h0 : aeval G.S (0 : 𝕜[X]) - sep_fn (aeval b.t (0 : 𝕜[X])) (aeval b.t (0 : 𝕜[X])) = 0 := by
      apply ContinuousLinearMap.ext; intro x
      change (aeval G.S (0 : 𝕜[X])) x - (Jp ((aeval b.t (0 : 𝕜[X])) (Pp x)) + Jm ((aeval b.t (0 : 𝕜[X])) (Pm x))) = 0
      rw [map_zero, map_zero]
      simp only [zero_apply, map_zero, add_zero, sub_self]
    exact le_trans (le_of_eq ((congrArg norm h0).trans norm_zero)) hν_pos.le
  · push_neg at hd2
    obtain ⟨pt_p, hpp_eq, hpt_p_l1⟩ := exists_X_sq_mul_of_dvd hp_plus.1
    obtain ⟨pt_m, hpm_eq, hpt_m_l1⟩ := exists_X_sq_mul_of_dvd hp_minus.1
    have hpt_p_deg : pt_p.natDegree ≤ d :=
      (natDegree_lt_of_X_sq_mul_lt (hpp_eq ▸ hp_plus.2.1)).le
    have hpt_m_deg : pt_m.natDegree ≤ d :=
      (natDegree_lt_of_X_sq_mul_lt (hpm_eq ▸ hp_minus.2.1)).le
    let Dp : G.E →L[𝕜] G.E := Jp.toContinuousLinearMap ∘L (b.t ^ 2) ∘L Pp
    let Dm : G.E →L[𝕜] G.E := Jm.toContinuousLinearMap ∘L (b.t ^ 2) ∘L Pm
    let R : G.E →L[𝕜] G.E := ((lam⁻¹ : ℝ) : 𝕜) • (G.S ^ P)
    have hZ_norm : ‖Z‖ ≤ B := by
      have htB : ‖b.t‖ ≤ B := by simpa using b.norm_pow_le_B τ 1
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x => ?_
      have hp_pos : 0 < p := GridSpec.p_pos
      have hr := G.norm_Jrow_pair_rpow_eq hrm_ne_rp (b.t (Pp x)) (-(b.t (Pm x)))
      change ‖Jp (b.t (Pp x)) - Jm (b.t (Pm x))‖ ≤ B * ‖x‖
      have hsum_eq : ‖Jp (b.t (Pp x)) - Jm (b.t (Pm x))‖ ^ p =
          ‖b.t (Pp x)‖ ^ p + ‖b.t (Pm x)‖ ^ p := by
        have : Jp (b.t (Pp x)) - Jm (b.t (Pm x)) = Jm (-(b.t (Pm x))) + Jp (b.t (Pp x)) := by
          rw [map_neg]; abel
        rw [this]
        have hpair : ‖Jm (-(b.t (Pm x))) + Jp (b.t (Pp x))‖ ^ p =
            ‖-(b.t (Pm x))‖ ^ p + ‖b.t (Pp x)‖ ^ p :=
          G.norm_Jrow_pair_rpow_eq hrm_ne_rp _ _
        rw [hpair, norm_neg, add_comm]
      have hle_p : ‖b.t (Pp x)‖ ^ p + ‖b.t (Pm x)‖ ^ p ≤ (B * ‖x‖) ^ p := by
        rw [Real.mul_rpow (by linarith) (norm_nonneg x)]
        calc ‖b.t (Pp x)‖ ^ p + ‖b.t (Pm x)‖ ^ p
            ≤ (B * ‖Pp x‖) ^ p + (B * ‖Pm x‖) ^ p :=
              add_le_add (Real.rpow_le_rpow (norm_nonneg _) (b.t.le_of_opNorm_le htB _) hp_pos.le)
                (Real.rpow_le_rpow (norm_nonneg _) (b.t.le_of_opNorm_le htB _) hp_pos.le)
          _ = B ^ p * (‖Pm x‖ ^ p + ‖Pp x‖ ^ p) := by
              rw [Real.mul_rpow (by linarith) (norm_nonneg _),
                Real.mul_rpow (by linarith) (norm_nonneg _)]; ring
          _ ≤ B ^ p * ‖x‖ ^ p :=
              mul_le_mul_of_nonneg_left (G.norm_Prow_pair_rpow_le hrm_ne_rp x)
                (Real.rpow_nonneg (by linarith) p)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp (hsum_eq ▸ hle_p)
    have hRZ : ‖R - Z‖ ≤ 2 / lam := by
      have heq : R - Z = ((lam⁻¹ : ℝ) : 𝕜) • (G.S ^ P - (lam : 𝕜) • Z) := by
        dsimp only [R]; rw [smul_sub, smul_smul, ← RCLike.ofReal_mul,
          inv_mul_cancel₀ hlam_pos.ne', RCLike.ofReal_one, one_smul]
      rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hlam_pos)]
      exact (mul_le_mul_of_nonneg_left hlong (inv_nonneg.mpr hlam_pos.le)).trans_eq
        (by field_simp [hlam_pos.ne'])
    have hSD_norm : ‖G.S - G.D‖ ≤ η := by
      have h := h22.1 X (by simp [sepGrid]; omega)
      simpa [polyL1Norm_X] using h
    have hS_norm : ‖G.S‖ ≤ B + 1 := by
      have h := h22.2.1 X (by simp [sepGrid]; omega)
      rw [aeval_X, aeval_X, polyL1Norm_X, mul_one, mul_one] at h
      have htB : ‖b.t‖ ≤ B := by simpa using b.norm_pow_le_B τ 1
      have h1τ : 1 + τ ≤ B := b.one_add_le_B τ
      exact h.trans (add_le_add (max_le htB h1τ) hη1)
    have hZsq : Z * Z = Dp + Dm := by
      apply ContinuousLinearMap.ext; intro x
      change Jp (b.t (Pp (Jp (b.t (Pp x)) - Jm (b.t (Pm x))))) -
          Jm (b.t (Pm (Jp (b.t (Pp x)) - Jm (b.t (Pm x))))) =
        Jp ((b.t ^ 2) (Pp x)) + Jm ((b.t ^ 2) (Pm x))
      rw [show Pp (Jp (b.t (Pp x)) - Jm (b.t (Pm x))) = b.t (Pp x) from by
          rw [map_sub, show Pp (Jp (b.t (Pp x))) = b.t (Pp x) from G.Prow_Jrow_self rp _,
            show Pp (Jm (b.t (Pm x))) = 0 from G.Prow_Jrow_of_ne hrm_ne_rp.symm _, sub_zero],
        show Pm (Jp (b.t (Pp x)) - Jm (b.t (Pm x))) = -(b.t (Pm x)) from by
          rw [map_sub, show Pm (Jp (b.t (Pp x))) = 0 from G.Prow_Jrow_of_ne hrm_ne_rp _,
            show Pm (Jm (b.t (Pm x))) = b.t (Pm x) from G.Prow_Jrow_self rm _, zero_sub],
        map_neg, map_neg, sub_neg_eq_add]
      rfl
    have hDZ : G.D * Z = Dp - Dm := by
      apply ContinuousLinearMap.ext; intro x
      change G.D (Jp (b.t (Pp x)) - Jm (b.t (Pm x))) =
        Jp ((b.t ^ 2) (Pp x)) - Jm ((b.t ^ 2) (Pm x))
      rw [map_sub,
        show G.D (Jp (b.t (Pp x))) = Jp (b.t (b.t (Pp x))) from G.D_Jrow_copy rp hrp_copy _,
        show G.D (Jm (b.t (Pm x))) = Jm (b.t (b.t (Pm x))) from G.D_Jrow_copy rm hrm_copy _]
      rfl
    have hR2_err : ‖R * R - (Dp + Dm)‖ ≤ (4 * B + 2) / lam := by
      rw [← hZsq]
      have hid : R * R - Z * Z = (R - Z) * (R - Z) + Z * (R - Z) + (R - Z) * Z := by
        symm
        calc (R - Z) * (R - Z) + Z * (R - Z) + (R - Z) * Z
            = ((R - Z) + Z) * (R - Z) + (R - Z) * Z := by rw [add_mul]
          _ = R * (R - Z) + (R - Z) * Z := by rw [sub_add_cancel]
          _ = (R * R - R * Z) + (R * Z - Z * Z) := by rw [mul_sub, sub_mul]
          _ = R * R - Z * Z := by abel
      rw [hid]
      have h1 : ‖(R - Z) * (R - Z)‖ ≤ (2 / lam) * (2 / lam) :=
        (norm_mul_le _ _).trans (mul_le_mul hRZ hRZ (norm_nonneg _) (by positivity))
      have h2 : ‖Z * (R - Z)‖ ≤ B * (2 / lam) :=
        (norm_mul_le _ _).trans (mul_le_mul hZ_norm hRZ (norm_nonneg _) (by linarith))
      have h3 : ‖(R - Z) * Z‖ ≤ (2 / lam) * B :=
        (norm_mul_le _ _).trans (mul_le_mul hRZ hZ_norm (norm_nonneg _) (by positivity))
      have hsq : (2 / lam) * (2 / lam) ≤ 2 / lam := by
        have : 2 / lam ≤ 1 := (div_le_one hlam_pos).mpr hlam
        nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hlam_pos]
      have := norm_add_le ((R - Z) * (R - Z) + Z * (R - Z)) ((R - Z) * Z)
      have := norm_add_le ((R - Z) * (R - Z)) (Z * (R - Z))
      have hrhs : (4 * B + 2) / lam = B * (2 / lam) + (2 / lam) * B + 2 / lam := by ring
      linarith
    have hSR_err : ‖G.S * R - (Dp - Dm)‖ ≤ (2 * B + 2) / lam + η * B := by
      rw [← hDZ]
      have hid : G.S * R - G.D * Z = G.S * (R - Z) + (G.S - G.D) * Z := by
        symm
        calc G.S * (R - Z) + (G.S - G.D) * Z
            = (G.S * R - G.S * Z) + (G.S * Z - G.D * Z) := by rw [mul_sub, sub_mul]
          _ = G.S * R - G.D * Z := by abel
      rw [hid]
      have h1 : ‖G.S * (R - Z)‖ ≤ (B + 1) * (2 / lam) :=
        (norm_mul_le _ _).trans (mul_le_mul hS_norm hRZ (norm_nonneg _) (by linarith))
      have h2 : ‖(G.S - G.D) * Z‖ ≤ η * B :=
        (norm_mul_le _ _).trans (mul_le_mul hSD_norm hZ_norm (norm_nonneg _) hη0.le)
      have hrhs : (2 * B + 2) / lam + η * B = (B + 1) * (2 / lam) + η * B := by ring
      exact (norm_add_le _ _).trans (by linarith)
    let rp_poly : 𝕜[X] :=
      ((lam⁻¹ ^ 2 / 2 : ℝ) : 𝕜) • X ^ (2 * P) + ((lam⁻¹ / 2 : ℝ) : 𝕜) • X ^ (P + 1)
    let rm_poly : 𝕜[X] :=
      ((lam⁻¹ ^ 2 / 2 : ℝ) : 𝕜) • X ^ (2 * P) - ((lam⁻¹ / 2 : ℝ) : 𝕜) • X ^ (P + 1)
    have hterm1 : ((lam⁻¹ ^ 2 / 2 : ℝ) : 𝕜) • G.S ^ (2 * P) =
        ((1 / 2 : ℝ) : 𝕜) • (R * R) := by
      apply ContinuousLinearMap.ext; intro x
      change ((lam⁻¹ ^ 2 / 2 : ℝ) : 𝕜) • (G.S ^ (2 * P)) x =
        ((1 / 2 : ℝ) : 𝕜) • (((lam⁻¹ : ℝ) : 𝕜) • (G.S ^ P) (((lam⁻¹ : ℝ) : 𝕜) • (G.S ^ P) x))
      rw [map_smul, smul_smul, smul_smul,
        show (G.S ^ P) ((G.S ^ P) x) = (G.S ^ (2 * P)) x by
          change ((G.S ^ P) * (G.S ^ P)) x = _
          rw [← pow_add, show P + P = 2 * P by omega],
        ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
      congr 1; congr 1; ring
    have hterm2 : ((lam⁻¹ / 2 : ℝ) : 𝕜) • G.S ^ (P + 1) =
        ((1 / 2 : ℝ) : 𝕜) • (G.S * R) := by
      apply ContinuousLinearMap.ext; intro x
      change ((lam⁻¹ / 2 : ℝ) : 𝕜) • (G.S ^ (P + 1)) x =
        ((1 / 2 : ℝ) : 𝕜) • G.S (((lam⁻¹ : ℝ) : 𝕜) • (G.S ^ P) x)
      rw [map_smul, smul_smul,
        show G.S ((G.S ^ P) x) = (G.S ^ (P + 1)) x by
          change (G.S * (G.S ^ P)) x = _
          rw [← pow_succ'],
        ← RCLike.ofReal_mul]
      congr 1; congr 1; ring
    have hRp_eq : aeval G.S rp_poly = ((1 / 2 : ℝ) : 𝕜) • (R * R + G.S * R) := by
      dsimp only [rp_poly]
      rw [map_add, map_smul, map_smul, map_pow, map_pow, aeval_X, hterm1, hterm2]
      apply ContinuousLinearMap.ext; intro x
      exact (smul_add ((1 / 2 : ℝ) : 𝕜) ((R * R) x) ((G.S * R) x)).symm
    have hRm_eq : aeval G.S rm_poly = ((1 / 2 : ℝ) : 𝕜) • (R * R - G.S * R) := by
      dsimp only [rm_poly]
      rw [map_sub, map_smul, map_smul, map_pow, map_pow, aeval_X, hterm1, hterm2]
      apply ContinuousLinearMap.ext; intro x
      exact (smul_sub ((1 / 2 : ℝ) : 𝕜) ((R * R) x) ((G.S * R) x)).symm
    have hRp_err : ‖aeval G.S rp_poly - Dp‖ ≤ varpi := by
      rw [hRp_eq]
      have heq : ((1 / 2 : ℝ) : 𝕜) • (R * R + G.S * R) - Dp =
          ((1 / 2 : ℝ) : 𝕜) • ((R * R - (Dp + Dm)) + (G.S * R - (Dp - Dm))) := by
        apply ContinuousLinearMap.ext; intro x
        have h12 : ((1 / 2 : ℝ) : 𝕜) • (Dp x + Dp x) = Dp x := by
          rw [← two_smul 𝕜 (Dp x), smul_smul, show ((1 / 2 : ℝ) : 𝕜) * (2 : 𝕜) = 1 by
            push_cast; norm_num, one_smul]
        have hsum : (R * R) x - (Dp x + Dm x) + ((G.S * R) x - (Dp x - Dm x)) =
            ((R * R) x + (G.S * R) x) - (Dp x + Dp x) := by abel
        simp only [sub_apply, add_apply, smul_apply]
        conv_rhs => rw [hsum, smul_sub, h12]
      rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri := norm_add_le (R * R - (Dp + Dm)) (G.S * R - (Dp - Dm))
      have hcalc : (1 / 2) * ((4 * B + 2) / lam + ((2 * B + 2) / lam + η * B)) = varpi := by
        dsimp only [varpi]; ring
      linarith
    have hRm_err : ‖aeval G.S rm_poly - Dm‖ ≤ varpi := by
      rw [hRm_eq]
      have heq : ((1 / 2 : ℝ) : 𝕜) • (R * R - G.S * R) - Dm =
          ((1 / 2 : ℝ) : 𝕜) • ((R * R - (Dp + Dm)) - (G.S * R - (Dp - Dm))) := by
        apply ContinuousLinearMap.ext; intro x
        have h12 : ((1 / 2 : ℝ) : 𝕜) • (Dm x + Dm x) = Dm x := by
          rw [← two_smul 𝕜 (Dm x), smul_smul, show ((1 / 2 : ℝ) : 𝕜) * (2 : 𝕜) = 1 by
            push_cast; norm_num, one_smul]
        have hsum : (R * R) x - (Dp x + Dm x) - ((G.S * R) x - (Dp x - Dm x)) =
            ((R * R) x - (G.S * R) x) - (Dm x + Dm x) := by abel
        simp only [sub_apply, add_apply, smul_apply]
        conv_rhs => rw [hsum, smul_sub, h12]
      rw [heq, norm_smul, RCLike.norm_ofReal, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have htri := norm_sub_le (R * R - (Dp + Dm)) (G.S * R - (Dp - Dm))
      have hcalc : (1 / 2) * ((4 * B + 2) / lam + ((2 * B + 2) / lam + η * B)) = varpi := by
        dsimp only [varpi]; ring
      linarith
    have hterm : ∀ (pt : 𝕜[X]) (r_poly : 𝕜[X]) (r : Fin G.r_star) (hr : G.IsCopy r),
        pt.natDegree ≤ d → polyL1Norm pt ≤ θ →
        ‖aeval G.S r_poly - (G.Jrow r).toContinuousLinearMap ∘L (b.t ^ 2) ∘L G.Prow r‖ ≤ varpi →
        ‖aeval G.S (pt * r_poly) -
          (G.Jrow r).toContinuousLinearMap ∘L aeval b.t (X ^ 2 * pt) ∘L G.Prow r‖ ≤
        θ * ((B + 1) * varpi + η * B) := fun pt r_poly r hr hdeg hl1 hre =>
      grid_aeval_mul_inter_bound G r hr pt r_poly hτ0.le hη0.le hη1 hθ0.le hdeg hl1
        h22.2.1 h22.2.2.1 hre
    let g₀ : 𝕜[X] := pt_p * rp_poly + pt_m * rm_poly
    have hg₀_dvd : X ^ 2 ∣ g₀ := by
      have hrp_dvd : X ^ 2 ∣ rp_poly := by
        refine dvd_add ?_ ?_
        · rw [Polynomial.smul_eq_C_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow X (by linarith only [hP_d2])) _
        · rw [Polynomial.smul_eq_C_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow X (by linarith only [hP_d2])) _
      have hrm_dvd : X ^ 2 ∣ rm_poly := by
        refine dvd_sub ?_ ?_
        · rw [Polynomial.smul_eq_C_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
        · rw [Polynomial.smul_eq_C_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _
      exact dvd_add (dvd_mul_of_dvd_right hrp_dvd _) (dvd_mul_of_dvd_right hrm_dvd _)
    have hlam_inv_pos : 0 < lam⁻¹ := inv_pos.mpr hlam_pos
    have hlam_inv_sq_pos : 0 < lam⁻¹ ^ 2 / 2 :=
      div_pos (pow_pos hlam_inv_pos 2) two_pos
    have hlam_inv_half_pos : 0 < lam⁻¹ / 2 :=
      div_pos hlam_inv_pos two_pos
    have hlam_inv_sq_le : lam⁻¹ ^ 2 ≤ lam⁻¹ := by
      have hle1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      rw [sq]
      exact mul_le_of_le_one_left hlam_inv_pos.le hle1
    have hl1_rp : polyL1Norm rp_poly ≤ 1 / lam := polyL1Norm_rp_le hlam
    have hl1_rm : polyL1Norm rm_poly ≤ 1 / lam := polyL1Norm_rm_le hlam
    have hg₀_l1 : polyL1Norm g₀ ≤ 2 * θ / lam := by
      refine (polyL1Norm_add_le _ _).trans ?_
      have h1 := (polyL1Norm_mul_le pt_p rp_poly).trans
        (mul_le_mul (hpt_p_l1.trans_le hp_plus.2.2.1) hl1_rp (polyL1Norm_nonneg _) hθ0.le)
      have h2 := (polyL1Norm_mul_le pt_m rm_poly).trans
        (mul_le_mul (hpt_m_l1.trans_le hp_minus.2.2.1) hl1_rm (polyL1Norm_nonneg _) hθ0.le)
      have hcalc : θ * (1 / lam) + θ * (1 / lam) = 2 * θ / lam := by ring
      linarith
    have hG0_err : ‖aeval G.S g₀ - sep_fn (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤
        2 * θ * ((B + 1) * varpi + η * B) := by
      have h1 := hterm pt_p rp_poly rp ((hcopy_iff rp).mpr (Or.inr rfl)) hpt_p_deg
        (hpt_p_l1.trans_le hp_plus.2.2.1) hRp_err
      have h2 := hterm pt_m rm_poly rm ((hcopy_iff rm).mpr (Or.inl rfl)) hpt_m_deg
        (hpt_m_l1.trans_le hp_minus.2.2.1) hRm_err
      rw [← hpp_eq] at h1; rw [← hpm_eq] at h2
      have hsplit : aeval G.S g₀ - sep_fn (aeval b.t p_plus) (aeval b.t p_minus) =
          (aeval G.S (pt_p * rp_poly) - Jp.toContinuousLinearMap ∘L aeval b.t p_plus ∘L Pp) +
          (aeval G.S (pt_m * rm_poly) - Jm.toContinuousLinearMap ∘L aeval b.t p_minus ∘L Pm) := by
        dsimp only [g₀, sep_fn]; rw [map_add]; abel
      rw [hsplit]
      calc ‖(aeval G.S (pt_p * rp_poly) - Jp.toContinuousLinearMap ∘L aeval b.t p_plus ∘L Pp) +
              (aeval G.S (pt_m * rm_poly) - Jm.toContinuousLinearMap ∘L aeval b.t p_minus ∘L Pm)‖
          ≤ θ * ((B + 1) * varpi + η * B) + θ * ((B + 1) * varpi + η * B) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 * θ * ((B + 1) * varpi + η * B) := by ring
    have hA0_contr : ‖sep_fn (aeval b.t p_plus) (aeval b.t p_minus)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      have hp_pos : 0 < p := GridSpec.p_pos
      have hsum_eq : ‖sep_fn (aeval b.t p_plus) (aeval b.t p_minus) x‖ ^ p =
          ‖aeval b.t p_minus (Pm x)‖ ^ p + ‖aeval b.t p_plus (Pp x)‖ ^ p := by
        change ‖Jp (aeval b.t p_plus (Pp x)) + Jm (aeval b.t p_minus (Pm x))‖ ^ p = _
        rw [add_comm]
        exact G.norm_Jrow_pair_rpow_eq hrm_ne_rp _ _
      have hle_p : ‖aeval b.t p_minus (Pm x)‖ ^ p + ‖aeval b.t p_plus (Pp x)‖ ^ p ≤ ‖x‖ ^ p := by
        have hpm_le : ‖aeval b.t p_minus (Pm x)‖ ≤ ‖Pm x‖ := by
          have := (aeval b.t p_minus).le_of_opNorm_le hp_minus.2.2.2 (Pm x)
          rwa [one_mul] at this
        have hpp_le : ‖aeval b.t p_plus (Pp x)‖ ≤ ‖Pp x‖ := by
          have := (aeval b.t p_plus).le_of_opNorm_le hp_plus.2.2.2 (Pp x)
          rwa [one_mul] at this
        exact (add_le_add
          (Real.rpow_le_rpow (norm_nonneg _) hpm_le hp_pos.le)
          (Real.rpow_le_rpow (norm_nonneg _) hpp_le hp_pos.le)).trans
          (G.norm_Prow_pair_rpow_le hrm_ne_rp x)
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp_pos).mp (hsum_eq ▸ hle_p)
    let g : 𝕜[X] := (((max 1 ‖aeval G.toBlock.t g₀‖)⁻¹ : ℝ) : 𝕜) • polyTrunc G.toBlock.d g₀
    obtain ⟨hg_mem, hg_err⟩ := exists_test_of_approx_grid G hg₀_dvd hg₀_l1
    refine ⟨_, hg_mem, ?_⟩
    have h := norm_sub_le_of_max_err hA0_contr hg_err hG0_err (by positivity)
    have hν_eq : 2 * (2 * θ * ((B + 1) * varpi + η * B)) = ν := by
      dsimp only [ν]; rw [← mul_assoc, ← mul_assoc]; norm_num
    rw [← hν_eq]
    exact h

private theorem sep_reach_opt (b : Block (ENNReal.ofReal p) 𝕜)
    (P : ℕ) (hP_d2 : b.d + 2 ≤ P)
    {lam θ u ρ : ℝ} (hρ : 1 < ρ) (hu_pos : 0 < u)
    (hθ_next_pos : 0 < 2 * θ / lam) (withReach : Bool) :
    let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
    let rm : Fin G.r_star := ⟨0, G.hr_star⟩
    let rp : Fin G.r_star := ⟨b.d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
    let W_minus : G.E →L[𝕜] b.K := (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • G.Prow rm
    let W_dual_plus : StrongDual 𝕜 G.E →L[𝕜] StrongDual 𝕜 b.K :=
      (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) •
        (ContinuousLinearMap.compL 𝕜 b.K G.E 𝕜).flip (G.Jrow rp).toContinuousLinearMap
    ∃ ro : Option {μ : ℝ // 0 < μ ∧ ∀ (v : G.toBlock.K)
      (w : StrongDual 𝕜 G.toBlock.K),
      ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖W_minus v‖ → 1 / 2 ≤ ‖W_dual_plus w‖ →
      ∃ g ∈ G.toBlock.Tests (2 * θ / lam), μ ≤ RCLike.re (w (aeval G.toBlock.t g v))},
      withReach = true → ro.isSome := by
  set d := b.d
  have hd_pos : 0 < d := b.hd
  let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
  have hGl : G.l = 1 := rfl
  let rm : Fin G.r_star := ⟨0, G.hr_star⟩
  let rp : Fin G.r_star := ⟨d, sepGrid_d_lt b P hP_d2 ρ lam u hρ hu_pos⟩
  obtain ⟨hrm_ne_rp, hrm_copy, hrp_copy, _⟩ := sepGrid_props b P hP_d2 hρ hu_pos
  let Jp : b.K →ₗᵢ[𝕜] G.E := G.Jrow rp
  let Pm : G.E →L[𝕜] b.K := G.Prow rm
  let W_minus : G.E →L[𝕜] b.K := (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pm
  let W_dual_plus : StrongDual 𝕜 G.E →L[𝕜] StrongDual 𝕜 b.K :=
    (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) •
      (ContinuousLinearMap.compL 𝕜 b.K G.E 𝕜).flip Jp.toContinuousLinearMap
  cases withReach with
  | false => exact ⟨none, fun h => by cases h⟩
  | true =>
      have hqual : ∀ (v : G.E) (w : StrongDual 𝕜 G.E), W_minus v ≠ 0 → W_dual_plus w ≠ 0 →
          ∃ g₀ : 𝕜[X], X ^ 2 ∣ g₀ ∧ w (aeval G.S g₀ v) ≠ 0 := by
        intro v w hv hw
        have hPm_ne : Pm v ≠ 0 := fun h0 => hv (by simp [W_minus, h0])
        have hwp_ne : ∃ u : b.K, w (Jp u) ≠ 0 := by
          by_contra hall; push_neg at hall; apply hw; ext u; simp [W_dual_plus, hall u]
        obtain ⟨u_tgt, hu_tgt⟩ := hwp_ne
        let k₀ : ℕ := (d - 1) * P + 1
        -- Every chain vector of index ≥ k₀ is annihilated by Pm
        have hPm_chain_ge : ∀ (r : Fin G.r_star) (i : Fin G.c), k₀ ≤ r.val * P + i.val →
            Pm (G.chainVec r.val i) = 0 := by
          intro r i hidx
          by_cases hlt : r.val < d
          · have hhead : G.headLen r ≤ i.val := by
              by_cases h0 : r.val = 0
              · by_cases hd1 : d = 1
                · have hreq : r = rm := Fin.ext h0
                  rw [hreq, GridSpec.headLen, hrm_copy]
                  have hidx' : (d - 1) * P + 1 ≤ i.val := by simpa [k₀, h0] using hidx
                  rw [hd1] at hidx'
                  change b.d ≤ i.val
                  have : b.d = 1 := hd1
                  omega
                · exfalso
                  have hi : i.val < P := i.isLt
                  have hidx' : (d - 1) * P + 1 ≤ i.val := by simpa [k₀, h0] using hidx
                  have hP_le : P ≤ (d - 1) * P := by
                    simpa only [one_mul] using Nat.mul_le_mul_right P (show 1 ≤ d - 1 by omega)
                  omega
              · have hnr : G.headLen r = d - r.val := by
                  unfold GridSpec.headLen
                  have hrow : G.rowKind r = RowKind.recomp (d - r.val) (by omega)
                      (by change d - r.val ≤ b.d; omega) ((-lam : 𝕜) • (X : 𝕜[X]))
                      ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl])) u hu_pos := by
                    dsimp only [G, sepGrid, d]; rw [dite_eq_right h0, dite_eq_left hlt]
                  rw [hrow]
                rw [hnr]
                by_contra hcon
                have hi_lt : i.val < d - r.val := not_le.mp hcon
                have hle : r.val * P + i.val ≤ (d - 1) * P := by
                  by_cases hr_last : r.val = d - 1
                  · rw [hr_last]; omega
                  · have h1 : (r.val + 1) * P ≤ (d - 1) * P := Nat.mul_le_mul_right P (by omega)
                    have h2 : i.val < P := i.isLt
                    calc r.val * P + i.val ≤ r.val * P + P := Nat.add_le_add_left h2.le _
                      _ = (r.val + 1) * P := by ring
                      _ ≤ (d - 1) * P := h1
                omega
            rw [G.chainVec_gap r hhead, GridSpec.gapVec, map_smul]
            by_cases h0 : r.val = 0
            · have hreq : r = rm := Fin.ext h0
              rw [hreq]
              have hP0 : Pm (G.phi rm i) = 0 :=
                G.Prow_phi_of_ge_d rm (by rw [hreq, GridSpec.headLen, hrm_copy] at hhead; exact hhead)
              rw [hP0, smul_zero]
            · have hP0 : Pm (G.phi r i) = 0 :=
                G.Prow_phi_of_ne_row (fun h => h0 (by rw [← h])) i
              rw [hP0, smul_zero]
          · -- Row r ≥ d is in the second group, so all its coordinates lie in rows ≥ d
            have hzero_row0 : ∀ (m : ℕ) (r' : Fin G.r_star), d ≤ r'.val → r'.val - d ≤ m →
                ∀ (j : Fin G.c), Pm (G.chainVec r'.val j) = 0 := by
              intro m
              induction m with
              | zero =>
                  intro r' hr' hle j
                  have hreq : r' = rp := Fin.ext (by simp [rp]; omega)
                  subst hreq
                  by_cases hj : j.val < d
                  · rw [G.chainVec_copy_head rp hrp_copy hj, map_smul,
                      show Pm ((G.Jrow rp) ((G.b.t ^ j.val) G.b.e)) = 0 from
                        G.Prow_Jrow_of_ne hrm_ne_rp _, smul_zero]
                  · rw [G.chainVec_copy_gap rp hrp_copy (not_lt.mp hj), GridSpec.gapVec,
                      map_smul, show Pm (G.phi rp j) = 0 from
                        G.Prow_phi_of_ne_row hrm_ne_rp j, smul_zero]
              | succ m ih =>
                  intro r' hr' hle j
                  by_cases hreq : r'.val = d
                  · exact ih r' hr' (by omega) j
                  · have hr0 : r'.val ≠ 0 := by omega
                    have hnotlt : ¬ r'.val < d := by omega
                    have hrec : G.rowKind r' = RowKind.recomp (2 * d - r'.val)
                        (by have := r'.isLt; dsimp only [G, sepGrid, d] at this; omega)
                        (by change 2 * d - r'.val ≤ b.d; omega)
                        ((lam : 𝕜) • (X : 𝕜[X])) ((Polynomial.natDegree_smul_le _ _).trans (by simp [hGl]))
                        (u ^ 4) (pow_pos hu_pos 4) := by
                      dsimp only [G, sepGrid, d]
                      rw [dite_eq_right hr0, dite_eq_right hnotlt, dite_eq_right hreq]
                    by_cases hj : j.val < 2 * d - r'.val
                    · rw [G.chainVec_rec_head r' hrec hj, map_add, map_sum, map_smul,
                        show Pm (G.phi r' j) = 0 from
                          G.Prow_phi_of_ne_row (fun h => hr0 (by rw [← h])) j,
                        smul_zero, add_zero]
                      refine Finset.sum_eq_zero fun k _ => ?_
                      rw [map_smul, ih ⟨r'.val - 1, by dsimp only [G, sepGrid, d] at hr' ⊢; omega⟩
                        (by dsimp only [d] at *; omega)
                        (by dsimp only [d] at *; omega) _, smul_zero]
                    · rw [G.chainVec_rec_gap r' hrec (not_lt.mp hj), GridSpec.gapVec,
                        map_smul, show Pm (G.phi r' j) = 0 from
                          G.Prow_phi_of_ne_row (fun h => hr0 (by rw [← h])) j,
                        smul_zero]
            exact hzero_row0 (r.val - d) r (not_lt.mp hlt) le_rfl i
        -- Every Jp u lies in ran (S ^ (k₀ + 1))
        have hJp_ran : ∃ w₀ : G.E, (G.S ^ (k₀ + 1)) w₀ = Jp u_tgt := by
          have hspan : ∃ (α : Fin d → 𝕜), ∑ i : Fin d, α i • G.chainVec d ⟨i.val, by have := i.isLt; dsimp only [G, sepGrid, d] at this ⊢; omega⟩ = Jp u_tgt := by
            refine ⟨fun i => (b.xi i u_tgt) * (((u ^ 3)⁻¹ : ℝ) : 𝕜), ?_⟩
            conv_rhs => rw [← b.sum_xi_smul u_tgt]
            rw [map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [G.chainVec_copy_head rp hrp_copy i.isLt, smul_smul,
              mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ (pow_pos hu_pos 3).ne',
              RCLike.ofReal_one, mul_one, map_smul]
            rfl
          obtain ⟨α, hα⟩ := hspan
          refine ⟨∑ i : Fin d, α i • (G.S ^ (d * P + i.val - (k₀ + 1))) (G.chainVec 0 ⟨0, G.c_pos⟩), ?_⟩
          rw [map_sum, ← hα]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul]
          congr 1
          have hk_le : k₀ + 1 ≤ d * P + i.val := by
            dsimp only [k₀]
            have hdP : (d - 1) * P + P = d * P := by
              have := Nat.sub_add_cancel hd_pos
              calc (d - 1) * P + P = ((d - 1) + 1) * P := by ring
                _ = d * P := by rw [this]
            omega
          change ((G.S ^ (k₀ + 1)) * (G.S ^ (d * P + i.val - (k₀ + 1)))) _ = _
          rw [← pow_add, Nat.add_sub_cancel' hk_le]
          exact G.S_pow_cyclic rp ⟨i.val, by have := i.isLt; dsimp only [G, sepGrid, d] at this ⊢; omega⟩
        -- Express v = S^k * f(S) * h_{0,0} with k < k₀ and f(0) ≠ 0
        have hv_rep : ∃ (q_v : 𝕜[X]), aeval G.S q_v (G.chainVec 0 ⟨0, G.c_pos⟩) = v :=
          G.toBlock.cyclic_surj v
        obtain ⟨q_v, hqv⟩ := hv_rep
        have hqv_ne : q_v ≠ 0 := by
          rintro rfl; apply hPm_ne; rw [← hqv]; simp
        obtain ⟨k, f, hfk_not_dvd, hqv_eq⟩ := WfDvdMonoid.max_power_factor hqv_ne (irreducible_X (R := 𝕜))
        have hk_lt : k < k₀ := by
          by_contra hk_ge
          push_neg at hk_ge
          apply hPm_ne
          rw [← hqv, hqv_eq, map_mul, map_pow, aeval_X]
          have : aeval G.S f (G.chainVec 0 ⟨0, G.c_pos⟩) =
              ∑ idx : Fin G.r_star × Fin G.c,
                G.chainBasis.repr (aeval G.S f (G.chainVec 0 ⟨0, G.c_pos⟩)) idx •
                  G.chainVec idx.1.val idx.2 := by
            conv_lhs => rw [← G.chainBasis.sum_repr (aeval G.S f (G.chainVec 0 ⟨0, G.c_pos⟩))]
            exact Finset.sum_congr rfl fun _ _ => by rw [G.chainBasis_apply]
          change Pm ((G.S ^ k) (aeval G.S f (G.chainVec 0 ⟨0, G.c_pos⟩))) = 0
          rw [this, map_sum, map_sum]
          refine Finset.sum_eq_zero fun ⟨r, i⟩ _ => ?_
          rw [map_smul, map_smul, ← G.S_pow_cyclic r i]
          change _ • Pm (((G.S ^ k) * (G.S ^ (r.val * P + i.val))) _) = 0
          rw [← pow_add, G.S_pow_chainVec]
          by_cases hlt_d : (0 + (k + (r.val * P + i.val))) / P < G.r_star
          · have hidx_ge : k₀ ≤ ((0 + (k + (r.val * P + i.val))) / P) * P +
                (0 + (k + (r.val * P + i.val))) % P := by
              have hdm : ((0 + (k + (r.val * P + i.val))) / P) * P +
                  (0 + (k + (r.val * P + i.val))) % P = 0 + (k + (r.val * P + i.val)) := by
                rw [mul_comm, Nat.div_add_mod]
              omega
            have hge : Pm (G.chainVec ((0 + (k + (r.val * P + i.val))) / P)
                ⟨(0 + (k + (r.val * P + i.val))) % P, Nat.mod_lt _ G.c_pos⟩) = 0 :=
              hPm_chain_ge ⟨(0 + (k + (r.val * P + i.val))) / P, hlt_d⟩
                ⟨(0 + (k + (r.val * P + i.val))) % P, Nat.mod_lt _ G.c_pos⟩ hidx_ge
            have hGc : G.c = P := rfl
            simp only [hGc, Fin.val_mk, zero_add] at hge ⊢
            rw [hge, smul_zero]
          · have hGc : G.c = P := rfl
            simp only [hGc, Fin.val_mk, zero_add] at hlt_d ⊢
            rw [G.chainVec_of_ge (not_lt.mp hlt_d), map_zero, smul_zero]
        obtain ⟨w₀, hw₀⟩ := hJp_ran
        obtain ⟨q_w, hqw⟩ := G.toBlock.cyclic_surj w₀
        have hcop : IsCoprime ((X : 𝕜[X]) ^ G.toBlock.d) f :=
          ((irreducible_X (R := 𝕜)).coprime_iff_not_dvd.mpr hfk_not_dvd).pow_left
        obtain ⟨a_p, b_p, hab⟩ := hcop
        refine ⟨X ^ 2 * (X ^ (k₀ + 1 - (k + 2)) * q_w * b_p), dvd_mul_right _ _, ?_⟩
        have heval_eq : aeval G.S (X ^ 2 * (X ^ (k₀ + 1 - (k + 2)) * q_w * b_p)) v = Jp u_tgt := by
          rw [← hqv, hqv_eq]
          change (aeval G.S (X ^ 2 * (X ^ (k₀ + 1 - (k + 2)) * q_w * b_p)) *
              aeval G.S (X ^ k * f)) (G.chainVec 0 ⟨0, G.c_pos⟩) = Jp u_tgt
          rw [← map_mul]
          have hprod : X ^ 2 * (X ^ (k₀ + 1 - (k + 2)) * q_w * b_p) * (X ^ k * f) =
              X ^ (k₀ + 1) * q_w * (b_p * f) := by
            have hpow : X ^ 2 * X ^ (k₀ + 1 - (k + 2)) * X ^ k = (X : 𝕜[X]) ^ (k₀ + 1) := by
              rw [← pow_add, ← pow_add, show 2 + (k₀ + 1 - (k + 2)) + k = k₀ + 1 by omega]
            calc X ^ 2 * (X ^ (k₀ + 1 - (k + 2)) * q_w * b_p) * (X ^ k * f)
                = (X ^ 2 * X ^ (k₀ + 1 - (k + 2)) * X ^ k) * q_w * (b_p * f) := by ring
              _ = X ^ (k₀ + 1) * q_w * (b_p * f) := by rw [hpow]
          rw [hprod]
          have hbf : b_p * f = 1 - a_p * X ^ G.toBlock.d := by linear_combination hab
          rw [hbf, mul_sub, mul_one]
          simp only [map_sub, map_mul, map_pow, aeval_X,
            show G.S ^ G.toBlock.d = 0 from G.S_pow_eq_zero,
            mul_zero, sub_zero]
          change (G.S ^ (k₀ + 1)) (aeval G.toBlock.t q_w G.toBlock.e) = Jp u_tgt
          rw [hqw, hw₀]
        rwa [heval_eq]
      obtain ⟨μ, hμ_pos, hμ⟩ := reach_of_qual_tests G.toBlock W_minus W_dual_plus hθ_next_pos hqual
      exact ⟨some ⟨μ, hμ_pos, hμ⟩, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
theorem exists_separation_step (b : Block (ENNReal.ofReal p) 𝕜)
    {τ η lam θ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hlam : 2 ≤ lam) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (minDim : ℕ) (withReach : Bool) :
    let B := b.B τ
    let varpi := (3 * B + 2) / lam + η * B / 2
    let ν := 4 * θ * ((B + 1) * varpi + η * B)
    ∃ (b_next : Block (ENNReal.ofReal p) 𝕜) (step : StepData p 𝕜 b b_next),
      step.τ_curr = τ ∧ step.η_next = η ∧ step.θ_curr = θ ∧
      step.θ_next = 2 * θ / lam ∧ step.ν_next = ν ∧
      minDim ≤ b_next.d ∧
      (withReach = true → step.reach.isSome) ∧
      step.conv.isNone ∧
      step.coord.isSep := by
  intro B varpi ν
  set d := b.d
  have hd_pos : 0 < d := b.hd
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hB1 : 1 ≤ B := b.one_le_B hτ0.le
  have hlam_pos : 0 < lam := by linarith
  have hθ_next_pos : 0 < 2 * θ / lam := by positivity
  have hθ_next_le : 2 * θ / lam ≤ θ := (div_le_iff₀ hlam_pos).mpr (by nlinarith)
  have hϖ_pos : 0 < varpi := by dsimp only [varpi]; positivity
  have hν_pos : 0 < ν := by dsimp only [ν]; positivity
  set ρ : ℝ := (1 + τ) ^ ((d : ℝ)⁻¹)
  have hρ : 1 < ρ := Real.one_lt_rpow (by linarith) (inv_pos.mpr hd_rpos)
  have hρd : ρ ^ d = 1 + τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ hd_rpos.ne', Real.rpow_one]
  -- Step 2: choose u ∈ (0, 1) and P ≥ max (d + 2) minDim
  set C₁ : ℝ := max ((1 + τ) * b.kappa) ((1 + τ) * (1 + lam))
  set M₀ : ℝ := (1 + lam) ^ d * (b.kappa' + 1)
  set C₂ : ℝ := 2 * b.kappa * (3 + b.kappa') + 2 * (d : ℝ) ^ 2 * ((1 + τ) * (1 + lam) + b.kappa')
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hM₀_pos : 0 < M₀ := by have := b.kappa'_nonneg; positivity
  have hC₂_pos : 0 < C₂ := by
    have := b.kappa_pos; have := b.kappa'_nonneg; positivity
  set δ : ℝ := η / (2 * ((d : ℝ) + 1) * B ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hδη : 2 * ((d : ℝ) + 1) * B ^ 2 * δ ≤ η := by
    dsimp only [δ]; field_simp; exact le_rfl
  set u : ℝ := min (min (1 / 2) (δ / ((4 * (d : ℝ) - 1) * C₁))) (1 / C₂)
  have h4d1_pos : (0 : ℝ) < 4 * (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    linarith
  have hu_pos : 0 < u := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have hu_lt_one : u < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hu_β : (4 * (d : ℝ) - 1) * C₁ * u ≤ δ := by
    have h : u ≤ δ / ((4 * (d : ℝ) - 1) * C₁) := (min_le_left _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ (mul_pos h4d1_pos hC₁_pos)).mp h
    linarith
  have hu_C₂ : C₂ * u ≤ 1 := by
    have h : u ≤ 1 / C₂ := min_le_right _ _
    have := (le_div_iff₀ hC₂_pos).mp h
    linarith
  have hex_P : ∃ P : ℕ, max (d + 2) minDim ≤ P ∧ M₀ ≤ u ^ 6 * ρ ^ (P - 1) := by
    have htend : Filter.Tendsto (fun k : ℕ => ρ ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hρ
    obtain ⟨k, hk⟩ := (htend.eventually_ge_atTop (M₀ / u ^ 6)).exists
    refine ⟨max (max (d + 2) minDim) (k + 1), le_max_left _ _, ?_⟩
    have hρk : M₀ / u ^ 6 ≤ ρ ^ (max (max (d + 2) minDim) (k + 1) - 1) :=
      hk.trans (pow_le_pow_right₀ hρ.le (by omega))
    have := (div_le_iff₀ (pow_pos hu_pos 6)).mp hρk
    linarith
  obtain ⟨P, hP_ge, hM₀_le⟩ := hex_P
  have hP_d2 : d + 2 ≤ P := (le_max_left _ _).trans hP_ge
  have hP_minDim : minDim ≤ P := (le_max_right _ _).trans hP_ge
  -- Instantiate separation grid
  let G : GridSpec p 𝕜 := sepGrid b P hP_d2 ρ lam u hρ hu_pos
  have hGd : G.b = b := rfl
  have hGc : G.c = P := rfl
  have hGr : G.r_star = 2 * d := rfl
  have hGl : G.l = 1 := rfl
  let rm : Fin G.r_star := ⟨0, by omega⟩
  let rp : Fin G.r_star := ⟨d, by omega⟩
  obtain ⟨hrm_ne_rp, hrm_copy, hrp_copy, hcopy_iff⟩ := sepGrid_props b P hP_d2 hρ hu_pos
  let Jm : b.K →ₗᵢ[𝕜] G.E := G.Jrow rm
  let Jp : b.K →ₗᵢ[𝕜] G.E := G.Jrow rp
  let Pm : G.E →L[𝕜] b.K := G.Prow rm
  let Pp : G.E →L[𝕜] b.K := G.Prow rp
  -- Step 2b: Boundary bound and Lemma 2.2
  have hβ_le : G.beta ≤ δ :=
    sep_beta_le b P hP_d2 hρ hu_pos hu_lt_one hlam_pos hρd hu_β hM₀_le
  have h22 := G.lemma2_2 hτ0 hτ1 hρd.le hβ_le hδη hη1
  -- Step 3: Long power S^P ≈ λ • Z where Z = J_+ t P_+ - J_- t P_-
  have hlong := sep_long_power b P hP_d2 hρ hu_pos hu_lt_one hlam_pos hτ1 hρd hu_C₂
  -- Step 4: Splitting
  let V : b.K →ₗᵢ[𝕜] G.E :=
    { toFun := fun v => ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (Jm v + Jp v)
      map_add' := fun u v => by simp [map_add, smul_add]; abel
      map_smul' := fun a v => by
        change _ = a • _
        rw [map_smul, map_smul, ← smul_add, smul_comm]
      norm_map' := fun v => by
        change ‖((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (Jm v + Jp v)‖ = ‖v‖
        have hp_pos : 0 < p := GridSpec.p_pos
        have h2p_pos : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h2p_pos)]
        have hsum : ‖Jm v + Jp v‖ = (2 : ℝ) ^ (1 / p) * ‖v‖ := by
          have hr : ‖Jm v + Jp v‖ ^ p = ‖v‖ ^ p + ‖v‖ ^ p :=
            G.norm_Jrow_pair_rpow_eq hrm_ne_rp v v
          rw [← two_mul] at hr
          have h := congrArg (fun z : ℝ => z ^ (1 / p)) hr
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h
          conv_rhs at h =>
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg (norm_nonneg v) p),
              ← Real.rpow_mul (norm_nonneg v), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
          exact h
        rw [hsum]; field_simp [h2p_pos.ne'] }
  let V_dual : StrongDual 𝕜 b.K →ₗᵢ[𝕜] StrongDual 𝕜 G.E := sepVDual G rm rp hrm_ne_rp
  let W_minus : G.E →L[𝕜] b.K := (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pm
  let W_plus : G.E →L[𝕜] b.K := (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pp
  let W_dual_minus : StrongDual 𝕜 G.E →L[𝕜] StrongDual 𝕜 b.K :=
    (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) •
      (ContinuousLinearMap.compL 𝕜 b.K G.E 𝕜).flip Jm.toContinuousLinearMap
  let W_dual_plus : StrongDual 𝕜 G.E →L[𝕜] StrongDual 𝕜 b.K :=
    (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) •
      (ContinuousLinearMap.compL 𝕜 b.K G.E 𝕜).flip Jp.toContinuousLinearMap
  let sep_fn : (b.K →L[𝕜] b.K) → (b.K →L[𝕜] b.K) → (G.E →L[𝕜] G.E) :=
    fun Ap Am => Jp.toContinuousLinearMap ∘L Ap ∘L Pp + Jm.toContinuousLinearMap ∘L Am ∘L Pm
  -- Step 4 test splitting proof
  have hsplit_test := sep_split_test b P hP_d2 hρ hu_pos hτ0 hη0 hη1 hlam hθ0 h22 hlong
  -- Step 5: Reach (when withReach = true)
  have hreach_opt := sep_reach_opt b P hP_d2 hρ hu_pos hθ_next_pos withReach
  obtain ⟨reach_opt, hreach_some⟩ := hreach_opt
  -- Package StepData
  refine ⟨G.toBlock,
    { V := V
      V_dual := V_dual
      W_plus := W_plus
      W_minus := W_minus
      W_dual_plus := W_dual_plus
      W_dual_minus := W_dual_minus
      W_plus_V := fun v => by
        change (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • (G.Prow rp) (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) •
          ((G.Jrow rm) v + (G.Jrow rp) v)) = v
        rw [show (G.Prow rp) (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • ((G.Jrow rm) v + (G.Jrow rp) v)) =
              ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • ((G.Prow rp) ((G.Jrow rm) v) + (G.Prow rp) ((G.Jrow rp) v)) from
            ((G.Prow rp).map_smul _ _).trans (congrArg _ ((G.Prow rp).map_add _ _))]
        have h0 : (G.Prow rp) ((G.Jrow rm) v) = 0 := G.Prow_Jrow_of_ne hrm_ne_rp.symm v
        have hv' : (G.Prow rp) ((G.Jrow rp) v) = v := G.Prow_Jrow_self rp v
        rw [h0, hv']
        change (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • ((0 : b.K) + v) = v
        rw [zero_add, smul_smul, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne',
          RCLike.ofReal_one, one_smul]
      W_minus_V := fun v => by
        change (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • (G.Prow rm) (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) •
          ((G.Jrow rm) v + (G.Jrow rp) v)) = v
        rw [show (G.Prow rm) (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • ((G.Jrow rm) v + (G.Jrow rp) v)) =
              ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • ((G.Prow rm) ((G.Jrow rm) v) + (G.Prow rm) ((G.Jrow rp) v)) from
            ((G.Prow rm).map_smul _ _).trans (congrArg _ ((G.Prow rm).map_add _ _))]
        have hv' : (G.Prow rm) ((G.Jrow rm) v) = v := G.Prow_Jrow_self rm v
        have h0 : (G.Prow rm) ((G.Jrow rp) v) = 0 := G.Prow_Jrow_of_ne hrm_ne_rp v
        rw [hv', h0]
        change (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (v + (0 : b.K)) = v
        rw [add_zero, smul_smul, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne',
          RCLike.ofReal_one, one_smul]
      W_dual_plus_Vdual := fun β => by
        ext v
        change (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
          (((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
            (β ((G.Prow rm) ((G.Jrow rp) v)) + β ((G.Prow rp) ((G.Jrow rp) v)))) = β v
        have h0 : (G.Prow rm) ((G.Jrow rp) v) = 0 := G.Prow_Jrow_of_ne hrm_ne_rp v
        have hv' : (G.Prow rp) ((G.Jrow rp) v) = v := G.Prow_Jrow_self rp v
        rw [h0, hv']
        change (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
          (((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
            (β (0 : b.K) + β v)) = β v
        rw [map_zero, zero_add, ← mul_assoc, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', RCLike.ofReal_one, one_mul]
      W_dual_minus_Vdual := fun β => by
        ext v
        change (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
          (((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
            (β ((G.Prow rm) ((G.Jrow rm) v)) + β ((G.Prow rp) ((G.Jrow rm) v)))) = β v
        have hv' : (G.Prow rm) ((G.Jrow rm) v) = v := G.Prow_Jrow_self rm v
        have h0 : (G.Prow rp) ((G.Jrow rm) v) = 0 := G.Prow_Jrow_of_ne hrm_ne_rp.symm v
        rw [hv', h0]
        change (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
          (((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
            (β v + β (0 : b.K))) = β v
        rw [map_zero, add_zero, ← mul_assoc, ← RCLike.ofReal_mul,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', RCLike.ofReal_one, one_mul]
      pyth := fun v => by
        have hp_pos : 0 < p := GridSpec.p_pos
        have h2p_pos : 0 < (2 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by norm_num) _
        have hpow : ∀ u : b.K, ‖(((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • u‖ ^ p = 2 * ‖u‖ ^ p := by
          intro u
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos h2p_pos,
            Real.mul_rpow h2p_pos.le (norm_nonneg u), ← Real.rpow_mul (by norm_num),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        change (‖(((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pm v‖ ^ p +
          ‖(((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pp v‖ ^ p) / 2 ≤ ‖v‖ ^ p
        rw [hpow, hpow]
        have hpair : ‖Pm v‖ ^ p + ‖Pp v‖ ^ p ≤ ‖v‖ ^ p :=
          G.norm_Prow_pair_rpow_le hrm_ne_rp v
        linarith
      pyth_dual := fun w => by
        set q := Real.conjExponent p
        have hq_pos : 0 < q := hp_conj_pos
        have h2q_pos : 0 < (2 : ℝ) ^ (1 / q) := Real.rpow_pos_of_pos (by norm_num) _
        have hpow : ∀ φ : StrongDual 𝕜 b.K, ‖(((2 : ℝ) ^ (1 / q) : ℝ) : 𝕜) • φ‖ ^ q = 2 * ‖φ‖ ^ q := by
          intro φ
          rw [norm_smul, RCLike.norm_ofReal, abs_of_pos h2q_pos,
            Real.mul_rpow h2q_pos.le (norm_nonneg φ), ← Real.rpow_mul (by norm_num),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        change (‖(((2 : ℝ) ^ (1 / q) : ℝ) : 𝕜) • w.comp Jm.toContinuousLinearMap‖ ^ q +
          ‖(((2 : ℝ) ^ (1 / q) : ℝ) : 𝕜) • w.comp Jp.toContinuousLinearMap‖ ^ q) / 2 ≤ ‖w‖ ^ q
        rw [hpow, hpow]
        have hpair : ‖w.comp Jm.toContinuousLinearMap‖ ^ q +
            ‖w.comp Jp.toContinuousLinearMap‖ ^ q ≤ ‖w‖ ^ q :=
          G.norm_dual_Jrow_pair_rpow_le hrm_ne_rp w
        linarith
      sep := sep_fn
      sep_sub := fun Ap Am Bp Bm => by
        apply ContinuousLinearMap.ext; intro v
        change (Jp (Ap (Pp v)) + Jm (Am (Pm v))) - (Jp (Bp (Pp v)) + Jm (Bm (Pm v))) =
          Jp ((Ap - Bp) (Pp v)) + Jm ((Am - Bm) (Pm v))
        rw [sub_apply, sub_apply, map_sub, map_sub]
        abel
      norm_sep_le := fun Ap Am {M'} hAp hAm => by
        have hM'0 : 0 ≤ M' := le_trans (norm_nonneg _) hAp
        refine ContinuousLinearMap.opNorm_le_bound _ hM'0 fun v => ?_
        have hp_pos : 0 < p := GridSpec.p_pos
        have hsum_eq : ‖sep_fn Ap Am v‖ ^ p = ‖Am (Pm v)‖ ^ p + ‖Ap (Pp v)‖ ^ p := by
          change ‖Jp (Ap (Pp v)) + Jm (Am (Pm v))‖ ^ p = _
          rw [add_comm]
          exact G.norm_Jrow_pair_rpow_eq hrm_ne_rp _ _
        have hle_p : ‖Am (Pm v)‖ ^ p + ‖Ap (Pp v)‖ ^ p ≤ (M' * ‖v‖) ^ p := by
          rw [Real.mul_rpow hM'0 (norm_nonneg v)]
          calc ‖Am (Pm v)‖ ^ p + ‖Ap (Pp v)‖ ^ p
              ≤ (M' * ‖Pm v‖) ^ p + (M' * ‖Pp v‖) ^ p :=
                add_le_add (Real.rpow_le_rpow (norm_nonneg _) (Am.le_of_opNorm_le hAm _) hp_pos.le)
                  (Real.rpow_le_rpow (norm_nonneg _) (Ap.le_of_opNorm_le hAp _) hp_pos.le)
            _ = M' ^ p * (‖Pm v‖ ^ p + ‖Pp v‖ ^ p) := by
                rw [Real.mul_rpow hM'0 (norm_nonneg _), Real.mul_rpow hM'0 (norm_nonneg _)]; ring
            _ ≤ M' ^ p * ‖v‖ ^ p :=
                mul_le_mul_of_nonneg_left (G.norm_Prow_pair_rpow_le hrm_ne_rp v)
                  (Real.rpow_nonneg hM'0 p)
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp_pos).mp (hsum_eq ▸ hle_p)
      eval_sep := fun Ap Am v w => by
        have h2pq : (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
            (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) = (2 : 𝕜) := by
          rw [← RCLike.ofReal_mul, mul_comm ((2 : ℝ) ^ (1 / Real.conjExponent p)),
            two_rpow_p_mul_q (p := p)]
          exact RCLike.ofReal_ofNat 2
        have hmap : ∀ (r : Fin G.r_star) (A : b.K →L[𝕜] b.K) (u : b.K) (c : 𝕜),
            w ((G.Jrow r) (A (c • u))) = c * w ((G.Jrow r) (A u)) := fun r A u c => by
          have h1 : A (c • u) = c • A u := map_smul A c u
          have h2 : (G.Jrow r) (c • A u) = c • (G.Jrow r) (A u) := map_smul (G.Jrow r) c (A u)
          have h3 : w (c • (G.Jrow r) (A u)) = c * w ((G.Jrow r) (A u)) :=
            (w.map_smul c _).trans (smul_eq_mul c _)
          exact (congrArg (fun x => w ((G.Jrow r) x)) h1).trans
            ((congrArg w h2).trans h3)
        change w (Jp (Ap (Pp v)) + Jm (Am (Pm v))) =
          ((((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
              w (Jp (Ap ((((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pp v))) +
           (((2 : ℝ) ^ (1 / Real.conjExponent p) : ℝ) : 𝕜) *
              w (Jm (Am ((((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pm v)))) / (2 : 𝕜)
        have hw_add : w (Jp (Ap (Pp v)) + Jm (Am (Pm v))) =
            w (Jp (Ap (Pp v))) + w (Jm (Am (Pm v))) :=
          w.map_add _ _
        have hp_map : w (Jp (Ap ((((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pp v))) =
            (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) * w (Jp (Ap (Pp v))) :=
          hmap rp Ap (Pp v) _
        have hm_map : w (Jm (Am ((((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) • Pm v))) =
            (((2 : ℝ) ^ (1 / p) : ℝ) : 𝕜) * w (Jm (Am (Pm v))) :=
          hmap rm Am (Pm v) _
        rw [hw_add, hp_map, hm_map,
          ← mul_assoc, h2pq, ← mul_assoc, h2pq, ← mul_add, mul_div_cancel_left₀ _ two_ne_zero]
      τ_curr := τ
      η_next := η
      θ_curr := θ
      θ_next := 2 * θ / lam
      ν_next := ν
      hτ_pos := hτ0
      hτ_le := hτ1
      hη_pos := hη0
      hη_le := hη1
      hθ_curr_pos := hθ0
      hθ_curr_le := hθ1
      hθ_next_pos := hθ_next_pos
      hθ_next_le := hθ_next_le
      hν_pos := hν_pos
      inter_primal := fun g hg => by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hη0.le (polyL1Norm_nonneg g)) fun v => ?_
        have heq2 : (aeval G.S g ∘L V.toContinuousLinearMap -
            V.toContinuousLinearMap ∘L aeval b.t g) v = (aeval G.S g - aeval G.D g) (V v) := by
          change (aeval G.S g) (V v) - V ((aeval b.t g) v) = (aeval G.S g) (V v) - (aeval G.D g) (V v)
          congr 1
          change ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (Jm (aeval b.t g v) + Jp (aeval b.t g v)) =
            (aeval G.D g) (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (Jm v + Jp v))
          rw [map_smul, map_add,
            show (aeval G.D g) (Jm v) = Jm (aeval b.t g v) from G.aeval_D_Jrow_copy rm hrm_copy g v,
            show (aeval G.D g) (Jp v) = Jp (aeval b.t g v) from G.aeval_D_Jrow_copy rp hrp_copy g v]
        change ‖(aeval G.S g ∘L V.toContinuousLinearMap -
            V.toContinuousLinearMap ∘L aeval b.t g) v‖ ≤ η * polyL1Norm g * ‖v‖
        rw [heq2]
        simpa [V.norm_map] using (aeval G.S g - aeval G.D g).le_of_opNorm_le (h22.1 g hg) (V v)
      inter_dual := fun g hg β => by
        have h2q_pos : 0 < (2 : ℝ) ^ (1 / Real.conjExponent p) := Real.rpow_pos_of_pos (by norm_num) _
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg hη0.le (polyL1Norm_nonneg g)) (norm_nonneg β)) fun x => ?_
        have heq : ((V_dual β).comp (aeval G.S g) - V_dual (β.comp (aeval b.t g))) x =
            ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
              (β (Pm ((aeval G.S g - aeval G.D g) x)) + β (Pp ((aeval G.S g - aeval G.D g) x))) := by
          let x' : G.E := x
          have hPm : aeval b.t g (Pm x') = Pm (aeval G.D g x') :=
            (G.Prow_aeval_D_copy rm hrm_copy g x').symm
          have hPp : aeval b.t g (Pp x') = Pp (aeval G.D g x') :=
            (G.Prow_aeval_D_copy rp hrp_copy g x').symm
          change ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
              (β (Pm (aeval G.S g x')) + β (Pp (aeval G.S g x'))) -
            ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
              (β (aeval b.t g (Pm x')) + β (aeval b.t g (Pp x'))) =
            ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) *
              (β (Pm ((aeval G.S g - aeval G.D g) x')) + β (Pp ((aeval G.S g - aeval G.D g) x')))
          rw [hPm, hPp]
          simp only [ContinuousLinearMap.sub_apply, map_sub]
          ring
        change ‖((V_dual β).comp (aeval G.S g) - V_dual (β.comp (aeval b.t g))) x‖ ≤
          η * polyL1Norm g * ‖β‖ * ‖x‖
        rw [heq, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr h2q_pos)]
        set y := (aeval G.S g - aeval G.D g) x
        have h1 : ‖β (Pm y) + β (Pp y)‖ ≤ ‖β‖ * (‖Pm y‖ + ‖Pp y‖) :=
          (norm_add_le _ _).trans (by
            have := β.le_opNorm (Pm y); have := β.le_opNorm (Pp y); linarith)
        have h2 := add_le_two_rpow_inv_q_mul_lp (p := p) (norm_nonneg (Pm y)) (norm_nonneg (Pp y))
        have hp : 0 < p := GridSpec.p_pos (p := p)
        have h3 : (‖Pm y‖ ^ p + ‖Pp y‖ ^ p) ^ (1 / p) ≤ ‖y‖ := by
          have hr := Real.rpow_le_rpow
            (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
            (G.norm_Prow_pair_rpow_le hrm_ne_rp y) (one_div_nonneg.mpr hp.le)
          rwa [← Real.rpow_mul (norm_nonneg y), mul_one_div_cancel hp.ne',
            Real.rpow_one] at hr
        have hy : ‖y‖ ≤ η * polyL1Norm g * ‖x‖ :=
          (aeval G.S g - aeval G.D g).le_of_opNorm_le (h22.1 g hg) x
        calc ((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ * ‖β (Pm y) + β (Pp y)‖
            ≤ ((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ *
                (‖β‖ * ((2 : ℝ) ^ (1 / Real.conjExponent p) * ‖y‖)) :=
              mul_le_mul_of_nonneg_left
                (h1.trans (mul_le_mul_of_nonneg_left
                  (h2.trans (mul_le_mul_of_nonneg_left h3 h2q_pos.le)) (norm_nonneg _)))
                (inv_nonneg.mpr h2q_pos.le)
          _ = ‖β‖ * ‖y‖ := by field_simp [h2q_pos.ne']
          _ ≤ ‖β‖ * (η * polyL1Norm g * ‖x‖) := mul_le_mul_of_nonneg_left hy (norm_nonneg _)
          _ = η * polyL1Norm g * ‖β‖ * ‖x‖ := by ring
      aeval_norm := fun g hg => h22.2.1 g hg
      split_test := hsplit_test
      reach := reach_opt
      conv := none
      dim_ge_two_mul := by
        change 2 * d ≤ 2 * d * P
        nlinarith
      coord := StepCoord.sep (2 * d) P rfl (by omega)
        (LinearIsometryEquiv.refl 𝕜 G.E)
        rfl
        (fun _ _ => rfl)
        (fun v r i => by
          let r' : Fin G.r_star := r
          let i' : Fin G.c := i
          have hrm := GridSpec.Jrow_apply G rm r' i' v
          have hrp := GridSpec.Jrow_apply G rp r' i' v
          change (((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) *
            ((G.Jrow rm v).ofLp (r', i') + (G.Jrow rp v).ofLp (r', i'))) = _
          rw [hrm, hrp]
          by_cases h1 : r.val = 0
          · have hr1 : r' = rm := Fin.ext h1
            subst hr1
            by_cases hi : i.val < d
            · simp [r', i', h1, hi, hrm_ne_rp, hGd, d, rm, rp]; exact Or.inl rfl
            · simp [r', i', h1, hi, hrm_ne_rp, hGd, d]
          · by_cases h2 : r.val = d
            · have hr2 : r' = rp := Fin.ext h2
              subst hr2
              by_cases hi : i.val < d
              · simp [r', i', h1, h2, hi, hrm_ne_rp.symm, hGd, d, rm, rp]; exact Or.inl rfl
              · simp [r', i', h1, h2, hi, hrm_ne_rp.symm, hGd, d]
            · have hr1 : r' ≠ rm := fun h => h1 (congrArg Fin.val h)
              have hr2 : r' ≠ rp := fun h => h2 (congrArg Fin.val h)
              simp [r', i', hr1, hr2, h1, h2, d])
        (fun β u => by
          dsimp [V_dual, sepVDual, Pm, Pp, GridSpec.Prow, rm, rp, d]
          rfl)},
    rfl, rfl, rfl, rfl, rfl,
    by change minDim ≤ 2 * d * P; nlinarith,
    hreach_some, rfl, trivial⟩

end SeparationHelpers

end InvariantSubset
