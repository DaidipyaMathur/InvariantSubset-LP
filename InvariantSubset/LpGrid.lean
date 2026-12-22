/-
Copyright (c) 2026 Daidipya Mathur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import InvariantSubset.Block

@[expose] public section

/-!
# `ℓ^p` Row Grids (Core Finite-Dimensional Engine)

Formalizes Section 2 (Lemmas 2.1 and 2.2) of Badea–Calderaro–Noor–Reis (arXiv:2612.17942)
on `PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin c => 𝕜)` for generic `[RCLike 𝕜]`
and `1 < p < ∞`, using Banach-space duality in place of Hilbert adjoints.
-/

open Polynomial Module

noncomputable section

namespace InvariantSubset

instance fact_one_le_ofReal {p : ℝ} [Fact (1 < p)] : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Fact.out : 1 < p).le⟩

/-- Classification of a row head in a grid. -/
inductive RowKind {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 ≤ ENNReal.ofReal p)]
    (b : Block (ENNReal.ofReal p) 𝕜) (l : ℕ) where
  | copy (s : ℝ) (hs : 0 < s)
  | recomp (nr : ℕ) (hnr1 : 1 ≤ nr) (hnr2 : nr ≤ b.d)
      (a : 𝕜[X]) (ha : a.natDegree ≤ l) (Γ : ℝ) (hΓ : 0 < Γ)

/-- Specification of an `ℓ^p` row grid attached to a block `b`. -/
structure GridSpec (p : ℝ) (𝕜 : Type) [RCLike 𝕜] [Fact (1 < p)] where
  b : Block (ENNReal.ofReal p) 𝕜
  r_star : ℕ
  hr_star : 1 ≤ r_star
  l : ℕ
  hl : 1 ≤ l
  c : ℕ
  hc : b.d + l + 1 ≤ c
  ρ : ℝ
  hρ : 1 < ρ
  rowKind : Fin r_star → RowKind b l
  row0_copy : ∃ (s : ℝ) (hs : 0 < s), rowKind ⟨0, hr_star⟩ = RowKind.copy s hs
  γ : Fin r_star → ℝ
  hγ : ∀ r : Fin r_star, 0 < γ r

namespace GridSpec

variable {p : ℝ} {𝕜 : Type} [RCLike 𝕜] [Fact (1 < p)]

theorem p_pos : 0 < p := lt_trans zero_lt_one (Fact.out : 1 < p)

theorem ofReal_p_ne_zero : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr p_pos).ne'

omit [Fact (1 < p)] in
theorem ofReal_p_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top

theorem ofReal_p_toReal : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal p_pos.le

/-- Ambient `ℓ^p` grid space `E = ℓ^p(Fin r_star × Fin c, 𝕜)`. -/
abbrev E (G : GridSpec p 𝕜) : Type :=
  PiLp (ENNReal.ofReal p) (fun _ : Fin G.r_star × Fin G.c => 𝕜)

/-- Head length `n_r` of row `r` (`b.d` for copy heads, `nr` for recursion heads). -/
def headLen (G : GridSpec p 𝕜) (r : Fin G.r_star) : ℕ :=
  match G.rowKind r with
  | RowKind.copy _ _ => G.b.d
  | RowKind.recomp nr _ _ _ _ _ _ => nr

theorem one_le_headLen (G : GridSpec p 𝕜) (r : Fin G.r_star) : 1 ≤ G.headLen r := by
  unfold headLen
  cases G.rowKind r with
  | copy _ _ => exact G.b.hd
  | recomp _ hnr1 _ _ _ _ _ => exact hnr1

theorem headLen_le_d (G : GridSpec p 𝕜) (r : Fin G.r_star) : G.headLen r ≤ G.b.d := by
  unfold headLen
  cases G.rowKind r with
  | copy _ _ => exact le_rfl
  | recomp _ _ hnr2 _ _ _ _ => exact hnr2

theorem headLen_lt_c (G : GridSpec p 𝕜) (r : Fin G.r_star) : G.headLen r < G.c := by
  have := G.headLen_le_d r
  have := G.hc
  have := G.hl
  omega

theorem d_lt_c (G : GridSpec p 𝕜) : G.b.d < G.c := by
  have := G.hc; have := G.hl; omega

theorem c_pos (G : GridSpec p 𝕜) : 0 < G.c :=
  lt_of_lt_of_le (Nat.zero_lt_of_lt G.b.hd) G.d_lt_c.le

/-- Predicate: row `r` has a copy head. -/
def IsCopy (G : GridSpec p 𝕜) (r : Fin G.r_star) : Prop :=
  ∃ (s : ℝ) (hs : 0 < s), G.rowKind r = RowKind.copy s hs

/-- Standard coordinate basis vector `φ_{r, i}`. -/
def phi (G : GridSpec p 𝕜) (r : Fin G.r_star) (i : Fin G.c) : G.E :=
  WithLp.toLp (ENNReal.ofReal p) (Pi.single (r, i) (1 : 𝕜))

theorem phi_apply (G : GridSpec p 𝕜) (r r' : Fin G.r_star) (i i' : Fin G.c) :
    (G.phi r i).ofLp (r', i') = if r' = r ∧ i' = i then (1 : 𝕜) else 0 := by
  simp only [phi, Pi.single_apply, Prod.mk.injEq]

theorem norm_phi (G : GridSpec p 𝕜) (r : Fin G.r_star) (i : Fin G.c) :
    ‖G.phi r i‖ = 1 := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ofReal_p_toReal]; exact p_pos
  rw [PiLp.norm_eq_sum hp_pos]
  rw [Finset.sum_eq_single (r, i)]
  · simp [phi, Real.one_rpow]
  · intro x _ hx
    simp [phi, hx, Real.zero_rpow hp_pos.ne']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Norm of a coordinate evaluation: `‖x (r, i)‖ ≤ ‖x‖`. -/
theorem norm_coord_le (G : GridSpec p 𝕜) (x : G.E) (r : Fin G.r_star) (i : Fin G.c) :
    ‖x.ofLp (r, i)‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x (r, i)

/-- Gap vector `g_{r, i} = γ_r ρ^i φ_{r, i}`. -/
def gapVec (G : GridSpec p 𝕜) (r : Fin G.r_star) (i : Fin G.c) : G.E :=
  ((G.γ r * G.ρ ^ i.val : ℝ) : 𝕜) • G.phi r i

theorem norm_gapVec (G : GridSpec p 𝕜) (r : Fin G.r_star) (i : Fin G.c) :
    ‖G.gapVec r i‖ = G.γ r * G.ρ ^ i.val := by
  rw [gapVec, norm_smul, G.norm_phi, mul_one, RCLike.norm_ofReal,
    abs_of_pos (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _))]

/-- Isometric embedding `J_r : K →ₗᵢ[𝕜] E` onto the first `b.d` coordinates of row `r`. -/
def Jrow (G : GridSpec p 𝕜) (r : Fin G.r_star) : G.b.K →ₗᵢ[𝕜] G.E where
  toFun v := WithLp.toLp (ENNReal.ofReal p) fun idx =>
    if h : idx.1 = r ∧ idx.2.val < G.b.d then (G.b.e_coord v).ofLp ⟨idx.2.val, h.2⟩ else 0
  map_add' u v := by
    ext idx; simp only [map_add, PiLp.add_apply]; split_ifs <;> simp
  map_smul' a v := by
    ext idx; simp only [map_smul, PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  norm_map' v := by
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ofReal_p_toReal]; exact p_pos
    rw [← G.b.e_coord.norm_map v]
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    congr 1
    let emb : Fin G.b.d ↪ Fin G.r_star × Fin G.c :=
      ⟨fun i => (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
       fun i j h => Fin.ext (congrArg (fun x => x.2.val) h)⟩
    symm
    calc ∑ i : Fin G.b.d, ‖(G.b.e_coord v).ofLp i‖ ^ (ENNReal.ofReal p).toReal
        = ∑ idx ∈ Finset.univ.map emb,
            ‖(if h : idx.1 = r ∧ idx.2.val < G.b.d
              then (G.b.e_coord v).ofLp ⟨idx.2.val, h.2⟩ else 0)‖ ^ (ENNReal.ofReal p).toReal := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [emb, Function.Embedding.coeFn_mk]
            rw [dite_eq_left ⟨rfl, i.isLt⟩]
            rfl
      _ = ∑ idx : Fin G.r_star × Fin G.c,
            ‖(if h : idx.1 = r ∧ idx.2.val < G.b.d
              then (G.b.e_coord v).ofLp ⟨idx.2.val, h.2⟩ else 0)‖ ^ (ENNReal.ofReal p).toReal := by
            refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hidx => ?_
            have hnot : ¬ (idx.1 = r ∧ idx.2.val < G.b.d) := by
              rintro ⟨h1, h2⟩
              apply hidx
              rw [Finset.mem_map]
              exact ⟨⟨idx.2.val, h2⟩, Finset.mem_univ _, Prod.ext h1.symm (Fin.ext rfl)⟩
            simp [hnot, Real.zero_rpow hp_pos.ne']

theorem Jrow_apply (G : GridSpec p 𝕜) (r r' : Fin G.r_star) (i : Fin G.c) (v : G.b.K) :
    (G.Jrow r v).ofLp (r', i) =
      if h : r' = r ∧ i.val < G.b.d then (G.b.e_coord v).ofLp ⟨i.val, h.2⟩ else 0 := rfl

/-- Coordinate projection `P_r : E →L[𝕜] K` extracting the first `b.d` coordinates of row `r`. -/
def Prow (G : GridSpec p 𝕜) (r : Fin G.r_star) : G.E →L[𝕜] G.b.K :=
  let L : G.E →ₗ[𝕜] G.b.K :=
    { toFun := fun x => G.b.e_coord.symm
        (WithLp.toLp (ENNReal.ofReal p) fun i => x.ofLp (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩))
      map_add' := fun x y => by simp [← map_add]; rfl
      map_smul' := fun a x => by simp [← map_smul]; rfl }
  L.mkContinuous 1 fun x => by
    rw [one_mul]
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ofReal_p_toReal]; exact p_pos
    change ‖G.b.e_coord.symm _‖ ≤ ‖x‖
    rw [G.b.e_coord.symm.norm_map, PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
      (by positivity : 0 ≤ 1 / (ENNReal.ofReal p).toReal)
    let emb : Fin G.b.d ↪ Fin G.r_star × Fin G.c :=
      ⟨fun i => (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
       fun i j h => Fin.ext (congrArg (fun z => z.2.val) h)⟩
    calc ∑ i : Fin G.b.d, ‖x.ofLp (emb i)‖ ^ (ENNReal.ofReal p).toReal
        = ∑ idx ∈ Finset.univ.map emb, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal :=
            (Finset.sum_map Finset.univ emb (fun idx => ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal)).symm
      _ ≤ ∑ idx : Fin G.r_star × Fin G.c, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem norm_Prow_le_one (G : GridSpec p 𝕜) (r : Fin G.r_star) : ‖G.Prow r‖ ≤ 1 := by
  unfold Prow
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem Prow_Jrow_self (G : GridSpec p 𝕜) (r : Fin G.r_star) (v : G.b.K) :
    G.Prow r (G.Jrow r v) = v := by
  change G.b.e_coord.symm _ = v
  apply G.b.e_coord.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  simp [Jrow_apply, i.isLt]

theorem Prow_Jrow_of_ne (G : GridSpec p 𝕜) {r₁ r₂ : Fin G.r_star} (h : r₁ ≠ r₂) (v : G.b.K) :
    G.Prow r₁ (G.Jrow r₂ v) = 0 := by
  change G.b.e_coord.symm _ = 0
  apply G.b.e_coord.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_zero]
  ext i
  simp [Jrow_apply, h]

theorem Prow_phi_of_ne_row (G : GridSpec p 𝕜) {r₁ r₂ : Fin G.r_star} (h : r₁ ≠ r₂) (i : Fin G.c) :
    G.Prow r₁ (G.phi r₂ i) = 0 := by
  change G.b.e_coord.symm _ = 0
  apply G.b.e_coord.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_zero]
  ext j
  simp [phi_apply, h]

theorem Prow_phi_of_ge_d (G : GridSpec p 𝕜) (r : Fin G.r_star) {i : Fin G.c} (hi : G.b.d ≤ i.val) :
    G.Prow r (G.phi r i) = 0 := by
  change G.b.e_coord.symm _ = 0
  apply G.b.e_coord.injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_zero]
  ext j
  simp only [phi_apply, true_and, WithLp.ofLp_zero, Pi.zero_apply]
  split_ifs with h
  · have : j.val = i.val := congrArg Fin.val h
    omega
  · rfl

theorem Prow_gapVec_of_ge_d (G : GridSpec p 𝕜) (r : Fin G.r_star) {i : Fin G.c} (hi : G.b.d ≤ i.val) :
    G.Prow r (G.gapVec r i) = 0 := by
  rw [gapVec, map_smul, G.Prow_phi_of_ge_d r hi, smul_zero]

/-! ### Chain basis `h_{r, i}` -/

/-- Recursive construction of the chain vectors `h r i` (`0` for `r ≥ r_star`). -/
def chainVec (G : GridSpec p 𝕜) : ℕ → Fin G.c → G.E
  | 0, i =>
      match G.rowKind ⟨0, G.hr_star⟩ with
      | RowKind.copy s _ =>
          if hi : i.val < G.b.d then
            (s : 𝕜) • G.Jrow ⟨0, G.hr_star⟩ ((G.b.t ^ i.val) G.b.e)
          else
            G.gapVec ⟨0, G.hr_star⟩ i
      | RowKind.recomp _ _ _ _ _ _ _ => 0
  | r + 1, i =>
      if hr : r + 1 < G.r_star then
        let rf : Fin G.r_star := ⟨r + 1, hr⟩
        match G.rowKind rf with
        | RowKind.copy s _ =>
            if hi : i.val < G.b.d then
              (s : 𝕜) • G.Jrow rf ((G.b.t ^ i.val) G.b.e)
            else
              G.gapVec rf i
        | RowKind.recomp nr _ _ a _ Γ _ =>
            if hi : i.val < nr then
              (∑ j : Fin (G.l + 1),
                a.coeff j.val •
                  chainVec G r ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩) +
              (Γ : 𝕜) • G.phi rf i
            else
              G.gapVec rf i
      else 0

theorem chainVec_of_ge (G : GridSpec p 𝕜) {r : ℕ} (hr : G.r_star ≤ r) (i : Fin G.c) :
    G.chainVec r i = 0 := by
  cases r with
  | zero => exact absurd G.hr_star (not_le_of_gt (by omega))
  | succ r => unfold chainVec; simp [not_lt.mpr hr]

theorem chainVec_copy_head (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) {i : Fin G.c} (hi : i.val < G.b.d) :
    G.chainVec r.val i = (s : 𝕜) • G.Jrow r ((G.b.t ^ i.val) G.b.e) := by
  cases r with
  | mk rval hr =>
      cases rval with
      | zero => unfold chainVec; simp [hk, hi]
      | succ r => unfold chainVec; simp [hr, hk, hi]

theorem chainVec_copy_gap (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) {i : Fin G.c} (hi : G.b.d ≤ i.val) :
    G.chainVec r.val i = G.gapVec r i := by
  cases r with
  | mk rval hr =>
      cases rval with
      | zero => unfold chainVec; simp [hk, not_lt.mpr hi]
      | succ r => unfold chainVec; simp [hr, hk, not_lt.mpr hi]

theorem chainVec_rec_head (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ)
    {i : Fin G.c} (hi : i.val < nr) :
    G.chainVec r.val i =
      (∑ j : Fin (G.l + 1),
        a.coeff j.val • G.chainVec (r.val - 1) ⟨i.val + j.val, by
          have := G.hc; have := j.isLt; omega⟩) +
      (Γ : 𝕜) • G.phi r i := by
  cases r with
  | mk rval hr =>
      cases rval with
      | zero =>
          obtain ⟨s, hs, h0⟩ := G.row0_copy
          rw [h0] at hk; cases hk
      | succ r =>
          conv_lhs => unfold chainVec
          dsimp only
          rw [dite_eq_left hr, hk]
          dsimp only
          rw [dite_eq_left hi, Nat.add_sub_cancel]

theorem chainVec_rec_gap (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ)
    {i : Fin G.c} (hi : nr ≤ i.val) :
    G.chainVec r.val i = G.gapVec r i := by
  cases r with
  | mk rval hr =>
      cases rval with
      | zero =>
          obtain ⟨s, hs, h0⟩ := G.row0_copy
          rw [h0] at hk; cases hk
      | succ r =>
          unfold chainVec
          simp [hr, hk, not_lt.mpr hi]

theorem chainVec_gap (G : GridSpec p 𝕜) (r : Fin G.r_star) {i : Fin G.c}
    (hi : G.headLen r ≤ i.val) : G.chainVec r.val i = G.gapVec r i := by
  cases hk : G.rowKind r with
  | copy s hs =>
      simp only [headLen, hk] at hi
      exact G.chainVec_copy_gap r hk hi
  | recomp nr hnr1 hnr2 a ha Γ hΓ =>
      simp only [headLen, hk] at hi
      exact G.chainVec_rec_gap r hk hi

/-- Every chain vector of row `r` vanishes on all rows `r' > r`. -/
theorem chainVec_eq_zero_of_lt (G : GridSpec p 𝕜) (r : ℕ) (i : Fin G.c)
    {r' : Fin G.r_star} (hrr' : r < r'.val) (i' : Fin G.c) :
    (G.chainVec r i).ofLp (r', i') = 0 := by
  induction r generalizing i with
  | zero =>
      obtain ⟨s, hs, hk⟩ := G.row0_copy
      have h0 : (⟨0, G.hr_star⟩ : Fin G.r_star) ≠ r' := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      by_cases hi : i.val < G.b.d
      · rw [G.chainVec_copy_head ⟨0, G.hr_star⟩ hk hi]
        simp [Jrow_apply, h0.symm]
      · rw [G.chainVec_copy_gap ⟨0, G.hr_star⟩ hk (not_lt.mp hi)]
        simp [gapVec, phi_apply, h0.symm]
  | succ r ih =>
      by_cases hr : r + 1 < G.r_star
      · let rf : Fin G.r_star := ⟨r + 1, hr⟩
        have hne : r' ≠ rf := fun h => by
          have := congrArg Fin.val h; simp [rf] at this; omega
        cases hk : G.rowKind rf with
        | copy s hs =>
            by_cases hi : i.val < G.b.d
            · rw [G.chainVec_copy_head rf hk hi]; simp [Jrow_apply, hne]
            · rw [G.chainVec_copy_gap rf hk (not_lt.mp hi)]; simp [gapVec, phi_apply, hne]
        | recomp nr hnr1 hnr2 a ha Γ hΓ =>
            by_cases hi : i.val < nr
            · rw [G.chainVec_rec_head rf hk hi]
              simp only [PiLp.add_apply, PiLp.smul_apply,
                WithLp.ofLp_sum, Finset.sum_apply, phi_apply, hne, false_and, ↓reduceIte,
                smul_zero, add_zero]
              refine Finset.sum_eq_zero fun j _ => ?_
              have hrf : rf.val - 1 = r := rfl
              rw [hrf, ih _ (by omega), smul_zero]
            · rw [G.chainVec_rec_gap rf hk (not_lt.mp hi)]; simp [gapVec, phi_apply, hne]
      · rw [G.chainVec_of_ge (not_lt.mp hr)]; simp

/-- The chain vectors `{h_{r, i}}` are linearly independent. -/
theorem linearIndependent_chainVec (G : GridSpec p 𝕜) :
    LinearIndependent 𝕜 (fun idx : Fin G.r_star × Fin G.c => G.chainVec idx.1.val idx.2) := by
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  have hzero : ∀ k : ℕ, ∀ r : Fin G.r_star, G.r_star - 1 - r.val ≤ k →
      ∀ i : Fin G.c, α (r, i) = 0 := by
    intro k
    induction k with
    | zero =>
        intro r hr
        have hrow : ∀ i' : Fin G.c,
            ∑ i : Fin G.c, α (r, i) • (G.chainVec r.val i).ofLp (r, i') = 0 := by
          intro i'
          have ev := congrArg (fun x : G.E => x.ofLp (r, i')) hsum
          simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, WithLp.ofLp_zero,
            Pi.zero_apply] at ev
          rw [Fintype.sum_prod_type] at ev
          rw [Finset.sum_eq_single r] at ev
          · exact ev
          · intro r' _ hne
            have hlt : r'.val < r.val := by
              have := r'.isLt; have := r.isLt; omega
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [G.chainVec_eq_zero_of_lt r'.val i hlt i', smul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        cases hk : G.rowKind r with
        | copy s hs =>
            have hs0 : (s : 𝕜) ≠ 0 := by exact_mod_cast hs.ne'
            have hgap : ∀ i : Fin G.c, G.b.d ≤ i.val → α (r, i) = 0 := by
              intro i hi
              have ev := hrow i
              rw [Finset.sum_eq_single i] at ev
              · rw [G.chainVec_copy_gap r hk hi] at ev
                have hγ0 : G.γ r ≠ 0 := (G.hγ r).ne'
                have hρ0 : G.ρ ≠ 0 := (lt_trans zero_lt_one G.hρ).ne'
                simp [gapVec, phi_apply, hγ0, hρ0] at ev
                exact ev
              · intro j _ hji
                by_cases hj : j.val < G.b.d
                · rw [G.chainVec_copy_head r hk hj]
                  simp [Jrow_apply, not_lt.mpr hi]
                · rw [G.chainVec_copy_gap r hk (not_lt.mp hj)]
                  simp [gapVec, phi_apply, hji.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hhead : ∑ j : Fin G.b.d,
                α (r, ⟨j.val, lt_trans j.isLt G.d_lt_c⟩) • G.b.basis_cyclic j = 0 := by
              apply G.b.e_coord.injective
              rw [map_zero, map_sum]
              ext j
              have ev := hrow ⟨j.val, lt_trans j.isLt G.d_lt_c⟩
              have hsplit : ∑ i : Fin G.c, α (r, i) •
                  (G.chainVec r.val i).ofLp (r, ⟨j.val, lt_trans j.isLt G.d_lt_c⟩) =
                  ∑ k : Fin G.b.d, α (r, ⟨k.val, lt_trans k.isLt G.d_lt_c⟩) •
                    ((s : 𝕜) • (G.b.e_coord (G.b.basis_cyclic k)).ofLp j) := by
                let emb : Fin G.b.d ↪ Fin G.c :=
                  ⟨fun k => ⟨k.val, lt_trans k.isLt G.d_lt_c⟩,
                   fun k₁ k₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
                · rw [Finset.sum_map]
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [G.chainVec_copy_head r hk k.isLt, PiLp.smul_apply, Jrow_apply,
                    dite_eq_left ⟨rfl, j.isLt⟩, G.b.basis_cyclic_apply]
                  simp only [smul_eq_mul]
                  change α (r, ⟨k.val, _⟩) * ((s : 𝕜) * (G.b.e_coord ((G.b.t ^ k.val) G.b.e)).ofLp j) = _
                  ring
                · intro i _ hi
                  have hge : G.b.d ≤ i.val := by
                    by_contra hlt
                    apply hi
                    rw [Finset.mem_map]
                    exact ⟨⟨i.val, not_le.mp hlt⟩, Finset.mem_univ _, rfl⟩
                  rw [hgap i hge, zero_smul]
              rw [hsplit] at ev
              have hsc : (s : 𝕜) • (∑ k : Fin G.b.d,
                  α (r, ⟨k.val, lt_trans k.isLt G.d_lt_c⟩) •
                    (G.b.e_coord (G.b.basis_cyclic k)).ofLp j) = 0 := by
                rw [Finset.smul_sum]
                convert ev using 2 with k
                simp [mul_left_comm]
              have h0 := (smul_eq_zero.mp hsc).resolve_left hs0
              simpa [WithLp.ofLp_sum, Finset.sum_apply, map_smul] using h0
            have hlin := Fintype.linearIndependent_iff.mp G.b.basis_cyclic.linearIndependent
              (fun j : Fin G.b.d => α (r, ⟨j.val, lt_trans j.isLt G.d_lt_c⟩)) hhead
            intro i
            by_cases hi : i.val < G.b.d
            · exact hlin ⟨i.val, hi⟩
            · exact hgap i (not_lt.mp hi)
        | recomp nr hnr1 hnr2 a ha Γ hΓ =>
            intro i
            have ev := hrow i
            rw [Finset.sum_eq_single i] at ev
            · by_cases hi : i.val < nr
              · rw [G.chainVec_rec_head r hk hi] at ev
                have hr_pos : 1 ≤ r.val := by
                  by_contra h0
                  have hr0 : r = ⟨0, G.hr_star⟩ := Fin.ext (by dsimp; omega)
                  obtain ⟨s, hs, h0k⟩ := G.row0_copy
                  rw [hr0, h0k] at hk; cases hk
                have hprev : (∑ j : Fin (G.l + 1),
                    a.coeff j.val • G.chainVec (r.val - 1)
                      ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩).ofLp (r, i) = 0 := by
                  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  rw [G.chainVec_eq_zero_of_lt (r.val - 1) _ (by omega) i, smul_zero]
                have hΓ0 : Γ ≠ 0 := hΓ.ne'
                simp [PiLp.add_apply, hprev, phi_apply, hΓ0] at ev
                exact ev
              · rw [G.chainVec_rec_gap r hk (not_lt.mp hi)] at ev
                have hγ0 : G.γ r ≠ 0 := (G.hγ r).ne'
                have hρ0 : G.ρ ≠ 0 := (lt_trans zero_lt_one G.hρ).ne'
                simp [gapVec, phi_apply, hγ0, hρ0] at ev
                exact ev
            · intro j _ hji
              by_cases hj : j.val < nr
              · rw [G.chainVec_rec_head r hk hj]
                have hr_pos : 1 ≤ r.val := by
                  by_contra h0
                  have hr0 : r = ⟨0, G.hr_star⟩ := Fin.ext (by dsimp; omega)
                  obtain ⟨s, hs, h0k⟩ := G.row0_copy
                  rw [hr0, h0k] at hk; cases hk
                have hprev : (∑ m : Fin (G.l + 1),
                    a.coeff m.val • G.chainVec (r.val - 1)
                      ⟨j.val + m.val, by have := G.hc; have := m.isLt; omega⟩).ofLp (r, i) = 0 := by
                  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
                  refine Finset.sum_eq_zero fun m _ => ?_
                  rw [G.chainVec_eq_zero_of_lt (r.val - 1) _ (by omega) i, smul_zero]
                simp [PiLp.add_apply, hprev, phi_apply, hji.symm]
              · rw [G.chainVec_rec_gap r hk (not_lt.mp hj)]
                simp [gapVec, phi_apply, hji.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
        intro r hr
        have hrow : ∀ i' : Fin G.c,
            ∑ i : Fin G.c, α (r, i) • (G.chainVec r.val i).ofLp (r, i') = 0 := by
          intro i'
          have ev := congrArg (fun x : G.E => x.ofLp (r, i')) hsum
          simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, WithLp.ofLp_zero,
            Pi.zero_apply] at ev
          rw [Fintype.sum_prod_type] at ev
          rw [Finset.sum_eq_single r] at ev
          · exact ev
          · intro r' _ hne
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · refine Finset.sum_eq_zero fun i _ => ?_
              rw [G.chainVec_eq_zero_of_lt r'.val i hlt i', smul_zero]
            · refine Finset.sum_eq_zero fun i _ => ?_
              rw [ih r' (by omega) i, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        cases hk : G.rowKind r with
        | copy s hs =>
            have hs0 : (s : 𝕜) ≠ 0 := by exact_mod_cast hs.ne'
            have hgap : ∀ i : Fin G.c, G.b.d ≤ i.val → α (r, i) = 0 := by
              intro i hi
              have ev := hrow i
              rw [Finset.sum_eq_single i] at ev
              · rw [G.chainVec_copy_gap r hk hi] at ev
                have hγ0 : G.γ r ≠ 0 := (G.hγ r).ne'
                have hρ0 : G.ρ ≠ 0 := (lt_trans zero_lt_one G.hρ).ne'
                simp [gapVec, phi_apply, hγ0, hρ0] at ev
                exact ev
              · intro j _ hji
                by_cases hj : j.val < G.b.d
                · rw [G.chainVec_copy_head r hk hj]
                  simp [Jrow_apply, not_lt.mpr hi]
                · rw [G.chainVec_copy_gap r hk (not_lt.mp hj)]
                  simp [gapVec, phi_apply, hji.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hhead : ∑ j : Fin G.b.d,
                α (r, ⟨j.val, lt_trans j.isLt G.d_lt_c⟩) • G.b.basis_cyclic j = 0 := by
              apply G.b.e_coord.injective
              rw [map_zero, map_sum]
              ext j
              have ev := hrow ⟨j.val, lt_trans j.isLt G.d_lt_c⟩
              have hsplit : ∑ i : Fin G.c, α (r, i) •
                  (G.chainVec r.val i).ofLp (r, ⟨j.val, lt_trans j.isLt G.d_lt_c⟩) =
                  ∑ m : Fin G.b.d, α (r, ⟨m.val, lt_trans m.isLt G.d_lt_c⟩) •
                    ((s : 𝕜) • (G.b.e_coord (G.b.basis_cyclic m)).ofLp j) := by
                let emb : Fin G.b.d ↪ Fin G.c :=
                  ⟨fun m => ⟨m.val, lt_trans m.isLt G.d_lt_c⟩,
                   fun m₁ m₂ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
                rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
                · rw [Finset.sum_map]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [G.chainVec_copy_head r hk m.isLt, PiLp.smul_apply, Jrow_apply,
                    dite_eq_left ⟨rfl, j.isLt⟩, G.b.basis_cyclic_apply]
                  simp only [smul_eq_mul]
                  change α (r, ⟨m.val, _⟩) * ((s : 𝕜) * (G.b.e_coord ((G.b.t ^ m.val) G.b.e)).ofLp j) = _
                  ring
                · intro i _ hi
                  have hge : G.b.d ≤ i.val := by
                    by_contra hlt
                    apply hi
                    rw [Finset.mem_map]
                    exact ⟨⟨i.val, not_le.mp hlt⟩, Finset.mem_univ _, rfl⟩
                  rw [hgap i hge, zero_smul]
              rw [hsplit] at ev
              have hsc : (s : 𝕜) • (∑ m : Fin G.b.d,
                  α (r, ⟨m.val, lt_trans m.isLt G.d_lt_c⟩) •
                    (G.b.e_coord (G.b.basis_cyclic m)).ofLp j) = 0 := by
                rw [Finset.smul_sum]
                convert ev using 2 with m
                simp [mul_left_comm]
              have h0 := (smul_eq_zero.mp hsc).resolve_left hs0
              simpa [WithLp.ofLp_sum, Finset.sum_apply, map_smul] using h0
            have hlin := Fintype.linearIndependent_iff.mp G.b.basis_cyclic.linearIndependent
              (fun j : Fin G.b.d => α (r, ⟨j.val, lt_trans j.isLt G.d_lt_c⟩)) hhead
            intro i
            by_cases hi : i.val < G.b.d
            · exact hlin ⟨i.val, hi⟩
            · exact hgap i (not_lt.mp hi)
        | recomp nr hnr1 hnr2 a ha Γ hΓ =>
            intro i
            have ev := hrow i
            rw [Finset.sum_eq_single i] at ev
            · by_cases hi : i.val < nr
              · rw [G.chainVec_rec_head r hk hi] at ev
                have hr_pos : 1 ≤ r.val := by
                  by_contra h0
                  have hr0 : r = ⟨0, G.hr_star⟩ := Fin.ext (by dsimp; omega)
                  obtain ⟨s, hs, h0k⟩ := G.row0_copy
                  rw [hr0, h0k] at hk; cases hk
                have hprev : (∑ j : Fin (G.l + 1),
                    a.coeff j.val • G.chainVec (r.val - 1)
                      ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩).ofLp (r, i) = 0 := by
                  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
                  refine Finset.sum_eq_zero fun j _ => ?_
                  rw [G.chainVec_eq_zero_of_lt (r.val - 1) _ (by omega) i, smul_zero]
                have hΓ0 : Γ ≠ 0 := hΓ.ne'
                simp [PiLp.add_apply, hprev, phi_apply, hΓ0] at ev
                exact ev
              · rw [G.chainVec_rec_gap r hk (not_lt.mp hi)] at ev
                have hγ0 : G.γ r ≠ 0 := (G.hγ r).ne'
                have hρ0 : G.ρ ≠ 0 := (lt_trans zero_lt_one G.hρ).ne'
                simp [gapVec, phi_apply, hγ0, hρ0] at ev
                exact ev
            · intro j _ hji
              by_cases hj : j.val < nr
              · rw [G.chainVec_rec_head r hk hj]
                have hr_pos : 1 ≤ r.val := by
                  by_contra h0
                  have hr0 : r = ⟨0, G.hr_star⟩ := Fin.ext (by dsimp; omega)
                  obtain ⟨s, hs, h0k⟩ := G.row0_copy
                  rw [hr0, h0k] at hk; cases hk
                have hprev : (∑ m : Fin (G.l + 1),
                    a.coeff m.val • G.chainVec (r.val - 1)
                      ⟨j.val + m.val, by have := G.hc; have := m.isLt; omega⟩).ofLp (r, i) = 0 := by
                  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
                  refine Finset.sum_eq_zero fun m _ => ?_
                  rw [G.chainVec_eq_zero_of_lt (r.val - 1) _ (by omega) i, smul_zero]
                simp [PiLp.add_apply, hprev, phi_apply, hji.symm]
              · rw [G.chainVec_rec_gap r hk (not_lt.mp hj)]
                simp [gapVec, phi_apply, hji.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
  rintro ⟨r, i⟩
  exact hzero (G.r_star - 1) r (by omega) i

/-- The chain basis of `G.E`. -/
def chainBasis (G : GridSpec p 𝕜) : Basis (Fin G.r_star × Fin G.c) 𝕜 G.E :=
  letI : Nonempty (Fin G.r_star × Fin G.c) := ⟨(⟨0, G.hr_star⟩, ⟨0, G.c_pos⟩)⟩
  basisOfLinearIndependentOfCardEqFinrank G.linearIndependent_chainVec (by
    change Fintype.card (Fin G.r_star × Fin G.c) =
      finrank 𝕜 (PiLp (ENNReal.ofReal p) (fun _ : Fin G.r_star × Fin G.c => 𝕜))
    rw [(WithLp.linearEquiv (ENNReal.ofReal p) 𝕜 (Fin G.r_star × Fin G.c → 𝕜)).finrank_eq,
      Module.finrank_pi])

@[simp]
theorem chainBasis_apply (G : GridSpec p 𝕜) (r : Fin G.r_star) (i : Fin G.c) :
    G.chainBasis (r, i) = G.chainVec r.val i := by
  simp [chainBasis]

/-! ### The chain shift `S` -/

/-- The chain shift operator `S : E →L[𝕜] E`. -/
def S (G : GridSpec p 𝕜) : G.E →L[𝕜] G.E :=
  (G.chainBasis.constr 𝕜 fun idx : Fin G.r_star × Fin G.c =>
    if hi : idx.2.val + 1 < G.c then
      G.chainVec idx.1.val ⟨idx.2.val + 1, hi⟩
    else
      G.chainVec (idx.1.val + 1) ⟨0, G.c_pos⟩).toContinuousLinearMap

theorem S_chainVec (G : GridSpec p 𝕜) (r : ℕ) (i : Fin G.c) :
    G.S (G.chainVec r i) =
      if hi : i.val + 1 < G.c then
        G.chainVec r ⟨i.val + 1, hi⟩
      else
        G.chainVec (r + 1) ⟨0, G.c_pos⟩ := by
  by_cases hr : r < G.r_star
  · rw [← G.chainBasis_apply ⟨r, hr⟩ i, S, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.constr_basis]
  · rw [G.chainVec_of_ge (not_lt.mp hr), map_zero]
    split_ifs
    · rw [G.chainVec_of_ge (not_lt.mp hr)]
    · rw [G.chainVec_of_ge (by omega)]

theorem S_chainVec_lt (G : GridSpec p 𝕜) (r : ℕ) {i : Fin G.c} (hi : i.val + 1 < G.c) :
    G.S (G.chainVec r i) = G.chainVec r ⟨i.val + 1, hi⟩ := by
  rw [G.S_chainVec, dite_eq_left hi]

theorem S_chainVec_last (G : GridSpec p 𝕜) (r : ℕ) {i : Fin G.c} (hi : i.val = G.c - 1) :
    G.S (G.chainVec r i) = G.chainVec (r + 1) ⟨0, G.c_pos⟩ := by
  rw [G.S_chainVec, dite_eq_right (by have := G.c_pos; omega)]

/-- Iterating `S` along the chain: `S^k (h_{r, i}) = h_{r + (i+k)/c, (i+k)%c}`. -/
theorem S_pow_chainVec (G : GridSpec p 𝕜) (k r : ℕ) (i : Fin G.c) :
    (G.S ^ k) (G.chainVec r i) =
      G.chainVec (r + (i.val + k) / G.c) ⟨(i.val + k) % G.c, Nat.mod_lt _ G.c_pos⟩ := by
  induction k generalizing r i with
  | zero =>
      simp only [pow_zero, one_apply_eq_self, Nat.add_zero,
        Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
      rw [pow_succ']
      change G.S ((G.S ^ k) (G.chainVec r i)) = _
      rw [ih, G.S_chainVec]
      set q := (i.val + k) / G.c
      set rem := (i.val + k) % G.c
      have hdm : G.c * q + rem = i.val + k := Nat.div_add_mod (i.val + k) G.c
      have hml : rem < G.c := Nat.mod_lt (i.val + k) G.c_pos
      have hdiv : i.val + (k + 1) = G.c * q + (rem + 1) := by omega
      split_ifs with hrem
      · congr 1
        · rw [hdiv, Nat.mul_add_div G.c_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]
        · ext; dsimp only
          rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
      · have heq : rem + 1 = G.c := by dsimp at hrem; omega
        congr 1
        · rw [hdiv, heq, Nat.mul_add_div G.c_pos, Nat.div_self G.c_pos]; omega
        · ext; dsimp only
          rw [hdiv, heq, Nat.mul_add_mod, Nat.mod_self]

/-- Equation (2.2): `S^c (h_{r, i}) = h_{r + 1, i}`. -/
theorem S_pow_c_chainVec (G : GridSpec p 𝕜) (r : ℕ) (i : Fin G.c) :
    (G.S ^ G.c) (G.chainVec r i) = G.chainVec (r + 1) i := by
  rw [G.S_pow_chainVec]
  congr 1
  · rw [Nat.add_div_right _ G.c_pos, Nat.div_eq_of_lt i.isLt]
  · ext; simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- `S` is nilpotent of index `r_star * c`. -/
theorem S_pow_eq_zero (G : GridSpec p 𝕜) : G.S ^ (G.r_star * G.c) = 0 := by
  have hlin : (G.S ^ (G.r_star * G.c)).toLinearMap = 0 := by
    apply G.chainBasis.ext
    rintro ⟨r, i⟩
    change (G.S ^ (G.r_star * G.c)) (G.chainBasis (r, i)) = 0
    rw [G.chainBasis_apply, G.S_pow_chainVec]
    apply G.chainVec_of_ge
    have hle : G.r_star * G.c ≤ i.val + G.r_star * G.c := Nat.le_add_left _ _
    have := Nat.div_le_div_right (c := G.c) hle
    rw [Nat.mul_div_cancel _ G.c_pos] at this
    omega
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun hlin x

/-- `h_{0, 0}` is a cyclic vector for `S` with `(S ^ (r*c + i)) h_{0,0} = h_{r, i}`. -/
theorem S_pow_cyclic (G : GridSpec p 𝕜) (r : Fin G.r_star) (i : Fin G.c) :
    (G.S ^ (r.val * G.c + i.val)) (G.chainVec 0 ⟨0, G.c_pos⟩) = G.chainVec r.val i := by
  rw [G.S_pow_chainVec]
  congr 1
  · change 0 + (0 + (r.val * G.c + i.val)) / G.c = r.val
    rw [Nat.zero_add, Nat.zero_add, Nat.mul_comm r.val G.c, Nat.mul_add_div G.c_pos,
      Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  · ext; simp [Nat.mul_comm r.val G.c, Nat.mod_eq_of_lt i.isLt]

/-- Package `(G.E, G.S, h_{0,0})` as a `Block` of dimension `r_star * c`. -/
def toBlock (G : GridSpec p 𝕜) : Block (ENNReal.ofReal p) 𝕜 :=
  let eqIdx : Fin G.r_star × Fin G.c ≃ Fin (G.r_star * G.c) := finProdFinEquiv
  { d := G.r_star * G.c
    hd := Nat.mul_pos G.hr_star G.c_pos
    K := G.E
    e_coord :=
      { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) (fun k => x.ofLp (eqIdx.symm k))
        invFun := fun y => WithLp.toLp (ENNReal.ofReal p) (fun idx => y.ofLp (eqIdx idx))
        left_inv := fun x => by ext idx; simp
        right_inv := fun y => by ext k; simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        norm_map' := fun x => by
          have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ofReal_p_toReal]; exact p_pos
          rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
          congr 1
          exact Fintype.sum_equiv eqIdx.symm _ _ fun _ => rfl }
    t := G.S
    pow_zero := G.S_pow_eq_zero
    e := G.chainVec 0 ⟨0, G.c_pos⟩
    basis_cyclic := G.chainBasis.reindex eqIdx
    basis_cyclic_apply := fun k => by
      have hk := eqIdx.apply_symm_apply k
      rw [Module.Basis.reindex_apply, G.chainBasis_apply]
      have hval : k.val = (eqIdx.symm k).1.val * G.c + (eqIdx.symm k).2.val := by
        have hv := congrArg Fin.val hk
        change (eqIdx.symm k).2.val + G.c * (eqIdx.symm k).1.val = k.val at hv
        linarith
      rw [hval, G.S_pow_cyclic] }

/-! ### Lemma 2.1: Action of `S` and `S^c` on coordinates -/

/-- Lemma 2.1(a), gap interior: `S φ_{r, i} = ρ φ_{r, i+1}`. -/
theorem S_phi_gap_lt (G : GridSpec p 𝕜) (r : Fin G.r_star) {i : Fin G.c}
    (h1 : G.headLen r ≤ i.val) (h2 : i.val + 1 < G.c) :
    G.S (G.phi r i) = (G.ρ : 𝕜) • G.phi r ⟨i.val + 1, h2⟩ := by
  have hg := G.chainVec_gap r h1
  have hg' := G.chainVec_gap r (i := ⟨i.val + 1, h2⟩) (by dsimp; omega)
  have hS := G.S_chainVec_lt r.val h2
  rw [hg, hg', gapVec, gapVec, map_smul] at hS
  have hne : ((G.γ r * G.ρ ^ i.val : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)).ne'
  have hdiv : ((G.γ r * G.ρ ^ (i.val + 1) : ℝ) : 𝕜) =
      ((G.γ r * G.ρ ^ i.val : ℝ) : 𝕜) * (G.ρ : 𝕜) := by
    push_cast; ring
  rw [hdiv, mul_smul] at hS
  exact smul_right_injective G.E hne hS

/-- Lemma 2.1(a), end of row: `S φ_{r, c-1} = (γ_r ρ^{c-1})⁻¹ • h_{r+1, 0}`. -/
theorem S_phi_last (G : GridSpec p 𝕜) (r : Fin G.r_star) :
    G.S (G.phi r ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩) =
      (((G.γ r * G.ρ ^ (G.c - 1))⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) ⟨0, G.c_pos⟩ := by
  have hge : G.headLen r ≤ G.c - 1 := Nat.le_sub_one_of_lt (G.headLen_lt_c r)
  have hg := G.chainVec_gap r (i := ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩) hge
  have hS := G.S_chainVec_last r.val (i := ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩) rfl
  rw [hg, gapVec, map_smul] at hS
  have hpos : 0 < G.γ r * G.ρ ^ (G.c - 1) :=
    mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)
  have h := congrArg (fun x : G.E => (((G.γ r * G.ρ ^ (G.c - 1))⁻¹ : ℝ) : 𝕜) • x) hS
  dsimp only at h
  have hinv : (((G.γ r * G.ρ ^ (G.c - 1))⁻¹ : ℝ) : 𝕜) *
      ((G.γ r * G.ρ ^ (G.c - 1) : ℝ) : 𝕜) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hpos.ne'
  rw [smul_smul, hinv, one_smul] at h
  exact h

/-- Lemma 2.1(a), copy head: `S (J_r v) = J_r (t v) + (ξ_{d-1}(v) / s_r) • g_{r, d}`. -/
theorem S_Jrow_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (v : G.b.K) :
    G.S (G.Jrow r v) =
      G.Jrow r (G.b.t v) +
        ((G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ v) / (s : 𝕜)) •
          G.gapVec r ⟨G.b.d, G.d_lt_c⟩ := by
  have hs0 : (s : 𝕜) ≠ 0 := by exact_mod_cast hs.ne'
  have hbasis : ∀ i : Fin G.b.d,
      G.S (G.Jrow r ((G.b.t ^ i.val) G.b.e)) =
        G.Jrow r (G.b.t ((G.b.t ^ i.val) G.b.e)) +
          ((G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ ((G.b.t ^ i.val) G.b.e)) / (s : 𝕜)) •
            G.gapVec r ⟨G.b.d, G.d_lt_c⟩ := by
    intro i
    have hch := G.chainVec_copy_head r hk (i := ⟨i.val, lt_trans i.isLt G.d_lt_c⟩) i.isLt
    have hS := G.S_chainVec_lt r.val (i := ⟨i.val, lt_trans i.isLt G.d_lt_c⟩)
      (by dsimp; have := i.isLt; have := G.d_lt_c; omega)
    rw [hch, map_smul] at hS
    by_cases hlast : i.val + 1 < G.b.d
    · have hch' := G.chainVec_copy_head r hk (i := ⟨i.val + 1, lt_trans hlast G.d_lt_c⟩) hlast
      rw [hch'] at hS
      have hxi0 : G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ ((G.b.t ^ i.val) G.b.e) = 0 := by
        rw [← G.b.basis_cyclic_apply i, Block.xi, LinearMap.coe_toContinuousLinearMap',
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne]
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hxi0, zero_div, zero_smul, add_zero]
      have hpow : G.b.t ((G.b.t ^ i.val) G.b.e) = (G.b.t ^ (i.val + 1)) G.b.e := by
        rw [pow_succ']; rfl
      rw [hpow]
      exact smul_right_injective G.E hs0 hS
    · have hi_eq : i.val = G.b.d - 1 := by omega
      have hi1_eq : i.val + 1 = G.b.d := by omega
      have hgap := G.chainVec_copy_gap r hk
        (i := ⟨i.val + 1, by have := i.isLt; have := G.d_lt_c; omega⟩)
        (by dsimp; omega)
      rw [hgap] at hS
      have hxi1 : G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ ((G.b.t ^ i.val) G.b.e) = 1 := by
        have hfin : i = ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ := Fin.ext hi_eq
        rw [hfin, ← G.b.basis_cyclic_apply, Block.xi, LinearMap.coe_toContinuousLinearMap',
          Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
      have hpow : G.b.t ((G.b.t ^ i.val) G.b.e) = 0 := by
        change (G.b.t * G.b.t ^ i.val) G.b.e = 0
        rw [← pow_succ', hi1_eq, G.b.pow_zero]; rfl
      rw [hpow, map_zero, zero_add, hxi1]
      have hfin : (⟨i.val + 1, by have := i.isLt; have := G.d_lt_c; omega⟩ : Fin G.c) =
          ⟨G.b.d, G.d_lt_c⟩ := Fin.ext hi1_eq
      rw [hfin] at hS
      have hmul := congrArg (fun x : G.E => ((s : 𝕜)⁻¹) • x) hS
      dsimp only at hmul
      rw [smul_smul, inv_mul_cancel₀ hs0, one_smul] at hmul
      simpa [div_eq_mul_inv] using hmul
  conv_lhs => rw [← G.b.sum_xi_smul v]
  conv_rhs => rw [← G.b.sum_xi_smul v]
  simp only [map_sum, map_smul]
  rw [Finset.sum_div, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hbasis i, smul_add, smul_smul, smul_eq_mul, mul_div_assoc]

/-- Lemma 2.1(a), recursion head interior: `S φ_{r, i} = φ_{r, i+1}` for `i + 1 < n_r`. -/
theorem S_phi_rec_lt (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ)
    {i : Fin G.c} (hi : i.val + 1 < nr) :
    G.S (G.phi r i) = G.phi r ⟨i.val + 1, by have := G.hc; have := G.hl; omega⟩ := by
  have hΓ0 : (Γ : 𝕜) ≠ 0 := by exact_mod_cast hΓ.ne'
  have h1 := G.chainVec_rec_head r hk (i := i) (by omega)
  have h2 := G.chainVec_rec_head r hk
    (i := ⟨i.val + 1, by have := G.hc; have := G.hl; omega⟩) hi
  have hS := G.S_chainVec_lt r.val (i := i) (by have := G.hc; have := G.hl; omega)
  rw [h1, h2, map_add, map_sum, map_smul] at hS
  have hsum_eq : ∑ j : Fin (G.l + 1), G.S (a.coeff j.val •
      G.chainVec (r.val - 1) ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩) =
      ∑ j : Fin (G.l + 1), a.coeff j.val •
        G.chainVec (r.val - 1) ⟨i.val + 1 + j.val, by have := G.hc; have := j.isLt; omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, G.S_chainVec_lt (r.val - 1) (by dsimp; have := G.hc; have := j.isLt; omega)]
    congr 2; ext; dsimp; omega
  rw [hsum_eq] at hS
  have hcancel := add_left_cancel hS
  exact smul_right_injective G.E hΓ0 hcancel

/-- Lemma 2.1(a), last coordinate of a recursion head:
`S φ_{r, nr - 1} = Γ⁻¹ • (g_{r, nr} - ∑ j ≤ l, a_j • h_{r-1, nr + j})`. -/
theorem S_phi_rec_last (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ) :
    G.S (G.phi r ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩) =
      ((Γ⁻¹ : ℝ) : 𝕜) • (G.gapVec r ⟨nr, by have := G.hc; have := G.hl; omega⟩ -
        ∑ j : Fin (G.l + 1), a.coeff j.val •
          G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩) := by
  have hΓ0 : (Γ : 𝕜) ≠ 0 := by exact_mod_cast hΓ.ne'
  have h1 := G.chainVec_rec_head r hk (i := ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩)
    (by dsimp; omega)
  have h2 := G.chainVec_rec_gap r hk (i := ⟨nr - 1 + 1, by have := G.hc; have := G.hl; omega⟩)
    (by dsimp; omega)
  have hS := G.S_chainVec_lt r.val (i := ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩)
    (by dsimp; have := G.hc; have := G.hl; omega)
  rw [h1, h2, map_add, map_sum, map_smul] at hS
  have hsum_eq : ∑ j : Fin (G.l + 1), G.S (a.coeff j.val •
      G.chainVec (r.val - 1) ⟨nr - 1 + j.val, by have := G.hc; have := j.isLt; omega⟩) =
      ∑ j : Fin (G.l + 1), a.coeff j.val •
        G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, G.S_chainVec_lt (r.val - 1) (by dsimp; have := G.hc; have := j.isLt; omega)]
    congr 2; ext; dsimp; omega
  rw [hsum_eq] at hS
  have hfin : (⟨nr - 1 + 1, by have := G.hc; have := G.hl; omega⟩ : Fin G.c) =
      ⟨nr, by have := G.hc; have := G.hl; omega⟩ := Fin.ext (by dsimp; omega)
  rw [hfin] at hS
  have hsub : (Γ : 𝕜) • G.S (G.phi r ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩) =
      G.gapVec r ⟨nr, by have := G.hc; have := G.hl; omega⟩ -
        ∑ j : Fin (G.l + 1), a.coeff j.val •
          G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩ :=
    eq_sub_of_add_eq' hS
  have hmul := congrArg (fun x : G.E => ((Γ⁻¹ : ℝ) : 𝕜) • x) hsub
  have hinv : ((Γ⁻¹ : ℝ) : 𝕜) * (Γ : 𝕜) = 1 := by exact_mod_cast inv_mul_cancel₀ hΓ.ne'
  rw [smul_smul, hinv, one_smul] at hmul
  exact hmul

/-- Lemma 2.1(b), gap: `S^c φ_{r, i} = (γ_r ρ^i)⁻¹ • h_{r+1, i}`. -/
theorem S_pow_c_phi_gap (G : GridSpec p 𝕜) (r : Fin G.r_star) {i : Fin G.c}
    (hi : G.headLen r ≤ i.val) :
    (G.S ^ G.c) (G.phi r i) =
      (((G.γ r * G.ρ ^ i.val)⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) i := by
  have hg := G.chainVec_gap r hi
  have hS := G.S_pow_c_chainVec r.val i
  rw [hg, gapVec, map_smul] at hS
  have hpos : 0 < G.γ r * G.ρ ^ i.val :=
    mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)
  have hmul := congrArg (fun x : G.E => (((G.γ r * G.ρ ^ i.val)⁻¹ : ℝ) : 𝕜) • x) hS
  have hinv : (((G.γ r * G.ρ ^ i.val)⁻¹ : ℝ) : 𝕜) * ((G.γ r * G.ρ ^ i.val : ℝ) : 𝕜) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hpos.ne'
  rw [smul_smul, hinv, one_smul] at hmul
  exact hmul

/-- Lemma 2.1(b), copy head: `S^c (J_r (t^i e)) = s_r⁻¹ • h_{r+1, i}`. -/
theorem S_pow_c_Jrow_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (i : Fin G.b.d) :
    (G.S ^ G.c) (G.Jrow r ((G.b.t ^ i.val) G.b.e)) =
      ((s⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) ⟨i.val, lt_trans i.isLt G.d_lt_c⟩ := by
  have hch := G.chainVec_copy_head r hk (i := ⟨i.val, lt_trans i.isLt G.d_lt_c⟩) i.isLt
  have hS := G.S_pow_c_chainVec r.val ⟨i.val, lt_trans i.isLt G.d_lt_c⟩
  rw [hch, map_smul] at hS
  have hmul := congrArg (fun x : G.E => ((s⁻¹ : ℝ) : 𝕜) • x) hS
  dsimp only at hmul
  have hinv : ((s⁻¹ : ℝ) : 𝕜) * (s : 𝕜) = 1 := by exact_mod_cast inv_mul_cancel₀ hs.ne'
  rw [smul_smul, hinv, one_smul] at hmul
  exact hmul

/-- Lemma 2.1(b), recursion head:
`S^c φ_{r, i} = Γ⁻¹ • (h_{r+1, i} - ∑ j ≤ l, a_j • h_{r, i+j})`. -/
theorem S_pow_c_phi_rec (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ)
    {i : Fin G.c} (hi : i.val < nr) :
    (G.S ^ G.c) (G.phi r i) =
      ((Γ⁻¹ : ℝ) : 𝕜) • (G.chainVec (r.val + 1) i -
        ∑ j : Fin (G.l + 1), a.coeff j.val •
          G.chainVec r.val ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩) := by
  have h1 := G.chainVec_rec_head r hk hi
  have hS := G.S_pow_c_chainVec r.val i
  have hr_pos : 1 ≤ r.val := by
    by_contra h0
    have hr0 : r = ⟨0, G.hr_star⟩ := Fin.ext (by dsimp; omega)
    obtain ⟨s, hs, h0k⟩ := G.row0_copy
    rw [hr0, h0k] at hk; cases hk
  rw [h1, map_add, map_sum, map_smul] at hS
  have hsum_eq : ∑ j : Fin (G.l + 1), (G.S ^ G.c) (a.coeff j.val •
      G.chainVec (r.val - 1) ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩) =
      ∑ j : Fin (G.l + 1), a.coeff j.val •
        G.chainVec r.val ⟨i.val + j.val, by have := G.hc; have := j.isLt; omega⟩ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, G.S_pow_c_chainVec, Nat.sub_add_cancel hr_pos]
  rw [hsum_eq] at hS
  have hsub := eq_sub_of_add_eq' hS
  have hmul := congrArg (fun x : G.E => ((Γ⁻¹ : ℝ) : 𝕜) • x) hsub
  have hinv : ((Γ⁻¹ : ℝ) : 𝕜) * (Γ : 𝕜) = 1 := by exact_mod_cast inv_mul_cancel₀ hΓ.ne'
  rw [smul_smul, hinv, one_smul] at hmul
  exact hmul

/-! ### Comparison operator `D`, boundary sum `β`, and Lemma 2.2 -/

/-- The block-diagonal comparison operator `D : E →L[𝕜] E`.
Acts as `J_r t P_r` on copy heads, weight-1 truncated shift on recursion heads,
and weight-`ρ` truncated shift on gaps. -/
def D (G : GridSpec p 𝕜) : G.E →L[𝕜] G.E :=
  let L : G.E →ₗ[𝕜] G.E :=
    { toFun := fun x => WithLp.toLp (ENNReal.ofReal p) fun idx =>
        match G.rowKind idx.1 with
        | RowKind.copy _ _ =>
            if h : idx.2.val < G.b.d then
              (G.b.e_coord (G.b.t (G.Prow idx.1 x))).ofLp ⟨idx.2.val, h⟩
            else if hprev : G.b.d < idx.2.val then
              (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
            else 0
        | RowKind.recomp nr _ _ _ _ _ _ =>
            if h : 0 < idx.2.val ∧ idx.2.val < nr then
              x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
            else if hprev : nr < idx.2.val then
              (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
            else 0
      map_add' := fun x y => by
        ext idx
        change (match G.rowKind idx.1 with
          | RowKind.copy _ _ =>
              if h : idx.2.val < G.b.d then
                (G.b.e_coord (G.b.t (G.Prow idx.1 (x + y)))).ofLp ⟨idx.2.val, h⟩
              else if hprev : G.b.d < idx.2.val then
                (G.ρ : 𝕜) * (x + y).ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0
          | RowKind.recomp nr _ _ _ _ _ _ =>
              if h : 0 < idx.2.val ∧ idx.2.val < nr then
                (x + y).ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else if hprev : nr < idx.2.val then
                (G.ρ : 𝕜) * (x + y).ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0) =
          (match G.rowKind idx.1 with
          | RowKind.copy _ _ =>
              if h : idx.2.val < G.b.d then
                (G.b.e_coord (G.b.t (G.Prow idx.1 x))).ofLp ⟨idx.2.val, h⟩
              else if hprev : G.b.d < idx.2.val then
                (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0
          | RowKind.recomp nr _ _ _ _ _ _ =>
              if h : 0 < idx.2.val ∧ idx.2.val < nr then
                x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else if hprev : nr < idx.2.val then
                (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0) +
          (match G.rowKind idx.1 with
          | RowKind.copy _ _ =>
              if h : idx.2.val < G.b.d then
                (G.b.e_coord (G.b.t (G.Prow idx.1 y))).ofLp ⟨idx.2.val, h⟩
              else if hprev : G.b.d < idx.2.val then
                (G.ρ : 𝕜) * y.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0
          | RowKind.recomp nr _ _ _ _ _ _ =>
              if h : 0 < idx.2.val ∧ idx.2.val < nr then
                y.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else if hprev : nr < idx.2.val then
                (G.ρ : 𝕜) * y.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0)
        cases hk : G.rowKind idx.1 <;> simp only [hk] <;> split_ifs <;> simp [map_add, mul_add]
      map_smul' := fun a x => by
        ext idx
        change (match G.rowKind idx.1 with
          | RowKind.copy _ _ =>
              if h : idx.2.val < G.b.d then
                (G.b.e_coord (G.b.t (G.Prow idx.1 (a • x)))).ofLp ⟨idx.2.val, h⟩
              else if hprev : G.b.d < idx.2.val then
                (G.ρ : 𝕜) * (a • x).ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0
          | RowKind.recomp nr _ _ _ _ _ _ =>
              if h : 0 < idx.2.val ∧ idx.2.val < nr then
                (a • x).ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else if hprev : nr < idx.2.val then
                (G.ρ : 𝕜) * (a • x).ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0) =
          a * (match G.rowKind idx.1 with
          | RowKind.copy _ _ =>
              if h : idx.2.val < G.b.d then
                (G.b.e_coord (G.b.t (G.Prow idx.1 x))).ofLp ⟨idx.2.val, h⟩
              else if hprev : G.b.d < idx.2.val then
                (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0
          | RowKind.recomp nr _ _ _ _ _ _ =>
              if h : 0 < idx.2.val ∧ idx.2.val < nr then
                x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else if hprev : nr < idx.2.val then
                (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
              else 0)
        cases hk : G.rowKind idx.1 <;> simp only [hk] <;> split_ifs <;> simp [map_smul, mul_left_comm] }
  L.toContinuousLinearMap

private theorem D_apply (G : GridSpec p 𝕜) (x : G.E) (idx : Fin G.r_star × Fin G.c) :
    (G.D x).ofLp idx =
      match G.rowKind idx.1 with
      | RowKind.copy _ _ =>
          if h : idx.2.val < G.b.d then
            (G.b.e_coord (G.b.t (G.Prow idx.1 x))).ofLp ⟨idx.2.val, h⟩
          else if hprev : G.b.d < idx.2.val then
            (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
          else 0
      | RowKind.recomp nr _ _ _ _ _ _ =>
          if h : 0 < idx.2.val ∧ idx.2.val < nr then
            x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
          else if hprev : nr < idx.2.val then
            (G.ρ : 𝕜) * x.ofLp (idx.1, ⟨idx.2.val - 1, by omega⟩)
          else 0 := rfl

theorem D_Jrow_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (v : G.b.K) :
    G.D (G.Jrow r v) = G.Jrow r (G.b.t v) := by
  ext ⟨r', i⟩
  rw [G.D_apply]
  by_cases hrr' : r' = r
  · subst hrr'
    rw [hk]
    dsimp only
    by_cases hi : i.val < G.b.d
    · rw [dite_eq_left hi, G.Prow_Jrow_self, Jrow_apply, dite_eq_left ⟨rfl, hi⟩]
    · rw [dite_eq_right hi, Jrow_apply]
      rw [show (if h : r' = r' ∧ i.val < G.b.d then (G.b.e_coord (G.b.t v)).ofLp ⟨i.val, h.2⟩ else 0) = 0
        from dite_eq_right (fun h => hi h.2)]
      by_cases hprev : G.b.d < i.val
      · rw [dite_eq_left hprev, Jrow_apply,
          show (if h : r' = r' ∧ (⟨i.val - 1, by omega⟩ : Fin G.c).val < G.b.d then (G.b.e_coord v).ofLp ⟨(⟨i.val - 1, by omega⟩ : Fin G.c).val, h.2⟩ else 0) = 0
            from dite_eq_right (fun h => by dsimp at h; omega),
          mul_zero]
      · rw [dite_eq_right hprev]
  · rw [Jrow_apply,
      show (if h : r' = r ∧ i.val < G.b.d then (G.b.e_coord (G.b.t v)).ofLp ⟨i.val, h.2⟩ else 0) = 0
        from dite_eq_right (fun h => hrr' h.1)]
    cases G.rowKind r' with
    | copy _ _ =>
        dsimp only
        by_cases hi : i.val < G.b.d
        · rw [dite_eq_left hi, G.Prow_Jrow_of_ne hrr', map_zero, map_zero]; rfl
        · rw [dite_eq_right hi]
          by_cases hprev : G.b.d < i.val
          · rw [dite_eq_left hprev, Jrow_apply,
              dite_eq_right (fun h : r' = r ∧ _ => hrr' h.1), mul_zero]
          · rw [dite_eq_right hprev]
    | recomp nr _ _ _ _ _ _ =>
        dsimp only
        by_cases h1 : 0 < i.val ∧ i.val < nr
        · rw [dite_eq_left h1, Jrow_apply, dite_eq_right (fun h : r' = r ∧ _ => hrr' h.1)]
        · rw [dite_eq_right h1]
          by_cases h2 : nr < i.val
          · rw [dite_eq_left h2, Jrow_apply, dite_eq_right (fun h : r' = r ∧ _ => hrr' h.1), mul_zero]
          · rw [dite_eq_right h2]

theorem D_phi_rec_lt (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ)
    {i : Fin G.c} (hi : i.val + 1 < nr) :
    G.D (G.phi r i) = G.phi r ⟨i.val + 1, by have := G.hc; have := G.hl; omega⟩ := by
  ext ⟨r', j⟩
  rw [G.D_apply]
  by_cases hrr' : r' = r
  · subst hrr'; rw [hk]; dsimp only
    rw [phi_apply]
    by_cases hj : 0 < j.val ∧ j.val < nr
    · rw [dite_eq_left hj, phi_apply]
      by_cases heq : j.val = i.val + 1
      · rw [ite_eq_left ⟨rfl, Fin.ext (by dsimp; omega)⟩, ite_eq_left ⟨rfl, Fin.ext heq⟩]
      · rw [ite_eq_right (fun h => heq (by have := congrArg Fin.val h.2; dsimp at this; omega)),
          ite_eq_right (fun h => heq (congrArg Fin.val h.2))]
    · rw [dite_eq_right hj, ite_eq_right (fun h => hj (by have := congrArg Fin.val h.2; dsimp at this; omega))]
      by_cases hprev : nr < j.val
      · rw [dite_eq_left hprev, phi_apply,
          ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega), mul_zero]
      · rw [dite_eq_right hprev]
  · rw [phi_apply, ite_eq_right (fun h => hrr' h.1)]
    cases G.rowKind r' <;> dsimp only <;> split_ifs <;>
      simp [G.Prow_phi_of_ne_row hrr', phi_apply, hrr']

theorem D_phi_rec_last (G : GridSpec p 𝕜) (r : Fin G.r_star)
    {nr : ℕ} {hnr1 : 1 ≤ nr} {hnr2 : nr ≤ G.b.d}
    {a : 𝕜[X]} {ha : a.natDegree ≤ G.l} {Γ : ℝ} {hΓ : 0 < Γ}
    (hk : G.rowKind r = RowKind.recomp nr hnr1 hnr2 a ha Γ hΓ) :
    G.D (G.phi r ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩) = 0 := by
  ext ⟨r', j⟩
  rw [G.D_apply]
  change _ = (0 : 𝕜)
  by_cases hrr' : r' = r
  · subst hrr'; rw [hk]; dsimp only
    split_ifs with h1 h2
    · rw [phi_apply, ite_eq_right]; rintro ⟨_, h⟩; have := congrArg Fin.val h; dsimp at this; omega
    · rw [phi_apply, ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega), mul_zero]
    · rfl
  · cases G.rowKind r' <;> dsimp only <;> split_ifs <;>
      simp [G.Prow_phi_of_ne_row hrr', phi_apply, hrr']

theorem D_phi_gap_lt (G : GridSpec p 𝕜) (r : Fin G.r_star) {i : Fin G.c}
    (h1 : G.headLen r ≤ i.val) (h2 : i.val + 1 < G.c) :
    G.D (G.phi r i) = (G.ρ : 𝕜) • G.phi r ⟨i.val + 1, h2⟩ := by
  ext ⟨r', j⟩
  rw [G.D_apply]
  by_cases hrr' : r' = r
  · subst hrr'
    cases hk : G.rowKind r' with
    | copy _ _ =>
        simp only [headLen, hk] at h1
        dsimp only
        rw [PiLp.smul_apply, phi_apply]
        by_cases hj : j.val < G.b.d
        · rw [dite_eq_left hj, G.Prow_phi_of_ge_d r' h1, map_zero, map_zero,
            ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega),
            smul_zero]
          rfl
        · rw [dite_eq_right hj]
          by_cases hprev : G.b.d < j.val
          · rw [dite_eq_left hprev, phi_apply]
            by_cases heq : j.val = i.val + 1
            · rw [ite_eq_left ⟨rfl, Fin.ext (by dsimp; omega)⟩,
                ite_eq_left ⟨rfl, Fin.ext heq⟩, smul_eq_mul, mul_one]
            · rw [ite_eq_right (fun h => heq (by have := congrArg Fin.val h.2; dsimp at this; omega)),
                ite_eq_right (fun h => heq (congrArg Fin.val h.2)), mul_zero, smul_zero]
          · rw [dite_eq_right hprev,
              ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega),
              smul_zero]
    | recomp nr _ _ _ _ _ _ =>
        simp only [headLen, hk] at h1
        dsimp only
        rw [PiLp.smul_apply, phi_apply]
        by_cases hj : 0 < j.val ∧ j.val < nr
        · rw [dite_eq_left hj, phi_apply,
            ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega),
            ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega),
            smul_zero]
        · rw [dite_eq_right hj]
          by_cases hprev : nr < j.val
          · rw [dite_eq_left hprev, phi_apply]
            by_cases heq : j.val = i.val + 1
            · rw [ite_eq_left ⟨rfl, Fin.ext (by dsimp; omega)⟩,
                ite_eq_left ⟨rfl, Fin.ext heq⟩, smul_eq_mul, mul_one]
            · rw [ite_eq_right (fun h => heq (by have := congrArg Fin.val h.2; dsimp at this; omega)),
                ite_eq_right (fun h => heq (congrArg Fin.val h.2)), mul_zero, smul_zero]
          · rw [dite_eq_right hprev,
              ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega),
              smul_zero]
  · rw [PiLp.smul_apply, phi_apply, ite_eq_right (fun h => hrr' h.1), smul_zero]
    cases G.rowKind r' <;> dsimp only <;> split_ifs <;>
      simp [G.Prow_phi_of_ne_row hrr', phi_apply, hrr']

theorem D_phi_last (G : GridSpec p 𝕜) (r : Fin G.r_star) :
    G.D (G.phi r ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩) = 0 := by
  have hge : G.headLen r ≤ G.c - 1 := Nat.le_sub_one_of_lt (G.headLen_lt_c r)
  ext ⟨r', j⟩
  rw [G.D_apply]
  change _ = (0 : 𝕜)
  by_cases hrr' : r' = r
  · subst hrr'
    cases hk : G.rowKind r' with
    | copy _ _ =>
        simp only [headLen, hk] at hge
        dsimp only; split_ifs with ha hb
        · rw [G.Prow_phi_of_ge_d r' (by omega), map_zero, map_zero]; rfl
        · rw [phi_apply, ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega), mul_zero]
        · rfl
    | recomp nr _ _ _ _ _ _ =>
        simp only [headLen, hk] at hge
        dsimp only; split_ifs with ha hb
        · rw [phi_apply, ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega)]
        · rw [phi_apply, ite_eq_right (fun h => by have := congrArg Fin.val h.2; dsimp at this; omega), mul_zero]
        · rfl
  · cases G.rowKind r' <;> dsimp only <;> split_ifs <;>
      simp [G.Prow_phi_of_ne_row hrr', phi_apply, hrr']

/-- On copy heads, `D` commutes with `P_r`: `P_r (D x) = t (P_r x)`. -/
theorem Prow_D_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (x : G.E) :
    G.Prow r (G.D x) = G.b.t (G.Prow r x) := by
  apply G.b.e_coord.injective
  ext i
  change (G.b.e_coord (G.b.e_coord.symm _)).ofLp i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change (G.D x).ofLp (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩) = _
  rw [G.D_apply, hk]; dsimp only
  rw [dite_eq_left i.isLt]

/-- Power intertwining on copy heads: `D^k ∘L J_r = J_r ∘L t^k`. -/
theorem D_pow_Jrow_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (k : ℕ) (v : G.b.K) :
    (G.D ^ k) (G.Jrow r v) = G.Jrow r ((G.b.t ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, G.D_Jrow_copy r hk, pow_succ']; rfl

/-- Dual power intertwining on copy heads: `P_r ∘L D^k = t^k ∘L P_r`. -/
theorem Prow_D_pow_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (k : ℕ) (x : G.E) :
    G.Prow r ((G.D ^ k) x) = (G.b.t ^ k) (G.Prow r x) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, G.Prow_D_copy r hk, ih, pow_succ']; rfl

/-- Polynomial intertwining on copy heads (primal). -/
theorem aeval_D_Jrow_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (q : 𝕜[X]) (v : G.b.K) :
    aeval G.D q (G.Jrow r v) = G.Jrow r (aeval G.b.t q v) := by
  rw [aeval_eq_sum_support, aeval_eq_sum_support]
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, G.D_pow_Jrow_copy r hk]

/-- Polynomial intertwining on copy heads (dual). -/
theorem Prow_aeval_D_copy (G : GridSpec p 𝕜) (r : Fin G.r_star) {s : ℝ} {hs : 0 < s}
    (hk : G.rowKind r = RowKind.copy s hs) (q : 𝕜[X]) (x : G.E) :
    G.Prow r (aeval G.D q x) = aeval G.b.t q (G.Prow r x) := by
  rw [aeval_eq_sum_support, aeval_eq_sum_support]
  simp only [_root_.sum_apply, _root_.smul_apply, map_sum, map_smul, G.Prow_D_pow_copy r hk]

/-- Projection onto the copy head of row `r`: `J_r ∘L P_r`. -/
def copyHeadProj (G : GridSpec p 𝕜) (r : Fin G.r_star) : G.E →L[𝕜] G.E :=
  (G.Jrow r).toContinuousLinearMap ∘L G.Prow r

/-- Sum of `J_r ∘L A ∘L P_r` over all copy-head rows. -/
def copySum (G : GridSpec p 𝕜) (A : G.b.K →L[𝕜] G.b.K) : G.E →L[𝕜] G.E := by
  classical
  exact ∑ r ∈ Finset.univ.filter (fun r : Fin G.r_star => G.IsCopy r),
    (G.Jrow r).toContinuousLinearMap ∘L A ∘L G.Prow r

/-- Coordinate-level power formula for `D^k` outside copy heads: every non-copy coordinate
is shifted forward by `k` within its head/gap with weight `1` or `ρ^k`. -/
theorem D_pow_noncopy_apply (G : GridSpec p 𝕜) (k : ℕ) (x : G.E) (idx : Fin G.r_star × Fin G.c)
    (hnc : ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d)) :
    ((G.D ^ k) x).ofLp idx =
      match G.rowKind idx.1 with
      | RowKind.copy _ _ =>
          if h : G.b.d + k ≤ idx.2.val then
            (G.ρ : 𝕜) ^ k * x.ofLp (idx.1, ⟨idx.2.val - k, by omega⟩)
          else 0
      | RowKind.recomp nr _ _ _ _ _ _ =>
          if h1 : k ≤ idx.2.val ∧ idx.2.val < nr then
            x.ofLp (idx.1, ⟨idx.2.val - k, by omega⟩)
          else if h2 : nr + k ≤ idx.2.val then
            (G.ρ : 𝕜) ^ k * x.ofLp (idx.1, ⟨idx.2.val - k, by omega⟩)
          else 0 := by
  induction k generalizing idx with
  | zero =>
      simp only [pow_zero, one_apply_eq_self, one_mul, Nat.add_zero, Nat.sub_zero,
        Nat.zero_le, true_and]
      cases hk : G.rowKind idx.1 with
      | copy s hs =>
          have hge : G.b.d ≤ idx.2.val := by
            by_contra hlt; exact hnc ⟨⟨s, hs, hk⟩, not_le.mp hlt⟩
          simp [hge]
      | recomp nr _ _ _ _ _ _ =>
          by_cases hlt : idx.2.val < nr
          · simp [hlt]
          · simp [hlt, not_lt.mp hlt]
  | succ k ih =>
      rw [pow_succ']
      change (G.D ((G.D ^ k) x)).ofLp idx = _
      rw [G.D_apply]
      cases hk : G.rowKind idx.1 with
      | copy s hs =>
          have hge : G.b.d ≤ idx.2.val := by
            by_contra hlt; exact hnc ⟨⟨s, hs, hk⟩, not_le.mp hlt⟩
          dsimp only
          rw [dite_eq_right (not_lt.mpr hge)]
          by_cases hprev : G.b.d < idx.2.val
          · rw [dite_eq_left hprev]
            have hnc' : ¬ (G.IsCopy idx.1 ∧ idx.2.val - 1 < G.b.d) := by
              rintro ⟨_, hlt⟩; omega
            rw [ih (idx.1, ⟨idx.2.val - 1, by omega⟩) hnc', hk]
            dsimp only
            by_cases hsub : G.b.d + k ≤ idx.2.val - 1
            · rw [dite_eq_left hsub, dite_eq_left (by omega)]
              have hfin : ((idx.1, ⟨idx.2.val - 1 - k, by omega⟩) : Fin G.r_star × Fin G.c) =
                  (idx.1, ⟨idx.2.val - (k + 1), by omega⟩) :=
                Prod.ext rfl (Fin.ext (by dsimp; omega))
              rw [hfin, pow_succ']
              ring
            · rw [dite_eq_right hsub, dite_eq_right (by omega), mul_zero]
          · rw [dite_eq_right hprev, dite_eq_right (by omega)]
      | recomp nr _ _ _ _ _ _ =>
          dsimp only
          by_cases h1 : 0 < idx.2.val ∧ idx.2.val < nr
          · rw [dite_eq_left h1]
            have hnc' : ¬ (G.IsCopy idx.1 ∧ idx.2.val - 1 < G.b.d) := by
              rintro ⟨⟨s, hs, hc⟩, _⟩; rw [hk] at hc; cases hc
            rw [ih (idx.1, ⟨idx.2.val - 1, by omega⟩) hnc', hk]
            dsimp only
            by_cases hsub : k ≤ idx.2.val - 1 ∧ idx.2.val - 1 < nr
            · rw [dite_eq_left hsub, dite_eq_left (by omega)]
              exact congrArg x.ofLp (Prod.ext rfl (Fin.ext (by dsimp; omega)))
            · rw [dite_eq_right hsub, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
          · rw [dite_eq_right h1]
            by_cases h2 : nr < idx.2.val
            · rw [dite_eq_left h2]
              have hnc' : ¬ (G.IsCopy idx.1 ∧ idx.2.val - 1 < G.b.d) := by
                rintro ⟨⟨s, hs, hc⟩, _⟩; rw [hk] at hc; cases hc
              rw [ih (idx.1, ⟨idx.2.val - 1, by omega⟩) hnc', hk]
              dsimp only
              rw [dite_eq_right (by omega)]
              by_cases hsub : nr + k ≤ idx.2.val - 1
              · rw [dite_eq_left hsub, dite_eq_right (by omega), dite_eq_left (by omega)]
                have hfin : ((idx.1, ⟨idx.2.val - 1 - k, by omega⟩) : Fin G.r_star × Fin G.c) =
                    (idx.1, ⟨idx.2.val - (k + 1), by omega⟩) :=
                  Prod.ext rfl (Fin.ext (by dsimp; omega))
                rw [hfin, pow_succ']
                ring
              · rw [dite_eq_right hsub, dite_eq_right (by omega), dite_eq_right (by omega), mul_zero]
            · rw [dite_eq_right h2, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- On the non-copy complement, `‖D^k x‖ ≤ ρ^k ‖x‖`. -/
theorem norm_D_pow_noncopy_le (G : GridSpec p 𝕜) (k : ℕ) (x : G.E)
    (hzero : ∀ r : Fin G.r_star, G.IsCopy r → G.Prow r x = 0) :
    ‖(G.D ^ k) x‖ ≤ G.ρ ^ k * ‖x‖ := by
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ofReal_p_toReal]; exact p_pos
  have hρ0 : 0 ≤ G.ρ := (lt_trans zero_lt_one G.hρ).le
  rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
  have hcopy_zero : ∀ idx : Fin G.r_star × Fin G.c,
      G.IsCopy idx.1 → idx.2.val < G.b.d → ((G.D ^ k) x).ofLp idx = 0 := by
    intro idx hc hi
    obtain ⟨s, hs, hk⟩ := hc
    have h := G.Prow_D_pow_copy idx.1 hk k x
    rw [hzero idx.1 ⟨s, hs, hk⟩, map_zero] at h
    have hv := congrArg (fun v => (G.b.e_coord v).ofLp ⟨idx.2.val, hi⟩) h
    simpa [Prow] using hv
  have hcoord : ∀ idx : Fin G.r_star × Fin G.c,
      ‖((G.D ^ k) x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
        G.ρ ^ (k * (ENNReal.ofReal p).toReal) *
          (if h : k ≤ idx.2.val then ‖x.ofLp (idx.1, ⟨idx.2.val - k, by omega⟩)‖ ^ (ENNReal.ofReal p).toReal else 0) := by
    intro idx
    by_cases hc : G.IsCopy idx.1 ∧ idx.2.val < G.b.d
    · rw [hcopy_zero idx hc.1 hc.2, norm_zero, Real.zero_rpow hp_pos.ne']
      exact mul_nonneg (Real.rpow_nonneg hρ0 _) (by split_ifs <;> positivity)
    · rw [G.D_pow_noncopy_apply k x idx hc]
      cases G.rowKind idx.1 with
      | copy _ _ =>
          dsimp only
          split_ifs with h1 h2
          · rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hρ0,
              Real.mul_rpow (pow_nonneg hρ0 _) (norm_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul hρ0]
          · omega
          · rw [norm_zero, Real.zero_rpow hp_pos.ne']; positivity
          · rw [norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
      | recomp nr _ _ _ _ _ _ =>
          dsimp only
          split_ifs with h1 h2 h3 h4
          · have h1le : (1 : ℝ) ≤ G.ρ ^ (k * (ENNReal.ofReal p).toReal) :=
              Real.one_le_rpow G.hρ.le (mul_nonneg (Nat.cast_nonneg k) hp_pos.le)
            nlinarith [Real.rpow_nonneg (norm_nonneg (x.ofLp (idx.1, ⟨idx.2.val - k, by omega⟩)))
              (ENNReal.ofReal p).toReal]
          · omega
          · rw [norm_mul, norm_pow, RCLike.norm_ofReal, abs_of_nonneg hρ0,
              Real.mul_rpow (pow_nonneg hρ0 _) (norm_nonneg _), ← Real.rpow_natCast,
              ← Real.rpow_mul hρ0]
          · omega
          · rw [norm_zero, Real.zero_rpow hp_pos.ne']; positivity
          · rw [norm_zero, Real.zero_rpow hp_pos.ne', mul_zero]
  have hsum : ∑ idx : Fin G.r_star × Fin G.c, ‖((G.D ^ k) x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
      G.ρ ^ (k * (ENNReal.ofReal p).toReal) *
        ∑ idx : Fin G.r_star × Fin G.c, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal := by
    refine (Finset.sum_le_sum fun idx _ => hcoord idx).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hρ0 _)
    let f : Fin G.r_star × Fin G.c → Fin G.r_star × Fin G.c := fun idx =>
      if h : k ≤ idx.2.val then (idx.1, ⟨idx.2.val - k, by omega⟩) else idx
    have hinj : Set.InjOn f {idx : Fin G.r_star × Fin G.c | k ≤ idx.2.val} := by
      rintro ⟨r₁, i₁⟩ h1 ⟨r₂, i₂⟩ h2 heq
      simp only [Set.mem_ofPred_eq] at h1 h2
      simp only [f, dite_eq_left h1, dite_eq_left h2, Prod.mk.injEq, Fin.ext_iff] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext (by dsimp at heq ⊢; omega))
    calc ∑ idx : Fin G.r_star × Fin G.c,
            (if h : k ≤ idx.2.val then ‖x.ofLp (idx.1, ⟨idx.2.val - k, by omega⟩)‖ ^ (ENNReal.ofReal p).toReal else 0)
        = ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => k ≤ idx.2.val),
            ‖x.ofLp (f idx)‖ ^ (ENNReal.ofReal p).toReal := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun idx _ => ?_
            by_cases hk : k ≤ idx.2.val <;> simp [f, hk]
      _ = ∑ idx' ∈ (Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c => k ≤ idx.2.val)).image f,
            ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal := by
            symm
            exact Finset.sum_image (by simpa [Set.InjOn] using hinj)
      _ ≤ ∑ idx' : Fin G.r_star × Fin G.c, ‖x.ofLp idx'‖ ^ (ENNReal.ofReal p).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _
  simp only [one_div]
  calc (∑ idx, ‖((G.D ^ k) x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹
      ≤ (G.ρ ^ (k * (ENNReal.ofReal p).toReal) *
          ∑ idx, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hsum (inv_nonneg.mpr hp_pos.le)
    _ = G.ρ ^ k * (∑ idx, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hρ0 _)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul hρ0, mul_assoc, mul_inv_cancel₀ hp_pos.ne', mul_one, Real.rpow_natCast]

/-- `ℓ^p` norm splitting for an operator that acts as `J_r ∘L A ∘L P_r` on copy heads and
preserves the coordinate complement with norm `≤ C`: `‖M‖ ≤ max ‖A‖ C`. -/
theorem opNorm_le_max_of_copy_split (G : GridSpec p 𝕜) (M : G.E →L[𝕜] G.E)
    (A : G.b.K →L[𝕜] G.b.K) {C : ℝ} (hC : 0 ≤ C)
    (hprimal : ∀ r : Fin G.r_star, G.IsCopy r → ∀ v : G.b.K, M (G.Jrow r v) = G.Jrow r (A v))
    (hdual : ∀ r : Fin G.r_star, G.IsCopy r → ∀ x : G.E, G.Prow r (M x) = A (G.Prow r x))
    (hrest : ∀ x : G.E, (∀ r : Fin G.r_star, G.IsCopy r → G.Prow r x = 0) → ‖M x‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ max ‖A‖ C := by
  classical
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := by rw [ofReal_p_toReal]; exact p_pos
  have hM0 : 0 ≤ max ‖A‖ C := le_trans hC (le_max_right _ _)
  let copyRows := Finset.univ.filter (fun r : Fin G.r_star => G.IsCopy r)
  refine ContinuousLinearMap.opNorm_le_bound _ hM0 fun x => ?_
  let x_copy : G.E := G.copySum (ContinuousLinearMap.id 𝕜 G.b.K) x
  let x_rest : G.E := x - x_copy
  have hx_copy_apply : ∀ idx : Fin G.r_star × Fin G.c,
      x_copy.ofLp idx = if G.IsCopy idx.1 ∧ idx.2.val < G.b.d then x.ofLp idx else 0 := by
    intro idx
    simp only [x_copy, copySum, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.id_apply]
    by_cases hc : G.IsCopy idx.1 ∧ idx.2.val < G.b.d
    · rw [if_pos hc, Finset.sum_eq_single idx.1]
      · rw [Jrow_apply, dif_pos ⟨rfl, hc.2⟩]
        change (G.b.e_coord (G.b.e_coord.symm _)).ofLp ⟨idx.2.val, hc.2⟩ = x.ofLp idx
        rw [LinearIsometryEquiv.apply_symm_apply]
      · intro r' _ hne; rw [Jrow_apply, dif_neg (fun h => hne h.1.symm)]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1⟩) h
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun r' hr' => ?_
      rw [Jrow_apply, dif_neg]
      rintro ⟨rfl, hlt⟩
      exact hc ⟨(Finset.mem_filter.mp hr').2, hlt⟩
  have hx_rest_apply : ∀ idx : Fin G.r_star × Fin G.c,
      x_rest.ofLp idx = if G.IsCopy idx.1 ∧ idx.2.val < G.b.d then 0 else x.ofLp idx := by
    intro idx
    change x.ofLp idx - x_copy.ofLp idx = _
    rw [hx_copy_apply]
    split_ifs <;> simp
  have hPx_rest : ∀ r : Fin G.r_star, G.IsCopy r → G.Prow r x_rest = 0 := by
    intro r hr
    apply G.b.e_coord.injective
    rw [map_zero]
    ext i
    change (G.b.e_coord (G.b.e_coord.symm _)).ofLp i = 0
    rw [LinearIsometryEquiv.apply_symm_apply]
    change x_rest.ofLp (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩) = 0
    rw [hx_rest_apply, ite_eq_left ⟨hr, i.isLt⟩]
  have hM_copy : M x_copy = G.copySum A x := by
    simp only [x_copy, copySum, _root_.sum_apply, map_sum, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.id_apply]
    refine Finset.sum_congr rfl fun r hr => hprimal r (Finset.mem_filter.mp hr).2 (G.Prow r x)
  have hM_copy_apply : ∀ idx : Fin G.r_star × Fin G.c,
      ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d) → (M x_copy).ofLp idx = 0 := by
    intro idx hnc
    rw [hM_copy]
    simp only [copySum, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Jrow_apply, dif_neg]
    rintro ⟨rfl, hlt⟩
    exact hnc ⟨(Finset.mem_filter.mp hr).2, hlt⟩
  have hM_rest_apply : ∀ idx : Fin G.r_star × Fin G.c,
      G.IsCopy idx.1 ∧ idx.2.val < G.b.d → (M x_rest).ofLp idx = 0 := by
    intro idx hc
    have h := hdual idx.1 hc.1 x_rest
    rw [hPx_rest idx.1 hc.1, map_zero] at h
    have hv := congrArg (fun v => (G.b.e_coord v).ofLp ⟨idx.2.val, hc.2⟩) h
    simpa [Prow] using hv
  have hsum_split : ∀ (y : G.E),
      ∑ idx : Fin G.r_star × Fin G.c, ‖y.ofLp idx‖ ^ (ENNReal.ofReal p).toReal =
        (∑ r ∈ copyRows, ‖G.Prow r y‖ ^ (ENNReal.ofReal p).toReal) +
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
            ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d)),
          ‖y.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) := by
    intro y
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun idx : Fin G.r_star × Fin G.c => G.IsCopy idx.1 ∧ idx.2.val < G.b.d)]
    congr 1
    have hsigma :
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
            G.IsCopy idx.1 ∧ idx.2.val < G.b.d),
          ‖y.ofLp idx‖ ^ (ENNReal.ofReal p).toReal =
        ∑ s ∈ copyRows.sigma (fun _ => (Finset.univ : Finset (Fin G.b.d))),
          ‖y.ofLp (s.1, ⟨s.2.val, lt_trans s.2.isLt G.d_lt_c⟩)‖ ^ (ENNReal.ofReal p).toReal := by
      refine Finset.sum_bij (fun idx hidx =>
          (⟨idx.1, ⟨idx.2.val, (Finset.mem_filter.mp hidx).2.2⟩⟩ : Σ _ : Fin G.r_star, Fin G.b.d))
        (fun idx hidx => Finset.mem_sigma.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2.1⟩,
           Finset.mem_univ _⟩)
        (fun a _ b _ heq => by
          have h1 : a.1 = b.1 := congrArg Sigma.fst heq
          have h2 : a.2.val = b.2.val := congrArg (fun z : Σ _ : Fin G.r_star, Fin G.b.d => z.2.val) heq
          exact Prod.ext h1 (Fin.ext h2))
        (fun ⟨r, i⟩ h => ⟨(r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp h).1).2, i.isLt⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsigma, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← G.b.e_coord.norm_map (G.Prow r y), PiLp.norm_eq_sum hp_pos, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        hp_pos.ne']
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    change y.ofLp (r, ⟨i.val, lt_trans i.isLt G.d_lt_c⟩) =
      (G.b.e_coord (G.b.e_coord.symm _)).ofLp i
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hcopy_le : ∑ r ∈ copyRows, ‖G.Prow r (M x)‖ ^ (ENNReal.ofReal p).toReal ≤
      (max ‖A‖ C) ^ (ENNReal.ofReal p).toReal *
        ∑ r ∈ copyRows, ‖G.Prow r x‖ ^ (ENNReal.ofReal p).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [hdual r (Finset.mem_filter.mp hr).2 x, ← Real.mul_rpow hM0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      hp_pos.le
  have hrest_le : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
          ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d)),
        ‖(M x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
      (max ‖A‖ C) ^ (ENNReal.ofReal p).toReal *
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
            ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d)),
          ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal := by
    have hMrest_eq : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
            ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d)),
          ‖(M x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal =
        ‖M x_rest‖ ^ (ENNReal.ofReal p).toReal := by
      rw [PiLp.norm_eq_sum hp_pos, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hp_pos.ne']
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idx : Fin G.r_star × Fin G.c => G.IsCopy idx.1 ∧ idx.2.val < G.b.d)]
      have hz : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
              G.IsCopy idx.1 ∧ idx.2.val < G.b.d),
            ‖(M x_rest).ofLp idx‖ ^ (ENNReal.ofReal p).toReal = 0 :=
        Finset.sum_eq_zero fun idx hidx => by
          rw [hM_rest_apply idx (Finset.mem_filter.mp hidx).2, norm_zero,
            Real.zero_rpow hp_pos.ne']
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hx_eq : x = x_copy + x_rest := by simp [x_rest]
      have : (M x).ofLp idx = (M x_rest).ofLp idx := by
        conv_lhs => rw [hx_eq, map_add]
        change (M x_copy).ofLp idx + (M x_rest).ofLp idx = _
        rw [hM_copy_apply idx (Finset.mem_filter.mp hidx).2, zero_add]
      rw [this]
    have hxrest_eq : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
            ¬ (G.IsCopy idx.1 ∧ idx.2.val < G.b.d)),
          ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal =
        ‖x_rest‖ ^ (ENNReal.ofReal p).toReal := by
      rw [PiLp.norm_eq_sum hp_pos, one_div,
        Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          hp_pos.ne']
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idx : Fin G.r_star × Fin G.c => G.IsCopy idx.1 ∧ idx.2.val < G.b.d)]
      have hz : ∑ idx ∈ Finset.univ.filter (fun idx : Fin G.r_star × Fin G.c =>
              G.IsCopy idx.1 ∧ idx.2.val < G.b.d),
            ‖x_rest.ofLp idx‖ ^ (ENNReal.ofReal p).toReal = 0 :=
        Finset.sum_eq_zero fun idx hidx => by
          rw [hx_rest_apply, ite_eq_left (Finset.mem_filter.mp hidx).2, norm_zero,
            Real.zero_rpow hp_pos.ne']
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun idx hidx => ?_
      rw [hx_rest_apply, ite_eq_right (Finset.mem_filter.mp hidx).2]
    rw [hMrest_eq, hxrest_eq, ← Real.mul_rpow hM0 (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _)
      ((hrest x_rest hPx_rest).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
      hp_pos.le
  rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
  have htot : ∑ idx : Fin G.r_star × Fin G.c, ‖(M x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal ≤
      (max ‖A‖ C) ^ (ENNReal.ofReal p).toReal *
        ∑ idx : Fin G.r_star × Fin G.c, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal := by
    rw [hsum_split (M x), hsum_split x, mul_add]
    exact add_le_add hcopy_le hrest_le
  simp only [one_div]
  calc (∑ idx, ‖(M x).ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹
      ≤ ((max ‖A‖ C) ^ (ENNReal.ofReal p).toReal *
          ∑ idx, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
          htot (inv_nonneg.mpr hp_pos.le)
    _ = max ‖A‖ C *
          (∑ idx, ‖x.ofLp idx‖ ^ (ENNReal.ofReal p).toReal) ^ (ENNReal.ofReal p).toReal⁻¹ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hM0 _)
          (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
          Real.rpow_rpow_inv hM0 hp_pos.ne']

/-- Norm bound for `D^k` on the full grid: if `ρ^d ≤ 1 + τ` and `k ≤ d`, then `‖D^k‖ ≤ B(τ)`. -/
theorem norm_D_pow_le_B (G : GridSpec p 𝕜) {τ : ℝ} (hρd : G.ρ ^ G.b.d ≤ 1 + τ) {k : ℕ}
    (hk : k ≤ G.b.d) : ‖G.D ^ k‖ ≤ G.b.B τ := by
  have hmax : max ‖G.b.t ^ k‖ (G.ρ ^ k) ≤ G.b.B τ :=
    max_le (G.b.norm_pow_le_B τ k)
      ((pow_le_pow_right₀ G.hρ.le hk).trans (hρd.trans (G.b.one_add_le_B τ)))
  refine le_trans ?_ hmax
  exact G.opNorm_le_max_of_copy_split (G.D ^ k) (G.b.t ^ k)
    (pow_nonneg (lt_trans zero_lt_one G.hρ).le _)
    (fun r ⟨_, _, hkr⟩ v => G.D_pow_Jrow_copy r hkr k v)
    (fun r ⟨_, _, hkr⟩ x => G.Prow_D_pow_copy r hkr k x)
    (fun x hx => G.norm_D_pow_noncopy_le k x hx)

/-- `aeval D q` norm bound for `deg q ≤ d`:
`‖aeval D q‖ ≤ max ‖aeval t q‖ ((1 + τ) * polyL1Norm q)`. -/
theorem norm_aeval_D_le (G : GridSpec p 𝕜) {τ : ℝ} (hτ : 0 ≤ τ) (hρd : G.ρ ^ G.b.d ≤ 1 + τ)
    {q : 𝕜[X]} (hdeg : q.natDegree ≤ G.b.d) :
    ‖aeval G.D q‖ ≤ max ‖aeval G.b.t q‖ ((1 + τ) * polyL1Norm q) := by
  refine G.opNorm_le_max_of_copy_split (aeval G.D q) (aeval G.b.t q)
    (mul_nonneg (by linarith) (polyL1Norm_nonneg q))
    (fun r ⟨_, _, hkr⟩ v => G.aeval_D_Jrow_copy r hkr q v)
    (fun r ⟨_, _, hkr⟩ x => G.Prow_aeval_D_copy r hkr q x)
    (fun x hx => ?_)
  rw [aeval_eq_sum_support, _root_.sum_apply]
  calc ‖∑ j ∈ q.support, q.coeff j • (G.D ^ j) x‖
      ≤ ∑ j ∈ q.support, ‖q.coeff j • (G.D ^ j) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ q.support, ‖q.coeff j‖ * ((1 + τ) * ‖x‖) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hjd : j ≤ G.b.d := (Polynomial.le_natDegree_of_mem_supp j hj).trans hdeg
          exact (G.norm_D_pow_noncopy_le j x hx).trans
            (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ G.hρ.le hjd).trans hρd) (norm_nonneg x))
    _ = (1 + τ) * polyL1Norm q * ‖x‖ := by
          rw [← Finset.sum_mul, polyL1Norm]; ring

/-- `‖aeval D q - copySum (aeval t q)‖ ≤ (1 + τ) * polyL1Norm q` for `deg q ≤ d`. -/
theorem norm_aeval_D_sub_copySum_le (G : GridSpec p 𝕜) {τ : ℝ} (hτ : 0 ≤ τ)
    (hρd : G.ρ ^ G.b.d ≤ 1 + τ) {q : 𝕜[X]} (hdeg : q.natDegree ≤ G.b.d) :
    ‖aeval G.D q - G.copySum (aeval G.b.t q)‖ ≤ (1 + τ) * polyL1Norm q := by
  classical
  have h1τ : 0 ≤ 1 + τ := by linarith
  have hM := G.opNorm_le_max_of_copy_split (aeval G.D q - G.copySum (aeval G.b.t q)) 0
    (mul_nonneg h1τ (polyL1Norm_nonneg q))
    (fun r hr v => by
      simp only [sub_apply, G.aeval_D_Jrow_copy r (hr.choose_spec.choose_spec) q v,
        copySum, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, zero_apply, map_zero]
      rw [Finset.sum_eq_single r]
      · rw [G.Prow_Jrow_self, sub_self]
      · intro r' _ hne; rw [G.Prow_Jrow_of_ne hne, map_zero, map_zero]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩) h)
    (fun r hr x => by
      simp only [sub_apply, map_sub,
        G.Prow_aeval_D_copy r (hr.choose_spec.choose_spec) q x,
        copySum, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, zero_apply, sub_eq_zero]
      rw [map_sum, Finset.sum_eq_single r]
      · rw [G.Prow_Jrow_self]
      · intro r' _ hne; rw [G.Prow_Jrow_of_ne hne.symm]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩) h)
    (fun x hx => by
      have hcs0 : G.copySum (aeval G.b.t q) x = 0 := by
        simp only [copySum, _root_.sum_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap]
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [hx r (Finset.mem_filter.mp hr).2, map_zero, map_zero]
      simp only [ContinuousLinearMap.sub_apply, hcs0, sub_zero]
      rw [aeval_eq_sum_support, _root_.sum_apply]
      calc ‖∑ j ∈ q.support, q.coeff j • (G.D ^ j) x‖
          ≤ ∑ j ∈ q.support, ‖q.coeff j • (G.D ^ j) x‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ q.support, ‖q.coeff j‖ * ((1 + τ) * ‖x‖) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_smul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hjd : j ≤ G.b.d := (Polynomial.le_natDegree_of_mem_supp j hj).trans hdeg
              exact (G.norm_D_pow_noncopy_le j x hx).trans
                (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ G.hρ.le hjd).trans hρd) (norm_nonneg x))
        _ = (1 + τ) * polyL1Norm q * ‖x‖ := by
              rw [← Finset.sum_mul, polyL1Norm]; ring)
  exact hM.trans (by rw [norm_zero, max_eq_right (mul_nonneg h1τ (polyL1Norm_nonneg q))])

/-! ### Boundary sum `β` and `‖S - D‖ ≤ β` -/

/-- Contribution of row `r`'s head to the boundary sum `β`. -/
def headBoundary (G : GridSpec p 𝕜) (r : Fin G.r_star) : ℝ :=
  match G.rowKind r with
  | RowKind.copy s _ => G.b.lastXiNorm * G.γ r * G.ρ ^ G.b.d / s
  | RowKind.recomp nr _ _ a _ Γ _ =>
      ‖G.gapVec r ⟨nr, by have := G.hc; have := G.hl; omega⟩ -
        ∑ j : Fin (G.l + 1), a.coeff j.val •
          G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩‖ / Γ

/-- Contribution of row `r`'s last coordinate to the boundary sum `β`. -/
def endBoundary (G : GridSpec p 𝕜) (r : Fin G.r_star) : ℝ :=
  if r.val + 1 < G.r_star then
    ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖ / (G.γ r * G.ρ ^ (G.c - 1))
  else 0

/-- The boundary sum `β` of equation (2.8). -/
def beta (G : GridSpec p 𝕜) : ℝ :=
  (∑ r : Fin G.r_star, G.headBoundary r) + (∑ r : Fin G.r_star, G.endBoundary r)

theorem headBoundary_nonneg (G : GridSpec p 𝕜) (r : Fin G.r_star) :
    0 ≤ G.headBoundary r := by
  unfold headBoundary
  cases G.rowKind r with
  | copy s hs =>
      exact div_nonneg
        (mul_nonneg
          (mul_nonneg (show 0 ≤ G.b.lastXiNorm from norm_nonneg _) (G.hγ r).le)
          (pow_pos (lt_trans zero_lt_one G.hρ) G.b.d).le)
        hs.le
  | recomp _ _ _ _ _ Γ hΓ =>
      exact div_nonneg (norm_nonneg _) hΓ.le

theorem endBoundary_nonneg (G : GridSpec p 𝕜) (r : Fin G.r_star) :
    0 ≤ G.endBoundary r := by
  unfold endBoundary
  split_ifs
  · exact div_nonneg (norm_nonneg _)
      (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)).le
  · exact le_rfl

theorem beta_nonneg (G : GridSpec p 𝕜) : 0 ≤ G.beta :=
  add_nonneg (Finset.sum_nonneg fun r _ => G.headBoundary_nonneg r)
    (Finset.sum_nonneg fun r _ => G.endBoundary_nonneg r)

/-- Equation (2.7): `‖S - D‖ ≤ β` on `ℓ^p`. -/
theorem norm_S_sub_D_le_beta (G : GridSpec p 𝕜) : ‖G.S - G.D‖ ≤ G.beta := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ G.beta_nonneg fun x => ?_
  have hrow_decomp : ∀ r : Fin G.r_star,
      (G.S - G.D) (WithLp.toLp (ENNReal.ofReal p) fun idx : Fin G.r_star × Fin G.c =>
          if idx.1 = r then x.ofLp idx else 0) =
        (match G.rowKind r with
          | RowKind.copy s _ =>
              ((G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ (G.Prow r x)) / (s : 𝕜)) •
                G.gapVec r ⟨G.b.d, G.d_lt_c⟩
          | RowKind.recomp nr _ _ a _ Γ _ =>
              x.ofLp (r, ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩) •
                (((Γ⁻¹ : ℝ) : 𝕜) • (G.gapVec r ⟨nr, by have := G.hc; have := G.hl; omega⟩ -
                  ∑ j : Fin (G.l + 1), a.coeff j.val •
                    G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩))) +
        (x.ofLp (r, ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩) •
          ((((G.γ r * G.ρ ^ (G.c - 1))⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) ⟨0, G.c_pos⟩)) := by
    intro r
    let xr : G.E := WithLp.toLp (ENNReal.ofReal p) fun idx => if idx.1 = r then x.ofLp idx else 0
    have hsplit : xr =
        (∑ i : Fin G.c, x.ofLp (r, i) • G.phi r i) := by
      ext ⟨r', j⟩
      simp only [xr, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, phi_apply]
      by_cases hrr' : r' = r
      · subst hrr'
        rw [if_pos rfl, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hrr']
        symm
        exact Finset.sum_eq_zero fun i _ => by simp [hrr']
    have hgap_terms : ∀ i : Fin G.c, G.headLen r ≤ i.val →
        (G.S - G.D) (G.phi r i) =
          if i.val = G.c - 1 then
            (((G.γ r * G.ρ ^ (G.c - 1))⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) ⟨0, G.c_pos⟩
          else 0 := by
      intro i hi
      by_cases hlast : i.val = G.c - 1
      · rw [if_pos hlast]
        have hfin : i = ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩ := Fin.ext hlast
        rw [hfin, ContinuousLinearMap.sub_apply, G.S_phi_last r, G.D_phi_last r, sub_zero]
      · rw [if_neg hlast]
        have hlt : i.val + 1 < G.c := by omega
        rw [ContinuousLinearMap.sub_apply, G.S_phi_gap_lt r hi hlt, G.D_phi_gap_lt r hi hlt,
          sub_self]
    cases hk : G.rowKind r with
    | copy s hs =>
        have hhead_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin G.c => i.val < G.b.d),
            x.ofLp (r, i) • G.phi r i = G.Jrow r (G.Prow r x) := by
          ext ⟨r', j⟩
          simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, phi_apply, Jrow_apply]
          by_cases hc : r' = r ∧ j.val < G.b.d
          · rw [dif_pos hc, Finset.sum_eq_single j]
            · simp only [hc.1, true_and, ↓reduceIte, smul_eq_mul, mul_one, Prow]
              change x.ofLp (r, j) = (G.b.e_coord (G.b.e_coord.symm _)).ofLp ⟨j.val, hc.2⟩
              rw [LinearIsometryEquiv.apply_symm_apply]
            · intro i _ hij; simp [hij.symm]
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc.2⟩) h
          · rw [dif_neg hc]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hlt : i.val < G.b.d := (Finset.mem_filter.mp hi).2
            split_ifs with hcond
            · exact absurd ⟨hcond.1, by have := congrArg Fin.val hcond.2; omega⟩ hc
            · simp
        rw [show (WithLp.toLp (ENNReal.ofReal p) fun idx => if idx.1 = r then x.ofLp idx else 0) = xr from rfl,
          hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin G.c => i.val < G.b.d), hhead_eq, map_add, map_sum]
        congr 1
        · rw [ContinuousLinearMap.sub_apply, G.S_Jrow_copy r hk, G.D_Jrow_copy r hk,
            add_sub_cancel_left]
        · have hge_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin G.c => ¬ i.val < G.b.d),
              (G.S - G.D) (x.ofLp (r, i) • G.phi r i) =
              x.ofLp (r, ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩) •
                ((((G.γ r * G.ρ ^ (G.c - 1))⁻¹ : ℝ) : 𝕜) • G.chainVec (r.val + 1) ⟨0, G.c_pos⟩) := by
            rw [Finset.sum_eq_single ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩]
            · rw [map_smul, hgap_terms _ (by simp [headLen, hk]; have := G.d_lt_c; omega)]
              simp
            · intro i hi hne
              have hge : G.b.d ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
              rw [map_smul, hgap_terms _ (by simp [headLen, hk]; exact hge),
                ite_eq_right (fun h => hne (Fin.ext h)), smul_zero]
            · intro h
              exact absurd (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp; have := G.d_lt_c; omega⟩) h
          exact hge_eq
    | recomp nr hnr1 hnr2 a ha Γ hΓ =>
        rw [show (WithLp.toLp (ENNReal.ofReal p) fun idx => if idx.1 = r then x.ofLp idx else 0) = xr from rfl,
          hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun i : Fin G.c => i.val < nr), map_add, map_sum, map_sum]
        congr 1
        · rw [Finset.sum_eq_single ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩]
          · rw [map_smul, sub_apply, G.S_phi_rec_last r hk,
              G.D_phi_rec_last r hk, sub_zero]
          · intro i hi hne
            have hlt : i.val < nr := (Finset.mem_filter.mp hi).2
            have hlt1 : i.val + 1 < nr := by
              have : i.val ≠ nr - 1 := fun h => hne (Fin.ext h)
              omega
            rw [map_smul, sub_apply, G.S_phi_rec_lt r hk hlt1,
              G.D_phi_rec_lt r hk hlt1, sub_self, smul_zero]
          · intro h
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩) h
        · rw [Finset.sum_eq_single ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩]
          · rw [map_smul, hgap_terms _ (by simp [headLen, hk]; have := G.hc; have := G.hl; omega)]
            simp
          · intro i hi hne
            have hge : nr ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
            rw [map_smul, hgap_terms _ (by simp [headLen, hk]; exact hge),
              ite_eq_right (fun h => hne (Fin.ext h)), smul_zero]
          · intro h
            exact absurd (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by dsimp; have := G.hc; have := G.hl; omega⟩) h
  have hx_eq : x = ∑ r : Fin G.r_star,
      WithLp.toLp (ENNReal.ofReal p) (fun idx : Fin G.r_star × Fin G.c =>
        if idx.1 = r then x.ofLp idx else 0) := by
    ext ⟨r', j⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single r']
    · simp
    · intro r _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hx_eq]
  rw [map_sum, beta, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [hrow_decomp r]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold headBoundary
    cases hk : G.rowKind r with
    | copy s hs =>
        rw [norm_smul, G.norm_gapVec, norm_div, RCLike.norm_ofReal, abs_of_pos hs]
        have hxi := (G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩).le_opNorm (G.Prow r x)
        have hPr : ‖G.Prow r x‖ ≤ ‖x‖ := by
          simpa using (G.Prow r).le_of_opNorm_le (G.norm_Prow_le_one r) x
        have h1 : ‖G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ (G.Prow r x)‖ ≤
            G.b.lastXiNorm * ‖x‖ :=
          hxi.trans (mul_le_mul_of_nonneg_left hPr (norm_nonneg _))
        have hpos : 0 ≤ G.γ r * G.ρ ^ G.b.d / s :=
          div_nonneg (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)).le hs.le
        calc ‖G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ (G.Prow r x)‖ / s *
                (G.γ r * G.ρ ^ G.b.d)
            = ‖G.b.xi ⟨G.b.d - 1, Nat.sub_lt G.b.hd zero_lt_one⟩ (G.Prow r x)‖ *
                (G.γ r * G.ρ ^ G.b.d / s) := by ring
          _ ≤ (G.b.lastXiNorm * ‖x‖) * (G.γ r * G.ρ ^ G.b.d / s) :=
                mul_le_mul_of_nonneg_right h1 hpos
          _ = G.b.lastXiNorm * G.γ r * G.ρ ^ G.b.d / s * ‖x‖ := by ring
    | recomp nr _ _ a _ Γ hΓ =>
        rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hΓ)]
        have hcoord := G.norm_coord_le x r ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩
        calc ‖x.ofLp (r, ⟨nr - 1, by have := G.hc; have := G.hl; omega⟩)‖ *
                (Γ⁻¹ * ‖G.gapVec r ⟨nr, by have := G.hc; have := G.hl; omega⟩ -
                  ∑ j : Fin (G.l + 1), a.coeff j.val •
                    G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩‖)
            ≤ ‖x‖ * (Γ⁻¹ * ‖G.gapVec r ⟨nr, by have := G.hc; have := G.hl; omega⟩ -
                  ∑ j : Fin (G.l + 1), a.coeff j.val •
                    G.chainVec (r.val - 1) ⟨nr + j.val, by have := G.hc; have := j.isLt; omega⟩‖) :=
                mul_le_mul_of_nonneg_right hcoord (by positivity)
          _ = _ := by ring
  · unfold endBoundary
    split_ifs with hlt
    · rw [norm_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _)))]
      have hcoord := G.norm_coord_le x r ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩
      have hpos : 0 ≤ (G.γ r * G.ρ ^ (G.c - 1))⁻¹ * ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖ :=
        mul_nonneg (inv_pos.mpr (mul_pos (G.hγ r) (pow_pos (lt_trans zero_lt_one G.hρ) _))).le
          (norm_nonneg _)
      calc ‖x.ofLp (r, ⟨G.c - 1, Nat.sub_lt G.c_pos zero_lt_one⟩)‖ *
              ((G.γ r * G.ρ ^ (G.c - 1))⁻¹ * ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖)
          ≤ ‖x‖ * ((G.γ r * G.ρ ^ (G.c - 1))⁻¹ * ‖G.chainVec (r.val + 1) ⟨0, G.c_pos⟩‖) :=
              mul_le_mul_of_nonneg_right hcoord hpos
        _ = _ := by ring
    · rw [G.chainVec_of_ge (by omega), smul_zero, smul_zero, norm_zero, zero_mul]

/-- Lemma 2.2 (Low powers): for `0 < τ ≤ 1`, `ρ^d ≤ 1 + τ`, `β ≤ δ`,
`2 * (d + 1) * B^2 * δ ≤ η ≤ 1`, and `q.natDegree ≤ d`. -/
theorem lemma2_2 (G : GridSpec p 𝕜) {τ δ η : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hρd : G.ρ ^ G.b.d ≤ 1 + τ) (hβδ : G.beta ≤ δ)
    (hδη : 2 * ((G.b.d : ℝ) + 1) * (G.b.B τ) ^ 2 * δ ≤ η) (hη1 : η ≤ 1) :
    (∀ q : 𝕜[X], q.natDegree ≤ G.b.d → ‖aeval G.S q - aeval G.D q‖ ≤ η * polyL1Norm q) ∧
    (∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖aeval G.S q‖ ≤ max ‖aeval G.b.t q‖ ((1 + τ) * polyL1Norm q) + η * polyL1Norm q) ∧
    (∀ r : Fin G.r_star, G.IsCopy r → ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖aeval G.S q ∘L (G.Jrow r).toContinuousLinearMap -
        (G.Jrow r).toContinuousLinearMap ∘L aeval G.b.t q‖ ≤ η * polyL1Norm q) ∧
    (∀ r : Fin G.r_star, G.IsCopy r → ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖G.Prow r ∘L aeval G.S q - aeval G.b.t q ∘L G.Prow r‖ ≤ η * polyL1Norm q) ∧
    (∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖aeval G.S q - G.copySum (aeval G.b.t q)‖ ≤ (1 + τ + η) * polyL1Norm q) := by
  have hB1 : 1 ≤ G.b.B τ := G.b.one_le_B hτ0.le
  have hδ0 : 0 ≤ δ := le_trans G.beta_nonneg hβδ
  have hpow : ∀ k ≤ G.b.d, ‖G.S ^ k - G.D ^ k‖ ≤ η ∧ ‖G.S ^ k‖ ≤ 2 * G.b.B τ :=
    norm_pow_sub_pow_le_of_telescoping G.S G.D hB1 hδ0 (hη1.trans hB1)
      (fun k hk => G.norm_D_pow_le_B hρd hk)
      (G.norm_S_sub_D_le_beta.trans hβδ)
      (by
        have h : (G.b.d : ℝ) ≤ (G.b.d : ℝ) + 1 := by linarith
        have : 0 ≤ (G.b.B τ) ^ 2 * δ := by positivity
        nlinarith)
  have hdiff : ∀ q : 𝕜[X], q.natDegree ≤ G.b.d →
      ‖aeval G.S q - aeval G.D q‖ ≤ η * polyL1Norm q := fun q hq =>
    norm_aeval_sub_le_of_pow_sub_le G.S G.D q fun k hk => (hpow k (hk.trans hq)).1
  refine ⟨hdiff, ?_, ?_, ?_, ?_⟩
  · intro q hq
    calc ‖aeval G.S q‖
        ≤ ‖aeval G.D q‖ + ‖aeval G.S q - aeval G.D q‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ max ‖aeval G.b.t q‖ ((1 + τ) * polyL1Norm q) + η * polyL1Norm q :=
            add_le_add (G.norm_aeval_D_le hτ0.le hρd hq) (hdiff q hq)
  · intro r hr q hq
    have heq : aeval G.S q ∘L (G.Jrow r).toContinuousLinearMap -
        (G.Jrow r).toContinuousLinearMap ∘L aeval G.b.t q =
        (aeval G.S q - aeval G.D q) ∘L (G.Jrow r).toContinuousLinearMap := by
      ext v
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap,
        G.aeval_D_Jrow_copy r hr.choose_spec.choose_spec q v]
    rw [heq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hJn : ‖(G.Jrow r).toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    exact (mul_le_of_le_one_right (norm_nonneg _) hJn).trans (hdiff q hq)
  · intro r hr q hq
    have heq : G.Prow r ∘L aeval G.S q - aeval G.b.t q ∘L G.Prow r =
        G.Prow r ∘L (aeval G.S q - aeval G.D q) := by
      ext x
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, map_sub,
        G.Prow_aeval_D_copy r hr.choose_spec.choose_spec q x]
    rw [heq]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (G.norm_Prow_le_one r)).trans (hdiff q hq)
  · intro q hq
    calc ‖aeval G.S q - G.copySum (aeval G.b.t q)‖
        = ‖(aeval G.S q - aeval G.D q) + (aeval G.D q - G.copySum (aeval G.b.t q))‖ := by
            congr 1; abel
      _ ≤ ‖aeval G.S q - aeval G.D q‖ + ‖aeval G.D q - G.copySum (aeval G.b.t q)‖ :=
            norm_add_le _ _
      _ ≤ η * polyL1Norm q + (1 + τ) * polyL1Norm q :=
            add_le_add (hdiff q hq) (G.norm_aeval_D_sub_copySum_le hτ0.le hρd hq)
      _ = (1 + τ + η) * polyL1Norm q := by ring

end GridSpec

end InvariantSubset
