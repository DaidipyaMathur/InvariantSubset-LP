/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Modifications Copyright (c) 2026 Daidipya Mathur.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import InvariantSubset.TowerEmbedding
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace InvariantSubset

/-! ### Measure space `Ω = ℕ × [0, 1)` and `L^p(Ω)` -/

/-- The underlying space `ℕ × ℝ` carrying `count × (volume|_{[0,1)})`. -/
abbrev Ω : Type := ℕ × ℝ

/-- The product measure `count × (volume.restrict [0, 1))`. -/
def μΩ : Measure Ω :=
  Measure.count.prod (volume.restrict (Ico (0 : ℝ) 1))

/-- The concrete Banach space `L^p(ℕ × [0, 1), 𝕜)`. -/
abbrev LpSpace (p : ℝ) (𝕜 : Type) [RCLike 𝕜] : Type :=
  Lp 𝕜 (ENNReal.ofReal p) μΩ

/-! ### Dyadic cells `{row} × [a, b)` -/

/-- A dyadic cell `{row} × [a, b)` inside `ℕ × [0, 1)`. -/
structure Cell where
  row : ℕ
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hab : a < b
  hb : b ≤ 1

namespace Cell

/-- The measurable subset `{row} × [a, b)` of `Ω`. -/
def set (c : Cell) : Set Ω :=
  {c.row} ×ˢ Ico c.a c.b

/-- The length `b - a` of the cell. -/
def len (c : Cell) : ℝ := c.b - c.a

theorem len_pos (c : Cell) : 0 < c.len := sub_pos.mpr c.hab

theorem len_nonneg (c : Cell) : 0 ≤ c.len := c.len_pos.le

theorem measurableSet (c : Cell) : MeasurableSet c.set :=
  (MeasurableSet.singleton c.row).prod measurableSet_Ico

theorem measure_eq (c : Cell) : μΩ c.set = ENNReal.ofReal c.len := by
  have hsub : Ico c.a c.b ⊆ Ico (0 : ℝ) 1 :=
    Ico_subset_Ico c.ha c.hb
  rw [μΩ, set, Measure.prod_prod, Measure.count_singleton, one_mul,
    Measure.restrict_apply measurableSet_Ico, inter_eq_left.mpr hsub,
    Real.volume_Ico, len]

theorem measure_ne_top (c : Cell) : μΩ c.set ≠ ⊤ := by
  rw [c.measure_eq]
  exact ENNReal.ofReal_ne_top

theorem measure_pos (c : Cell) : 0 < μΩ c.set := by
  rw [c.measure_eq]
  exact ENNReal.ofReal_pos.mpr c.len_pos

/-- Left half `{row} × [a, (a+b)/2)`. -/
def left (c : Cell) : Cell where
  row := c.row
  a := c.a
  b := (c.a + c.b) / 2
  ha := c.ha
  hab := by linarith [c.hab]
  hb := by linarith [c.hab, c.hb]

/-- Right half `{row} × [(a+b)/2, b)`. -/
def right (c : Cell) : Cell where
  row := c.row
  a := (c.a + c.b) / 2
  b := c.b
  ha := by linarith [c.ha, c.hab]
  hab := by linarith [c.hab]
  hb := c.hb

/-- Fresh full row `{k} × [0, 1)`. -/
def fresh (k : ℕ) : Cell where
  row := k
  a := 0
  b := 1
  ha := le_rfl
  hab := zero_lt_one
  hb := le_rfl

theorem left_len (c : Cell) : c.left.len = c.len / 2 := by
  simp only [left, len]; ring

theorem right_len (c : Cell) : c.right.len = c.len / 2 := by
  simp only [right, len]; ring

theorem fresh_len (k : ℕ) : (fresh k).len = 1 := by
  simp [fresh, len]

theorem left_union_right (c : Cell) : c.left.set ∪ c.right.set = c.set := by
  ext ⟨r, x⟩
  simp only [set, left, right, mem_union, mem_prod, mem_singleton_iff, mem_Ico]
  constructor
  · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
    · exact ⟨rfl, h1, by linarith [c.hab]⟩
    · exact ⟨rfl, by linarith [c.hab], h2⟩
  · rintro ⟨rfl, h1, h2⟩
    by_cases hx : x < (c.a + c.b) / 2
    · exact Or.inl ⟨rfl, h1, hx⟩
    · exact Or.inr ⟨rfl, not_lt.mp hx, h2⟩

theorem disjoint_left_right (c : Cell) : Disjoint c.left.set c.right.set := by
  rw [Set.disjoint_left]
  rintro ⟨r, x⟩ ⟨_, _, h1⟩ ⟨_, h2, _⟩
  dsimp only [left, right] at h1 h2
  linarith

theorem left_subset (c : Cell) : c.left.set ⊆ c.set := by
  rw [← c.left_union_right]; exact subset_union_left

theorem right_subset (c : Cell) : c.right.set ⊆ c.set := by
  rw [← c.left_union_right]; exact subset_union_right

theorem disjoint_of_ne_row {c₁ c₂ : Cell} (h : c₁.row ≠ c₂.row) :
    Disjoint c₁.set c₂.set := by
  rw [Set.disjoint_left]
  rintro ⟨r, x⟩ ⟨h1, _⟩ ⟨h2, _⟩
  simp only [mem_singleton_iff] at h1 h2
  exact h (h1.symm.trans h2)

end Cell

/-! ### Disjoint cell families and one step of bisection + fresh row allocation -/

/-- A finite family of pairwise disjoint cells using only rows `< nextRow`. -/
structure CellFamily (ι : Type) [Fintype ι] where
  cell : ι → Cell
  nextRow : ℕ
  row_lt : ∀ i, (cell i).row < nextRow
  disjoint : Pairwise fun i j => Disjoint (cell i).set (cell j).set

/-- Base family for `K 0 = 𝕜`: a single cell `{0} × [0, 1)`. -/
def baseCellFamily : CellFamily Unit where
  cell := fun _ => Cell.fresh 0
  nextRow := 1
  row_lt := fun _ => zero_lt_one
  disjoint := fun _ _ h => (h rfl).elim



section SingleCell

variable {𝕜 : Type} [RCLike 𝕜] (p q : ℝ) [hp : Fact (1 < p)]

private theorem hp_one_le : (1 : ENNReal) ≤ ENNReal.ofReal p := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal hp.out.le

private theorem hp_ne_zero : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (by linarith [hp.out])).ne'

omit hp in
private theorem hp_ne_top : ENNReal.ofReal p ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private theorem hp_toReal : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (by linarith [hp.out])

/-- Normalized indicator `ϕ_c = len(c)^(-1/p) · 1_{c.set}` in `L^p(Ω)`. -/
def cellInd (c : Cell) : LpSpace p 𝕜 :=
  indicatorConstLp (ENNReal.ofReal p) c.measurableSet c.measure_ne_top
    (((c.len ^ (-1 / p) : ℝ) : 𝕜))

theorem norm_cellInd (c : Cell) : ‖cellInd (𝕜 := 𝕜) p c‖ = 1 := by
  rw [cellInd, norm_indicatorConstLp (hp_ne_zero p) (hp_ne_top p),
    Measure.real_def, c.measure_eq, ENNReal.toReal_ofReal c.len_nonneg, hp_toReal p,
    RCLike.norm_ofReal, abs_of_nonneg (Real.rpow_nonneg c.len_nonneg _),
    ← Real.rpow_add c.len_pos]
  convert Real.rpow_zero c.len
  ring

omit hp in
private theorem smul_indicatorConstLp' {s : Set Ω} (hs : MeasurableSet s) (hμs : μΩ s ≠ ⊤)
    (a c : 𝕜) :
    a • indicatorConstLp (ENNReal.ofReal p) hs hμs c =
      indicatorConstLp (ENNReal.ofReal p) hs hμs (a * c) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul a (indicatorConstLp (ENNReal.ofReal p) hs hμs c),
    indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hs) (hμs := hμs) (c := c),
    indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := hs) (hμs := hμs) (c := a * c)]
    with ω h1 h2 h3
  rw [h1, Pi.smul_apply, h2, h3, smul_eq_mul]
  by_cases hω : ω ∈ s <;> simp [hω]
/-- Bisection identity: `2^(-1/p) · (ϕ_{c.left} + ϕ_{c.right}) = ϕ_c`. -/
theorem cellInd_bisect (c : Cell) :
    ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (cellInd (𝕜 := 𝕜) p c.left + cellInd (𝕜 := 𝕜) p c.right) =
      cellInd (𝕜 := 𝕜) p c := by
  have hscale : (((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) * (c.len / 2) ^ (-1 / p) = c.len ^ (-1 / p) := by
    have h2 : (2 : ℝ) ^ (-1 / p) = ((2 : ℝ) ^ (1 / p))⁻¹ := by
      rw [show (-1 / p : ℝ) = -(1 / p) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.div_rpow c.len_nonneg (by norm_num : (0 : ℝ) ≤ 2), h2, div_inv_eq_mul]
    have hpos : (2 : ℝ) ^ (1 / p) ≠ 0 := by positivity
    field_simp
  have h1 : ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • cellInd p c.left =
      indicatorConstLp (ENNReal.ofReal p) c.left.measurableSet c.left.measure_ne_top
        (((c.len ^ (-1 / p) : ℝ) : 𝕜)) := by
    rw [cellInd, smul_indicatorConstLp', ← RCLike.ofReal_mul, c.left_len, hscale]
  have h2 : ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • cellInd p c.right =
      indicatorConstLp (ENNReal.ofReal p) c.right.measurableSet c.right.measure_ne_top
        (((c.len ^ (-1 / p) : ℝ) : 𝕜)) := by
    rw [cellInd, smul_indicatorConstLp', ← RCLike.ofReal_mul, c.right_len, hscale]
  rw [smul_add, h1, h2, ← indicatorConstLp_disjoint_union c.left.measurableSet
    c.right.measurableSet c.left.measure_ne_top c.right.measure_ne_top c.disjoint_left_right]
  simp only [c.left_union_right, cellInd]

/-- Every `f ∈ L^p(Ω)` is integrable on any cell `c` (since `μΩ c.set < ∞` and `1 ≤ p`). -/
theorem integrableOn_cell (c : Cell) (f : LpSpace p 𝕜) :
    IntegrableOn f c.set μΩ := by
  have : IsFiniteMeasure (μΩ.restrict c.set) := isFiniteMeasure_restrict.mpr c.measure_ne_top
  exact ((Lp.memLp f).restrict c.set).integrable (hp_one_le p)

omit hp in
/-- Hölder bound on a single cell: `‖∫_{c} f‖ ≤ len(c)^(1/q) · (∫_{c} ‖f‖^p)^(1/p)`. -/
theorem norm_setIntegral_cell_le (hpq : p.HolderConjugate q) (c : Cell) (f : LpSpace p 𝕜) :
    ‖∫ ω in c.set, f ω ∂μΩ‖ ≤
      c.len ^ (1 / q) * (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
  have hμ : Fact (μΩ c.set < ⊤) := ⟨c.measure_ne_top.lt_top⟩
  have hfin : IsFiniteMeasure (μΩ.restrict c.set) :=
    isFiniteMeasure_restrict.mpr c.measure_ne_top
  have h1 : ‖∫ ω in c.set, f ω ∂μΩ‖ ≤ ∫ ω in c.set, ‖f ω‖ ∂μΩ :=
    norm_integral_le_integral_norm _
  have hf_lp : MemLp (fun ω => ‖f ω‖) (ENNReal.ofReal p) (μΩ.restrict c.set) :=
    (Lp.memLp f).norm.restrict c.set
  have h1_lq : MemLp (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal q) (μΩ.restrict c.set) :=
    memLp_const 1
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω => norm_nonneg (f ω))
    (ae_of_all _ fun _ => zero_le_one) hf_lp h1_lq
  simp only [mul_one, Real.one_rpow, integral_const, Measure.real_def,
    Measure.restrict_apply_univ, smul_eq_mul, c.measure_eq,
    ENNReal.toReal_ofReal c.len_nonneg] at hholder
  rw [mul_comm] at hholder
  exact h1.trans hholder


/-- `∫ ‖f‖^p dμΩ = ‖f‖^p` for `f ∈ L^p(Ω)`. -/
theorem integral_norm_rpow_eq (f : LpSpace p 𝕜) :
    ∫ ω, ‖f ω‖ ^ p ∂μΩ = ‖f‖ ^ p := by
  have hp0 : 0 < p := by linarith [hp.out]
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (hp_ne_zero p) (hp_ne_top p), hp_toReal p,
    ENNReal.toReal_rpow, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hm := ((Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)).aestronglyMeasurable
  rw [hp_toReal p] at hm
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _) hm]
  · congr 1
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm_eq_enorm]
  · exact Lp.aestronglyMeasurable f

/-- Cell averaging functional `ψ_c(f) = len(c)^(-1/q) · ∫_{c.set} f dμΩ`. -/
def cellAvg (hpq : p.HolderConjugate q) (c : Cell) : LpSpace p 𝕜 →L[𝕜] 𝕜 :=
  LinearMap.mkContinuous
    { toFun := fun f => (((c.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c.set, f ω ∂μΩ
      map_add' := fun f g => by
        have hfg : (fun ω => (f + g : LpSpace p 𝕜) ω) =ᵐ[μΩ.restrict c.set]
            (fun ω => f ω + g ω) :=
          (Lp.coeFn_add f g).filter_mono ae_restrict_le
        rw [integral_congr_ae hfg,
          integral_add (integrableOn_cell p c f) (integrableOn_cell p c g), mul_add]
      map_smul' := fun a f => by
        have haf : (fun ω => (a • f : LpSpace p 𝕜) ω) =ᵐ[μΩ.restrict c.set]
            (fun ω => a • f ω) :=
          (Lp.coeFn_smul a f).filter_mono ae_restrict_le
        rw [integral_congr_ae haf, integral_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul]
        ring }
    1
    (fun f => by
      change ‖(((c.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c.set, f ω ∂μΩ‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (Real.rpow_nonneg c.len_nonneg _)]
      have h1 := norm_setIntegral_cell_le p q hpq c f
      have h2 : (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) ≤ ‖f‖ := by
        have hle : ∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ ≤ ∫ ω, ‖f ω‖ ^ p ∂μΩ := by
          have hint := (Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)
          rw [hp_toReal p] at hint
          exact setIntegral_le_integral hint
            (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
        have hrpow := Real.rpow_le_rpow
          (setIntegral_nonneg c.measurableSet fun ω _ => Real.rpow_nonneg (norm_nonneg _) _)
          hle (one_div_nonneg.mpr hpq.pos.le)
        have hnorm : (∫ ω, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) = ‖f‖ := by
          rw [integral_norm_rpow_eq p f, ← Real.rpow_mul (norm_nonneg _),
            mul_one_div_cancel hpq.pos.ne', Real.rpow_one]
        exact hrpow.trans_eq hnorm
      calc c.len ^ (-1 / q) * ‖∫ ω in c.set, f ω ∂μΩ‖
          ≤ c.len ^ (-1 / q) * (c.len ^ (1 / q) * (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p)) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg c.len_nonneg _)
        _ = (c.len ^ (-1 / q) * c.len ^ (1 / q)) * (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by ring
        _ = (∫ ω in c.set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
            rw [← Real.rpow_add c.len_pos, show (-1 / q + 1 / q : ℝ) = 0 by ring,
              Real.rpow_zero, one_mul]
        _ ≤ ‖f‖ := h2)

/-- `ψ_c(ϕ_c) = 1`. -/
theorem cellAvg_cellInd_self (hpq : p.HolderConjugate q) (c : Cell) :
    cellAvg (𝕜 := 𝕜) p q hpq c (cellInd (𝕜 := 𝕜) p c) = 1 := by
  have hcoe : (fun ω => (cellInd (𝕜 := 𝕜) p c) ω) =ᵐ[μΩ.restrict c.set]
      fun _ => (((c.len ^ (-1 / p) : ℝ) : 𝕜)) := by
    filter_upwards [ae_restrict_of_ae
        (indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := c.measurableSet)
          (hμs := c.measure_ne_top) (c := (((c.len ^ (-1 / p) : ℝ) : 𝕜)))),
      ae_restrict_mem c.measurableSet] with ω hω hmem
    change (indicatorConstLp (ENNReal.ofReal p) c.measurableSet c.measure_ne_top
      (((c.len ^ (-1 / p) : ℝ) : 𝕜))) ω = _
    rw [hω, Set.indicator_of_mem hmem]
  change (((c.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c.set, (cellInd (𝕜 := 𝕜) p c) ω ∂μΩ = 1
  rw [integral_congr_ae hcoe, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    c.measure_eq, ENNReal.toReal_ofReal c.len_nonneg, RCLike.real_smul_eq_coe_mul,
    ← mul_assoc, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
  rw [show (1 : 𝕜) = ((1 : ℝ) : 𝕜) from RCLike.ofReal_one.symm]
  congr 1
  have hexp : -1 / q + 1 + -1 / p = 0 := by
    have := hpq.inv_add_inv_eq_one
    simp only [neg_div, one_div]
    linarith
  calc c.len ^ (-1 / q) * c.len * c.len ^ (-1 / p)
      = c.len ^ (-1 / q + 1 + -1 / p) := by
        rw [Real.rpow_add c.len_pos, Real.rpow_add c.len_pos, Real.rpow_one]
    _ = 1 := by rw [hexp, Real.rpow_zero]

/-- `ψ_{c₁}(ϕ_{c₂}) = 0` when `c₁` and `c₂` are disjoint. -/
theorem cellAvg_cellInd_disjoint (hpq : p.HolderConjugate q) {c₁ c₂ : Cell}
    (hd : Disjoint c₁.set c₂.set) :
    cellAvg (𝕜 := 𝕜) p q hpq c₁ (cellInd (𝕜 := 𝕜) p c₂) = 0 := by
  have hcoe : (fun ω => (cellInd (𝕜 := 𝕜) p c₂) ω) =ᵐ[μΩ.restrict c₁.set] fun _ => (0 : 𝕜) := by
    filter_upwards [ae_restrict_of_ae
        (indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := c₂.measurableSet)
          (hμs := c₂.measure_ne_top) (c := (((c₂.len ^ (-1 / p) : ℝ) : 𝕜)))),
      ae_restrict_mem c₁.measurableSet] with ω hω hmem
    change (indicatorConstLp (ENNReal.ofReal p) c₂.measurableSet c₂.measure_ne_top
      (((c₂.len ^ (-1 / p) : ℝ) : 𝕜))) ω = 0
    rw [hω, Set.indicator_of_notMem (Set.disjoint_left.mp hd hmem)]
  change (((c₁.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c₁.set, (cellInd (𝕜 := 𝕜) p c₂) ω ∂μΩ = 0
  rw [integral_congr_ae hcoe, integral_zero, mul_zero]

/-- Dual bisection identity: `2^(-1/q) · (ψ_{c.left} + ψ_{c.right}) = ψ_c`. -/
theorem cellAvg_bisect (hpq : p.HolderConjugate q) (c : Cell) :
    ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : 𝕜) • (cellAvg (𝕜 := 𝕜) p q hpq c.left + cellAvg (𝕜 := 𝕜) p q hpq c.right) =
      cellAvg (𝕜 := 𝕜) p q hpq c := by
  ext f
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  change ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : 𝕜) *
      ((((c.left.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c.left.set, f ω ∂μΩ +
       (((c.right.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c.right.set, f ω ∂μΩ) =
    (((c.len ^ (-1 / q) : ℝ) : 𝕜)) * ∫ ω in c.set, f ω ∂μΩ
  have hscale : (((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) * (c.len / 2) ^ (-1 / q) = c.len ^ (-1 / q) := by
    have h2 : (2 : ℝ) ^ (-1 / q) = ((2 : ℝ) ^ (1 / q))⁻¹ := by
      rw [show (-1 / q : ℝ) = -(1 / q) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.div_rpow c.len_nonneg (by norm_num : (0 : ℝ) ≤ 2), h2, div_inv_eq_mul]
    have hpos : (2 : ℝ) ^ (1 / q) ≠ 0 := by positivity
    field_simp
  rw [c.left_len, c.right_len, ← mul_add, ← mul_assoc, ← RCLike.ofReal_mul, hscale,
    ← setIntegral_union c.disjoint_left_right c.right.measurableSet
      (integrableOn_cell p c.left f) (integrableOn_cell p c.right f),
    c.left_union_right]

end SingleCell

/-! ### Stage 2b: Family-level isometry `J_cell` and norm-1 retraction `R_cell` -/

section FamilyMaps

variable {𝕜 : Type} [RCLike 𝕜] (p q : ℝ) [hp : Fact (1 < p)]

/-- Norm of a disjoint sum of `cellInd`s equals the `ℓ^p` norm of the coefficients. -/
theorem norm_sum_cellInd {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) (v : ι → 𝕜) :
    ‖∑ i : ι, v i • cellInd (𝕜 := 𝕜) p (F.cell i)‖ = (∑ i : ι, ‖v i‖ ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith [hp.out]
  -- Prove `‖∑ v_i • ϕ_i‖^p = ∑ ‖v_i‖^p`, then take `1/p`-th power
  suffices h : ‖∑ i : ι, v i • cellInd (𝕜 := 𝕜) p (F.cell i)‖ ^ p = ∑ i : ι, ‖v i‖ ^ p by
    rw [← h, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [← integral_norm_rpow_eq p]
  -- Pointwise a.e. equality: each `ω` lies in at most one `(F.cell i).set`
  have hsum_ae : (fun ω => (∑ i : ι, v i • cellInd (𝕜 := 𝕜) p (F.cell i) : LpSpace p 𝕜) ω) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (F.cell i).set.indicator
        (fun _ => v i * (((F.cell i).len ^ (-1 / p) : ℝ) : 𝕜)) ω := by
    have h1 : (fun ω => (∑ i : ι, v i • cellInd (𝕜 := 𝕜) p (F.cell i) : LpSpace p 𝕜) ω) =ᵐ[μΩ]
        fun ω => ∑ i : ι, (v i • cellInd (𝕜 := 𝕜) p (F.cell i) : LpSpace p 𝕜) ω := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ] with ω hω
        simpa using hω
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (v a • cellInd (𝕜 := 𝕜) p (F.cell a))
          (∑ i ∈ s, v i • cellInd (𝕜 := 𝕜) p (F.cell i)), ih] with ω hadd hih
        rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
    have h2 : ∀ i : ι, (fun ω => (v i • cellInd (𝕜 := 𝕜) p (F.cell i) : LpSpace p 𝕜) ω) =ᵐ[μΩ]
        fun ω => (F.cell i).set.indicator
          (fun _ => v i * (((F.cell i).len ^ (-1 / p) : ℝ) : 𝕜)) ω := fun i => by
      filter_upwards [Lp.coeFn_smul (v i) (cellInd (𝕜 := 𝕜) p (F.cell i)),
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (s := (F.cell i).set)
          (hs := (F.cell i).measurableSet) (hμs := (F.cell i).measure_ne_top)
          (c := (((F.cell i).len ^ (-1 / p) : ℝ) : 𝕜))] with ω hsmul hind
      rw [hsmul, Pi.smul_apply, cellInd, hind, smul_eq_mul]
      by_cases hmem : ω ∈ (F.cell i).set
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    filter_upwards [h1, ae_all_iff.mpr h2] with ω hω hall
    rw [hω]
    exact Finset.sum_congr rfl fun i _ => hall i
  have hpow_ae : (fun ω => ‖(∑ i : ι, v i • cellInd (𝕜 := 𝕜) p (F.cell i) : LpSpace p 𝕜) ω‖ ^ p) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (F.cell i).set.indicator
        (fun _ => ‖v i‖ ^ p * (F.cell i).len⁻¹) ω := by
    filter_upwards [hsum_ae] with ω hω
    rw [hω]
    by_cases hex : ∃ i, ω ∈ (F.cell i).set
    · obtain ⟨i₀, hi₀⟩ := hex
      have hother : ∀ j ≠ i₀, ω ∉ (F.cell j).set := fun j hj =>
        Set.disjoint_left.mp (F.disjoint hj.symm) hi₀
      rw [Finset.sum_eq_single i₀ (fun j _ hj => Set.indicator_of_notMem (hother j hj) _)
            (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single i₀ (fun j _ hj => Set.indicator_of_notMem (hother j hj) _)
            (fun h => (h (Finset.mem_univ _)).elim),
          Set.indicator_of_mem hi₀, Set.indicator_of_mem hi₀,
          norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg (F.cell i₀).len_nonneg _),
          Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (F.cell i₀).len_nonneg _),
          ← Real.rpow_mul (F.cell i₀).len_nonneg,
          show (-1 / p) * p = -1 by field_simp, Real.rpow_neg_one]
    · push Not at hex
      simp [Set.indicator_of_notMem (hex _), Real.zero_rpow hp0.ne']
  rw [integral_congr_ae hpow_ae, integral_finset_sum _ fun i _ =>
    (integrableOn_const (hs := (F.cell i).measure_ne_top)).integrable_indicator
      (F.cell i).measurableSet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (F.cell i).measurableSet, integral_const,
    Measure.real_def, Measure.restrict_apply_univ, (F.cell i).measure_eq,
    ENNReal.toReal_ofReal (F.cell i).len_nonneg, smul_eq_mul,
    mul_comm ((F.cell i).len), mul_assoc, inv_mul_cancel₀ (F.cell i).len_pos.ne', mul_one]

/-- The isometric embedding `J_cell F : ℓ^p(ι) →ₗᵢ[𝕜] L^p(Ω)` sending `e_i ↦ ϕ_{F.cell i}`. -/
def J_cell {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) :
    WithLp (ENNReal.ofReal p) (ι → 𝕜) →ₗᵢ[𝕜] LpSpace p 𝕜 where
  toLinearMap :=
    { toFun := fun v => ∑ i : ι, v.ofLp i • cellInd p (F.cell i)
      map_add' := fun u v => by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  norm_map' := fun v => by
    change ‖∑ i : ι, v.ofLp i • cellInd p (F.cell i)‖ = ‖v‖
    rw [norm_sum_cellInd p F v.ofLp,
      PiLp.norm_eq_sum (by rw [hp_toReal p]; linarith [hp.out]), hp_toReal p]

/-- The norm-1 retraction `R_cell F : L^p(Ω) →L[𝕜] ℓ^p(ι)` sending `f ↦ (ψ_{F.cell i}(f))_i`. -/
def R_cell (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι] (F : CellFamily ι) :
    LpSpace p 𝕜 →L[𝕜] WithLp (ENNReal.ofReal p) (ι → 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f => WithLp.toLp (ENNReal.ofReal p) (fun i => cellAvg p q hpq (F.cell i) f)
      map_add' := fun f g => by ext i; simp [map_add]
      map_smul' := fun a f => by ext i; simp [map_smul] }
    1
    (fun f => by
      have hp0 : 0 < p := by linarith [hp.out]
      rw [one_mul, PiLp.norm_eq_sum (by rw [hp_toReal p]; exact hp0), hp_toReal p]
      have hterm : ∀ i : ι, ‖cellAvg p q hpq (F.cell i) f‖ ^ p ≤
          ∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ := fun i => by
        have h1 : ‖cellAvg p q hpq (F.cell i) f‖ ≤
            (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
          change ‖(((F.cell i).len ^ (-1 / q) : ℝ) : 𝕜) * ∫ ω in (F.cell i).set, f ω ∂μΩ‖ ≤ _
          rw [norm_mul, RCLike.norm_ofReal,
            abs_of_nonneg (Real.rpow_nonneg (F.cell i).len_nonneg _)]
          calc (F.cell i).len ^ (-1 / q) * ‖∫ ω in (F.cell i).set, f ω ∂μΩ‖
              ≤ (F.cell i).len ^ (-1 / q) *
                  ((F.cell i).len ^ (1 / q) * (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p)) :=
                mul_le_mul_of_nonneg_left (norm_setIntegral_cell_le p q hpq (F.cell i) f)
                  (Real.rpow_nonneg (F.cell i).len_nonneg _)
            _ = ((F.cell i).len ^ (-1 / q) * (F.cell i).len ^ (1 / q)) *
                  (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by ring
            _ = (∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) := by
                rw [← Real.rpow_add (F.cell i).len_pos, show (-1 / q + 1 / q : ℝ) = 0 by ring,
                  Real.rpow_zero, one_mul]
        have h2 := Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le
        rwa [← Real.rpow_mul (setIntegral_nonneg (F.cell i).measurableSet
            fun ω _ => Real.rpow_nonneg (norm_nonneg _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one] at h2
      have hint : Integrable (fun ω => ‖f ω‖ ^ p) μΩ := by
        have h := (Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)
        rwa [hp_toReal p] at h
      have hsum : ∑ i : ι, ‖cellAvg p q hpq (F.cell i) f‖ ^ p ≤ ‖f‖ ^ p := by
        calc ∑ i : ι, ‖cellAvg p q hpq (F.cell i) f‖ ^ p
            ≤ ∑ i : ι, ∫ ω in (F.cell i).set, ‖f ω‖ ^ p ∂μΩ :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = ∫ ω in ⋃ i : ι, (F.cell i).set, ‖f ω‖ ^ p ∂μΩ := by
              rw [← integral_biUnion_finset Finset.univ
                (fun i _ => (F.cell i).measurableSet)
                (fun i _ j _ hij => F.disjoint hij)
                (fun i _ => hint.integrableOn)]
              simp
          _ ≤ ∫ ω, ‖f ω‖ ^ p ∂μΩ :=
              setIntegral_le_integral hint
                (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
          _ = ‖f‖ ^ p := integral_norm_rpow_eq p f
      have hr := Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
        hsum (one_div_nonneg.mpr hp0.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at hr)

theorem R_cell_J_cell (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (v : WithLp (ENNReal.ofReal p) (ι → 𝕜)) :
    R_cell (𝕜 := 𝕜) p q hpq F (J_cell (𝕜 := 𝕜) p F v) = v := by
  ext i
  change cellAvg p q hpq (F.cell i) (∑ j : ι, v.ofLp j • cellInd p (F.cell j)) = v.ofLp i
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_smul, cellAvg_cellInd_self, smul_eq_mul, mul_one]
  · intro j _ hji
    rw [map_smul, cellAvg_cellInd_disjoint p q hpq (F.disjoint hji.symm), smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem norm_R_cell_le_one (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) : ‖R_cell (𝕜 := 𝕜) p q hpq F‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end FamilyMaps


private theorem Cell.ext' {c₁ c₂ : Cell} (hr : c₁.row = c₂.row) (ha : c₁.a = c₂.a)
    (hb : c₁.b = c₂.b) : c₁ = c₂ := by
  cases c₁; cases c₂; simp_all

/-- The dyadic cell `{r} × [k / 2^m, (k + 1) / 2^m)`. -/
private def dyadicCell (r m k : ℕ) (hk : k < 2 ^ m) : Cell where
  row := r
  a := (k : ℝ) / (2 : ℝ) ^ m
  b := ((k : ℝ) + 1) / (2 : ℝ) ^ m
  ha := by positivity
  hab := by gcongr; linarith
  hb := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)


/-! ### Stage 4: Dual density via Riesz representation on `LpSpace p 𝕜` -/

section DualRep

variable {𝕜 : Type} [RCLike 𝕜] (p q : ℝ) [hp : Fact (1 < p)]

omit p q hp in
private theorem μΩ_row_inter_ne_top (row : ℕ) (E : Set ℝ) :
    μΩ ({row} ×ˢ (E ∩ Ico (0 : ℝ) 1)) ≠ ⊤ :=
  ((measure_mono (prod_mono_right inter_subset_right)).trans_lt
    (Cell.fresh row).measure_ne_top.lt_top).ne

omit p q hp in
private theorem norm_indicatorConstLp_sub_of_subset (r : ℝ) [hr : Fact (1 < r)]
    {s t : Set Ω} (hs : MeasurableSet s) (ht : MeasurableSet t) (hμt : μΩ t ≠ ⊤) (hst : s ⊆ t) :
    ‖indicatorConstLp (ENNReal.ofReal r) ht hμt (1 : 𝕜) -
      indicatorConstLp (ENNReal.ofReal r) hs ((measure_mono hst).trans_lt hμt.lt_top).ne (1 : 𝕜)‖ =
      (μΩ (t \ s)).toReal ^ (1 / r) := by
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hunion : s ∪ (t \ s) = t := union_diff_cancel hst
  have hμs : μΩ s ≠ ⊤ := ((measure_mono hst).trans_lt hμt.lt_top).ne
  have hμd : μΩ (t \ s) ≠ ⊤ := ((measure_mono diff_subset).trans_lt hμt.lt_top).ne
  have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r) hs (ht.diff hs)
    hμs hμd hdisj (c := (1 : 𝕜))
  have hsub : indicatorConstLp (ENNReal.ofReal r) ht hμt (1 : 𝕜) -
      indicatorConstLp (ENNReal.ofReal r) hs hμs (1 : 𝕜) =
      indicatorConstLp (ENNReal.ofReal r) (ht.diff hs) hμd (1 : 𝕜) := by
    rw [sub_eq_iff_eq_add', ← hadd]; simp only [hunion]
  rw [hsub, norm_indicatorConstLp (hp_ne_zero r) (hp_ne_top r),
    norm_one, one_mul, Measure.real_def, hp_toReal r]

private theorem μΩ_inter_fresh_ne_top (r : ℕ) (s : Set Ω) :
    μΩ (s ∩ (Cell.fresh r).set) ≠ ⊤ :=
  ((measure_mono inter_subset_right).trans_lt (Cell.fresh r).measure_ne_top.lt_top).ne

/-- Real-valued signed measure on row `r` induced by a continuous real-linear functional on `LpSpace p 𝕜`. -/
private def rowSignedMeasure (φ : LpSpace p 𝕜 →L[ℝ] ℝ) (r : ℕ) : SignedMeasure Ω := by
  classical
  refine
    { measureOf' := fun s =>
        if hs : MeasurableSet s then
          φ (indicatorConstLp (ENNReal.ofReal p) (hs.inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r s) (1 : 𝕜))
        else 0
      empty' := by
        simp only [MeasurableSet.empty, ↓reduceDIte, empty_inter]
        convert φ.map_zero
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp
      not_measurable' := fun s hs => dif_neg hs
      m_iUnion' := fun f hf hdisj => ?_ }
  have hp0 : 0 < p := by linarith [hp.out]
  simp only [MeasurableSet.iUnion hf, ↓reduceDIte, hf]
  -- Show `HasSum (fun i => 1_{f i ∩ row_r}) 1_{(⋃ i, f i) ∩ row_r}` in `LpSpace p 𝕜`
  have hsum_Lp : HasSum
      (fun i => indicatorConstLp (ENNReal.ofReal p) ((hf i).inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r (f i)) (1 : 𝕜))
      (indicatorConstLp (ENNReal.ofReal p)
        ((MeasurableSet.iUnion hf).inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r (⋃ i, f i)) (1 : 𝕜)) := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.eventually_atTop]
    let T : Set Ω := (⋃ i, f i) ∩ (Cell.fresh r).set
    let S : ℕ → Set Ω := fun k => (⋃ i < k, f i) ∩ (Cell.fresh r).set
    have hTm : MeasurableSet T := (MeasurableSet.iUnion hf).inter (Cell.fresh r).measurableSet
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      (MeasurableSet.biUnion (to_countable _) fun i _ => hf i).inter (Cell.fresh r).measurableSet
    have hTμ : μΩ T ≠ ⊤ := μΩ_inter_fresh_ne_top r (⋃ i, f i)
    have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
      diff_subset_diff_right (inter_subset_inter_left _
        (iUnion₂_mono' fun i hi => ⟨i, hi.trans_le hab, subset_rfl⟩))
    have hinter : ⋂ k, (T \ S k) = ∅ := by
      ext ω
      simp only [mem_iInter, mem_diff, T, S, mem_inter_iff, mem_iUnion,
        mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨⟨i, hxi⟩, hrow⟩ := (h 0).1
      exact (h (i + 1)).2 ⟨⟨i, Nat.lt_succ_self i, hxi⟩, hrow⟩
    have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
        (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
        ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
    have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal ^ (1 / p))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
        (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp h1
    obtain ⟨N, hN⟩ := (htend_real.eventually (gt_mem_nhds hε)).exists
    refine ⟨Finset.range N, fun F hF => ?_⟩
    have hsum_eq : ∑ i ∈ F, indicatorConstLp (ENNReal.ofReal p)
        ((hf i).inter (Cell.fresh r).measurableSet) (μΩ_inter_fresh_ne_top r (f i)) (1 : 𝕜) =
        indicatorConstLp (ENNReal.ofReal p)
          ((Finset.measurableSet_biUnion F fun i _ => hf i).inter (Cell.fresh r).measurableSet)
          (μΩ_inter_fresh_ne_top r (⋃ i ∈ F, f i)) (1 : 𝕜) := by
      clear hF
      induction F using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        apply Lp.ext
        filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ,
          indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
            (hs := (Finset.measurableSet_biUnion (∅ : Finset ℕ) fun i _ => hf i).inter
              (Cell.fresh r).measurableSet)
            (hμs := μΩ_inter_fresh_ne_top r (⋃ i ∈ (∅ : Finset ℕ), f i)) (c := (1 : 𝕜))]
          with ω h1 h2
        rw [h1, h2]
        simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        have hd : Disjoint (f a ∩ (Cell.fresh r).set) ((⋃ i ∈ s, f i) ∩ (Cell.fresh r).set) := by
          rw [Set.disjoint_left]
          rintro ω ⟨h1, _⟩ ⟨h2, _⟩
          simp only [mem_iUnion] at h2
          obtain ⟨i, his, hi⟩ := h2
          exact Set.disjoint_left.mp (hdisj (fun (heq : a = i) => ha (heq ▸ his))) h1 hi
        have hu : (f a ∩ (Cell.fresh r).set) ∪ ((⋃ i ∈ s, f i) ∩ (Cell.fresh r).set) =
            (⋃ i ∈ insert a s, f i) ∩ (Cell.fresh r).set := by
          ext ω; simp [mem_union, mem_inter_iff, mem_iUnion]; tauto
        rw [← indicatorConstLp_disjoint_union ((hf a).inter (Cell.fresh r).measurableSet)
          ((Finset.measurableSet_biUnion s fun i _ => hf i).inter (Cell.fresh r).measurableSet)
          (μΩ_inter_fresh_ne_top r (f a)) (μΩ_inter_fresh_ne_top r _) hd]
        simp only [hu]
    let SF : Set Ω := (⋃ i ∈ F, f i) ∩ (Cell.fresh r).set
    have hSFm : MeasurableSet SF :=
      (Finset.measurableSet_biUnion F fun i _ => hf i).inter (Cell.fresh r).measurableSet
    have hSFsub : SF ⊆ T := inter_subset_inter_left _ (iUnion₂_subset fun i _ => subset_iUnion f i)
    have hSFμ : μΩ SF ≠ ⊤ := ((measure_mono hSFsub).trans_lt hTμ.lt_top).ne
    rw [hsum_eq, dist_eq_norm, norm_sub_rev,
      norm_indicatorConstLp_sub_of_subset p hSFm hTm hTμ hSFsub]
    have hsub_diff : T \ SF ⊆ T \ S N := by
      refine diff_subset_diff_right (inter_subset_inter_left _ ?_)
      rintro ω hω
      simp only [mem_iUnion] at hω ⊢
      obtain ⟨i, hiN, hxi⟩ := hω
      exact ⟨i, hF (Finset.mem_range.mpr hiN), hxi⟩
    have hle : (μΩ (T \ SF)).toReal ≤ (μΩ (T \ S N)).toReal :=
      ENNReal.toReal_mono ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne (measure_mono hsub_diff)
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hle (one_div_nonneg.mpr hp0.le)).trans_lt hN
  exact hsum_Lp.map φ.toAddMonoidHom φ.continuous

private theorem rowSignedMeasure_ac (φ : LpSpace p 𝕜 →L[ℝ] ℝ) (r : ℕ) :
    (rowSignedMeasure p φ r) ≪ᵥ (μΩ.restrict (Cell.fresh r).set).toENNRealVectorMeasure := by
  classical
  intro s hμ
  change (if hs' : MeasurableSet s then _ else 0) = 0
  by_cases hs : MeasurableSet s
  · rw [dif_pos hs]
    rw [Measure.toENNRealVectorMeasure_apply_measurable hs,
      Measure.restrict_apply hs] at hμ
    have hzero : indicatorConstLp (ENNReal.ofReal p) (hs.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r s) (1 : 𝕜) = 0 := by
      apply Lp.ext
      have hae : ∀ᵐ ω ∂μΩ, ω ∉ s ∩ (Cell.fresh r).set := by
        simpa [ae_iff] using hμ
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
          (hs := hs.inter (Cell.fresh r).measurableSet) (hμs := μΩ_inter_fresh_ne_top r s)
          (c := (1 : 𝕜)),
        Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ, hae] with ω h1 h2 hω
      rw [h1, h2]
      simp [hω]
    rw [hzero, map_zero]
  · rw [dif_neg hs]

/-- Multiplication by `1_s` as a norm-1 continuous linear operator on `LpSpace p 𝕜`. -/
private noncomputable def restrictLpFun {s : Set Ω} (hs : MeasurableSet s) (f : LpSpace p 𝕜) :
    LpSpace p 𝕜 :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f)

private theorem coeFn_restrictLpFun {s : Set Ω} (hs : MeasurableSet s) (f : LpSpace p 𝕜) :
    (restrictLpFun p hs f : Ω → 𝕜) =ᵐ[μΩ] s.indicator f :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp

private noncomputable def restrictLp {s : Set Ω} (hs : MeasurableSet s) : LpSpace p 𝕜 →L[𝕜] LpSpace p 𝕜 :=
  LinearMap.mkContinuous
    { toFun := restrictLpFun p hs
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [coeFn_restrictLpFun p hs (f + g),
          Lp.coeFn_add (restrictLpFun p hs f) (restrictLpFun p hs g),
          coeFn_restrictLpFun p hs f, coeFn_restrictLpFun p hs g,
          Lp.coeFn_add f g] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hω : ω ∈ s
        · simp only [Set.indicator_of_mem hω, h5, Pi.add_apply]
        · simp only [Set.indicator_of_notMem hω, add_zero]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [coeFn_restrictLpFun p hs (c • f),
          Lp.coeFn_smul c (restrictLpFun p hs f),
          coeFn_restrictLpFun p hs f,
          Lp.coeFn_smul c f] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3]
        by_cases hω : ω ∈ s
        · simp only [Set.indicator_of_mem hω, h4, Pi.smul_apply]
        · simp only [Set.indicator_of_notMem hω, smul_zero] }
    1
    (fun f => by
      change ‖restrictLpFun p hs f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_def, Lp.norm_def]
      refine ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne ?_
      rw [eLpNorm_congr_ae (coeFn_restrictLpFun p hs f)]
      exact eLpNorm_indicator_le (f : Ω → 𝕜) hs.nullMeasurableSet)

private theorem coeFn_restrictLp {s : Set Ω} (hs : MeasurableSet s) (f : LpSpace p 𝕜) :
    (restrictLp p hs f : Ω → 𝕜) =ᵐ[μΩ] s.indicator f := by
  change (restrictLpFun p hs f : Ω → 𝕜) =ᵐ[μΩ] s.indicator f
  exact coeFn_restrictLpFun p hs f

/-- Pairing `f ↦ ∫ ω, g ω * f ω ∂μΩ` as a continuous linear functional on `LpSpace p 𝕜`. -/
private def lpPairing (hpq : p.HolderConjugate q) {g : Ω → 𝕜}
    (hg : MemLp g (ENNReal.ofReal q) μΩ) : StrongDual 𝕜 (LpSpace p 𝕜) :=
  have hq : Fact (1 < q) := ⟨hpq.symm.lt⟩
  have hint : ∀ f : LpSpace p 𝕜, Integrable (fun ω => g ω * f ω) μΩ := fun f => by
    have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
        hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
    haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
      ⟨by rw [h1, inv_one]⟩
    exact memLp_one_iff_integrable.mp (hg.mul' (r := 1) (Lp.memLp f))
  LinearMap.mkContinuous
    { toFun := fun f => ∫ ω, g ω * f ω ∂μΩ
      map_add' := fun f₁ f₂ => by
        have hae : (fun ω => g ω * (f₁ + f₂ : LpSpace p 𝕜) ω) =ᵐ[μΩ]
            fun ω => g ω * f₁ ω + g ω * f₂ ω := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with ω hω
          rw [hω, Pi.add_apply, mul_add]
        rw [integral_congr_ae hae, integral_add (hint f₁) (hint f₂)]
      map_smul' := fun c f => by
        have hae : (fun ω => g ω * (c • f : LpSpace p 𝕜) ω) =ᵐ[μΩ]
            fun ω => c • (g ω * f ω) := by
          filter_upwards [Lp.coeFn_smul c f] with ω hω
          rw [hω, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
        rw [integral_congr_ae hae, integral_smul, RingHom.id_apply] }
    (eLpNorm g (ENNReal.ofReal q) μΩ).toReal
    (fun f => by
      have h1 : ‖∫ ω, g ω * f ω ∂μΩ‖ ≤ ∫ ω, ‖g ω‖ * ‖f ω‖ ∂μΩ := by
        simpa [norm_mul] using norm_integral_le_integral_norm (fun ω => g ω * f ω)
      have h2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
        (ae_of_all _ fun ω => norm_nonneg (g ω))
        (ae_of_all _ fun ω => norm_nonneg (f ω)) hg.norm (Lp.memLp f).norm
      have hg_norm : (∫ ω, ‖g ω‖ ^ q ∂μΩ) ^ (1 / q) = (eLpNorm g (ENNReal.ofReal q) μΩ).toReal := by
        have hq0 : 0 < q := hpq.symm.pos
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (hp_ne_zero q) (hp_ne_top q), hp_toReal q,
          ← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
            (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)
            (by simpa [hp_toReal q] using (hg.integrable_norm_rpow (hp_ne_zero q) (hp_ne_top q)).aestronglyMeasurable)]
        · congr 2
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm_eq_enorm]
        · exact hg.aestronglyMeasurable
      have hf_norm : (∫ ω, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) = ‖f‖ := by
        rw [integral_norm_rpow_eq p f, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hpq.pos.ne', Real.rpow_one]
      rw [hg_norm, hf_norm] at h2
      exact h1.trans h2)

set_option maxHeartbeats 800000 in
private theorem exists_lp_dual_rep (hpq : p.HolderConjugate q) (ζ : StrongDual 𝕜 (LpSpace p 𝕜)) :
    ∃ g : LpSpace q 𝕜, ∀ f : LpSpace p 𝕜, ζ f = ∫ ω, g ω * f ω ∂μΩ := by
  have hq : Fact (1 < q) := ⟨hpq.symm.lt⟩
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  let φ_re : LpSpace p 𝕜 →L[ℝ] ℝ := RCLike.reCLM.comp (ζ.restrictScalars ℝ)
  let φ_im : LpSpace p 𝕜 →L[ℝ] ℝ := RCLike.imCLM.comp (ζ.restrictScalars ℝ)
  let μr : ℕ → Measure Ω := fun r => μΩ.restrict (Cell.fresh r).set
  haveI : ∀ r, IsFiniteMeasure (μr r) := fun r =>
    isFiniteMeasure_restrict.mpr (Cell.fresh r).measure_ne_top
  let g_re : Ω → ℝ := fun ω => (rowSignedMeasure p φ_re ω.1).rnDeriv (μr ω.1) ω
  let g_im : Ω → ℝ := fun ω => (rowSignedMeasure p φ_im ω.1).rnDeriv (μr ω.1) ω
  let g_raw : Ω → 𝕜 := fun ω => (g_re ω : 𝕜) + (RCLike.I : 𝕜) * (g_im ω : 𝕜)
  have hg_re_meas : Measurable g_re :=
    measurable_from_prod_countable_right fun r =>
      ((rowSignedMeasure p φ_re r).measurable_rnDeriv (μr r)).comp
        (measurable_const.prodMk measurable_id)
  have hg_im_meas : Measurable g_im :=
    measurable_from_prod_countable_right fun r =>
      ((rowSignedMeasure p φ_im r).measurable_rnDeriv (μr r)).comp
        (measurable_const.prodMk measurable_id)
  have hg_meas : Measurable g_raw :=
    (RCLike.continuous_ofReal.measurable.comp hg_re_meas).add
      (measurable_const.mul (RCLike.continuous_ofReal.measurable.comp hg_im_meas))
  -- On each row `r`, `g_raw` is integrable and `∫_{E ∩ fresh r} g_raw = ζ (1_{E ∩ fresh r})`
  have hg_int_row : ∀ r, IntegrableOn g_raw (Cell.fresh r).set μΩ := fun r => by
    have hre : IntegrableOn g_re (Cell.fresh r).set μΩ := by
      have h0 := (rowSignedMeasure p φ_re r).integrable_rnDeriv (μr r)
      refine h0.congr ?_
      filter_upwards [ae_restrict_mem (Cell.fresh r).measurableSet] with ω hω
      have hr : ω.1 = r := hω.1
      simp [g_re, hr]
    have him : IntegrableOn g_im (Cell.fresh r).set μΩ := by
      have h0 := (rowSignedMeasure p φ_im r).integrable_rnDeriv (μr r)
      refine h0.congr ?_
      filter_upwards [ae_restrict_mem (Cell.fresh r).measurableSet] with ω hω
      have hr : ω.1 = r := hω.1
      simp [g_im, hr]
    exact ((RCLike.ofRealCLM (K := 𝕜)).integrable_comp hre).add
      (((RCLike.ofRealCLM (K := 𝕜)).integrable_comp him).const_mul (RCLike.I : 𝕜))
  have hg_row_eq : ∀ r {E : Set Ω} (hE : MeasurableSet E),
      ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r E) (1 : 𝕜)) =
        ∫ ω in E ∩ (Cell.fresh r).set, g_raw ω ∂μΩ := fun r E hE => by
    have hre_eq : RCLike.re (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r E) (1 : 𝕜))) =
        ∫ ω in E ∩ (Cell.fresh r).set, g_re ω ∂μΩ := by
      have hwd := congrArg (fun ν : SignedMeasure Ω => ν E)
        ((rowSignedMeasure p φ_re r).withDensityᵥ_rnDeriv_eq (μr r) (rowSignedMeasure_ac p φ_re r))
      rw [withDensityᵥ_apply ((rowSignedMeasure p φ_re r).integrable_rnDeriv (μr r)) hE] at hwd
      have hrow : (rowSignedMeasure p φ_re r) E =
          RCLike.re (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r E) (1 : 𝕜))) := by
        classical
        change (if hs : MeasurableSet E then _ else 0) = _
        rw [dite_eq_left hE]; rfl
      rw [← hrow, ← hwd, Measure.restrict_restrict hE]
      refine setIntegral_congr_ae (hE.inter (Cell.fresh r).measurableSet)
        (Filter.Eventually.of_forall fun ω hω => ?_)
      have hr : ω.1 = r := hω.2.1
      simp [g_re, hr]
    have him_eq : RCLike.im (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
        (μΩ_inter_fresh_ne_top r E) (1 : 𝕜))) =
        ∫ ω in E ∩ (Cell.fresh r).set, g_im ω ∂μΩ := by
      have hwd := congrArg (fun ν : SignedMeasure Ω => ν E)
        ((rowSignedMeasure p φ_im r).withDensityᵥ_rnDeriv_eq (μr r) (rowSignedMeasure_ac p φ_im r))
      rw [withDensityᵥ_apply ((rowSignedMeasure p φ_im r).integrable_rnDeriv (μr r)) hE] at hwd
      have hrow : (rowSignedMeasure p φ_im r) E =
          RCLike.im (ζ (indicatorConstLp (ENNReal.ofReal p) (hE.inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r E) (1 : 𝕜))) := by
        classical
        change (if hs : MeasurableSet E then _ else 0) = _
        rw [dite_eq_left hE]; rfl
      rw [← hrow, ← hwd, Measure.restrict_restrict hE]
      refine setIntegral_congr_ae (hE.inter (Cell.fresh r).measurableSet)
        (Filter.Eventually.of_forall fun ω hω => ?_)
      have hr : ω.1 = r := hω.2.1
      simp [g_im, hr]
    apply RCLike.ext
    · rw [hre_eq, ← RCLike.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        ((hg_int_row r).mono_set inter_subset_right)]
      simp [g_raw]
    · rw [him_eq, ← RCLike.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _
        ((hg_int_row r).mono_set inter_subset_right)]
      rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
      · have him0 : ∀ z : 𝕜, RCLike.im z = 0 := fun z => by
          have h := RCLike.I_mul_re z
          rw [hI, zero_mul, map_zero] at h
          linarith
        simp only [← him_eq, RCLike.imCLM_apply, him0, integral_zero]
      · simp [g_raw, hI]
  -- Truncation sets `A N = (⋃ r < N, fresh r) ∩ {‖g_raw‖ ≤ N}`
  let A : ℕ → Set Ω := fun N => (⋃ r < N, (Cell.fresh r).set) ∩ {ω | ‖g_raw ω‖ ≤ (N : ℝ)}
  have hAm : ∀ N, MeasurableSet (A N) := fun N =>
    (MeasurableSet.biUnion (to_countable _) fun r _ => (Cell.fresh r).measurableSet).inter
      (measurableSet_le hg_meas.norm measurable_const)
  have hAμ : ∀ N, μΩ (A N) ≠ ⊤ := fun N => by
    have hsub : A N ⊆ ⋃ r ∈ Finset.range N, (Cell.fresh r).set := by
      rintro ω ⟨h1, _⟩
      simp only [mem_iUnion, Finset.mem_range] at h1 ⊢
      exact h1
    refine ((measure_mono hsub).trans_lt ?_).ne
    exact (measure_biUnion_finset_le _ _).trans_lt
      (ENNReal.sum_lt_top.mpr fun r _ => (Cell.fresh r).measure_ne_top.lt_top)
  -- For each `N`, `ζ (restrictLp (hAm N) f) = ∫ ω in A N, g_raw ω * f ω ∂μΩ`
  have hg_N_eq : ∀ N (f : LpSpace p 𝕜),
      ζ (restrictLp p (hAm N) f) = ∫ ω in A N, g_raw ω * f ω ∂μΩ := fun N => by
    let gN : Ω → 𝕜 := (A N).indicator g_raw
    have hgN_lp : MemLp gN (ENNReal.ofReal q) μΩ := by
      haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
      refine (memLp_indicator_iff_restrict (hAm N).nullMeasurableSet).mpr
        (MemLp.of_bound hg_meas.aestronglyMeasurable (N : ℝ)
          (ae_restrict_of_forall_mem (hAm N) fun ω hω => hω.2))
    let lhs : StrongDual 𝕜 (LpSpace p 𝕜) := ζ.comp (restrictLp p (hAm N))
    let rhs : StrongDual 𝕜 (LpSpace p 𝕜) := lpPairing p q hpq hgN_lp
    suffices h : ∀ f : LpSpace p 𝕜, lhs f = rhs f by
      intro f
      have hf := h f
      change ζ (restrictLp p (hAm N) f) = ∫ ω, gN ω * f ω ∂μΩ at hf
      rw [hf, ← integral_indicator (hAm N)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ A N <;> simp [gN, hω]
    intro f
    refine Lp.induction (hp_ne_top p) (motive := fun f : LpSpace p 𝕜 => lhs f = rhs f) ?_ ?_ ?_ f
    · intro c s hs hμs
      rw [Lp.simpleFunc.coe_indicatorConst]
      have h1 : indicatorConstLp (ENNReal.ofReal p) hs hμs.ne c =
          c • indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : 𝕜) := by
        rw [smul_indicatorConstLp', mul_one]
      rw [h1, map_smul, map_smul]
      congr 1
      -- `restrictLp (hAm N) (1_s) = 1_{s ∩ A N} = ∑_{r < N} 1_{(s ∩ A N) ∩ fresh r}`
      have hres : restrictLp p (hAm N) (indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : 𝕜)) =
          ∑ r ∈ Finset.range N,
            indicatorConstLp (ENNReal.ofReal p)
              ((hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
              (μΩ_inter_fresh_ne_top r (s ∩ A N)) (1 : 𝕜) := by
        apply Lp.ext
        let term : ℕ → LpSpace p 𝕜 := fun r =>
          indicatorConstLp (ENNReal.ofReal p)
            ((hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r (s ∩ A N)) (1 : 𝕜)
        have hsum_ae : (fun ω => (∑ r ∈ Finset.range N, term r : LpSpace p 𝕜) ω) =ᵐ[μΩ]
            fun ω => ∑ r ∈ Finset.range N,
              ((s ∩ A N) ∩ (Cell.fresh r).set).indicator (fun _ => (1 : 𝕜)) ω := by
          induction (Finset.range N) using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ] with ω hω; simpa using hω
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha]
            filter_upwards [Lp.coeFn_add (term a) (∑ r ∈ t, term r),
              indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
                (hs := (hs.inter (hAm N)).inter (Cell.fresh a).measurableSet)
                (hμs := μΩ_inter_fresh_ne_top a (s ∩ A N)) (c := (1 : 𝕜)),
              ih] with ω hadd hind hih
            rw [hadd, Pi.add_apply, hind, hih, Finset.sum_insert ha]
        filter_upwards [coeFn_restrictLpFun p (hAm N)
            (indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : 𝕜)),
          indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
            (hs := hs) (hμs := hμs.ne) (c := (1 : 𝕜)),
          hsum_ae] with ω h1 h2 h3
        change (restrictLpFun p (hAm N) (indicatorConstLp (ENNReal.ofReal p) hs hμs.ne (1 : 𝕜)) : Ω → 𝕜) ω =
          (∑ r ∈ Finset.range N, term r : LpSpace p 𝕜) ω
        rw [h1, h3]
        by_cases hωA : ω ∈ A N
        · rw [Set.indicator_of_mem hωA, h2]
          have hrow := hωA.1
          simp only [mem_iUnion] at hrow
          obtain ⟨r₀, hr₀N, hωr₀⟩ := hrow
          rw [Finset.sum_eq_single r₀]
          · by_cases hωs : ω ∈ s <;> simp [hωs, hωA, hωr₀]
          · intro r _ hrr₀
            have hnot : ω ∉ (Cell.fresh r).set :=
              Set.disjoint_left.mp (Cell.disjoint_of_ne_row (by simpa [Cell.fresh] using hrr₀.symm)) hωr₀
            simp [hnot]
          · intro h; exact (h (Finset.mem_range.mpr hr₀N)).elim
        · rw [Set.indicator_of_notMem hωA]
          symm
          exact Finset.sum_eq_zero fun r _ => by simp [hωA]
      change ζ (restrictLp p (hAm N) _) = ∫ ω, gN ω * (indicatorConstLp _ hs hμs.ne (1 : 𝕜)) ω ∂μΩ
      rw [hres, map_sum]
      have hlhs : ∑ r ∈ Finset.range N,
          ζ (indicatorConstLp (ENNReal.ofReal p)
            ((hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
            (μΩ_inter_fresh_ne_top r (s ∩ A N)) (1 : 𝕜)) =
          ∑ r ∈ Finset.range N, ∫ ω in (s ∩ A N) ∩ (Cell.fresh r).set, g_raw ω ∂μΩ :=
        Finset.sum_congr rfl fun r _ => hg_row_eq r (hs.inter (hAm N))
      rw [hlhs, ← integral_biUnion_finset (Finset.range N)
        (fun r _ => (hs.inter (hAm N)).inter (Cell.fresh r).measurableSet)
        (fun r₁ _ r₂ _ hne => (Cell.disjoint_of_ne_row (by simpa [Cell.fresh] using hne)).mono
          inter_subset_right inter_subset_right)
        (fun r _ => (hg_int_row r).mono_set inter_subset_right)]
      have hunion : (⋃ r ∈ Finset.range N, (s ∩ A N) ∩ (Cell.fresh r).set) = s ∩ A N := by
        ext ω
        simp only [mem_iUnion, Finset.mem_range, mem_inter_iff]
        constructor
        · rintro ⟨r, _, h1, _⟩; exact h1
        · rintro ⟨hωs, hωA⟩
          have hrow := hωA.1
          simp only [mem_iUnion] at hrow
          obtain ⟨r, hrN, hωr⟩ := hrow
          exact ⟨r, hrN, ⟨hωs, hωA⟩, hωr⟩
      rw [hunion, ← integral_indicator (hs.inter (hAm N))]
      refine integral_congr_ae ?_
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal p) (μ := μΩ)
          (hs := hs) (hμs := hμs.ne) (c := (1 : 𝕜))] with ω hω
      rw [hω]
      by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ A N <;> simp [gN, h1, h2]
    · intro f₁ f₂ _ _ _ h1 h2; rw [map_add, map_add, h1, h2]
    · exact isClosed_eq lhs.continuous rhs.continuous
  -- Bound `∫_{A N} ‖g_raw‖^q ≤ ‖ζ‖^q` for all `N`
  have hbound : ∀ N, ∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ ≤ ‖ζ‖ ^ q := fun N => by
    let hN : Ω → 𝕜 := (A N).indicator fun ω =>
      (((‖g_raw ω‖ ^ (q - 2) : ℝ) : 𝕜)) * starRingEnd 𝕜 (g_raw ω)
    have hhN_meas : Measurable hN :=
      (((RCLike.continuous_ofReal.measurable.comp (hg_meas.norm.pow_const _)).mul
        (RCLike.continuous_conj.measurable.comp hg_meas)).indicator (hAm N))
    have hhN_norm : ∀ ω, ‖hN ω‖ = (A N).indicator (fun ω => ‖g_raw ω‖ ^ (q - 1)) ω := fun ω => by
      by_cases hω : ω ∈ A N
      · simp only [hN, Set.indicator_of_mem hω, norm_mul, RCLike.norm_ofReal,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), RCLike.norm_conj]
        by_cases h0 : g_raw ω = 0
        · simp [h0, Real.zero_rpow (by linarith [hq.out] : q - 1 ≠ 0)]
        · have hpos : 0 < ‖g_raw ω‖ := norm_pos_iff.mpr h0
          rw [← Real.rpow_add_one hpos.ne']
          congr 1
          ring
      · simp [hN, hω]
    have hhN_lp : MemLp hN (ENNReal.ofReal p) μΩ := by
      haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
      have hbdd : ∀ᵐ ω ∂μΩ.restrict (A N), ‖hN ω‖ ≤ (N : ℝ) ^ (q - 1) := by
        filter_upwards [ae_restrict_mem (hAm N)] with ω hω
        rw [hhN_norm, Set.indicator_of_mem hω]
        exact Real.rpow_le_rpow (norm_nonneg _) hω.2 (by linarith [hq.out])
      have h1 : MemLp ((A N).indicator hN) (ENNReal.ofReal p) μΩ :=
        (memLp_indicator_iff_restrict (hAm N).nullMeasurableSet).mpr
          (MemLp.of_bound hhN_meas.aestronglyMeasurable ((N : ℝ) ^ (q - 1)) hbdd)
      have hind : (A N).indicator hN = hN := by
        ext ω; by_cases hω : ω ∈ A N <;> simp [hN, hω]
      rwa [hind] at h1
    let fN : LpSpace p 𝕜 := hhN_lp.toLp hN
    have hfN_res : restrictLp p (hAm N) fN = fN := by
      apply Lp.ext
      filter_upwards [coeFn_restrictLpFun p (hAm N) fN,
        MemLp.coeFn_toLp hhN_lp] with ω h1 h2
      change (restrictLpFun p (hAm N) fN : Ω → 𝕜) ω = (MemLp.toLp hN hhN_lp : Ω → 𝕜) ω
      rw [h1, h2]
      by_cases hω : ω ∈ A N
      · simp only [Set.indicator_of_mem hω]
        change (MemLp.toLp hN hhN_lp : Ω → 𝕜) ω = hN ω
        rw [h2]
      · simp [Set.indicator_of_notMem hω, hN, hω]
    have hmul_eq : ∀ᵐ ω ∂μΩ.restrict (A N), g_raw ω * fN ω = ((‖g_raw ω‖ ^ q : ℝ) : 𝕜) := by
      filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp hhN_lp),
        ae_restrict_mem (hAm N)] with ω h1 hω
      rw [h1]
      simp only [hN, Set.indicator_of_mem hω]
      by_cases h0 : g_raw ω = 0
      · simp [h0, Real.zero_rpow hq0.ne']
      · have hpos : 0 < ‖g_raw ω‖ := norm_pos_iff.mpr h0
        rw [mul_left_comm, RCLike.mul_conj, ← RCLike.ofReal_pow,
          ← RCLike.ofReal_mul, ← Real.rpow_natCast, Nat.cast_ofNat,
          ← Real.rpow_add hpos, sub_add_cancel]
    have hI_eq : ζ fN = (((∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ : ℝ) : 𝕜)) := by
      haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
      have hI_int : IntegrableOn (fun ω => ‖g_raw ω‖ ^ q) (A N) μΩ :=
        Integrable.of_bound (hg_meas.norm.pow_const q).aestronglyMeasurable ((N : ℝ) ^ q)
          (by filter_upwards [ae_restrict_mem (hAm N)] with ω hω
              rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Real.rpow_le_rpow (norm_nonneg _) hω.2 hq0.le)
      rw [← hfN_res, hg_N_eq N fN, integral_congr_ae hmul_eq]
      exact (RCLike.ofRealCLM (K := 𝕜)).integral_comp_comm hI_int
    set I : ℝ := ∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ
    have hI_nonneg : 0 ≤ I :=
      setIntegral_nonneg (hAm N) fun ω _ => Real.rpow_nonneg (norm_nonneg _) _
    have hfN_norm : ‖fN‖ = I ^ (1 / p) := by
      have hqp : (q - 1) * p = q := by
        have hinv := hpq.inv_add_inv_eq_one
        have hq0' : q ≠ 0 := hpq.symm.pos.ne'
        have hp0' : p ≠ 0 := hp0.ne'
        field_simp at hinv ⊢
        linarith
      have hpow : ‖fN‖ ^ p = I := by
        rw [← integral_norm_rpow_eq p fN]
        have hae : (fun ω => ‖fN ω‖ ^ p) =ᵐ[μΩ] (A N).indicator (fun ω => ‖g_raw ω‖ ^ q) := by
          filter_upwards [MemLp.coeFn_toLp hhN_lp] with ω hω
          rw [hω, hhN_norm]
          by_cases hmem : ω ∈ A N
          · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
              ← Real.rpow_mul (norm_nonneg _), hqp]
          · simp [hmem, Real.zero_rpow hp0.ne']
        rw [integral_congr_ae hae, integral_indicator (hAm N)]
      rw [← hpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hle : I ≤ ‖ζ‖ * I ^ (1 / p) := by
      have h1 : ‖ζ fN‖ ≤ ‖ζ‖ * ‖fN‖ := ζ.le_opNorm fN
      rw [hI_eq, RCLike.norm_ofReal, abs_of_nonneg hI_nonneg, hfN_norm] at h1
      exact h1
    by_cases hI0 : I = 0
    · rw [hI0]; exact Real.rpow_nonneg (norm_nonneg _) _
    · have hIpos : 0 < I := lt_of_le_of_ne hI_nonneg (Ne.symm hI0)
      have h1 : I ^ (1 / q) ≤ ‖ζ‖ := by
        have hmul : I ^ (1 / q) * I ^ (1 / p) = I := by
          rw [← Real.rpow_add hIpos, one_div, one_div, hpq.symm.inv_add_inv_eq_one, Real.rpow_one]
        nlinarith [Real.rpow_pos_of_pos hIpos (1 / p)]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hI_nonneg _) h1 hq0.le
      rwa [← Real.rpow_mul hI_nonneg, one_div_mul_cancel hq0.ne', Real.rpow_one] at h2
  -- Monotone convergence: `g_raw ∈ L^q(μΩ)`
  have hg_lp : MemLp g_raw (ENNReal.ofReal q) μΩ := by
    change eLpNorm g_raw (ENNReal.ofReal q) μΩ < ⊤
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (hp_ne_zero q) (hp_ne_top q), hp_toReal q]
    · refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) (ne_of_lt ?_)
      have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
        rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
          compl_inter_self, measure_empty, mul_zero]
      have hae_union : ∀ᵐ ω ∂μΩ, ω ∈ ⋃ N, A N := by
        rw [ae_iff]
        refine measure_mono_null ?_ hcompl
        rintro ⟨r, x⟩ hnot
        simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_setOf_eq] at hnot
        by_contra hnot'
        simp only [mem_prod, mem_univ, true_and, mem_compl_iff, not_not] at hnot'
        let N := max (r + 1) (⌈‖g_raw (r, x)‖⌉₊ + 1)
        apply hnot
        refine ⟨N, ?_, ?_⟩
        · exact ⟨r, by omega, rfl, hnot'⟩
        · exact (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖g_raw (r, x)‖⌉₊ ≤ N))
      have hmono : Monotone (fun N ω => (A N).indicator (fun ω => ‖g_raw ω‖ₑ ^ q) ω) := by
        intro M N hMN ω
        by_cases hω : ω ∈ A M
        · have hωN : ω ∈ A N := by
            refine ⟨?_, mem_setOf_eq.mpr ((mem_setOf_eq.mp hω.2).trans (by exact_mod_cast hMN))⟩
            obtain ⟨r, hr, hωr⟩ := mem_iUnion₂.mp hω.1
            exact mem_iUnion₂.mpr ⟨r, hr.trans_le hMN, hωr⟩
          simp [hω, hωN]
        · simp [hω]
      have hsup : (fun ω => ‖g_raw ω‖ₑ ^ q) =ᵐ[μΩ]
          fun ω => ⨆ N, (A N).indicator (fun ω => ‖g_raw ω‖ₑ ^ q) ω := by
        filter_upwards [hae_union] with ω hω
        obtain ⟨N, hωN⟩ := mem_iUnion.mp hω
        apply le_antisymm
        · exact le_iSup_of_le N (by simp [hωN])
        · exact iSup_le fun k => by by_cases hk : ω ∈ A k <;> simp [hk]
      rw [lintegral_congr_ae hsup,
        lintegral_iSup (fun N => (hg_meas.enorm.pow_const q).indicator (hAm N)) hmono]
      refine lt_of_le_of_lt (iSup_le fun N => ?_) (ENNReal.ofReal_lt_top (r := ‖ζ‖ ^ q))
      rw [lintegral_indicator (hAm N)]
      have hfin : ∫⁻ ω in A N, ‖g_raw ω‖ₑ ^ q ∂μΩ = ENNReal.ofReal (∫ ω in A N, ‖g_raw ω‖ ^ q ∂μΩ) := by
        haveI : IsFiniteMeasure (μΩ.restrict (A N)) := isFiniteMeasure_restrict.mpr (hAμ N)
        have hint : IntegrableOn (fun ω => ‖g_raw ω‖ ^ q) (A N) μΩ := by
          refine (MemLp.of_bound (hg_meas.norm.pow_const q).aestronglyMeasurable ((N : ℝ) ^ q)
            (ae_restrict_of_forall_mem (hAm N) fun ω hω => ?_)).integrable le_rfl
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) hω.2 hq0.le
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun ω => Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun ω => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm_eq_enorm]
      rw [hfin]
      exact ENNReal.ofReal_le_ofReal (hbound N)
    · exact hg_meas.aestronglyMeasurable
  -- Package `g := hg_lp.toLp g_raw` and conclude `ζ = lpPairing g` by `Lp.induction`
  refine ⟨hg_lp.toLp g_raw, fun f => ?_⟩
  have hcongr : ∫ ω, (hg_lp.toLp g_raw) ω * f ω ∂μΩ = ∫ ω, g_raw ω * f ω ∂μΩ := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg_lp] with ω hω
    rw [hω]
  rw [hcongr]
  let rhs : StrongDual 𝕜 (LpSpace p 𝕜) := lpPairing p q hpq hg_lp
  change ζ f = rhs f
  -- Show `ζ f = rhs f` by passing `N → ∞` in `ζ (restrictLp (hAm N) f) = ∫_{A N} g_raw * f`
  have htend_res : Filter.Tendsto (fun N => restrictLp p (hAm N) f) Filter.atTop (nhds f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
      rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hae_union : ∀ᵐ ω ∂μΩ, ω ∈ ⋃ N, A N := by
      rw [ae_iff]
      refine measure_mono_null ?_ hcompl
      rintro ⟨r, x⟩ hnot
      simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_setOf_eq] at hnot
      by_contra hnot'
      simp only [mem_prod, mem_univ, true_and, mem_compl_iff, not_not] at hnot'
      let N := max (r + 1) (⌈‖g_raw (r, x)‖⌉₊ + 1)
      apply hnot
      refine ⟨N, ⟨r, by omega, rfl, hnot'⟩,
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖g_raw (r, x)‖⌉₊ ≤ N))⟩
    have hnorm_eq : ∀ N, ‖restrictLp p (hAm N) f - f‖ =
        (∫ ω, (A N)ᶜ.indicator (fun ω => ‖f ω‖ ^ p) ω ∂μΩ) ^ (1 / p) := fun N => by
      have hpow : ‖restrictLp p (hAm N) f - f‖ ^ p =
          ∫ ω, (A N)ᶜ.indicator (fun ω => ‖f ω‖ ^ p) ω ∂μΩ := by
        rw [← integral_norm_rpow_eq p]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (restrictLp p (hAm N) f) f,
          coeFn_restrictLp p (hAm N) f] with ω h1 h2
        rw [h1, Pi.sub_apply, h2]
        by_cases hω : ω ∈ A N
        · simp [hω, Real.zero_rpow hp0.ne']
        · simp [hω]
      rw [← hpow, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    simp_rw [hnorm_eq]
    have hint_f : Integrable (fun ω => ‖f ω‖ ^ p) μΩ := by
      simpa [hp_toReal p] using (Lp.memLp f).integrable_norm_rpow (hp_ne_zero p) (hp_ne_top p)
    have htend_int : Filter.Tendsto
        (fun N => ∫ ω, (A N)ᶜ.indicator (fun ω => ‖f ω‖ ^ p) ω ∂μΩ) Filter.atTop (nhds 0) := by
      simpa using tendsto_integral_of_dominated_convergence (fun ω => ‖f ω‖ ^ p)
        (f := fun _ => (0 : ℝ))
        (fun N => (hint_f.aestronglyMeasurable).indicator (hAm N).compl) hint_f
        (fun N => Filter.Eventually.of_forall fun ω => by
          by_cases hω : ω ∈ A N
          · simp [hω, Real.rpow_nonneg (norm_nonneg _) _]
          · simp [hω, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
        (by
          filter_upwards [hae_union] with ω hω
          obtain ⟨N₀, hωN₀⟩ := mem_iUnion.mp hω
          refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
          have hωN : ω ∈ A N := by
            refine ⟨?_, mem_setOf_eq.mpr ((mem_setOf_eq.mp hωN₀.2).trans (by exact_mod_cast hN))⟩
            obtain ⟨r, hr, hωr⟩ := mem_iUnion₂.mp hωN₀.1
            exact mem_iUnion₂.mpr ⟨r, hr.trans_le hN, hωr⟩
          simp [hωN])
    simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hp0.ne')] using
      (Real.continuous_rpow_const (one_div_nonneg.mpr hp0.le)).continuousAt.tendsto.comp htend_int
  have htend_lhs : Filter.Tendsto (fun N => ζ (restrictLp p (hAm N) f)) Filter.atTop (nhds (ζ f)) :=
    ζ.continuous.continuousAt.tendsto.comp htend_res
  have htend_rhs : Filter.Tendsto (fun N => ∫ ω in A N, g_raw ω * f ω ∂μΩ)
      Filter.atTop (nhds (rhs f)) := by
    have hmul_int : Integrable (fun ω => g_raw ω * f ω) μΩ := by
      have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hp0.le),
          hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
      have hholder : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
        ⟨by rw [h1, inv_one]⟩
      exact memLp_one_iff_integrable.mp (hg_lp.mul' (Lp.memLp f))
    have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
      rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
        compl_inter_self, measure_empty, mul_zero]
    have hae_union : ∀ᵐ ω ∂μΩ, ω ∈ ⋃ N, A N := by
      rw [ae_iff]
      refine measure_mono_null ?_ hcompl
      rintro ⟨r, x⟩ hnot
      simp only [mem_compl_iff, mem_iUnion, A, mem_inter_iff, mem_setOf_eq] at hnot
      by_contra hnot'
      simp only [mem_prod, mem_univ, true_and, mem_compl_iff, not_not] at hnot'
      let N := max (r + 1) (⌈‖g_raw (r, x)‖⌉₊ + 1)
      apply hnot
      refine ⟨N, ⟨r, by omega, rfl, hnot'⟩,
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈‖g_raw (r, x)‖⌉₊ ≤ N))⟩
    simp_rw [← integral_indicator (hAm _)]
    exact tendsto_integral_of_dominated_convergence (fun ω => ‖g_raw ω * f ω‖)
      (fun N => hmul_int.aestronglyMeasurable.indicator (hAm N)) hmul_int.norm
      (fun N => Filter.Eventually.of_forall fun ω => by
        by_cases hω : ω ∈ A N
        · simp [hω, abs_of_nonneg (norm_nonneg _)]
        · simp [hω]; positivity)
      (by
        filter_upwards [hae_union] with ω hω
        obtain ⟨N₀, hωN₀⟩ := mem_iUnion.mp hω
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
        have hωN : ω ∈ A N := by
          refine ⟨?_, mem_setOf_eq.mpr ((mem_setOf_eq.mp hωN₀.2).trans (by exact_mod_cast hN))⟩
          obtain ⟨r, hr, hωr⟩ := mem_iUnion₂.mp hωN₀.1
          exact mem_iUnion₂.mpr ⟨r, hr.trans_le hN, hωr⟩
        simp [hωN])
  simp_rw [hg_N_eq] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

omit p q hp in
/-- Any submodule of `LpSpace r 𝕜` containing all dyadic cell indicators is dense. -/
private theorem topologicalClosure_eq_top_of_dyadic (r : ℝ) [hr : Fact (1 < r)]
    (M : Submodule 𝕜 (LpSpace r 𝕜))
    (hdyad : ∀ row m k (hk : k < 2 ^ m),
      indicatorConstLp (ENNReal.ofReal r) (dyadicCell row m k hk).measurableSet
        (dyadicCell row m k hk).measure_ne_top (1 : 𝕜) ∈ M) :
    M.topologicalClosure = ⊤ := by
  have hr0 : 0 < r := by linarith [hr.out]
  have hIco : ∀ (row : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
      indicatorConstLp (ENNReal.ofReal r)
        ((MeasurableSet.singleton row).prod measurableSet_Ico)
        (by
          rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
            Measure.restrict_apply measurableSet_Ico,
            inter_eq_left.mpr (Ico_subset_Ico le_rfl hb1), Real.volume_Ico]
          exact ENNReal.ofReal_ne_top)
        (1 : 𝕜) ∈ M.topologicalClosure := by
    intro row b hb0 hb1
    have hmeas_b : MeasurableSet ({row} ×ˢ Ico (0 : ℝ) b) :=
      (MeasurableSet.singleton row).prod measurableSet_Ico
    have hμ_b : μΩ ({row} ×ˢ Ico (0 : ℝ) b) ≠ ⊤ := by
      rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr (Ico_subset_Ico le_rfl hb1), Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    rw [show (_ ∈ M.topologicalClosure) ↔ (_ ∈ closure (M : Set (LpSpace r 𝕜))) from Iff.rfl,
      Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 / r) < ε := by
      have htend : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) / (2 : ℝ) ^ m) ^ (1 / r))
          Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
          simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
        simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hr0.ne')] using
          (Real.continuous_rpow_const (one_div_nonneg.mpr hr0.le)).continuousAt.tendsto.comp h0
      exact (htend.eventually (gt_mem_nhds hε)).exists
    let N : ℕ := ⌊b * (2 : ℝ) ^ m⌋₊
    have hNb : (N : ℝ) / (2 : ℝ) ^ m ≤ b := by
      rw [div_le_iff₀ (by positivity)]; exact Nat.floor_le (by positivity)
    have hN1 : N ≤ 2 ^ m := by
      have : (N : ℝ) ≤ (2 : ℝ) ^ m := (Nat.floor_le (by positivity)).trans
        (by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m])
      exact_mod_cast this
    have hsub : {row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m) ⊆ {row} ×ˢ Ico (0 : ℝ) b :=
      prod_mono_right (Ico_subset_Ico_right hNb)
    have hmeas_N : MeasurableSet ({row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) :=
      (MeasurableSet.singleton row).prod measurableSet_Ico
    have hmem_N : ∀ (n : ℕ) (hn : n ≤ 2 ^ m),
        indicatorConstLp (ENNReal.ofReal r)
          ((MeasurableSet.singleton row).prod measurableSet_Ico)
          (by
            rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
              Measure.restrict_apply measurableSet_Ico,
              inter_eq_left.mpr (Ico_subset_Ico le_rfl
                ((div_le_one (by positivity)).mpr (by exact_mod_cast hn))),
              Real.volume_Ico]
            exact ENNReal.ofReal_ne_top :
            μΩ ({row} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m)) ≠ ⊤)
          (1 : 𝕜) ∈ M := by
      intro n
      induction n with
      | zero =>
        intro _
        have hemp : ({row} ×ˢ Ico (0 : ℝ) (((0 : ℕ) : ℝ) / (2 : ℝ) ^ m) : Set Ω) = ∅ := by simp
        convert M.zero_mem
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp [hemp]
      | succ n ih =>
        intro hn
        have hn' : n < 2 ^ m := Nat.lt_of_succ_le hn
        have hdisj : Disjoint ({row} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m))
            (dyadicCell row m n hn').set := by
          rw [Set.disjoint_left]
          rintro ⟨r', x⟩ ⟨_, _, hx1⟩ ⟨_, hx2, _⟩
          dsimp [dyadicCell] at hx2; linarith
        have hunion : ({row} ×ˢ Ico (0 : ℝ) ((n : ℝ) / (2 : ℝ) ^ m)) ∪ (dyadicCell row m n hn').set =
            {row} ×ˢ Ico (0 : ℝ) ((((n + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m) := by
          ext ⟨r', x⟩
          simp only [Cell.set, dyadicCell, mem_union, mem_prod, mem_singleton_iff, mem_Ico,
            Nat.cast_add, Nat.cast_one]
          constructor
          · rintro (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩)
            · exact ⟨rfl, h1, h2.trans (by gcongr; linarith)⟩
            · exact ⟨rfl, (by positivity : (0 : ℝ) ≤ _).trans h1, h2⟩
          · rintro ⟨rfl, h1, h2⟩
            by_cases hx : x < (n : ℝ) / (2 : ℝ) ^ m
            · exact Or.inl ⟨rfl, h1, hx⟩
            · exact Or.inr ⟨rfl, not_lt.mp hx, h2⟩
        have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
          ((MeasurableSet.singleton row).prod measurableSet_Ico)
          (dyadicCell row m n hn').measurableSet
          (by
            rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
              Measure.restrict_apply measurableSet_Ico,
              inter_eq_left.mpr (Ico_subset_Ico le_rfl
                ((div_le_one (by positivity)).mpr (by exact_mod_cast hn'.le))),
              Real.volume_Ico]
            exact ENNReal.ofReal_ne_top)
          (dyadicCell row m n hn').measure_ne_top hdisj (c := (1 : 𝕜))
        have hmem := M.add_mem (ih hn'.le) (hdyad row m n hn')
        rw [← hadd] at hmem
        simpa only [hunion] using hmem
    refine ⟨_, hmem_N N hN1, ?_⟩
    rw [dist_eq_norm, norm_indicatorConstLp_sub_of_subset r hmeas_N hmeas_b hμ_b hsub]
    have hdiff_set : ({row} ×ˢ Ico (0 : ℝ) b) \ ({row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)) =
        {row} ×ˢ Ico ((N : ℝ) / (2 : ℝ) ^ m) b := by
      ext ⟨r', x⟩
      simp only [mem_diff, mem_prod, mem_singleton_iff, mem_Ico, not_and, not_lt]
      constructor
      · rintro ⟨⟨rfl, h1, h2⟩, h3⟩; exact ⟨rfl, h3 rfl h1, h2⟩
      · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨rfl, (by positivity : (0 : ℝ) ≤ _).trans h1, h2⟩, fun _ _ => h1⟩
    have hmeas_diff : (μΩ (({row} ×ˢ Ico (0 : ℝ) b) \
        ({row} ×ˢ Ico (0 : ℝ) ((N : ℝ) / (2 : ℝ) ^ m)))).toReal ≤ 1 / (2 : ℝ) ^ m := by
      rw [hdiff_set, μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
        Measure.restrict_apply measurableSet_Ico,
        inter_eq_left.mpr (Ico_subset_Ico (by positivity) hb1),
        Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hNb)]
      have hlt : b * (2 : ℝ) ^ m < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]; linarith
    exact (Real.rpow_le_rpow ENNReal.toReal_nonneg hmeas_diff (one_div_nonneg.mpr hr0.le)).trans_lt hm
  have hrow : ∀ (row : ℕ) {E : Set ℝ} (hE : MeasurableSet E),
      indicatorConstLp (ENNReal.ofReal r)
        ((MeasurableSet.singleton row).prod (hE.inter measurableSet_Ico))
        (μΩ_row_inter_ne_top row E) (1 : 𝕜) ∈ M.topologicalClosure := by
    intro row E hE
    induction E, hE using MeasurableSpace.induction_on_inter
        (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio with
    | empty =>
      convert M.topologicalClosure.zero_mem
      apply Lp.ext
      refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) μΩ).symm
      exact Filter.Eventually.of_forall fun ω => by simp
    | basic t ht =>
      rcases ht with ⟨b, rfl⟩
      let b' : ℝ := min (max b 0) 1
      have hset : ({row} ×ˢ (Iio b ∩ Ico (0 : ℝ) 1) : Set Ω) = {row} ×ˢ Ico (0 : ℝ) b' := by
        ext ⟨r', x⟩
        simp only [mem_prod, mem_singleton_iff, mem_inter_iff, mem_Iio, mem_Ico, b',
          lt_min_iff, lt_max_iff]
        constructor
        · rintro ⟨rfl, hxb, hx0, hx1⟩; exact ⟨rfl, hx0, Or.inl hxb, hx1⟩
        · rintro ⟨rfl, hx0, hxb | hx0', hx1⟩
          · exact ⟨rfl, hxb, hx0, hx1⟩
          · linarith
      have hres := hIco row (b := b') (le_min (le_max_right _ _) zero_le_one) (min_le_right _ _)
      convert hres using 2
    | compl t ht ih =>
      have hfull := hIco row zero_le_one le_rfl
      have hmem := M.topologicalClosure.sub_mem hfull ih
      have hdisj : Disjoint ({row} ×ˢ (t ∩ Ico (0 : ℝ) 1)) ({row} ×ˢ (tᶜ ∩ Ico (0 : ℝ) 1)) := by
        rw [Set.disjoint_left]; rintro ⟨r', x⟩ ⟨_, h1, _⟩ ⟨_, h2, _⟩; exact h2 h1
      have hunion : ({row} ×ˢ (t ∩ Ico (0 : ℝ) 1)) ∪ ({row} ×ˢ (tᶜ ∩ Ico (0 : ℝ) 1)) =
          {row} ×ˢ Ico (0 : ℝ) 1 := by
        ext ⟨r', x⟩; simp only [mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_compl_iff]; tauto
      have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
        ((MeasurableSet.singleton row).prod (ht.inter measurableSet_Ico))
        ((MeasurableSet.singleton row).prod (ht.compl.inter measurableSet_Ico))
        (μΩ_row_inter_ne_top row t) (μΩ_row_inter_ne_top row tᶜ) hdisj (c := (1 : 𝕜))
      have hsub_eq : indicatorConstLp (ENNReal.ofReal r)
          ((MeasurableSet.singleton row).prod (ht.compl.inter measurableSet_Ico))
          (μΩ_row_inter_ne_top row tᶜ) (1 : 𝕜) =
          indicatorConstLp (ENNReal.ofReal r)
            ((MeasurableSet.singleton row).prod measurableSet_Ico)
            (by
              rw [μΩ, Measure.prod_prod, Measure.count_singleton, one_mul,
                Measure.restrict_apply measurableSet_Ico, inter_self, Real.volume_Ico]
              exact ENNReal.ofReal_ne_top) (1 : 𝕜) -
          indicatorConstLp (ENNReal.ofReal r)
            ((MeasurableSet.singleton row).prod (ht.inter measurableSet_Ico))
            (μΩ_row_inter_ne_top row t) (1 : 𝕜) := by
        rw [eq_sub_iff_add_eq, add_comm, ← hadd]; simp only [hunion]
      rw [hsub_eq]; exact hmem
    | iUnion f hdisj hf ih =>
      let S : ℕ → Set Ω := fun k => {row} ×ˢ ((⋃ i < k, f i) ∩ Ico (0 : ℝ) 1)
      let T : Set Ω := {row} ×ˢ ((⋃ i, f i) ∩ Ico (0 : ℝ) 1)
      have hSm : ∀ k, MeasurableSet (S k) := fun k =>
        (MeasurableSet.singleton row).prod
          ((MeasurableSet.biUnion (to_countable _) fun i _ => hf i).inter measurableSet_Ico)
      have hTm : MeasurableSet T :=
        (MeasurableSet.singleton row).prod ((MeasurableSet.iUnion hf).inter measurableSet_Ico)
      have hSsub : ∀ k, S k ⊆ T := fun k =>
        prod_mono_right (inter_subset_inter_left _ (iUnion₂_subset fun i _ => subset_iUnion f i))
      have hTμ : μΩ T ≠ ⊤ := μΩ_row_inter_ne_top row (⋃ i, f i)
      have hSmem : ∀ k, indicatorConstLp (ENNReal.ofReal r) (hSm k)
          (μΩ_row_inter_ne_top row (⋃ i < k, f i)) (1 : 𝕜) ∈ M.topologicalClosure := by
        intro k
        induction k with
        | zero =>
          convert M.topologicalClosure.zero_mem
          apply Lp.ext
          refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) μΩ).symm
          exact Filter.Eventually.of_forall fun ω => by simp [S]
        | succ k ihk =>
          have hd : Disjoint (S k) ({row} ×ˢ (f k ∩ Ico (0 : ℝ) 1)) := by
            rw [Set.disjoint_left]
            rintro ⟨r', x⟩ ⟨_, hx1, _⟩ ⟨_, hx2, _⟩
            simp only [mem_iUnion] at hx1
            obtain ⟨i, hik, hxi⟩ := hx1
            exact Set.disjoint_left.mp (hdisj hik.ne) hxi hx2
          have hu : S k ∪ ({row} ×ˢ (f k ∩ Ico (0 : ℝ) 1)) = S (k + 1) := by
            ext ⟨r', x⟩
            simp only [S, mem_union, mem_prod, mem_singleton_iff, mem_inter_iff, mem_iUnion]
            constructor
            · rintro (⟨rfl, ⟨i, hik, hxi⟩, hx⟩ | ⟨rfl, hxk, hx⟩)
              · exact ⟨rfl, ⟨i, Nat.lt_succ_of_lt hik, hxi⟩, hx⟩
              · exact ⟨rfl, ⟨k, Nat.lt_succ_self k, hxk⟩, hx⟩
            · rintro ⟨rfl, ⟨i, hik, hxi⟩, hx⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
              · exact Or.inl ⟨rfl, ⟨i, hlt, hxi⟩, hx⟩
              · exact Or.inr ⟨rfl, hxi, hx⟩
          have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
            (hSm k) ((MeasurableSet.singleton row).prod ((hf k).inter measurableSet_Ico))
            (μΩ_row_inter_ne_top row _) (μΩ_row_inter_ne_top row _) hd (c := (1 : 𝕜))
          have hmem := M.topologicalClosure.add_mem ihk (ih k)
          rw [← hadd] at hmem; convert hmem using 1; simp only [hu]
      have htend : Filter.Tendsto
          (fun k => indicatorConstLp (ENNReal.ofReal r) (hSm k)
            (μΩ_row_inter_ne_top row (⋃ i < k, f i)) (1 : 𝕜))
          Filter.atTop (nhds (indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : 𝕜))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hnorm : ∀ k, ‖indicatorConstLp (ENNReal.ofReal r) (hSm k)
              (μΩ_row_inter_ne_top row (⋃ i < k, f i)) (1 : 𝕜) -
            indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : 𝕜)‖ =
            (μΩ (T \ S k)).toReal ^ (1 / r) := fun k => by
          rw [norm_sub_rev]; exact norm_indicatorConstLp_sub_of_subset r (hSm k) hTm hTμ (hSsub k)
        simp_rw [hnorm]
        have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
          diff_subset_diff_right (prod_mono_right (inter_subset_inter_left _
            (iUnion₂_mono' fun i hi => ⟨i, hi.trans_le hab, subset_rfl⟩)))
        have hinter : ⋂ k, (T \ S k) = ∅ := by
          ext ⟨r', x⟩
          simp only [mem_iInter, mem_diff, T, S, mem_prod, mem_singleton_iff, mem_inter_iff,
            mem_iUnion, mem_empty_iff_false, iff_false]
          intro h; obtain ⟨rfl, ⟨i, hxi⟩, hx⟩ := (h 0).1
          exact (h (i + 1)).2 ⟨rfl, ⟨i, Nat.lt_succ_self i, hxi⟩, hx⟩
        have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
            (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
            ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
        have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
          simpa [Function.comp_def] using
            (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
        simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hr0.ne')] using
          (Real.continuous_rpow_const (one_div_nonneg.mpr hr0.le)).continuousAt.tendsto.comp htend_real
      exact M.isClosed_topologicalClosure.mem_of_tendsto htend (Filter.Eventually.of_forall hSmem)
  rw [eq_top_iff]
  intro x _
  refine Lp.induction (hp_ne_top r) (motive := fun f : LpSpace r 𝕜 => f ∈ M.topologicalClosure) ?_ ?_ ?_ x
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    have h1 : indicatorConstLp (ENNReal.ofReal r) hs hμs.ne c =
        c • indicatorConstLp (ENNReal.ofReal r) hs hμs.ne (1 : 𝕜) := by
      rw [smul_indicatorConstLp', mul_one]
    rw [h1]
    refine M.topologicalClosure.smul_mem c ?_
    let E : ℕ → Set ℝ := fun row => {x : ℝ | (row, x) ∈ s}
    have hEm : ∀ row, MeasurableSet (E row) := fun row =>
      hs.preimage (measurable_const.prodMk measurable_id)
    let S : ℕ → Set Ω := fun k => ⋃ row < k, ({row} ×ˢ (E row ∩ Ico (0 : ℝ) 1))
    let T : Set Ω := s ∩ (univ ×ˢ Ico (0 : ℝ) 1)
    have hSm : ∀ k, MeasurableSet (S k) := fun k =>
      MeasurableSet.biUnion (to_countable _) fun row _ =>
        (MeasurableSet.singleton row).prod ((hEm row).inter measurableSet_Ico)
    have hTm : MeasurableSet T := hs.inter (MeasurableSet.univ.prod measurableSet_Ico)
    have hSsub : ∀ k, S k ⊆ T := by
      rintro k ⟨row, x⟩ h
      simp only [S, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff] at h
      obtain ⟨r', _, rfl, hxr, hx⟩ := h; exact ⟨hxr, trivial, hx⟩
    have hTμ : μΩ T ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hμs).ne
    have hSμ : ∀ k, μΩ (S k) ≠ ⊤ := fun k => ((measure_mono (hSsub k)).trans_lt hTμ.lt_top).ne
    have hsT : indicatorConstLp (ENNReal.ofReal r) hs hμs.ne (1 : 𝕜) =
        indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : 𝕜) := by
      apply Lp.ext
      have hcompl : μΩ (univ ×ˢ (Ico (0 : ℝ) 1)ᶜ) = 0 := by
        rw [μΩ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico.compl,
          compl_inter_self, measure_empty, mul_zero]
      have hae : ∀ᵐ ω ∂μΩ, ω ∈ (univ ×ˢ Ico (0 : ℝ) 1 : Set Ω) := by
        rw [ae_iff]; refine (congrArg μΩ ?_).trans hcompl; ext ⟨row, x⟩; simp
      refine (indicatorConstLp_coeFn.trans ?_).trans indicatorConstLp_coeFn.symm
      filter_upwards [hae] with ω hω
      by_cases hmem : ω ∈ s <;> simp [T, hmem, hω]
    rw [hsT]
    have hSmem : ∀ k, indicatorConstLp (ENNReal.ofReal r) (hSm k) (hSμ k) (1 : 𝕜) ∈
        M.topologicalClosure := by
      intro k
      induction k with
      | zero =>
        convert M.topologicalClosure.zero_mem
        apply Lp.ext
        refine (indicatorConstLp_coeFn.trans ?_).trans (Lp.coeFn_zero 𝕜 (ENNReal.ofReal r) μΩ).symm
        exact Filter.Eventually.of_forall fun ω => by simp [S]
      | succ k ihk =>
        have hd : Disjoint (S k) ({k} ×ˢ (E k ∩ Ico (0 : ℝ) 1)) := by
          rw [Set.disjoint_left]
          rintro ⟨row, x⟩ h1 ⟨h2, _⟩
          simp only [S, mem_iUnion, mem_prod, mem_singleton_iff] at h1 h2
          obtain ⟨r', hr', rfl, _⟩ := h1; omega
        have hu : S k ∪ ({k} ×ˢ (E k ∩ Ico (0 : ℝ) 1)) = S (k + 1) := by
          ext ⟨row, x⟩
          simp only [S, mem_union, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff]
          constructor
          · rintro (⟨r', hr', rfl, h⟩ | ⟨rfl, h⟩)
            · exact ⟨row, Nat.lt_succ_of_lt hr', rfl, h⟩
            · exact ⟨row, Nat.lt_succ_self row, rfl, h⟩
          · rintro ⟨r', hr', rfl, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hlt | rfl
            · exact Or.inl ⟨row, hlt, rfl, h⟩
            · exact Or.inr ⟨rfl, h⟩
        have hadd := indicatorConstLp_disjoint_union (p := ENNReal.ofReal r)
          (hSm k) ((MeasurableSet.singleton k).prod ((hEm k).inter measurableSet_Ico))
          (hSμ k) (μΩ_row_inter_ne_top k (E k)) hd (c := (1 : 𝕜))
        have hmem := M.topologicalClosure.add_mem ihk (hrow k (hEm k))
        rw [← hadd] at hmem; convert hmem using 1; simp only [hu]
    have htend : Filter.Tendsto
        (fun k => indicatorConstLp (ENNReal.ofReal r) (hSm k) (hSμ k) (1 : 𝕜))
        Filter.atTop (nhds (indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : 𝕜))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : ∀ k, ‖indicatorConstLp (ENNReal.ofReal r) (hSm k) (hSμ k) (1 : 𝕜) -
          indicatorConstLp (ENNReal.ofReal r) hTm hTμ (1 : 𝕜)‖ =
          (μΩ (T \ S k)).toReal ^ (1 / r) := fun k => by
        rw [norm_sub_rev]; exact norm_indicatorConstLp_sub_of_subset r (hSm k) hTm hTμ (hSsub k)
      simp_rw [hnorm]
      have hanti : Antitone (fun k => T \ S k) := fun a b hab =>
        diff_subset_diff_right (iUnion₂_mono' fun row hr => ⟨row, hr.trans_le hab, subset_rfl⟩)
      have hinter : ⋂ k, (T \ S k) = ∅ := by
        ext ⟨row, x⟩
        simp only [mem_iInter, mem_diff, T, S, mem_iUnion, mem_prod, mem_singleton_iff,
          mem_inter_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
        intro h; obtain ⟨hxs, hx⟩ := (h 0).1
        exact (h (row + 1)).2 ⟨row, Nat.lt_succ_self row, rfl, hxs, hx⟩
      have htend_μ : Filter.Tendsto (fun k => μΩ (T \ S k)) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def, hinter] using MeasureTheory.tendsto_measure_iInter_atTop
          (fun k => (hTm.diff (hSm k)).nullMeasurableSet) hanti
          ⟨0, ((measure_mono diff_subset).trans_lt hTμ.lt_top).ne⟩
      have htend_real : Filter.Tendsto (fun k => (μΩ (T \ S k)).toReal) Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using
          (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_μ
      simpa [Function.comp_def, Real.zero_rpow (inv_ne_zero hr0.ne')] using
        (Real.continuous_rpow_const (one_div_nonneg.mpr hr0.le)).continuousAt.tendsto.comp htend_real
    exact M.isClosed_topologicalClosure.mem_of_tendsto htend (Filter.Eventually.of_forall hSmem)
  · intro f g _ _ _ hf hg; exact M.topologicalClosure.add_mem hf hg
  · exact M.isClosed_topologicalClosure

end DualRep


/-! ### StepCoord-driven cell allocation (`stepSep` and `stepConv`) -/

/-- Fresh grid coordinates of a separation step (everything outside `(0, j)` and `(d, j)` for `j < d`). -/
abbrev sepFreshIdx (d r_star P : ℕ) : Type :=
  {idx : Fin r_star × Fin P // ¬(idx.1.val = 0 ∧ idx.2.val < d) ∧ ¬(idx.1.val = d ∧ idx.2.val < d)}

/-- Contiguous enumeration of `sepFreshIdx`. -/
noncomputable def eSepFresh (d r_star P : ℕ) :
    sepFreshIdx d r_star P ≃ Fin (Fintype.card (sepFreshIdx d r_star P)) :=
  Fintype.equivFin _

/-- One separation step of the cell tree on a grid `Fin r_star × Fin P` (`r_star = 2 * d`, `d < P`):
- `(0, j)` for `j < d` receives `(F.cell j).left`,
- `(d, j)` for `j < d` receives `(F.cell j).right`,
- all other coordinates receive fresh contiguous full rows starting at `F.nextRow`. -/
def CellFamily.stepSep {d : ℕ} (F : CellFamily (Fin d)) (r_star P : ℕ)
    (hr_star : r_star = 2 * d) (hd : 1 ≤ d) (hP : d < P) :
    CellFamily (Fin r_star × Fin P) where
  cell := fun idx =>
    if h0 : idx.1.val = 0 ∧ idx.2.val < d then
      (F.cell ⟨idx.2.val, h0.2⟩).left
    else if h1 : idx.1.val = d ∧ idx.2.val < d then
      (F.cell ⟨idx.2.val, h1.2⟩).right
    else
      Cell.fresh (F.nextRow + (eSepFresh d r_star P ⟨idx, ⟨h0, h1⟩⟩).val)
  nextRow := F.nextRow + Fintype.card (sepFreshIdx d r_star P)
  row_lt := fun ⟨r, j⟩ => by
    dsimp only
    split_ifs with h0 h1
    · exact (F.row_lt _).trans_le (Nat.le_add_right _ _)
    · exact (F.row_lt _).trans_le (Nat.le_add_right _ _)
    · dsimp only [Cell.fresh]
      exact Nat.add_lt_add_left (eSepFresh d r_star P _).isLt _
  disjoint := fun ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hne => by
    dsimp only
    split_ifs with h10 h20 h21 h11 h20' h21' h20'' h21''
    · have hj : (⟨j₁.val, h10.2⟩ : Fin d) ≠ ⟨j₂.val, h20.2⟩ := fun heq =>
        hne (Prod.ext (Fin.ext (h10.1.trans h20.1.symm)) (Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)))
      exact (F.disjoint hj).mono (F.cell _).left_subset (F.cell _).left_subset
    · by_cases hj : j₁.val = j₂.val
      · have hceq : (⟨j₁.val, h10.2⟩ : Fin d) = ⟨j₂.val, h21.2⟩ := Fin.ext hj
        rw [hceq]; exact (F.cell _).disjoint_left_right
      · have hjd : (⟨j₁.val, h10.2⟩ : Fin d) ≠ ⟨j₂.val, h21.2⟩ := fun h =>
          hj (congrArg (Fin.val : Fin d → ℕ) h)
        exact (F.disjoint hjd).mono (F.cell _).left_subset (F.cell _).right_subset
    · exact Cell.disjoint_of_ne_row (by have := F.row_lt ⟨j₁.val, h10.2⟩; dsimp only [Cell.left, Cell.fresh]; omega)
    · by_cases hj : j₁.val = j₂.val
      · have hceq : (⟨j₁.val, h11.2⟩ : Fin d) = ⟨j₂.val, h20'.2⟩ := Fin.ext hj
        rw [hceq]; exact (F.cell _).disjoint_left_right.symm
      · have hjd : (⟨j₁.val, h11.2⟩ : Fin d) ≠ ⟨j₂.val, h20'.2⟩ := fun h =>
          hj (congrArg (Fin.val : Fin d → ℕ) h)
        exact (F.disjoint hjd).mono (F.cell _).right_subset (F.cell _).left_subset
    · have hj : (⟨j₁.val, h11.2⟩ : Fin d) ≠ ⟨j₂.val, h21'.2⟩ := fun heq =>
        hne (Prod.ext (Fin.ext (h11.1.trans h21'.1.symm)) (Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)))
      exact (F.disjoint hj).mono (F.cell _).right_subset (F.cell _).right_subset
    · exact Cell.disjoint_of_ne_row (by have := F.row_lt ⟨j₁.val, h11.2⟩; dsimp only [Cell.right, Cell.fresh]; omega)
    · exact Cell.disjoint_of_ne_row (by have := F.row_lt ⟨j₂.val, h20''.2⟩; dsimp only [Cell.left, Cell.fresh]; omega)
    · exact Cell.disjoint_of_ne_row (by have := F.row_lt ⟨j₂.val, h21''.2⟩; dsimp only [Cell.right, Cell.fresh]; omega)
    · refine Cell.disjoint_of_ne_row ?_
      dsimp only [Cell.fresh]
      intro heq
      have hfin : eSepFresh d r_star P ⟨(r₁, j₁), ⟨h10, h11⟩⟩ =
          eSepFresh d r_star P ⟨(r₂, j₂), ⟨h20'', h21''⟩⟩ :=
        Fin.ext (Nat.add_left_cancel heq)
      exact hne (congrArg Subtype.val ((eSepFresh d r_star P).injective hfin))

theorem CellFamily.stepSep_nextRow_gt {d : ℕ} (F : CellFamily (Fin d)) (r_star P : ℕ)
    (hr_star : r_star = 2 * d) (hd : 1 ≤ d) (hP : d < P) :
    F.nextRow + 1 ≤ (F.stepSep r_star P hr_star hd hP).nextRow := by
  dsimp only [CellFamily.stepSep]
  have hpos : 0 < Fintype.card (sepFreshIdx d r_star P) :=
    Fintype.card_pos_iff.mpr ⟨⟨(⟨0, by omega⟩, ⟨d, hP⟩), by simp, by simp⟩⟩
  omega

theorem CellFamily.stepSep_exists_fresh {d : ℕ} (F : CellFamily (Fin d)) (r_star P : ℕ)
    (hr_star : r_star = 2 * d) (hd : 1 ≤ d) (hP : d < P) {r : ℕ}
    (hge : F.nextRow ≤ r) (hlt : r < (F.stepSep r_star P hr_star hd hP).nextRow) :
    ∃ idx : Fin r_star × Fin P, (F.stepSep r_star P hr_star hd hP).cell idx = Cell.fresh r := by
  let k : Fin (Fintype.card (sepFreshIdx d r_star P)) :=
    ⟨r - F.nextRow, by dsimp only [CellFamily.stepSep] at hlt; omega⟩
  let s := (eSepFresh d r_star P).symm k
  refine ⟨s.val, ?_⟩
  dsimp only [CellFamily.stepSep]
  rw [dif_neg s.property.1, dif_neg s.property.2]
  have happ : eSepFresh d r_star P ⟨s.val, ⟨s.property.1, s.property.2⟩⟩ = k :=
    (eSepFresh d r_star P).apply_symm_apply k
  rw [happ]
  congr 1
  dsimp only [k]
  omega

/-- Fresh grid coordinates of a conversion step (everything outside `(0, j)` for `j < d`). -/
abbrev convFreshIdx (d r_star c : ℕ) : Type :=
  {idx : Fin r_star × Fin c // ¬(idx.1.val = 0 ∧ idx.2.val < d)}

/-- Contiguous enumeration of `convFreshIdx`. -/
noncomputable def eConvFresh (d r_star c : ℕ) :
    convFreshIdx d r_star c ≃ Fin (Fintype.card (convFreshIdx d r_star c)) :=
  Fintype.equivFin _

/-- One conversion step of the cell tree on a grid `Fin r_star × Fin c` (`1 ≤ r_star`, `d < c`):
- `(0, j)` for `j < d` keeps `F.cell j` **unbisected**,
- all other coordinates receive fresh contiguous full rows starting at `F.nextRow`. -/
def CellFamily.stepConv {d : ℕ} (F : CellFamily (Fin d)) (r_star c : ℕ)
    (hr_star : 1 ≤ r_star) (hd : 1 ≤ d) (hc : d < c) :
    CellFamily (Fin r_star × Fin c) where
  cell := fun idx =>
    if h0 : idx.1.val = 0 ∧ idx.2.val < d then
      F.cell ⟨idx.2.val, h0.2⟩
    else
      Cell.fresh (F.nextRow + (eConvFresh d r_star c ⟨idx, h0⟩).val)
  nextRow := F.nextRow + Fintype.card (convFreshIdx d r_star c)
  row_lt := fun ⟨r, j⟩ => by
    dsimp only
    split_ifs with h0
    · exact (F.row_lt _).trans_le (Nat.le_add_right _ _)
    · dsimp only [Cell.fresh]
      exact Nat.add_lt_add_left (eConvFresh d r_star c _).isLt _
  disjoint := fun ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ hne => by
    dsimp only
    split_ifs with h10 h20 h20'
    · have hj : (⟨j₁.val, h10.2⟩ : Fin d) ≠ ⟨j₂.val, h20.2⟩ := fun heq =>
        hne (Prod.ext (Fin.ext (h10.1.trans h20.1.symm)) (Fin.ext (congrArg (Fin.val : Fin d → ℕ) heq)))
      exact F.disjoint hj
    · exact Cell.disjoint_of_ne_row (by have := F.row_lt ⟨j₁.val, h10.2⟩; dsimp only [Cell.fresh]; omega)
    · exact Cell.disjoint_of_ne_row (by have := F.row_lt ⟨j₂.val, h20'.2⟩; dsimp only [Cell.fresh]; omega)
    · refine Cell.disjoint_of_ne_row ?_
      dsimp only [Cell.fresh]
      intro heq
      have hfin : eConvFresh d r_star c ⟨(r₁, j₁), h10⟩ =
          eConvFresh d r_star c ⟨(r₂, j₂), h20'⟩ :=
        Fin.ext (Nat.add_left_cancel heq)
      exact hne (congrArg Subtype.val ((eConvFresh d r_star c).injective hfin))

theorem CellFamily.stepConv_nextRow_gt {d : ℕ} (F : CellFamily (Fin d)) (r_star c : ℕ)
    (hr_star : 1 ≤ r_star) (hd : 1 ≤ d) (hc : d < c) :
    F.nextRow + 1 ≤ (F.stepConv r_star c hr_star hd hc).nextRow := by
  dsimp only [CellFamily.stepConv]
  have hpos : 0 < Fintype.card (convFreshIdx d r_star c) :=
    Fintype.card_pos_iff.mpr ⟨⟨(⟨0, hr_star⟩, ⟨d, hc⟩), by simp⟩⟩
  omega

theorem CellFamily.stepConv_exists_fresh {d : ℕ} (F : CellFamily (Fin d)) (r_star c : ℕ)
    (hr_star : 1 ≤ r_star) (hd : 1 ≤ d) (hc : d < c) {r : ℕ}
    (hge : F.nextRow ≤ r) (hlt : r < (F.stepConv r_star c hr_star hd hc).nextRow) :
    ∃ idx : Fin r_star × Fin c, (F.stepConv r_star c hr_star hd hc).cell idx = Cell.fresh r := by
  let k : Fin (Fintype.card (convFreshIdx d r_star c)) :=
    ⟨r - F.nextRow, by dsimp only [CellFamily.stepConv] at hlt; omega⟩
  let s := (eConvFresh d r_star c).symm k
  refine ⟨s.val, ?_⟩
  dsimp only [CellFamily.stepConv]
  rw [dif_neg s.property]
  have happ : eConvFresh d r_star c ⟨s.val, s.property⟩ = k :=
    (eConvFresh d r_star c).apply_symm_apply k
  rw [happ]
  congr 1
  dsimp only [k]
  omega

/-- Reindex a `CellFamily` along an equivalence `κ ≃ ι`. -/
def CellFamily.reindex {ι κ : Type} [Fintype ι] [Fintype κ] (F : CellFamily ι)
    (e : κ ≃ ι) : CellFamily κ where
  cell k := F.cell (e k)
  nextRow := F.nextRow
  row_lt k := F.row_lt (e k)
  disjoint _ _ h := F.disjoint (fun heq => h (e.injective heq))

/-- Equivalence `Fin d ≃ Fin r × Fin c` induced by `hd : d = r * c` and `finProdFinEquiv.symm`. -/
def finEquivProd {d r c : ℕ} (hd : d = r * c) : Fin d ≃ Fin r × Fin c :=
  (finCongr hd).trans finProdFinEquiv.symm

section TowerEmbed

variable {𝕜 : Type} [RCLike 𝕜] {p q : ℝ} [hp : Fact (1 < p)] {α : ℝ}

/-- One-step compatibility for separation: `J_cell (stepSep F) (equiv (V v)) = J_cell F (e_curr v)`. -/
theorem J_cell_stepSep_V {d r_star P : ℕ} (F : CellFamily (Fin d))
    (hr_star : r_star = 2 * d) (hd : 1 ≤ d) (hP : d < P)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin d => 𝕜))
    (u : PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin P => 𝕜))
    (hu : ∀ (r : Fin r_star) (j : Fin P),
      u.ofLp (r, j) =
        if h : (r.val = 0 ∨ r.val = d) ∧ j.val < d then
          ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) * v.ofLp ⟨j.val, h.2⟩
        else 0) :
    J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u = J_cell (𝕜 := 𝕜) p F v := by
  change ∑ idx : Fin r_star × Fin P, u.ofLp idx • cellInd p ((F.stepSep r_star P hr_star hd hP).cell idx) =
    ∑ i : Fin d, v.ofLp i • cellInd p (F.cell i)
  rw [Fintype.sum_prod_type]
  let r0 : Fin r_star := ⟨0, by omega⟩
  let rd : Fin r_star := ⟨d, by omega⟩
  have hr0_ne_rd : r0 ≠ rd := fun h => by have := congrArg Fin.val h; simp [r0, rd] at this; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr0_ne_rd.symm, Finset.mem_univ rd⟩)]
  have hrest : ∑ r ∈ (Finset.univ.erase r0).erase rd,
      ∑ j : Fin P, u.ofLp (r, j) • cellInd (𝕜 := 𝕜) p ((F.stepSep r_star P hr_star hd hP).cell (r, j)) = 0 :=
    Finset.sum_eq_zero fun (r : Fin r_star) hr => Finset.sum_eq_zero fun (j : Fin P) _ => by
      have h1 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Fin.ext h)
      have h2 : r.val ≠ d := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      rw [hu r j, dif_neg (by rintro ⟨h | h, _⟩ <;> omega), zero_smul]
  rw [hrest, add_zero]
  have hrow0 : ∑ j : Fin P, u.ofLp (r0, j) • cellInd (𝕜 := 𝕜) p ((F.stepSep r_star P hr_star hd hP).cell (r0, j)) =
      ∑ i : Fin d, ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (v.ofLp i • cellInd (𝕜 := 𝕜) p (F.cell i).left) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin P => j.val < d)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin P => ¬ j.val < d),
        u.ofLp (r0, j) • cellInd (𝕜 := 𝕜) p ((F.stepSep r_star P hr_star hd hP).cell (r0, j)) = 0 :=
      Finset.sum_eq_zero fun (j : Fin P) hj => by
        rw [hu r0 j, dif_neg (by rintro ⟨_, h⟩; exact (Finset.mem_filter.mp hj).2 h), zero_smul]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      (fun i _ => ⟨⟨i.val, lt_trans i.isLt hP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun j hj => by
        have hlt := (Finset.mem_filter.mp hj).2
        rw [hu r0 j, dif_pos ⟨Or.inl rfl, hlt⟩, smul_smul]
        simp [CellFamily.stepSep, r0, hlt])
  have hrowd : ∑ j : Fin P, u.ofLp (rd, j) • cellInd (𝕜 := 𝕜) p ((F.stepSep r_star P hr_star hd hP).cell (rd, j)) =
      ∑ i : Fin d, ((((2 : ℝ) ^ (1 / p))⁻¹ : ℝ) : 𝕜) • (v.ofLp i • cellInd (𝕜 := 𝕜) p (F.cell i).right) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin P => j.val < d)]
    have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin P => ¬ j.val < d),
        u.ofLp (rd, j) • cellInd (𝕜 := 𝕜) p ((F.stepSep r_star P hr_star hd hP).cell (rd, j)) = 0 :=
      Finset.sum_eq_zero fun (j : Fin P) hj => by
        rw [hu rd j, dif_neg (by rintro ⟨_, h⟩; exact (Finset.mem_filter.mp hj).2 h), zero_smul]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
      (fun i _ => ⟨⟨i.val, lt_trans i.isLt hP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun j hj => by
        have hlt := (Finset.mem_filter.mp hj).2
        have hd_ne : d ≠ 0 := by omega
        rw [hu rd j, dif_pos ⟨Or.inr rfl, hlt⟩, smul_smul]
        simp [CellFamily.stepSep, rd, hlt, hd_ne])
  rw [hrow0, hrowd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_add, ← smul_add, smul_comm, cellInd_bisect p (F.cell i)]

/-- One-step compatibility for conversion: `J_cell (stepConv F) u = J_cell F v`. -/
theorem J_cell_stepConv_V {d r_star c : ℕ} (F : CellFamily (Fin d))
    (hr_star : 1 ≤ r_star) (hd : 1 ≤ d) (hc : d < c)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin d => 𝕜))
    (u : PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin c => 𝕜))
    (hu : ∀ (r : Fin r_star) (j : Fin c),
      u.ofLp (r, j) = if h : r.val = 0 ∧ j.val < d then v.ofLp ⟨j.val, h.2⟩ else 0) :
    J_cell (𝕜 := 𝕜) p (F.stepConv r_star c hr_star hd hc) u = J_cell (𝕜 := 𝕜) p F v := by
  change ∑ idx : Fin r_star × Fin c, u.ofLp idx • cellInd p ((F.stepConv r_star c hr_star hd hc).cell idx) =
    ∑ i : Fin d, v.ofLp i • cellInd p (F.cell i)
  rw [Fintype.sum_prod_type]
  let r0 : Fin r_star := ⟨0, hr_star⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
  have hrest : ∑ r ∈ Finset.univ.erase r0,
      ∑ j : Fin c, u.ofLp (r, j) • cellInd (𝕜 := 𝕜) p ((F.stepConv r_star c hr_star hd hc).cell (r, j)) = 0 :=
    Finset.sum_eq_zero fun (r : Fin r_star) hr => Finset.sum_eq_zero fun (j : Fin c) _ => by
      have h1 : r.val ≠ 0 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      rw [hu r j, dif_neg (by rintro ⟨h, _⟩; exact h1 h), zero_smul]
  rw [hrest, add_zero, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin c => j.val < d)]
  have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin c => ¬ j.val < d),
      u.ofLp (r0, j) • cellInd (𝕜 := 𝕜) p ((F.stepConv r_star c hr_star hd hc).cell (r0, j)) = 0 :=
    Finset.sum_eq_zero fun (j : Fin c) hj => by
      rw [hu r0 j, dif_neg (by rintro ⟨_, h⟩; exact (Finset.mem_filter.mp hj).2 h), zero_smul]
  rw [hz, add_zero]
  refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
    (fun i _ => ⟨⟨i.val, lt_trans i.isLt hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    (fun j hj => by
      have hlt := (Finset.mem_filter.mp hj).2
      rw [hu r0 j, dif_pos ⟨rfl, hlt⟩]
      simp [CellFamily.stepConv, r0, hlt])

/-- Reindexing invariance of `J_cell`. -/
theorem J_cell_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (F : CellFamily ι) (e : κ ≃ ι)
    (u : PiLp (ENNReal.ofReal p) (fun _ : κ => 𝕜))
    (w : PiLp (ENNReal.ofReal p) (fun _ : ι => 𝕜))
    (huw : ∀ k : κ, u.ofLp k = w.ofLp (e k)) :
    J_cell (𝕜 := 𝕜) p (F.reindex e) u = J_cell (𝕜 := 𝕜) p F w := by
  change ∑ k : κ, u.ofLp k • cellInd p (F.cell (e k)) = ∑ idx : ι, w.ofLp idx • cellInd p (F.cell idx)
  exact Fintype.sum_equiv e _ _ fun k => by rw [huw k]

/-- One step of cell family evolution driven directly by `StepCoord`. -/
private def stepCellOf {b_curr b_next : Block (ENNReal.ofReal p) 𝕜}
    {V : b_curr.K →ₗᵢ[𝕜] b_next.K}
    {V_dual : StrongDual 𝕜 b_curr.K →ₗᵢ[𝕜] StrongDual 𝕜 b_next.K}
    (sc : StepCoord p 𝕜 b_curr b_next V V_dual)
    (F : CellFamily (Fin b_curr.d)) : CellFamily (Fin b_next.d) :=
  match sc with
  | .sep r_star P hr_star hP _ hd_eq _ _ _ =>
      (F.stepSep r_star P hr_star b_curr.hd hP).reindex (finEquivProd hd_eq)
  | .conv r_star c hr_star hc _ hd_eq _ _ _ =>
      (F.stepConv r_star c hr_star b_curr.hd hc).reindex (finEquivProd hd_eq)

/-- Recursive cell family for `InvSubTower`, aligned directly with each block's `e_coord`. -/
private def invTowerSeq (T : InvSubTower p 𝕜 α) : ∀ n, CellFamily (Fin (T.state n).block.d) :=
  Nat.rec
    { cell := fun i => Cell.fresh i.val
      nextRow := (T.state 0).block.d
      row_lt := fun i => i.isLt
      disjoint := fun _ _ h => Cell.disjoint_of_ne_row (fun heq => h (Fin.ext heq)) }
    (fun n F => stepCellOf (T.step n).coord F)

private theorem invTowerSeq_nextRow_ge (T : InvSubTower p 𝕜 α) :
    ∀ n, n + 1 ≤ (invTowerSeq T n).nextRow := by
  intro n
  induction n with
  | zero => exact (T.state 0).block.hd
  | succ n ih =>
    change n + 2 ≤ (stepCellOf (T.step n).coord (invTowerSeq T n)).nextRow
    cases (T.step n).coord with
    | sep r_star P hr_star hP _ hd_eq _ _ _ =>
      change n + 2 ≤ ((invTowerSeq T n).stepSep r_star P hr_star (T.state n).block.hd hP).nextRow
      have hgt := (invTowerSeq T n).stepSep_nextRow_gt r_star P hr_star (T.state n).block.hd hP
      omega
    | conv r_star c hr_star hc _ hd_eq _ _ _ =>
      change n + 2 ≤ ((invTowerSeq T n).stepConv r_star c hr_star (T.state n).block.hd hc).nextRow
      have hgt := (invTowerSeq T n).stepConv_nextRow_gt r_star c hr_star (T.state n).block.hd hc
      omega

private theorem invTowerSeq_exists_fresh (T : InvSubTower p 𝕜 α) (r : ℕ) :
    ∃ b ≤ r, ∃ i : Fin (T.state b).block.d, (invTowerSeq T b).cell i = Cell.fresh r := by
  suffices h : ∀ n, r < (invTowerSeq T n).nextRow →
      ∃ b ≤ n, ∃ i : Fin (T.state b).block.d, (invTowerSeq T b).cell i = Cell.fresh r from
    h r (by have := invTowerSeq_nextRow_ge T r; omega)
  intro n
  induction n with
  | zero =>
    intro hr
    exact ⟨0, le_rfl, ⟨r, hr⟩, rfl⟩
  | succ n ih =>
    intro hr
    by_cases hlt : r < (invTowerSeq T n).nextRow
    · obtain ⟨b, hb, i, hi⟩ := ih hlt
      exact ⟨b, hb.trans (Nat.le_succ n), i, hi⟩
    · have hge : (invTowerSeq T n).nextRow ≤ r := not_lt.mp hlt
      change r < (stepCellOf (T.step n).coord (invTowerSeq T n)).nextRow at hr
      cases hc : (T.step n).coord with
      | sep r_star P hr_star hP _ hd_eq _ _ _ =>
        rw [hc] at hr
        change r < ((invTowerSeq T n).stepSep r_star P hr_star (T.state n).block.hd hP).nextRow at hr
        obtain ⟨idx, hidx⟩ := (invTowerSeq T n).stepSep_exists_fresh r_star P hr_star
          (T.state n).block.hd hP hge hr
        refine ⟨n + 1, le_rfl, (finEquivProd hd_eq).symm idx, ?_⟩
        change (stepCellOf (T.step n).coord (invTowerSeq T n)).cell ((finEquivProd hd_eq).symm idx) = _
        rw [hc]
        change ((invTowerSeq T n).stepSep r_star P hr_star (T.state n).block.hd hP).cell
          ((finEquivProd hd_eq) ((finEquivProd hd_eq).symm idx)) = Cell.fresh r
        simpa using hidx
      | conv r_star c hr_star hc' _ hd_eq _ _ _ =>
        rw [hc] at hr
        change r < ((invTowerSeq T n).stepConv r_star c hr_star (T.state n).block.hd hc').nextRow at hr
        obtain ⟨idx, hidx⟩ := (invTowerSeq T n).stepConv_exists_fresh r_star c hr_star
          (T.state n).block.hd hc' hge hr
        refine ⟨n + 1, le_rfl, (finEquivProd hd_eq).symm idx, ?_⟩
        change (stepCellOf (T.step n).coord (invTowerSeq T n)).cell ((finEquivProd hd_eq).symm idx) = _
        rw [hc]
        change ((invTowerSeq T n).stepConv r_star c hr_star (T.state n).block.hd hc').cell
          ((finEquivProd hd_eq) ((finEquivProd hd_eq).symm idx)) = Cell.fresh r
        simpa using hidx

private theorem dyadicCell_congr {row m₁ m₂ k₁ k₂ : ℕ}
    {h₁ : k₁ < 2 ^ m₁} {h₂ : k₂ < 2 ^ m₂} (hm : m₁ = m₂) (hk : k₁ = k₂) :
    dyadicCell row m₁ k₁ h₁ = dyadicCell row m₂ k₂ h₂ := by
  subst hm; subst hk; rfl

private theorem dyadicCell_zero (row : ℕ) :
    dyadicCell row 0 0 (by simp) = Cell.fresh row := by
  refine Cell.ext' rfl ?_ ?_ <;> simp [dyadicCell, Cell.fresh]

private theorem dyadicCell_left (row m k : ℕ) (hk : k < 2 ^ m) :
    (dyadicCell row m k hk).left =
      dyadicCell row (m + 1) (2 * k) (by rw [pow_succ]; omega) := by
  refine Cell.ext' rfl ?_ ?_
  · simp only [Cell.left, dyadicCell, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp
  · simp only [Cell.left, dyadicCell, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp; ring

private theorem dyadicCell_right (row m k : ℕ) (hk : k < 2 ^ m) :
    (dyadicCell row m k hk).right =
      dyadicCell row (m + 1) (2 * k + 1) (by rw [pow_succ]; omega) := by
  refine Cell.ext' rfl ?_ ?_
  · simp only [Cell.right, dyadicCell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp; ring
  · simp only [Cell.right, dyadicCell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
    field_simp; ring

/-- `dyadicCell row m k` is partitioned by depth-`m + t` dyadic cells belonging to `F`. -/
private def CellCovered {ι : Type} [Fintype ι] (F : CellFamily ι)
    (row m k : ℕ) (hk : k < 2 ^ m) : Prop :=
  ∃ t : ℕ, ∀ j : ℕ, k * 2 ^ t ≤ j → ∀ (hj2 : j < (k + 1) * 2 ^ t),
    ∃ i : ι, F.cell i = dyadicCell row (m + t) j (by
      have h1 : (k + 1) * 2 ^ t ≤ 2 ^ m * 2 ^ t := Nat.mul_le_mul_right _ hk
      rw [← pow_add] at h1
      exact lt_of_lt_of_le hj2 h1)

private theorem invTowerSeq_step_bisect (T : InvSubTower p 𝕜 α) (n : ℕ)
    (hsep : (T.step n).coord.isSep) (i : Fin (T.state n).block.d) :
    (∃ iL, (invTowerSeq T (n + 1)).cell iL = ((invTowerSeq T n).cell i).left) ∧
    (∃ iR, (invTowerSeq T (n + 1)).cell iR = ((invTowerSeq T n).cell i).right) := by
  cases hc : (T.step n).coord with
  | sep r_star P hr_star hP _ hd_eq _ _ _ =>
    constructor
    · refine ⟨(finEquivProd hd_eq).symm (⟨0, by have := (T.state n).block.hd; omega⟩,
        ⟨i.val, lt_trans i.isLt hP⟩), ?_⟩
      change (stepCellOf (T.step n).coord (invTowerSeq T n)).cell _ = _
      rw [hc]
      change ((invTowerSeq T n).stepSep r_star P hr_star (T.state n).block.hd hP).cell
        ((finEquivProd hd_eq) ((finEquivProd hd_eq).symm _)) = _
      rw [(finEquivProd hd_eq).apply_symm_apply]
      simp [CellFamily.stepSep, i.isLt]
    · refine ⟨(finEquivProd hd_eq).symm (⟨(T.state n).block.d, by have := (T.state n).block.hd; omega⟩,
        ⟨i.val, lt_trans i.isLt hP⟩), ?_⟩
      change (stepCellOf (T.step n).coord (invTowerSeq T n)).cell _ = _
      rw [hc]
      change ((invTowerSeq T n).stepSep r_star P hr_star (T.state n).block.hd hP).cell
        ((finEquivProd hd_eq) ((finEquivProd hd_eq).symm _)) = _
      rw [(finEquivProd hd_eq).apply_symm_apply]
      have hd_ne : (T.state n).block.d ≠ 0 := by have := (T.state n).block.hd; omega
      simp [CellFamily.stepSep, i.isLt, hd_ne]
  | conv _ _ _ _ _ _ _ _ _ =>
    rw [hc] at hsep
    exact hsep.elim

private theorem invTowerSeq_step_keep (T : InvSubTower p 𝕜 α) (n : ℕ)
    (hconv : ¬ (T.step n).coord.isSep) (i : Fin (T.state n).block.d) :
    ∃ i', (invTowerSeq T (n + 1)).cell i' = (invTowerSeq T n).cell i := by
  cases hc : (T.step n).coord with
  | sep _ _ _ _ _ _ _ _ _ =>
    rw [hc] at hconv
    exact (hconv trivial).elim
  | conv r_star c hr_star hc' _ hd_eq _ _ _ =>
    refine ⟨(finEquivProd hd_eq).symm (⟨0, hr_star⟩, ⟨i.val, lt_trans i.isLt hc'⟩), ?_⟩
    change (stepCellOf (T.step n).coord (invTowerSeq T n)).cell _ = _
    rw [hc]
    change ((invTowerSeq T n).stepConv r_star c hr_star (T.state n).block.hd hc').cell
      ((finEquivProd hd_eq) ((finEquivProd hd_eq).symm _)) = _
    rw [(finEquivProd hd_eq).apply_symm_apply]
    simp [CellFamily.stepConv, i.isLt]

private theorem invTowerSeq_covered_step (T : InvSubTower p 𝕜 α) (n : ℕ)
    {row m k : ℕ} {hk : k < 2 ^ m}
    (hcov : CellCovered (invTowerSeq T n) row m k hk) :
    CellCovered (invTowerSeq T (n + 1)) row m k hk := by
  obtain ⟨t, ht⟩ := hcov
  by_cases hsep : (T.step n).coord.isSep
  · refine ⟨t + 1, fun j hj1 hj2 => ?_⟩
    have hj0_1 : k * 2 ^ t ≤ j / 2 := by
      have h : 2 * (k * 2 ^ t) ≤ j := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (k * 2 ^ t) 2] at hj1; exact hj1
      omega
    have hj0_2 : j / 2 < (k + 1) * 2 ^ t := by
      have h : j < 2 * ((k + 1) * 2 ^ t) := by
        rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm ((k + 1) * 2 ^ t) 2] at hj2; exact hj2
      omega
    obtain ⟨i, hi⟩ := ht (j / 2) hj0_1 hj0_2
    obtain ⟨⟨iL, hiL⟩, ⟨iR, hiR⟩⟩ := invTowerSeq_step_bisect T n hsep i
    rcases Nat.even_or_odd' j with ⟨s, rfl | rfl⟩
    · refine ⟨iL, ?_⟩
      rw [hiL, hi, dyadicCell_left]
      exact dyadicCell_congr (by omega) (by omega)
    · refine ⟨iR, ?_⟩
      rw [hiR, hi, dyadicCell_right]
      exact dyadicCell_congr (by omega) (by omega)
  · refine ⟨t, fun j hj1 hj2 => ?_⟩
    obtain ⟨i, hi⟩ := ht j hj1 hj2
    obtain ⟨i', hi'⟩ := invTowerSeq_step_keep T n hsep i
    exact ⟨i', hi'.trans hi⟩

private theorem invTowerSeq_covered_all (T : InvSubTower p 𝕜 α)
    (row m : ℕ) : ∀ k (hk : k < 2 ^ m),
      ∃ n : ℕ, CellCovered (invTowerSeq T n) row m k hk := by
  induction m with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨b, _, i, hi⟩ := invTowerSeq_exists_fresh T row
    exact ⟨b, 0, fun j hj1 hj2 => ⟨i, by
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hi, ← dyadicCell_zero row]⟩⟩
  | succ m ih =>
    intro k hk
    have hk2 : k / 2 < 2 ^ m := by rw [pow_succ] at hk; omega
    obtain ⟨n₀, hcov₀⟩ := ih (k / 2) hk2
    obtain ⟨n, hn_sep, hcov⟩ : ∃ n, (T.step n).coord.isSep ∧
        CellCovered (invTowerSeq T n) row m (k / 2) hk2 := by
      by_cases h0 : n₀ % 3 ≠ 2
      · exact ⟨n₀, T.isSep_of_ne n₀ h0, hcov₀⟩
      · exact ⟨n₀ + 1, T.isSep_of_ne (n₀ + 1) (by omega), invTowerSeq_covered_step T n₀ hcov₀⟩
    obtain ⟨t, ht⟩ := hcov
    refine ⟨n + 1, t, fun j hj1 hj2 => ?_⟩
    have hlo : (k / 2) * 2 ^ t ≤ j / 2 := by
      have h1 : 2 * (k / 2) ≤ k := by omega
      have hmul : 2 * (k / 2) * 2 ^ t ≤ j := (Nat.mul_le_mul_right _ h1).trans hj1
      have hmul' : 2 * ((k / 2) * 2 ^ t) ≤ j := by rwa [← Nat.mul_assoc]
      omega
    have hhi : j / 2 < (k / 2 + 1) * 2 ^ t := by
      have h1 : k + 1 ≤ 2 * (k / 2 + 1) := by omega
      have hmul : j < 2 * (k / 2 + 1) * 2 ^ t := hj2.trans_le (Nat.mul_le_mul_right _ h1)
      have hmul' : j < 2 * ((k / 2 + 1) * 2 ^ t) := by rwa [← Nat.mul_assoc]
      omega
    obtain ⟨i, hi⟩ := ht (j / 2) hlo hhi
    obtain ⟨⟨iL, hiL⟩, ⟨iR, hiR⟩⟩ := invTowerSeq_step_bisect T n hn_sep i
    rcases Nat.even_or_odd' j with ⟨s, rfl | rfl⟩
    · refine ⟨iL, ?_⟩
      rw [hiL, hi, dyadicCell_left]
      exact dyadicCell_congr (by omega) (by omega)
    · refine ⟨iR, ?_⟩
      rw [hiR, hi, dyadicCell_right]
      exact dyadicCell_congr (by omega) (by omega)

private theorem indicatorConstLp_cell_congr (r : ℝ) [Fact (1 < r)] {c₁ c₂ : Cell} (h : c₁ = c₂) :
    indicatorConstLp (ENNReal.ofReal r) c₁.measurableSet c₁.measure_ne_top (1 : 𝕜) =
      indicatorConstLp (ENNReal.ofReal r) c₂.measurableSet c₂.measure_ne_top (1 : 𝕜) := by
  subst h; rfl

private theorem indicatorConstLp_cell_eq_smul_cellInd (r : ℝ) [Fact (1 < r)] (c : Cell) :
    indicatorConstLp (ENNReal.ofReal r) c.measurableSet c.measure_ne_top (1 : 𝕜) =
      (((c.len ^ (1 / r) : ℝ) : 𝕜)) • cellInd r c := by
  rw [cellInd, smul_indicatorConstLp', ← RCLike.ofReal_mul, ← Real.rpow_add c.len_pos,
    show 1 / r + -1 / r = 0 by ring, Real.rpow_zero, RCLike.ofReal_one]

private theorem indicator_dyadicCell_mem_of_covered (r : ℝ) [Fact (1 < r)]
    (M : Submodule 𝕜 (LpSpace r 𝕜)) (row : ℕ) :
    ∀ (t m k : ℕ) (hk : k < 2 ^ m),
      (∀ (j : ℕ), k * 2 ^ t ≤ j → ∀ (hj2 : j < (k + 1) * 2 ^ t),
        indicatorConstLp (ENNReal.ofReal r)
          (dyadicCell row (m + t) j (by
            have h1 : (k + 1) * 2 ^ t ≤ 2 ^ m * 2 ^ t := Nat.mul_le_mul_right _ hk
            rw [← pow_add] at h1
            exact lt_of_lt_of_le hj2 h1)).measurableSet
          (dyadicCell row (m + t) j (by
            have h1 : (k + 1) * 2 ^ t ≤ 2 ^ m * 2 ^ t := Nat.mul_le_mul_right _ hk
            rw [← pow_add] at h1
            exact lt_of_lt_of_le hj2 h1)).measure_ne_top (1 : 𝕜) ∈ M) →
      indicatorConstLp (ENNReal.ofReal r) (dyadicCell row m k hk).measurableSet
        (dyadicCell row m k hk).measure_ne_top (1 : 𝕜) ∈ M := by
  intro t
  induction t with
  | zero =>
    intro m k hk h
    simpa only [Nat.add_zero] using h k (by simp) (by simp)
  | succ t ih =>
    intro m k hk h
    let c := dyadicCell row m k hk
    have hkL : 2 * k < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hkR : 2 * k + 1 < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hL : indicatorConstLp (ENNReal.ofReal r) (dyadicCell row (m + 1) (2 * k) hkL).measurableSet
        (dyadicCell row (m + 1) (2 * k) hkL).measure_ne_top (1 : 𝕜) ∈ M :=
      ih (m + 1) (2 * k) hkL fun j hj1 hj2 => by
        have hmem := h j (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith)
        convert hmem using 1
        exact indicatorConstLp_cell_congr r (dyadicCell_congr (by omega) rfl)
    have hR : indicatorConstLp (ENNReal.ofReal r) (dyadicCell row (m + 1) (2 * k + 1) hkR).measurableSet
        (dyadicCell row (m + 1) (2 * k + 1) hkR).measure_ne_top (1 : 𝕜) ∈ M :=
      ih (m + 1) (2 * k + 1) hkR fun j hj1 hj2 => by
        have hmem := h j (by rw [pow_succ]; nlinarith) (by rw [pow_succ]; nlinarith)
        convert hmem using 1
        exact indicatorConstLp_cell_congr r (dyadicCell_congr (by omega) rfl)
    rw [← dyadicCell_left row m k hk] at hL
    rw [← dyadicCell_right row m k hk] at hR
    have hsum := M.add_mem hL hR
    rw [← indicatorConstLp_disjoint_union c.left.measurableSet c.right.measurableSet
      c.left.measure_ne_top c.right.measure_ne_top c.disjoint_left_right] at hsum
    simpa only [c.left_union_right] using hsum

private theorem invTowerSeq_J_cell_mono (T : InvSubTower p 𝕜 α) (r : ℝ) [Fact (1 < r)]
    {m n : ℕ} (hmn : m ≤ n) (v : PiLp (ENNReal.ofReal r) (fun _ : Fin (T.state m).block.d => 𝕜)) :
    ∃ w : PiLp (ENNReal.ofReal r) (fun _ : Fin (T.state n).block.d => 𝕜),
      J_cell (𝕜 := 𝕜) r (invTowerSeq T n) w = J_cell (𝕜 := 𝕜) r (invTowerSeq T m) v := by
  induction hmn with
  | refl => exact ⟨v, rfl⟩
  | @step k _ ih =>
    obtain ⟨w, hw⟩ := ih
    cases hc : (T.step k).coord with
    | sep r_star P hr_star hP _ hd_eq _ _ _ =>
      let u : PiLp (ENNReal.ofReal r) (fun _ : Fin r_star × Fin P => 𝕜) :=
        WithLp.toLp (ENNReal.ofReal r) fun idx =>
          if h : (idx.1.val = 0 ∨ idx.1.val = (T.state k).block.d) ∧ idx.2.val < (T.state k).block.d then
            ((((2 : ℝ) ^ (1 / r))⁻¹ : ℝ) : 𝕜) * w.ofLp ⟨idx.2.val, h.2⟩
          else 0
      refine ⟨WithLp.toLp (ENNReal.ofReal r) fun j => u.ofLp (finEquivProd hd_eq j), ?_⟩
      change J_cell (𝕜 := 𝕜) r (stepCellOf (T.step k).coord (invTowerSeq T k)) _ = _
      rw [hc]
      calc J_cell (𝕜 := 𝕜) r (((invTowerSeq T k).stepSep r_star P hr_star (T.state k).block.hd hP).reindex
              (finEquivProd hd_eq)) (WithLp.toLp (ENNReal.ofReal r) fun j => u.ofLp (finEquivProd hd_eq j))
          = J_cell (𝕜 := 𝕜) r ((invTowerSeq T k).stepSep r_star P hr_star (T.state k).block.hd hP) u :=
            J_cell_reindex _ _ _ _ (fun _ => rfl)
        _ = J_cell (𝕜 := 𝕜) r (invTowerSeq T k) w :=
            J_cell_stepSep_V (p := r) (invTowerSeq T k) hr_star (T.state k).block.hd hP w u (fun _ _ => rfl)
        _ = J_cell (𝕜 := 𝕜) r (invTowerSeq T m) v := hw
    | conv r_star c hr_star hc' _ hd_eq _ _ _ =>
      let u : PiLp (ENNReal.ofReal r) (fun _ : Fin r_star × Fin c => 𝕜) :=
        WithLp.toLp (ENNReal.ofReal r) fun idx =>
          if h : idx.1.val = 0 ∧ idx.2.val < (T.state k).block.d then
            w.ofLp ⟨idx.2.val, h.2⟩
          else 0
      refine ⟨WithLp.toLp (ENNReal.ofReal r) fun j => u.ofLp (finEquivProd hd_eq j), ?_⟩
      change J_cell (𝕜 := 𝕜) r (stepCellOf (T.step k).coord (invTowerSeq T k)) _ = _
      rw [hc]
      calc J_cell (𝕜 := 𝕜) r (((invTowerSeq T k).stepConv r_star c hr_star (T.state k).block.hd hc').reindex
              (finEquivProd hd_eq)) (WithLp.toLp (ENNReal.ofReal r) fun j => u.ofLp (finEquivProd hd_eq j))
          = J_cell (𝕜 := 𝕜) r ((invTowerSeq T k).stepConv r_star c hr_star (T.state k).block.hd hc') u :=
            J_cell_reindex _ _ _ _ (fun _ => rfl)
        _ = J_cell (𝕜 := 𝕜) r (invTowerSeq T k) w :=
            J_cell_stepConv_V (p := r) (invTowerSeq T k) hr_star (T.state k).block.hd hc' w u (fun _ _ => rfl)
        _ = J_cell (𝕜 := 𝕜) r (invTowerSeq T m) v := hw

private theorem invTowerSeq_range_dense (T : InvSubTower p 𝕜 α) (r : ℝ) [Fact (1 < r)]
    (x : LpSpace r 𝕜) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : PiLp (ENNReal.ofReal r) (fun _ : Fin (T.state n).block.d => 𝕜),
      ‖x - J_cell (𝕜 := 𝕜) r (invTowerSeq T n) v‖ ≤ δ := by
  let M : Submodule 𝕜 (LpSpace r 𝕜) :=
    { carrier := {y | ∃ N, ∃ v : PiLp (ENNReal.ofReal r) (fun _ : Fin (T.state N).block.d => 𝕜),
        y = J_cell (𝕜 := 𝕜) r (invTowerSeq T N) v}
      zero_mem' := ⟨0, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨N₁, v₁, rfl⟩ ⟨N₂, v₂, rfl⟩
        obtain ⟨w₁, hw₁⟩ := invTowerSeq_J_cell_mono T r (le_max_left N₁ N₂) v₁
        obtain ⟨w₂, hw₂⟩ := invTowerSeq_J_cell_mono T r (le_max_right N₁ N₂) v₂
        exact ⟨max N₁ N₂, w₁ + w₂, by rw [map_add, hw₁, hw₂]⟩
      smul_mem' := by
        rintro a _ ⟨N, v, rfl⟩
        exact ⟨N, a • v, by rw [map_smul]⟩ }
  have hdyad : ∀ row m k (hk : k < 2 ^ m),
      indicatorConstLp (ENNReal.ofReal r) (dyadicCell row m k hk).measurableSet
        (dyadicCell row m k hk).measure_ne_top (1 : 𝕜) ∈ M := by
    intro row m k hk
    obtain ⟨n, t, ht⟩ := invTowerSeq_covered_all T row m k hk
    refine indicator_dyadicCell_mem_of_covered r M row t m k hk fun j hj1 hj2 => ?_
    obtain ⟨i, hi⟩ := ht j hj1 hj2
    rw [indicatorConstLp_cell_eq_smul_cellInd]
    refine M.smul_mem _ ⟨n, WithLp.toLp (ENNReal.ofReal r) (Pi.single (M := fun _ => 𝕜) i (1 : 𝕜)), ?_⟩
    rw [← hi]
    change cellInd (𝕜 := 𝕜) r ((invTowerSeq T n).cell i) =
      ∑ i' : Fin (T.state n).block.d,
        Pi.single (M := fun _ => 𝕜) i (1 : 𝕜) i' • cellInd (𝕜 := 𝕜) r ((invTowerSeq T n).cell i')
    rw [Finset.sum_eq_single i]
    · simp
    · intro j' _ hji'; simp [Pi.single_eq_of_ne hji']
    · intro h; exact (h (Finset.mem_univ _)).elim
  have htop := topologicalClosure_eq_top_of_dyadic r M hdyad
  have hxcl : x ∈ closure (M : Set (LpSpace r 𝕜)) := by
    change x ∈ M.topologicalClosure; rw [htop]; trivial
  obtain ⟨y, ⟨N, v, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hxcl δ hδ
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨w, hw⟩ := invTowerSeq_J_cell_mono T r hn v
  exact ⟨w, by rw [hw, ← dist_eq_norm]; exact hdist.le⟩
theorem stepSep_R_cell_J_cell {d r_star P : ℕ} (F : CellFamily (Fin d))
    (hr_star : r_star = 2 * d) (hd : 1 ≤ d) (hP : d < P)
    (hpq : p.HolderConjugate q)
    (u : PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin P => 𝕜)) :
    R_cell (𝕜 := 𝕜) p q hpq F (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u) =
      WithLp.toLp (ENNReal.ofReal p) fun i : Fin d =>
        ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : 𝕜) *
          (u.ofLp (⟨0, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩) +
           u.ofLp (⟨d, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩)) := by
  ext i
  change cellAvg p q hpq (F.cell i) (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u) = _
  rw [← cellAvg_bisect p q hpq (F.cell i)]
  change ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : 𝕜) *
    (cellAvg p q hpq (F.cell i).left (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u) +
     cellAvg p q hpq (F.cell i).right (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u)) = _
  have hL : cellAvg p q hpq (F.cell i).left (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u) =
      u.ofLp (⟨0, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩) := by
    have hcell : (F.stepSep r_star P hr_star hd hP).cell (⟨0, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩) =
        (F.cell i).left := by simp [CellFamily.stepSep, i.isLt]
    rw [← hcell]
    exact congrArg (fun z => z.ofLp (⟨0, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩))
      (R_cell_J_cell p q hpq (F.stepSep r_star P hr_star hd hP) u)
  have hR : cellAvg p q hpq (F.cell i).right (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP) u) =
      u.ofLp (⟨d, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩) := by
    have hd_ne : d ≠ 0 := by omega
    have hcell : (F.stepSep r_star P hr_star hd hP).cell (⟨d, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩) =
        (F.cell i).right := by simp [CellFamily.stepSep, i.isLt, hd_ne]
    rw [← hcell]
    exact congrArg (fun z => z.ofLp (⟨d, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩))
      (R_cell_J_cell p q hpq (F.stepSep r_star P hr_star hd hP) u)
  rw [hL, hR]

theorem stepConv_R_cell_J_cell {d r_star c : ℕ} (F : CellFamily (Fin d))
    (hr_star : 1 ≤ r_star) (hd : 1 ≤ d) (hc : d < c)
    (hpq : p.HolderConjugate q)
    (u : PiLp (ENNReal.ofReal p) (fun _ : Fin r_star × Fin c => 𝕜)) :
    R_cell (𝕜 := 𝕜) p q hpq F (J_cell (𝕜 := 𝕜) p (F.stepConv r_star c hr_star hd hc) u) =
      WithLp.toLp (ENNReal.ofReal p) fun i : Fin d =>
        u.ofLp (⟨0, hr_star⟩, ⟨i.val, lt_trans i.isLt hc⟩) := by
  ext i
  change cellAvg p q hpq (F.cell i) (J_cell (𝕜 := 𝕜) p (F.stepConv r_star c hr_star hd hc) u) = _
  have hcell : (F.stepConv r_star c hr_star hd hc).cell (⟨0, hr_star⟩, ⟨i.val, lt_trans i.isLt hc⟩) =
      F.cell i := by simp [CellFamily.stepConv, i.isLt]
  rw [← hcell]
  exact congrArg (fun z => z.ofLp (⟨0, hr_star⟩, ⟨i.val, lt_trans i.isLt hc⟩))
    (R_cell_J_cell p q hpq (F.stepConv r_star c hr_star hd hc) u)

theorem stepSep_proj_comp {d r_star P : ℕ} (F : CellFamily (Fin d))
    (hr_star : r_star = 2 * d) (hd : 1 ≤ d) (hP : d < P)
    (hpq : p.HolderConjugate q) (x : LpSpace p 𝕜) :
    R_cell (𝕜 := 𝕜) p q hpq F (J_cell (𝕜 := 𝕜) p (F.stepSep r_star P hr_star hd hP)
      (R_cell (𝕜 := 𝕜) p q hpq (F.stepSep r_star P hr_star hd hP) x)) = R_cell (𝕜 := 𝕜) p q hpq F x := by
  rw [stepSep_R_cell_J_cell F hr_star hd hP hpq]
  ext i
  change ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : 𝕜) *
    (cellAvg p q hpq ((F.stepSep r_star P hr_star hd hP).cell (⟨0, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩)) x +
     cellAvg p q hpq ((F.stepSep r_star P hr_star hd hP).cell (⟨d, by omega⟩, ⟨i.val, lt_trans i.isLt hP⟩)) x) =
    cellAvg p q hpq (F.cell i) x
  have hd_ne : d ≠ 0 := by omega
  simp only [CellFamily.stepSep, i.isLt, hd_ne, and_self, false_and, ↓reduceDIte]
  exact DFunLike.congr_fun (cellAvg_bisect p q hpq (F.cell i)) x

theorem stepConv_proj_comp {d r_star c : ℕ} (F : CellFamily (Fin d))
    (hr_star : 1 ≤ r_star) (hd : 1 ≤ d) (hc : d < c)
    (hpq : p.HolderConjugate q) (x : LpSpace p 𝕜) :
    R_cell (𝕜 := 𝕜) p q hpq F (J_cell (𝕜 := 𝕜) p (F.stepConv r_star c hr_star hd hc)
      (R_cell (𝕜 := 𝕜) p q hpq (F.stepConv r_star c hr_star hd hc) x)) = R_cell (𝕜 := 𝕜) p q hpq F x := by
  rw [stepConv_R_cell_J_cell F hr_star hd hc hpq]
  ext i
  change cellAvg p q hpq ((F.stepConv r_star c hr_star hd hc).cell (⟨0, hr_star⟩, ⟨i.val, lt_trans i.isLt hc⟩)) x =
    cellAvg p q hpq (F.cell i) x
  simp [CellFamily.stepConv, i.isLt]

/-- Symmetry of the cell-averaging projection between `L^p` and `L^q` for any `CellFamily ι`. -/
theorem integral_mul_cell_proj (hpq : p.HolderConjugate q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : CellFamily ι) (g : LpSpace q 𝕜) (f : LpSpace p 𝕜) :
    haveI : Fact (1 < q) := ⟨hpq.symm.lt⟩
    ∫ ω, g ω * (J_cell (𝕜 := 𝕜) p F (R_cell (𝕜 := 𝕜) p q hpq F f)) ω ∂μΩ =
      ∫ ω, (J_cell (𝕜 := 𝕜) q F (R_cell (𝕜 := 𝕜) q p hpq.symm F g)) ω * f ω ∂μΩ := by
  haveI : Fact (1 < q) := ⟨hpq.symm.lt⟩
  change ∫ ω, g ω * (∑ i : ι, cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p 𝕜) ω ∂μΩ =
    ∫ ω, (∑ i : ι, cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q 𝕜) ω * f ω ∂μΩ
  have hsum_p : (fun ω => (∑ i : ι, cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p 𝕜) ω) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p 𝕜) ω := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal p) μΩ] with ω hω; simpa using hω
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (cellAvg p q hpq (F.cell a) f • cellInd (𝕜 := 𝕜) p (F.cell a))
        (∑ i ∈ s, cellAvg p q hpq (F.cell i) f • cellInd (𝕜 := 𝕜) p (F.cell i)), ih] with ω hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  have hsum_q : (fun ω => (∑ i : ι, cellAvg q p hpq.symm (F.cell i) g • cellInd (𝕜 := 𝕜) q (F.cell i) : LpSpace q 𝕜) ω) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (cellAvg q p hpq.symm (F.cell i) g • cellInd (𝕜 := 𝕜) q (F.cell i) : LpSpace q 𝕜) ω := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => filter_upwards [Lp.coeFn_zero 𝕜 (ENNReal.ofReal q) μΩ] with ω hω; simpa using hω
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (cellAvg q p hpq.symm (F.cell a) g • cellInd (𝕜 := 𝕜) q (F.cell a))
        (∑ i ∈ s, cellAvg q p hpq.symm (F.cell i) g • cellInd (𝕜 := 𝕜) q (F.cell i)), ih] with ω hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
  have hlhs_ae : (fun ω => g ω * (∑ i : ι, cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p 𝕜) ω) =ᵐ[μΩ]
      fun ω => ∑ i : ι, g ω * (cellAvg p q hpq (F.cell i) f • cellInd p (F.cell i) : LpSpace p 𝕜) ω := by
    filter_upwards [hsum_p] with ω hω; rw [hω, Finset.mul_sum]
  have hrhs_ae : (fun ω => (∑ i : ι, cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q 𝕜) ω * f ω) =ᵐ[μΩ]
      fun ω => ∑ i : ι, (cellAvg q p hpq.symm (F.cell i) g • cellInd q (F.cell i) : LpSpace q 𝕜) ω * f ω := by
    filter_upwards [hsum_q] with ω hω; rw [hω, Finset.sum_mul]
  have hint_mul : ∀ (u : LpSpace q 𝕜) (v : LpSpace p 𝕜), Integrable (fun ω => u ω * v ω) μΩ :=
    fun u v => by
      have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
          hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
      haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
        ⟨by rw [h1, inv_one]⟩
      exact memLp_one_iff_integrable.mp ((Lp.memLp u).mul' (Lp.memLp v))
  rw [integral_congr_ae hlhs_ae, integral_congr_ae hrhs_ae,
    integral_finset_sum _ fun i _ => hint_mul g _,
    integral_finset_sum _ fun i _ => hint_mul _ f]
  refine Finset.sum_congr rfl fun i _ => ?_
  set c := F.cell i
  have hexp : c.len ^ (-1 / q) * c.len ^ (-1 / p) = c.len⁻¹ := by
    rw [← Real.rpow_add c.len_pos, ← Real.rpow_neg_one]
    congr 1
    have := hpq.inv_add_inv_eq_one
    simp only [neg_div, one_div] at this ⊢; linarith
  have hL : ∫ ω, g ω * (cellAvg p q hpq c f • cellInd p c : LpSpace p 𝕜) ω ∂μΩ =
      (((c.len⁻¹ : ℝ) : 𝕜)) * (∫ ω in c.set, g ω ∂μΩ) * (∫ ω in c.set, f ω ∂μΩ) := by
    have hae : (fun ω => g ω * (cellAvg p q hpq c f • cellInd p c : LpSpace p 𝕜) ω) =ᵐ[μΩ]
        c.set.indicator (fun ω => g ω * ((((c.len⁻¹ : ℝ) : 𝕜)) * ∫ ω' in c.set, f ω' ∂μΩ)) := by
      filter_upwards [Lp.coeFn_smul (cellAvg p q hpq c f) (cellInd (𝕜 := 𝕜) p c),
        indicatorConstLp_coeFn (p := ENNReal.ofReal p) (hs := c.measurableSet)
          (hμs := c.measure_ne_top) (c := (((c.len ^ (-1 / p) : ℝ) : 𝕜)))] with ω h1 h2
      rw [h1, Pi.smul_apply, cellInd, h2, smul_eq_mul]
      by_cases hω : ω ∈ c.set
      · simp only [Set.indicator_of_mem hω]
        change g ω * ((((c.len ^ (-1 / q) : ℝ) : 𝕜)) * (∫ ω' in c.set, f ω' ∂μΩ) *
          (((c.len ^ (-1 / p) : ℝ) : 𝕜))) = _
        rw [mul_right_comm _ (∫ ω' in c.set, f ω' ∂μΩ), ← RCLike.ofReal_mul, hexp]
      · simp [hω]
    rw [integral_congr_ae hae, integral_indicator c.measurableSet, integral_mul_const]; ring
  have hR : ∫ ω, (cellAvg q p hpq.symm c g • cellInd q c : LpSpace q 𝕜) ω * f ω ∂μΩ =
      (((c.len⁻¹ : ℝ) : 𝕜)) * (∫ ω in c.set, g ω ∂μΩ) * (∫ ω in c.set, f ω ∂μΩ) := by
    have hae : (fun ω => (cellAvg q p hpq.symm c g • cellInd q c : LpSpace q 𝕜) ω * f ω) =ᵐ[μΩ]
        c.set.indicator (fun ω => ((((c.len⁻¹ : ℝ) : 𝕜)) * ∫ ω' in c.set, g ω' ∂μΩ) * f ω) := by
      filter_upwards [Lp.coeFn_smul (cellAvg q p hpq.symm c g) (cellInd (𝕜 := 𝕜) q c),
        indicatorConstLp_coeFn (p := ENNReal.ofReal q) (hs := c.measurableSet)
          (hμs := c.measure_ne_top) (c := (((c.len ^ (-1 / q) : ℝ) : 𝕜)))] with ω h1 h2
      rw [h1, Pi.smul_apply, cellInd, h2, smul_eq_mul]
      by_cases hω : ω ∈ c.set
      · simp only [Set.indicator_of_mem hω]
        change ((((c.len ^ (-1 / p) : ℝ) : 𝕜)) * (∫ ω' in c.set, g ω' ∂μΩ) *
          (((c.len ^ (-1 / q) : ℝ) : 𝕜))) * f ω = _
        rw [mul_right_comm _ (∫ ω' in c.set, g ω' ∂μΩ), ← RCLike.ofReal_mul,
          mul_comm (c.len ^ (-1 / p)), hexp]
      · simp [hω]
    rw [integral_congr_ae hae, integral_indicator c.measurableSet, integral_const_mul]
  rw [hL, hR]

/-- Reflexivity of `LpSpace p 𝕜` (`1 < p < ∞`) deduced in 8 lines from `exists_lp_dual_rep`. -/
theorem lpSpace_reflexive (hpq : p.HolderConjugate q)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 (LpSpace p 𝕜))) :
    ∃ x : LpSpace p 𝕜, ∀ ζ : StrongDual 𝕜 (LpSpace p 𝕜), Φ ζ = ζ x := by
  haveI : Fact (1 < q) := ⟨hpq.symm.lt⟩
  let P_q : LpSpace q 𝕜 →L[𝕜] StrongDual 𝕜 (LpSpace p 𝕜) :=
    let L : LpSpace q 𝕜 →ₗ[𝕜] StrongDual 𝕜 (LpSpace p 𝕜) :=
      { toFun := fun g => lpPairing p q hpq (Lp.memLp g)
        map_add' := fun g₁ g₂ => by
          ext f; simp only [ContinuousLinearMap.add_apply]
          change ∫ ω, (g₁ + g₂ : LpSpace q 𝕜) ω * f ω ∂μΩ =
            ∫ ω, g₁ ω * f ω ∂μΩ + ∫ ω, g₂ ω * f ω ∂μΩ
          have hint : ∀ u : LpSpace q 𝕜, Integrable (fun ω => u ω * f ω) μΩ := fun u => by
            have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
              rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
                ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
                hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
            haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
              ⟨by rw [h1, inv_one]⟩
            exact memLp_one_iff_integrable.mp ((Lp.memLp u).mul' (Lp.memLp f))
          rw [← integral_add (hint g₁) (hint g₂)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add g₁ g₂] with ω hω
          rw [hω, Pi.add_apply, add_mul]
        map_smul' := fun a g => by
          ext f; simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          change ∫ ω, (a • g : LpSpace q 𝕜) ω * f ω ∂μΩ = a * ∫ ω, g ω * f ω ∂μΩ
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul a g] with ω hω
          rw [hω, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    L.mkContinuous 1 fun g => by
      rw [one_mul, Lp.norm_def]
      change ‖lpPairing p q hpq (Lp.memLp g)‖ ≤ (eLpNorm (g : Ω → 𝕜) (ENNReal.ofReal q) μΩ).toReal
      refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f => ?_
      change ‖∫ ω, g ω * f ω ∂μΩ‖ ≤ (eLpNorm (g : Ω → 𝕜) (ENNReal.ofReal q) μΩ).toReal * ‖f‖
      have h1 : ‖∫ ω, g ω * f ω ∂μΩ‖ ≤ ∫ ω, ‖g ω‖ * ‖f ω‖ ∂μΩ := by
        simpa [norm_mul] using norm_integral_le_integral_norm (fun ω => g ω * f ω)
      have h2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
        (ae_of_all _ fun ω => norm_nonneg (g ω))
        (ae_of_all _ fun ω => norm_nonneg (f ω)) (Lp.memLp g).norm (Lp.memLp f).norm
      have hg_n : (∫ ω, ‖g ω‖ ^ q ∂μΩ) ^ (1 / q) = (eLpNorm (g : Ω → 𝕜) (ENNReal.ofReal q) μΩ).toReal := by
        rw [integral_norm_rpow_eq q g, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one, Lp.norm_def]
      have hf_n : (∫ ω, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) = ‖f‖ := by
        rw [integral_norm_rpow_eq p f, ← Real.rpow_mul (norm_nonneg _),
          mul_one_div_cancel hpq.pos.ne', Real.rpow_one]
      rw [hg_n, hf_n] at h2
      exact h1.trans h2
  obtain ⟨x, hx⟩ := exists_lp_dual_rep q p hpq.symm (Φ.comp P_q)
  refine ⟨x, fun ζ => ?_⟩
  obtain ⟨g, hg⟩ := exists_lp_dual_rep p q hpq ζ
  have hζ_eq : ζ = P_q g := by ext f; exact hg f
  rw [hζ_eq]
  change (Φ.comp P_q) g = (P_q g) x
  rw [hx g]
  change ∫ ω, x ω * g ω ∂μΩ = ∫ ω, g ω * x ω ∂μΩ
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω => mul_comm _ _)

/-- **Tower embedding into `LpSpace p 𝕜`**: constructs compatible isometric embeddings
`J_n : K_n →ₗᵢ[𝕜] LpSpace p 𝕜` and norm-1 retractions `R_n : LpSpace p 𝕜 →L[𝕜] K_n` via
`StepCoord`-driven dyadic cell bisection (bisecting on separation steps `n % 3 = 0, 1`,
preserving unbisected on conversion steps `n % 3 = 2`, and allocating fresh contiguous rows
at every step). -/
theorem exists_embed (T : InvSubTower p 𝕜 α) (hpq : p.HolderConjugate q) :
    ∃ (J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] LpSpace p 𝕜)
      (R : ∀ n, LpSpace p 𝕜 →L[𝕜] (T.state n).block.K),
      IsEmbed T J R := by
  haveI : Fact (1 < q) := ⟨hpq.symm.lt⟩
  have hq_eq : q = Real.conjExponent p := by
    have h1 := hpq.inv_add_inv_eq_one
    have h2 := (Real.HolderConjugate.conjExponent hp.out).inv_add_inv_eq_one
    exact inv_injective (by linarith)
  let Fseq : ∀ n, CellFamily (Fin (T.state n).block.d) := invTowerSeq T
  let J : ∀ n, (T.state n).block.K →ₗᵢ[𝕜] LpSpace p 𝕜 := fun n =>
    (J_cell (𝕜 := 𝕜) p (Fseq n)).comp (T.state n).block.e_coord.toLinearIsometry
  let R : ∀ n, LpSpace p 𝕜 →L[𝕜] (T.state n).block.K := fun n =>
    (T.state n).block.e_coord.symm.toContinuousLinearMap.comp (R_cell (𝕜 := 𝕜) p q hpq (Fseq n))
  have hcomp_eq : ∀ n v, J (n + 1) ((T.step n).V v) = J n v := fun n v => by
    change J_cell (𝕜 := 𝕜) p (stepCellOf (T.step n).coord (Fseq n))
      ((T.state (n + 1)).block.e_coord ((T.step n).V v)) =
      J_cell (𝕜 := 𝕜) p (Fseq n) ((T.state n).block.e_coord v)
    cases hc : (T.step n).coord with
    | sep r_star P hr_star hP equiv hd_eq e_coord_eq V_eq _ =>
      calc J_cell (𝕜 := 𝕜) p (((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP).reindex
              (finEquivProd hd_eq)) ((T.state (n + 1)).block.e_coord ((T.step n).V v))
          = J_cell (𝕜 := 𝕜) p ((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP)
              (equiv ((T.step n).V v)) :=
            J_cell_reindex _ _ _ _ (fun k => e_coord_eq ((T.step n).V v) k)
        _ = J_cell (𝕜 := 𝕜) p (Fseq n) ((T.state n).block.e_coord v) :=
            J_cell_stepSep_V (Fseq n) hr_star (T.state n).block.hd hP
              ((T.state n).block.e_coord v) (equiv ((T.step n).V v)) (V_eq v)
    | conv r_star c hr_star hc' equiv hd_eq e_coord_eq V_eq _ =>
      calc J_cell (𝕜 := 𝕜) p (((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc').reindex
              (finEquivProd hd_eq)) ((T.state (n + 1)).block.e_coord ((T.step n).V v))
          = J_cell (𝕜 := 𝕜) p ((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc')
              (equiv ((T.step n).V v)) :=
            J_cell_reindex _ _ _ _ (fun k => e_coord_eq ((T.step n).V v) k)
        _ = J_cell (𝕜 := 𝕜) p (Fseq n) ((T.state n).block.e_coord v) :=
            J_cell_stepConv_V (Fseq n) hr_star (T.state n).block.hd hc'
              ((T.state n).block.e_coord v) (equiv ((T.step n).V v)) (V_eq v)
  have hproj_comp : ∀ n x, R n (J (n + 1) (R (n + 1) x)) = R n x := fun n x => by
    change (T.state n).block.e_coord.symm
        (R_cell (𝕜 := 𝕜) p q hpq (Fseq n)
          (J_cell (𝕜 := 𝕜) p (stepCellOf (T.step n).coord (Fseq n))
            ((T.state (n + 1)).block.e_coord
              ((T.state (n + 1)).block.e_coord.symm
                (R_cell (𝕜 := 𝕜) p q hpq (stepCellOf (T.step n).coord (Fseq n)) x))))) =
      (T.state n).block.e_coord.symm (R_cell (𝕜 := 𝕜) p q hpq (Fseq n) x)
    rw [LinearIsometryEquiv.apply_symm_apply]
    congr 1
    cases (T.step n).coord with
    | sep r_star P hr_star hP _ hd_eq _ _ _ =>
      have hJeq : J_cell (𝕜 := 𝕜) p (((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP).reindex
              (finEquivProd hd_eq))
            (R_cell (𝕜 := 𝕜) p q hpq (((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP).reindex
              (finEquivProd hd_eq)) x) =
          J_cell (𝕜 := 𝕜) p ((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP)
            (R_cell (𝕜 := 𝕜) p q hpq ((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP) x) :=
        J_cell_reindex _ _ _ _ (fun _ => rfl)
      exact (congrArg (R_cell (𝕜 := 𝕜) p q hpq (Fseq n)) hJeq).trans
        (stepSep_proj_comp (Fseq n) hr_star (T.state n).block.hd hP hpq x)
    | conv r_star c hr_star hc' _ hd_eq _ _ _ =>
      have hJeq : J_cell (𝕜 := 𝕜) p (((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc').reindex
              (finEquivProd hd_eq))
            (R_cell (𝕜 := 𝕜) p q hpq (((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc').reindex
              (finEquivProd hd_eq)) x) =
          J_cell (𝕜 := 𝕜) p ((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc')
            (R_cell (𝕜 := 𝕜) p q hpq ((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc') x) :=
        J_cell_reindex _ _ _ _ (fun _ => rfl)
      exact (congrArg (R_cell (𝕜 := 𝕜) p q hpq (Fseq n)) hJeq).trans
        (stepConv_proj_comp (Fseq n) hr_star (T.state n).block.hd hc' hpq x)
  have hcomp_dual : ∀ n β u, β (R n (J (n + 1) u)) = (T.step n).V_dual β u := fun n β u => by
    change β ((T.state n).block.e_coord.symm
      (R_cell (𝕜 := 𝕜) p q hpq (Fseq n)
        (J_cell (𝕜 := 𝕜) p (stepCellOf (T.step n).coord (Fseq n)) ((T.state (n + 1)).block.e_coord u)))) =
      (T.step n).V_dual β u
    cases (T.step n).coord with
    | sep r_star P hr_star hP equiv hd_eq e_coord_eq _ Vdual_eq =>
      dsimp only [stepCellOf]
      have hJeq : J_cell (𝕜 := 𝕜) p (((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP).reindex
              (finEquivProd hd_eq)) ((T.state (n + 1)).block.e_coord u) =
          J_cell (𝕜 := 𝕜) p ((Fseq n).stepSep r_star P hr_star (T.state n).block.hd hP) (equiv u) :=
        J_cell_reindex _ _ _ _ (fun k => e_coord_eq u k)
      rw [hJeq, stepSep_R_cell_J_cell _ _ _ _ hpq]
      have hvec :
          WithLp.toLp (ENNReal.ofReal p) (fun i : Fin (T.state n).block.d =>
            ((((2 : ℝ) ^ (1 / q))⁻¹ : ℝ) : 𝕜) *
              ((equiv u).ofLp (⟨0, by have := (T.state n).block.hd; omega⟩, ⟨i.val, lt_trans i.isLt hP⟩) +
               (equiv u).ofLp (⟨(T.state n).block.d, by have := (T.state n).block.hd; omega⟩, ⟨i.val, lt_trans i.isLt hP⟩))) =
          ((((2 : ℝ) ^ (1 / Real.conjExponent p))⁻¹ : ℝ) : 𝕜) •
            (WithLp.toLp (ENNReal.ofReal p) (fun i : Fin (T.state n).block.d =>
                (equiv u).ofLp (⟨0, by have := (T.state n).block.hd; omega⟩, ⟨i.val, lt_trans i.isLt hP⟩)) +
             WithLp.toLp (ENNReal.ofReal p) (fun i : Fin (T.state n).block.d =>
                (equiv u).ofLp (⟨(T.state n).block.d, by have := (T.state n).block.hd; omega⟩, ⟨i.val, lt_trans i.isLt hP⟩))) := by
        ext i; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hq_eq]
      rw [hvec, Vdual_eq, map_smul, map_add, map_smul, map_add, smul_eq_mul]
    | conv r_star c hr_star hc' equiv hd_eq e_coord_eq _ Vdual_eq =>
      dsimp only [stepCellOf]
      have hJeq : J_cell (𝕜 := 𝕜) p (((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc').reindex
              (finEquivProd hd_eq)) ((T.state (n + 1)).block.e_coord u) =
          J_cell (𝕜 := 𝕜) p ((Fseq n).stepConv r_star c hr_star (T.state n).block.hd hc') (equiv u) :=
        J_cell_reindex _ _ _ _ (fun k => e_coord_eq u k)
      rw [hJeq, stepConv_R_cell_J_cell _ _ _ _ hpq, Vdual_eq]
  refine ⟨J, R, ?_⟩
  exact
    { comp := hcomp_eq
      retract := fun n v => by
        change (T.state n).block.e_coord.symm
          (R_cell (𝕜 := 𝕜) p q hpq (Fseq n) (J_cell (𝕜 := 𝕜) p (Fseq n) ((T.state n).block.e_coord v))) = v
        rw [R_cell_J_cell, LinearIsometryEquiv.symm_apply_apply]
      norm_R := fun n => by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
        rw [one_mul]
        change ‖(T.state n).block.e_coord.symm (R_cell (𝕜 := 𝕜) p q hpq (Fseq n) x)‖ ≤ ‖x‖
        rw [LinearIsometryEquiv.norm_map]
        simpa using (R_cell (𝕜 := 𝕜) p q hpq (Fseq n)).le_of_opNorm_le (norm_R_cell_le_one p q hpq _) x
      proj_comp := hproj_comp
      comp_dual := hcomp_dual
      dense := fun x δ hδ => by
        obtain ⟨N, hN⟩ := invTowerSeq_range_dense T p x hδ
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨v, hv⟩ := hN n hn
        refine ⟨(T.state n).block.e_coord.symm v, ?_⟩
        simpa [J] using hv
      dense_dual := fun ζ => by
        obtain ⟨g, hg⟩ := exists_lp_dual_rep p q hpq ζ
        let Pq : ∀ n, LpSpace q 𝕜 →L[𝕜] LpSpace q 𝕜 :=
          fun n => proj (J_cell (𝕜 := 𝕜) q (Fseq n)) (R_cell (𝕜 := 𝕜) q p hpq.symm (Fseq n))
        have hint_mul : ∀ (u : LpSpace q 𝕜) (f : LpSpace p 𝕜), Integrable (fun ω => u ω * f ω) μΩ :=
          fun u f => by
            have h1 : (ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹ = 1 := by
              rw [← ENNReal.ofReal_inv_of_pos hpq.symm.pos, ← ENNReal.ofReal_inv_of_pos hpq.pos,
                ← ENNReal.ofReal_add (inv_nonneg.mpr hpq.symm.pos.le) (inv_nonneg.mpr hpq.pos.le),
                hpq.symm.inv_add_inv_eq_one, ENNReal.ofReal_one]
            haveI : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
              ⟨by rw [h1, inv_one]⟩
            exact memLp_one_iff_integrable.mp ((Lp.memLp u).mul' (Lp.memLp f))
        have hbound : ∀ n, ‖ζ - ζ.comp ((J n).toContinuousLinearMap ∘L R n)‖ ≤ ‖g - Pq n g‖ := by
          intro n
          have heq : ζ - ζ.comp ((J n).toContinuousLinearMap ∘L R n) =
              lpPairing p q hpq (Lp.memLp (g - Pq n g)) := by
            ext f
            change ζ f - ζ (J n (R n f)) = ∫ ω, (g - Pq n g : LpSpace q 𝕜) ω * f ω ∂μΩ
            rw [hg f, hg (J n (R n f))]
            have hJR : J n (R n f) = J_cell (𝕜 := 𝕜) p (Fseq n) (R_cell (𝕜 := 𝕜) p q hpq (Fseq n) f) := by
              change J_cell (𝕜 := 𝕜) p (Fseq n)
                ((T.state n).block.e_coord
                  ((T.state n).block.e_coord.symm (R_cell (𝕜 := 𝕜) p q hpq (Fseq n) f))) = _
              rw [LinearIsometryEquiv.apply_symm_apply]
            rw [hJR, integral_mul_cell_proj hpq (Fseq n) g f]
            change ∫ ω, g ω * f ω ∂μΩ - ∫ ω, (Pq n g) ω * f ω ∂μΩ = _
            rw [← integral_sub (hint_mul g f) (hint_mul (Pq n g) f)]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub g (Pq n g)] with ω hω
            rw [hω, Pi.sub_apply, sub_mul]
          rw [heq]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
          change ‖∫ ω, (g - Pq n g : LpSpace q 𝕜) ω * f ω ∂μΩ‖ ≤ ‖g - Pq n g‖ * ‖f‖
          have h1 : ‖∫ ω, (g - Pq n g : LpSpace q 𝕜) ω * f ω ∂μΩ‖ ≤
              ∫ ω, ‖(g - Pq n g : LpSpace q 𝕜) ω‖ * ‖f ω‖ ∂μΩ := by
            simpa [norm_mul] using norm_integral_le_integral_norm
              (fun ω => (g - Pq n g : LpSpace q 𝕜) ω * f ω)
          have h2 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq.symm
            (ae_of_all _ fun ω => norm_nonneg ((g - Pq n g : LpSpace q 𝕜) ω))
            (ae_of_all _ fun ω => norm_nonneg (f ω)) (Lp.memLp (g - Pq n g)).norm (Lp.memLp f).norm
          have hgn : (∫ ω, ‖(g - Pq n g : LpSpace q 𝕜) ω‖ ^ q ∂μΩ) ^ (1 / q) = ‖g - Pq n g‖ := by
            rw [integral_norm_rpow_eq q (g - Pq n g), ← Real.rpow_mul (norm_nonneg _),
              mul_one_div_cancel hpq.symm.pos.ne', Real.rpow_one]
          have hfn : (∫ ω, ‖f ω‖ ^ p ∂μΩ) ^ (1 / p) = ‖f‖ := by
            rw [integral_norm_rpow_eq p f, ← Real.rpow_mul (norm_nonneg _),
              mul_one_div_cancel hpq.pos.ne', Real.rpow_one]
          rw [hgn, hfn] at h2
          exact h1.trans h2
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := invTowerSeq_range_dense T q g (by linarith : 0 < ε / 4)
        refine ⟨N, fun n hn => ?_⟩
        obtain ⟨w, hw⟩ := hN n hn
        have hdist_q : ‖g - Pq n g‖ ≤ ε / 2 := by
          have hsub : ‖g - Pq n g‖ ≤ 2 * ‖g - J_cell (𝕜 := 𝕜) q (Fseq n) w‖ :=
            norm_sub_proj_le (J_cell (𝕜 := 𝕜) q (Fseq n)) (R_cell (𝕜 := 𝕜) q p hpq.symm (Fseq n))
              (R_cell_J_cell q p hpq.symm (Fseq n)) (norm_R_cell_le_one q p hpq.symm (Fseq n)) g w
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
        exact (hbound n).trans_lt (hdist_q.trans_lt (half_lt_self hε)) }

end TowerEmbed

end InvariantSubset
