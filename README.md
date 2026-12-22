# Invariant Subset Problem on Reflexive $L^p(\mathbb{N} \times [0, 1), \mathbb{k})$ Spaces ($1 < p < \infty$)

A Lean 4 formalization proving that for every $1 < p < \infty$, every scalar field
$\mathbb{k} \in \{\mathbb{R}, \mathbb{C}\}$ (parameterized via `[RCLike 𝕜]`), and every
$\varepsilon > 0$, the reflexive Banach space $L^p(\mathbb{N} \times [0, 1), \mu_\Omega; \mathbb{k})$
admits a bounded linear operator $T$ with $\|T\| < 1 + \varepsilon$ such that every non-zero
vector is hypercyclic for both $T$ and its Banach-space transpose $T^*$, and consequently the
only closed non-empty invariant subsets of $T$ and $T^*$ are $\{0\}$ and the whole space.

This formalization extends the Hilbert-space construction of
Badea–Calderaro–Noor–Reis ([arXiv:2612.17942](https://arxiv.org/abs/2612.17942)) to reflexive
$L^p$ spaces over $\mathbb{R}$ and $\mathbb{C}$ by building on the $L^p$ cell-embedding
framework of Mathur–Gupta ([arXiv:2612.12033](https://arxiv.org/abs/2612.12033),
[ISP-LP](https://github.com/DaidipyaMathur/ISP-LP), `PALOMAR-2026-12-22-000064`).

## Main Theorems

Defined in `Statement.lean` (importing Mathlib only) and proved in `Solution.lean`:

* `Solution.main_Lp (𝕜 : Type) [RCLike 𝕜] (p : ℝ) [Fact (1 < p)] (ε : ℝ) : Statement.MainLp 𝕜 p ε` —
  Existence of $T$ on $L^p(\mathbb{N} \times [0, 1), \mu_\Omega; \mathbb{k})$ with $\|T\| < 1 + \varepsilon$,
  universal hypercyclicity of $T$ and `dualOp T`, and no non-trivial closed non-empty invariant
  subsets for either $T$ or `dualOp T`.
* `Solution.complex_Lp (p : ℝ) [Fact (1 < p)] (ε : ℝ) : Statement.ComplexLp p ε` —
  Specialization to $\mathbb{k} = \mathbb{C}$.
* `Solution.real_Lp (p : ℝ) [Fact (1 < p)] (ε : ℝ) : Statement.RealLp p ε` —
  Specialization to $\mathbb{k} = \mathbb{R}$.
* `Solution.LpSpace_not_finiteDimensional` — Non-vacuity check that $L^p(\mathbb{N} \times [0, 1), \mathbb{k})$
  is infinite-dimensional.
* `Solution.id_has_nontrivial_closed_invariant_subset` — Falsifiability check that the identity
  operator does have a non-trivial closed non-empty invariant subset.

## Repository Structure

* `Statement.lean` — Standalone definitions and theorem statements (Mathlib only).
* `Challenge.lean` — Standalone unproved theorem signatures for independent checking and Comparator (Mathlib only).
* `Solution.lean` — Top-level proofs connecting `InvariantSubset.Statement` to `Statement.lean`, plus non-vacuity and falsifiability proofs.
* `Audit.lean` — Axiom audit (`#print axioms`) for all five exported theorems in `Solution`.
* `comparator.json` — Comparator configuration checking `Challenge` against `Solution`.
* `InvariantSubset/` — Core formalization:
  * `PolyNorms.lean`, `Block.lean` — Polynomial $\ell^1$ norms, blocks, and polynomial tests over `[RCLike 𝕜]`.
  * `LpGrid.lean`, `StepData.lean` — Finite-dimensional $\ell^p$ row grids and unified step interface.
  * `Separation.lean`, `Conversion.lean` — Two-ended separation and simplified conversion steps.
  * `Tower.lean`, `Fibers.lean`, `TowerEmbedding.lean` — Mod-3 tower construction, fiber splitting, limit operator, and universal hypercyclicity.
  * `LpEmbedding.lean` — Dyadic cell embedding into $L^p(\mathbb{N} \times [0, 1), \mu_\Omega; \mathbb{k})$ and $L^q$ duality / reflexivity.
  * `Statement.lean` — Top-level internal theorems (`InvariantSubset_Lp`, `InvariantSubset_ComplexLp`, `InvariantSubset_RealLp`).

## Scope Notes

* The concrete space formalized is $L^p(\mathbb{N} \times [0, 1), \mu_\Omega; \mathbb{k})$ with
  $\mu_\Omega = \mathrm{count} \times (\mathrm{volume}\vert_{[0,1)})$, for $1 < p < \infty$,
  `[RCLike 𝕜]` ($\mathbb{R}$ and $\mathbb{C}$), and $\varepsilon > 0$.
* Isometric identifications with $\ell^2(\mathbb{N}, \mathbb{k})$ (at $p = 2$) or
  $L^p([0, 1], \mathbb{k})$ are outside the scope of this formalization.

## Referee Verification

Requires [elan](https://github.com/leanprover/elan). From the repository root:

```bash
# 1. Fetch prebuilt Mathlib oleans matching lake-manifest.json
lake exe cache get

# 2. Build the full proof
lake build Solution

# 3. Check axioms
lake env lean Audit.lean

# 4. Verify no sorry / admit / custom axioms in the proof files
grep -rnE '\b(sorry|admit|axiom)\b' InvariantSubset/ Statement.lean Solution.lean
```

## License

Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
