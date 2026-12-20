# BV and BD in Lean

Functions of bounded variation and of bounded deformation in Lean 4 / Mathlib (`v4.36.0`): two
libraries, `BV` and `BD`, with the geometric measure theory they need.

The library is growing. When you use it, please cite the repository at the commit you used (see
[Citation](#citation)).

`BV` is a library on functions of bounded variation and sets of finite
perimeter on open subsets of a finite-dimensional real normed space `E` (inner product space
from the De Giorgi part on), built on Mathlib's distributions `𝓓'(Ω, F)`.

Main results include `|Df|(Ω) = V(f, Ω)`, strict approximation, compactness, Lebesgue
decomposition, approximate differentiability, Poincaré and Sobolev–Poincaré inequalities,
coarea formulas, De Giorgi's structure theorem `|D1_A| = 𝓗^{n-1} ⌞ ∂*A`, Gauss–Green, Federer's
theorem, Federer–Vol'pert with the jump part of `Df`, the chain rule (composition with Lipschitz
maps, Vol'pert's formula), vector-valued functions, traces and extension on Lipschitz domains, and
slicing. No `sorry`.

`BV/Main.lean` restates the headline theorems on `ℝⁿ = EuclideanSpace ℝ (Fin n)` with Lebesgue
measure (namespace `BV.Euclidean`); readers should start with the showcase and the glossary
below.

`BD` is a library on functions of bounded deformation on open subsets of `ℝⁿ`, built on `BV`:
null sets and lower semicontinuity of `|Eu|`, the Korn–Poincaré inequality, traces on Lipschitz
graphs, the jump set (`𝓗^{n-1}(Θ_u \ J_u) = 0`, rectifiability) and the jump formula, the
decomposition `Eu = e(u) dx + E^j u + E^c u`, `SBD` and `SBD^p`, and slicing. `BD/Main.lean`
restates its headline theorems (namespace `BD.Main`).

## Showcase

`Showcase/Statements.lean` imports **only Mathlib**. In under 300 lines it defines total variation,
`BV`, perimeter, points of density `1/2`, approximate discontinuity and jump points, and for `BD`
the representation `Eu = σ μ`, from scratch, and states seven results as propositions:

- the derivative of a `BV` function is a measure, with `|Df|(Ω) = V(f, Ω)`;
- the coarea formula `V(f, Ω) = ∫ P({f > t}, Ω) dt`;
- De Giorgi–Federer: `P(E, Ω) = 𝓗^{n-1}(Ω ∩ E^{1/2})` and the Gauss–Green formula;
- Federer–Vol'pert: `S_f` is countably `(n-1)`-rectifiable, `𝓗^{n-1}`-almost all of it is jump
  points, and `|Df| = |f⁺ - f⁻| 𝓗^{n-1}` on `S_f`;
- the Besicovitch–Federer projection theorem (codimension one);
- the relative isoperimetric inequality in balls;
- for `u ∈ BD(Ω)`: `J_u ⊆ Θ_u`, `𝓗^{n-1}(Θ_u \ J_u) = 0`, `Θ_u` is countably `(n-1)`-rectifiable,
  `|Eu|` vanishes on `𝓗^{n-1}`-null sets, and `Eu = (u⁺ - u⁻) ⊙ ν_u 𝓗^{n-1}` on `Θ_u`.

`𝓗^{n-1}` is Mathlib's Euclidean Hausdorff measure `μHE[n - 1]`. `Showcase/Proofs.lean` derives
the statements from the libraries (through `Showcase/Bridge.lean`, which identifies the plain
definitions with the library's and shows `μHE[d] = (ω_d / 2^d) μH[d]`) and prints their axioms.
These are a representative selection, not a complete list of results.

For everything else, `BV/Main.lean` lists the headline theorems on `ℝⁿ`, stated with the library's
own notions. `Showcase/Glossary.lean` (with `Showcase/Glossary/*.lean`) characterizes each of these
notions in plain Mathlib terms, with uniqueness statements for chosen objects (`|Df|`, the polar
density, the Lebesgue decomposition, normals, traces). Reading order: `Showcase/Statements.lean`,
then the glossary, then `BV/Main.lean`.

## Layout

### `BV/`: functions of bounded variation

All declarations live in `namespace BV` (lemmas extending Mathlib namespaces keep their root
names).

| Directory | Contents |
|---|---|
| `BV/ForMathlib` | general functional analysis and measure theory (Hahn–Banach, signed Riesz, …) |
| `BV/GMT` | geometric measure theory without BV: isodiametric inequality, Hausdorff measure normalization and densities, rectifiability (also by Lipschitz graphs, `GraphRectifiable`, with adapted charts in `GraphChart`), approximate limits; purely unrectifiable sets and the Besicovitch–Federer projection theorem in codimension one (`GMT/BesicovitchFederer/` + `GMT/BesicovitchFederer.lean`) |
| `BV/Basic` | weak derivatives, total variation, the derivative measure `Df`, `\|Df\|(Ω) = V(f, Ω)` |
| `BV/Approx` | mollification, strict approximation |
| `BV/Space` | the Banach space `BV(Ω)`, compactness |
| `BV/Inequalities` | Poincaré, Sobolev, Sobolev–Poincaré, Lipschitz maps, approximate differentiability |
| `BV/Decomposition` | Lebesgue and polar decomposition, Cantor/jump parts, `W^{1,1}` |
| `BV/Perimeter` | finite perimeter, relative isoperimetric inequality, coarea |
| `BV/DeGiorgi` | reduced boundary, blow-up, rectifiability, structure theorem, Gauss–Green, Federer |
| `BV/Fine` | fine properties: Federer–Vol'pert and the jump part of `Df` |
| `BV/Vector` | vector-valued BV: components, `\|Du\|` (Frobenius norm), polar decomposition, jump set |
| `BV/Chain` | composition with Lipschitz functions, Vol'pert's chain rule (scalar and vector-valued) |
| `BV/SBV` | Ambrosio's closure and compactness theorems in `SBV` |
| `BV/Trace` | Lipschitz domains, traces, Gauss–Green, extension operator |
| `BV/Slicing` | one-dimensional slices (for functions whose derivative in one direction is a measure), characterization of `BV` by slices |

### `BD/`: functions of bounded deformation

A second library, `BD`, next to `BV` (namespace `BD`).

| Directory / file | Contents |
|---|---|
| `BD/Defs.lean` | definitions only: `Eu`, `\|Eu\|`, `BD(Ω)`, `BD_loc(Ω)`, mean oscillation, discontinuity and jump sets, the density set `Θ_u`, the parts of `Eu`, `SBD(Ω)`, `SBD^p(Ω)` |
| `BD/Basic` | `Eu` is determined by `u`, `C¹` fields, notions of limit (`Basic`); restriction, rigid motions, sums, cutoff (`Operations`); `\|Eu\|` vanishes on `ℋ^{n-1}`-null sets (`NullSets`) and on sets with null projections (`Projection`); Lipschitz test functions (`LipschitzTest`); `\|Eu\|` by duality, lower semicontinuity (`Semicontinuity`); two-valued fields across a Lipschitz graph (`TwoValued`) |
| `BD/KornPoincare` | Korn–Poincaré on balls: `∫_{B_t} \|u - ρ\| ≤ C t \|Eu\|(B_t)` with `ρ` rigid |
| `BD/Trace` | traces `γ^±` of `u` on the two sides of a Lipschitz graph (`Trace.lean`); one-sided limits of `u·ξ` (`Directional`), traces for `∂_t G = q m` in flat coordinates (`Flat`, `FlatLimit`, `FlatJump`), limits on one side and on half balls (`Side`) |
| `BD/Jump` | the jump set: `Θ^ε_u` (`Density`); Ambrosio–Coscia–Dal Maso 1997, Prop. 3.5, `ℋ^{n-1}(Θ_u \ J_u) = 0` (`Set`); `J_u ⊆ Θ_u` (`PositiveDensity`); the jump formula on a Lipschitz graph (`Part`) and `Eu ⌞ J_u = (u⁺ - u⁻) ⊙ ν_u 𝓗^{n-1} ⌞ J_u` (`Formula`); flatness at jump points (`Flatness`); limits of ball averages (`Averages`) |
| `BD/Decomposition.lean` | `\|Eu\| = \|e(u)\| dx + \|Eu\| ⌞ J_u + \|E^c u\|`; the Cantor part vanishes on `ℋ^{n-1}`-σ-finite sets |
| `BD/SBD` | `SBD(Ω)`, `SBD^p(Ω)`: structure, a criterion, examples |
| `BD/Slicing` | slicing: `⟨Eu ξ, ξ⟩(B) = ∫ Du^ξ_y(B^ξ_y) dy`, `\|⟨Eu ξ, ξ⟩\|(B) = ∫ \|Du^ξ_y\|(B^ξ_y) dy` (`Basic`); the absolutely continuous and jump parts of the slices, slices of `SBD` fields are `SBV` (`Fine`); characterization of `BD` by slices (`Converse`) |
| `BD/Main.lean` | the headline results of `BD` (namespace `BD.Main`), for users of the library |

### Documentation

- `docs/bv_and_bd.tex` ([PDF](docs/bv_and_bd.pdf)): overview (structure, conventions, main results
  in words; 8 pages).
- `docs/bv_and_bd_reference.tex` ([PDF](docs/bv_and_bd_reference.pdf)): reference with precise
  statements, Lean names and proof ideas.

Both compile with `pdflatex` (or `lualatex`); both need `biber` for their bibliographies (`latexmk -pdf` runs everything).

## Building

```
lake exe cache get
lake build            # BV, BD and Showcase, no sorry
```

## Authorship and license

The Lean code in this repository was written by the AI models Claude Opus 5.5 and Claude Sonnet 5.5
(Anthropic), using Claude Code, under the guidance of Sergio Conti, who chose the statements and the
proof strategies. The correctness of the proofs is checked by the Lean kernel.

Copyright (c) 2026 Sergio Conti.
The code is released under the Apache License 2.0, see [`LICENSE`](LICENSE).

## Citation

There is no accompanying paper. If you use this code, please cite the repository, pinned to the
commit you used (the library keeps evolving, so names and statements may change). Replace
`<commit>` by the commit hash, e.g. the output of `git rev-parse HEAD`, or the `rev` recorded for
this package in the `lake-manifest.json` of your project:

```bibtex
@software{Conti2026BVBD,
  author = {Conti, Sergio},
  title  = {{BV} and {BD} in {L}ean: functions of bounded variation and of bounded deformation},
  year   = {2026},
  url    = {https://github.com/sergioconti/BV-and-BD-in-Lean},
  note   = {Commit \texttt{<commit>},
            \url{https://github.com/sergioconti/BV-and-BD-in-Lean/tree/<commit>}},
}
```

Metadata for citing the code are also in [`CITATION.cff`](CITATION.cff).
