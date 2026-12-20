/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Glossary.Derivative
import Showcase.Glossary.Fine
import Showcase.Glossary.Vector
import Showcase.Glossary.Trace

/-!
# Glossary: the notions used in `BV/Main.lean`, in plain Mathlib terms

`BV/Main.lean` states the headline theorems of the library on `ℝⁿ = EuclideanSpace ℝ (Fin n)`,
using about 50 notions defined in the library. The glossary characterizes each of them by a theorem
whose statement uses only Mathlib and notions explained earlier in the glossary, so that a reader
can go from `Showcase/Statements.lean` (six results in plain Mathlib) through the glossary to
`BV/Main.lean` without opening the development files. Objects that are chosen (measures given by
the Riesz theorem, densities, normals, traces) are characterized by their defining properties
together with a uniqueness statement. The proofs are short: they cite results of the library
(characterizations and uniqueness statements proved there for a general space `E`).

Read in this order:

1. `Showcase/Glossary/Derivative.lean`: `𝓗[k]`, `variation`, `MemBV`, `perimeter`,
   `lineDerivMeasure` (`D_v f`), `derivMeasure` (`Df`), `totalVariation` (`|Df|` on `Ω`), `varPush`
   (`|Df|` on `ℝⁿ`), `polarDensity`, `polarExt` (`Df = ν |Df|`), `Opens.leb`, `derivDensity` (`∇f`),
   `derivSing` (`D^s f`), `derivDensityExt`, `approxDiscSetIn`, `derivCantor` (`D^c f`), `IsSBV`,
   `IsW11`, `BVSpace`.
2. `Showcase/Glossary/Fine.lean`: `HasDensity`, `approxDiscSet` (`S_f`), `approxDiscSetIn`,
   `IsApproxJump`, `jumpSet` (`J_f`), `apLimsup`, `apLiminf` (`f⁺`, `f⁻`), `IsCountablyRectifiable`,
   `IsPurelyUnrectifiable`, `projOrth`, `reducedBoundary` (`∂*f`), `reducedNormal`, `blowupSet`.
3. `Showcase/Glossary/Vector.lean`: `frobNorm`, `vcomp`, `MemBVVec`, `derivMeasureVec` (`Du`),
   `totalVariationVec` (`|Du|`), `varPushVec`, `polarExtVec`, `approxDiscSetVec`, `jumpSetVec`,
   `upperTrace`, `lowerTrace`, `jumpNormal` (`u⁺`, `u⁻`, `ν_u`), `vapLim` (`ũ`).
4. `Showcase/Glossary/Trace.lean`: `IsLipschitzDomain`, `traceOn`, the boundary and inner normal of
   a Lipschitz domain, `graphHeight`, `lipGraph`, `graphNormal`, `IsTransversal`, `lineSlice`.

Inside `namespace Showcase.Glossary` the plain definitions of `Showcase/Statements.lean` shadow
library names, so library notions are written with the prefix `BV.` where needed
(`BV.totalVariation`, `BV.approxDiscSet`, `BV.jumpSet`, `BV.perimeter`).
-/
