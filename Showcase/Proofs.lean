/-
Copyright (c) 2026 Sergio Conti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sergio Conti
-/
import Showcase.Proofs.DerivMeasure
import Showcase.Proofs.Coarea
import Showcase.Proofs.DeGiorgiFederer
import Showcase.Proofs.FedererVolpert
import Showcase.Proofs.BesicovitchFederer
import Showcase.Proofs.BDJumpSet

/-!
# Showcase: proofs of the statements in `Showcase/Statements.lean`

Each statement of `Showcase/Statements.lean` (plain Mathlib) is derived from the libraries `BV`
and `BD` in `Showcase/Proofs/*.lean`, through the comparison of definitions in
`Showcase/Bridge.lean`. The axioms used are printed below; they are the three standard axioms of
Lean and Mathlib.
-/

#print axioms Showcase.derivMeasureStatement
#print axioms Showcase.coareaStatement
#print axioms Showcase.deGiorgiFedererStatement
#print axioms Showcase.federerVolpertStatement
#print axioms Showcase.besicovitchFedererStatement
#print axioms Showcase.relativeIsoperimetricStatement
#print axioms Showcase.bdJumpSetStatement
