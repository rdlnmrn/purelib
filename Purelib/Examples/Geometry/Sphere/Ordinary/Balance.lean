module

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Topology.Surface.Triangulation.Octahedron
public import Purelib.Examples.Geometry.Sphere.Ordinary
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links

/-!
# Source-balance bridges linking curved sphere curvature, ordinary incidence, and seam links

Retains the curved-curvature and ordinary-incidence source-balance comparisons
against the checked seam-link fold without forcing ordinary/meridian/strip
constructions to serialize behind `Reference.Seams.Links`.
-/

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Seams.Links.Based.Star.Whole.Actual.Matched

/-- The independently constructed geometric Euler source and actual ordered curvature programmes have the same output.

Both source owners remain distinct. Their two actual negative readings
meet at the same retained quotient-frame programme head; stateful double
negation derives the positive comparison without exponentiation or a
supplied Euler/count/output equation.
-/
private def euler_meaning : NamedEquivalent output.name Seams.Links.Frame.eulerOutput.name :=
  (coherent_doubleNeg output).trans
    ((coherentNeg_respects (CoherentNamed.neg output) (CoherentNamed.neg Seams.Links.Frame.eulerOutput)
      (quotient_meaning.symm.trans Seams.Links.Frame.frame_euler)).trans
        (coherent_doubleNeg Seams.Links.Frame.eulerOutput).symm)

/-- Retain the missing signed eight-face curvature head once in the original source residual. -/
private def negativeOutput := CoherentNamed.neg output

/-- Retain the full old corrected-interior head with its original negative residual sign. -/
public def negativeInterior := CoherentNamed.neg Fold.correctedInterior

/-- The complete curvature residual keeps the actual boundary and every canonical and filled-reference term.

The middle head is the negative of the actual ordered sixteen-programme
curvature output. The final head remains the original canonical whole
minus the ordered period-reference minus corner-reference source whole;
neither the canonical nor the filled correction is set to zero.
-/
private def curvatureResidual := Sum.sumList [Seams.Links.balance.folds.1, negativeOutput, negativeInterior]

/-- The saved curvature residual retains its exact original three-head arithmetic word. -/
private theorem curvatureResidual_original : curvatureResidual =
    Sum.sumList [Seams.Links.balance.folds.1, negativeOutput, negativeInterior] := rfl

/-- The full original signed source residual adopts the actual derived curvature programme controller.

Both residual heads are retained. Only their middle source occurrence is
compared, using the independently proved quotient-frame to curvature
reading; the boundary and full corrected-interior occurrences keep their
original order and owners.
-/
private def curvature_residual_meaning : NamedEquivalent Fold.residual.name curvatureResidual.name :=
  let zero := CoherentNamed.Coherence.exact 0
  let tail := CoherentNamed.add negativeInterior zero
  let middle := Congruence.coherentAdd_respects QuotientTrace.quotientOutput negativeOutput tail tail
    quotient_meaning (NamedEquivalent.refl _)
  let compared := Congruence.coherentAdd_respects Seams.Links.balance.folds.1 Seams.Links.balance.folds.1
    (CoherentNamed.add QuotientTrace.quotientOutput tail) (CoherentNamed.add negativeOutput tail)
    (NamedEquivalent.refl _) middle
  let onFirst := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
    (Sum.sumList [Seams.Links.balance.folds.1, negativeOutput, negativeInterior]).name)
    compared Fold.residual_original.symm
  Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent Fold.residual.name head.name)
    onFirst curvatureResidual_original.symm

/-- The actual original source balance has its full curved-curvature, canonical and filled interpretation. -/
private def source_balance := Fold.source_balance.trans curvature_residual_meaning

/-- The full curvature residual retains the independently computed original source integer and same saved period.

This composes the genuine geometric SourceBalance reader with the actual
curvature programme interpretation. Its integer and period are the old
computed values; no desired output, winding or Euler relation is supplied.
-/
private def residual_reading := source_balance.symm.trans Seams.Links.reading

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Surface

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Incidence.Balance

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam (Filling)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Reference.Seams
open Reference.Seams.Links.Rows.Weights
open Links.Based.Star.Whole.Actual.Matched
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- The two retained original Euler source owners read the same independently proved incidence in the same period.

Each owner keeps its own completed source/controller tuple. The original
corner enumeration derives one reading; the original reference scan
derives the other. The exact octahedron incidence determines their common
integer without an output, exponential or desired-count premise.
-/
private def euler : NamedEquivalent Euler.output.name Links.Frame.eulerOutput.name := by
  have read := Euler.reading
  rewrite [Octahedron.euler] at read
  exact read.trans ((Multiple.intMultiple_mul canonicalFolds.1 2).trans Links.Frame.euler_reading.symm)

/-- The actual twelve-programme frame is the negative of the genuine ordinary-plus-curved-corner contribution.

The full ordinary coefficient uses the true velocity and acceleration
banks. Actual complementary-half programmes and the checked occurrence
permutation identify its curved-corner correction. Both original frame
and corner/source owners remain distinct operands; their relation is
derived through the independently constructed geometric Euler readers.
-/
private def frame : NamedEquivalent QuotientTrace.quotientOutput.name
    (CoherentNamed.neg (CoherentNamed.add Total.output Total.ordinaryWhole)).name :=
  Links.Frame.frame_euler.trans (coherentNeg_respects _ _ (euler.symm.trans Total.meaning))

/-- The same admitted eight-face curvature whole has the actual ordinary and curved-corner source interpretation. -/
public def curvature : NamedEquivalent Reference.Curved.Curvature.Surface.output.name
    (CoherentNamed.add Total.output Total.ordinaryWhole).name :=
  Euler.curvature.trans Total.meaning

/-- Retain the actual signed physical contribution from the two distinct complete source folds. -/
@[expose] public def negativeContribution := CoherentNamed.neg (CoherentNamed.add Total.output Total.ordinaryWhole)

/-- Retain the full corrected interior head without discarding any canonical or filled source occurrence. -/
@[expose] public def negativeInterior := CoherentNamed.neg Fold.correctedInterior

/-- The source residual retains boundary, the physical contributions and the full corrected interior. -/
@[expose] public def residual := Sum.sumList [Links.balance.folds.1, negativeContribution, negativeInterior]

/-- The source-residual transplant changes only its middle head through the genuine frame/source controller. -/
private def residual_meaning : NamedEquivalent Fold.residual.name residual.name := by
  let zero := CoherentNamed.Coherence.exact 0
  let tail := CoherentNamed.add negativeInterior zero
  have middle := coherentAdd_respects QuotientTrace.quotientOutput negativeContribution tail tail
    frame (NamedEquivalent.refl _)
  have compared := coherentAdd_respects Links.balance.folds.1 Links.balance.folds.1
    (CoherentNamed.add QuotientTrace.quotientOutput tail) (CoherentNamed.add negativeContribution tail)
    (NamedEquivalent.refl _) middle
  have before : NamedEquivalent Fold.residual.name
      (Sum.sumList [Links.balance.folds.1, negativeContribution, negativeInterior]).name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
      (Sum.sumList [Links.balance.folds.1, negativeContribution, negativeInterior]).name)
      compared Fold.residual_original.symm
  exact before

/-- The actual original SourceBalance has its true physical ordinary/corner/frame interpretation with full residual.

The six canonical-minus-filled sources, the developed term, both signed
reference folds, old twelve frame programmes and both independent integer
inventories remain retained. No correction is assigned zero and no Euler,
curvature, winding or source balance is supplied as a premise.
-/
public def source_balance : NamedEquivalent Links.balance.output.name residual.name :=
  Fold.source_balance.trans residual_meaning

/-- The complete physical residual reads the same original computed integer and canonical period. -/
private def residual_reading : NamedEquivalent residual.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved : Canonical))
      canonicalFolds.1).name := source_balance.symm.trans Links.reading

end Purelib.Examples.Geometry.Sphere.Ordinary.Incidence.Balance
