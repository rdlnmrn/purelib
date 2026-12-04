module

import Purelib.Geometry.Space.Sphere.Stereographic.Atlas.Seam
import Purelib.RationalFunctions.Curve.Differential
import TestPurelib.Geometry.Sphere.MetricIdentity
import TestPurelib.Geometry.SphereExact

/-!
# Same-bank full sphere connection word

The original twelve Horner occurrences retain their actual three restoring
windows in all four quadrants. The twenty-four signed connection sources
sew to the existing original atlas frame bank before the independent raw,
cut and endpoint scan is used for the operational signed source period.
-/

namespace TestPurelib.Geometry.SphereConnectionLoop

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source
open Purelib.Geometry.Space.Sphere.Stereographic.Cells
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve (RationalCurve)
open Occurrences (Occurrence)

/-- The actual original source loop retains all twelve original program occurrences. -/
example : Atlas.Seam.programs.length = 12 := Atlas.Seam.programs_length

/-- Both signed sides remain present at each original position, in the same original paired order. -/
example : Atlas.Seam.sourceWord.length = 24 := Atlas.Seam.sourceWord_length

/-- The middle window of the second original quadrant retains its actual nonlinear restoring data. -/
example : Occurrences.quadrant 4 = 1 ∧ Occurrences.window 4 = (1 / 3, 3 / 11) := by decide

/-- The terminal window remains the actual last occurrence in the fourth original quadrant. -/
example : Occurrences.quadrant 11 = 3 ∧ Occurrences.window 11 = (2 / 3, 1 / 5) := by decide

/-- The same original target program is adopted from its existing real-circle bank. -/
example (index : Occurrence) : Atlas.Seam.target index =
    (Atlas.Seam.original index).scale (⟨0, -1⟩ : Canonical) := Atlas.Seam.target_eq index

/-- The original correction occurrence is read from the same existing physical atlas frame-program bank. -/
example (index : Occurrence) : Atlas.Seam.correction index =
    (Atlas.Seam.original index).scale (⟨0, 2⟩ : Canonical) := Atlas.Seam.correction_eq index

/-- Each original prepared differential retains its same actual two cached derivative polynomials. -/
example (index : Occurrence) (time : Rational) : (Atlas.Seam.differential index).tangent time =
    (Integral.preparations.get (Occurrences.quadrant index)).differential.tangent time := by
  rewrite [Atlas.Seam.differential_eq]
  exact RationalCurve.Differential.cast_tangent _ _ time

/-- The same actual full-bank occurrence has its original whole-cell physical source admission. -/
example (index : Occurrence) : Circle.Logarithm.RestoredAdmission (Atlas.Seam.differential index)
    (Atlas.Seam.original index) (Occurrences.window index).1 (Occurrences.window index).2 :=
  Atlas.Seam.admitted index

/-- Its actual restored point reads the same original quadrant boundary owner. -/
example (index : Occurrence) (parameter : Rational) : Atlas.Seam.originalPoint index parameter =
    Integral.boundaries.point (Occurrences.quadrant index) 1
      (((Occurrences.window index).1 + parameter * (Occurrences.window index).2) /
        (1 - (Occurrences.window index).1 * (parameter * (Occurrences.window index).2))) :=
  Atlas.Seam.point_original index parameter

/-- The actual twenty-four-source connection word sews to the same retained twelve-source frame bank. -/
private def sewn : Equivalence.NamedEquivalent (RefinementProgram.outputSum Atlas.Seam.sourceWord).name
    Atlas.frameOutput.name := Atlas.Seam.output_eq_frame

/-- Only after genuine source sewing does the original independent scan give its signed source multiplier. -/
private def scanned : Equivalence.NamedEquivalent (RefinementProgram.outputSum Atlas.Seam.sourceWord).name
    (intMultiple Atlas.frameWinding Atlas.circleOutput).name := Atlas.Seam.scanned_period

/-- The same original frame edges retain the raw reading minus eight. -/
example : Atlas.frameEdges.raw = -8 := Atlas.frameComparisons.wholeRaw_eq

/-- The original scanner keeps its independently computed half-open cut count minus two. -/
example : Atlas.frameComparisons.wholeCrossings = -2 := Atlas.frameComparisons.wholeCrossings_eq

/-- The original closed-frame scan retains its raw factor four without renormalization. -/
example : Atlas.frameEdges.raw = 4 * Atlas.frameComparisons.wholeTurn.winding :=
  Atlas.frameComparisons.raw_eq_four_mul

/-- The same original quarter comparisons retain the actual consecutive endpoint directions. -/
example (index : Quadrant) : (Atlas.frameComparisons.get index).traversal.terminal.direction =
    (Atlas.frameComparisons.get (Quadrant.next index)).traversal.initial.direction :=
  Atlas.frameComparisons.meeting index

/-- Every same original quadratic frame edge retains the actual source interval zero to one. -/
example (index : Quadrant) :
    (Integral.preparations.get index).edge.negativeConjugateSquare.start = 0 ∧
      (Integral.preparations.get index).edge.negativeConjugateSquare.stop = 1 :=
  FramePath.endpoints (Integral.preparations.get index)

end TestPurelib.Geometry.SphereConnectionLoop
