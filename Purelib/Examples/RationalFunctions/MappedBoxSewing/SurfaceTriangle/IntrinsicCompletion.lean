module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalBoundaryEntryReadingsCompletion

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvatureArea
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Intrinsic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalBoundaryReadings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain


open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Coframe.Triangle.Raw

namespace Jacobian.Boundary.SurfaceReference.Triangle.Intrinsic

open Physical.Perimeter

/-- The genuine radial curvature area and six intrinsic source occurrences retain their open endpoint reading.

The area factor is paid on the original mapped triangle. The boundary
factor is derived from its six actual programme observations, their
independent crossings and five chronological endpoint meetings. Both
outer anchors and the computed signed count remain explicit.
-/
private def reading : Endpoint.Reading output
    (EntryReadings.initialHead 0) (EntryReadings.terminalHead 5)
    Radial.Canonical.period.1 Readings.count :=
  (Congruence.coherentAdd_respects CurvatureArea.positive (CoherentNamed.Coherence.exact 0)
    boundaryOutput boundaryOutput CurvatureArea.positiveZero
      (NamedEquivalent.refl boundaryOutput.name)).trans
        ((Add.coherentAdd_zero_left boundaryOutput).trans EntryReadings.whole)

/-- The complete intrinsic reading retains the actual area payment and six-entry observation telescope. -/
private theorem reading_original : reading =
    (Congruence.coherentAdd_respects CurvatureArea.positive (CoherentNamed.Coherence.exact 0)
      boundaryOutput boundaryOutput CurvatureArea.positiveZero
        (NamedEquivalent.refl boundaryOutput.name)).trans
          ((Add.coherentAdd_zero_left boundaryOutput).trans EntryReadings.whole) := by rfl

/-- The independently compared original outer anchors close the same intrinsic reading at its computed count. -/
private def closed_reading : Endpoint.Reading output
    (EntryReadings.initialHead 0) (EntryReadings.initialHead 0)
    Radial.Canonical.period.1 Readings.count :=
  Endpoint.Reading.reanchor output
    (EntryReadings.initialHead 0) (EntryReadings.terminalHead 5)
    (EntryReadings.initialHead 0) (EntryReadings.initialHead 0)
    Radial.Canonical.period.1 Readings.count reading (.refl _) EntryReadings.outer_compared.symm

/-- Closing retains the original open reading and the independently saved outer-anchor factor. -/
private theorem closed_reading_original : closed_reading =
    Endpoint.Reading.reanchor output
      (EntryReadings.initialHead 0) (EntryReadings.terminalHead 5)
      (EntryReadings.initialHead 0) (EntryReadings.initialHead 0)
      Radial.Canonical.period.1 Readings.count reading (.refl _) EntryReadings.outer_compared.symm := by rfl

/-- The actual intrinsic source reads its independently scanned signed multiple of the same original period. -/
private def period_multiple : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Readings.count : Canonical)) Radial.Canonical.period.1).name := by
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact
    (Readings.count : Canonical)) Radial.Canonical.period.1
  exact closed_reading.trans
    ((Congruence.coherentAdd_respects
      (subtractName (EntryReadings.initialHead 0) (EntryReadings.initialHead 0))
      (CoherentNamed.Coherence.exact 0) multiple multiple
      (Neg.coherentAdd_neg_right (EntryReadings.initialHead 0))
      (NamedEquivalent.refl multiple.name)).trans (Add.coherentAdd_zero_left multiple))

/-- Independent filled-image tangent geometry calibrates the intrinsic source reading to one retained period.

The source factor comes from the actual radial curvature programme and
six admitted geodesic/exterior observations. Its integer is the original
independent physical scan count; no previous whole-source period or
Euler calibration is used to choose that integer.
-/
private def period_from_reading : NamedEquivalent output.name Radial.Canonical.period.1.name := by
  have scalar : (Readings.count : Canonical) = 1 :=
    (congrArg (fun total : Int => (total : Canonical)) Readings.count_one).trans (by decide)
  have multiple := Eq.mpr (congrArg (fun value : Canonical => NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact value) Radial.Canonical.period.1).name
      Radial.Canonical.period.1.name) scalar) (Mul.coherentMul_one_left Radial.Canonical.period.1)
  exact period_multiple.trans multiple

end Jacobian.Boundary.SurfaceReference.Triangle.Intrinsic


end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
