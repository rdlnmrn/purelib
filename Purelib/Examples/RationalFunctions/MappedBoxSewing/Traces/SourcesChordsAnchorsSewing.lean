module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Traces.Sources.Chords
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors

public import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Algebra.Ring.IntCast
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.Examples.RationalFunctions.MappedBoxSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Geometry.Plane.Point.RationalMap.Curve
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Curvature.Expressions
import Purelib.Geometry.Plane.Metric.Connection.Expressions
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Traces.Sources.Chords.Anchors.Sewing
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Algebra.Ring
/-- The actual next side is read in the original counterclockwise four-side order. -/
@[expose] public def following : VectorData (Fin 4) 4 := .cons 1 (.cons 2 (.cons 3 (.cons 0 .nil)))

/-- Consecutive original source sides share their actual geometric endpoint. -/
public theorem source_meets (side : Fin 4) :
    (sourcePoints 1).get side = (sourcePoints 0).get (following side) := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals decide

/-- The complete retained physical frame curves meet at their same original side vertices. -/
private theorem trace_meets (side : Fin 4) :
    (retained.get side).output.outputCurve.point 1 =
      (retained.get (following side)).output.outputCurve.point 0 := by
  rewrite [output_curve_original side, output_curve_original (following side),
    point_value side 1 (by decide) (by decide),
    point_value (following side) 0 (by decide) (by decide), source_meets side]
  rfl

/-- Full saved scanner samples normalize those same genuine physical meeting points to the same direction. -/
public theorem scan_meets (side : Fin 4) :
    (scans.get side).traversal.terminal.direction =
      (scans.get (following side)).traversal.initial.direction := by
  have lastParameter : (scans.get side).interval.upper = 1 :=
    congrArg Purelib.Data.Rat.Interval.Bounds.upper (scan_interval side)
  have firstParameter : (scans.get (following side)).interval.lower = 0 :=
    congrArg Purelib.Data.Rat.Interval.Bounds.lower (scan_interval (following side))
  exact (retained.get side).output.outputPrepared.sample_direction_eq_of_point_eq
    (retained.get (following side)).output.outputPrepared 1
    (scans.get side).interval.upper
    (scans.get (following side)).interval.lower
    (scans.get side).traversal.terminal
    (scans.get (following side)).traversal.initial
    (domain side _) (domain (following side) _)
    ((congrArg (retained.get side).output.outputCurve.point lastParameter).trans
      ((trace_meets side).trans
        (congrArg (retained.get (following side)).output.outputCurve.point firstParameter).symm))

/-- The independent canonical phase arrays retain the same actual adjacent scanner directions. -/
public theorem phase_meets (side : Fin 4) :
    lastPhases side =
      firstPhases (following side) :=
  (vectorOfFn_apply (fun root : Fin 4 => (scans.get root).traversal.terminal.direction) side).trans
    ((scan_meets side).trans (vectorOfFn_apply
      (fun root : Fin 4 => (scans.get root).traversal.initial.direction) (following side)).symm)

open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Chords

/-- The two retained adjacent prefixes read the same original canonical program after exact phase incidence. -/
private theorem prefix_program_meets (side : Fin 4) :
    (lastPrefixes.get side).program = (firstPrefixes.get (following side)).program := by
  have last : (lastPrefixes.get side).program =
      (Endpoint.Prefix.ofDirection canonical (lastPhases side)).program :=
    congrArg (fun actual : Endpoint.Prefix canonical (lastPhases side) => actual.program)
      (DependentVector.ofFn_get _ side)
  have first : (firstPrefixes.get (following side)).program =
      (Endpoint.Prefix.ofDirection canonical (firstPhases (following side))).program :=
    congrArg (fun actual : Endpoint.Prefix canonical (firstPhases (following side)) => actual.program)
      (DependentVector.ofFn_get _ (following side))
  exact last.trans ((congrArg (fun phase : Direction 1 =>
    (Endpoint.Prefix.ofDirection canonical phase).program) (phase_meets side)).trans first.symm)

/-- The actual adjacent prefix caches select the same original canonical quadrant. -/
private theorem prefix_quadrant_meets (side : Fin 4) :
    (lastPrefixes.get side).quadrant = (firstPrefixes.get (following side)).quadrant := by
  have last : (lastPrefixes.get side).quadrant =
      (Endpoint.Prefix.ofDirection canonical (lastPhases side)).quadrant :=
    congrArg (fun actual : Endpoint.Prefix canonical (lastPhases side) => actual.quadrant)
      (DependentVector.ofFn_get _ side)
  have first : (firstPrefixes.get (following side)).quadrant =
      (Endpoint.Prefix.ofDirection canonical (firstPhases (following side))).quadrant :=
    congrArg (fun actual : Endpoint.Prefix canonical (firstPhases (following side)) => actual.quadrant)
      (DependentVector.ofFn_get _ (following side))
  exact last.trans ((congrArg (fun phase : Direction 1 =>
    (Endpoint.Prefix.ofDirection canonical phase).quadrant) (phase_meets side)).trans first.symm)

/-- The same adjacent prefix observations retain their genuine equal canonical side parameter. -/
private theorem prefix_time_meets (side : Fin 4) :
    (lastPrefixes.get side).time = (firstPrefixes.get (following side)).time := by
  have last : (lastPrefixes.get side).time =
      (Endpoint.Prefix.ofDirection canonical (lastPhases side)).time :=
    congrArg (fun actual : Endpoint.Prefix canonical (lastPhases side) => actual.time)
      (DependentVector.ofFn_get _ side)
  have first : (firstPrefixes.get (following side)).time =
      (Endpoint.Prefix.ofDirection canonical (firstPhases (following side))).time :=
    congrArg (fun actual : Endpoint.Prefix canonical (firstPhases (following side)) => actual.time)
      (DependentVector.ofFn_get _ (following side))
  exact last.trans ((congrArg (fun phase : Direction 1 =>
    (Endpoint.Prefix.ofDirection canonical phase).time) (phase_meets side)).trans first.symm)

/-- The independently completed original prefix heads remain equal by their same retained program identities. -/
private theorem prefix_head_meets (side : Fin 4) :
    lastPrefixOutputs side = firstPrefixOutputs (following side) :=
  (vectorOfFn_apply _ side).trans ((congrArg RefinementProgram.output (prefix_program_meets side)).trans
    (vectorOfFn_apply (fun root : Fin 4 => (firstPrefixes.get root).program.output) (following side)).symm)

/-- Both retained whole raw endpoint folds agree by their original program, quadrant and head cache equations. -/
private theorem raw_meets (side : Fin 4) : lastRaw side = firstRaw (following side) := by
  have last : lastRaw side = Endpoint.folds canonical
      (lastPrefixes.get side).quadrant (lastPrefixes.get side).program
        canonicalHeads (lastPrefixOutputs side) := vectorOfFn_apply _ side
  have first : firstRaw (following side) = Endpoint.folds canonical
      (firstPrefixes.get (following side)).quadrant (firstPrefixes.get (following side)).program
        canonicalHeads (firstPrefixOutputs (following side)) := vectorOfFn_apply _ (following side)
  rewrite [last, first, prefix_quadrant_meets, prefix_program_meets, prefix_head_meets]
  rfl

/-- Genuine cyclic physical incidence identifies the complete saved included-cut endpoint folds. -/
public theorem endpoint_meets (side : Fin 4) :
    lastEndpoints side = firstEndpoints (following side) := by
  have last : lastEndpoints side = Endpoint.ofFolds
      (lastPrefixes.get side).quadrant (lastPrefixes.get side).time
        (lastRaw side) canonicalFolds := vectorOfFn_apply _ side
  have first : firstEndpoints (following side) = Endpoint.ofFolds
      (firstPrefixes.get (following side)).quadrant (firstPrefixes.get (following side)).time
        (firstRaw (following side)) canonicalFolds := vectorOfFn_apply _ (following side)
  rewrite [last, first, prefix_quadrant_meets, prefix_time_meets, raw_meets]
  rfl

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Read the same original signed crossing coefficient of each independently retained physical side scanner. -/
@[expose] public def coefficient (side : Fin 4) : Canonical := ((scans.get side).traversal.crossings : Canonical)

/-- The original retained target reading is its actual endpoint discrepancy plus that side's signed period. -/
public theorem reading_original (side : Fin 4) : readings side =
    CoherentNamed.add (subtractName (lastEndpoints side).1 (firstEndpoints side).1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (coefficient side)) canonicalFolds.1) :=
  vectorOfFn_apply _ side

/-- The two actual final side readings sew at their genuinely equal saved middle endpoint. -/
private def final_pair : NamedEquivalent
    (CoherentNamed.add (readings 2) (readings 3)).name
    (CoherentNamed.add (subtractName (firstEndpoints 0).1 (firstEndpoints 2).1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (coefficient 2 + coefficient 3))
        canonicalFolds.1)).name := by
  rewrite [reading_original 2, reading_original 3, endpoint_meets 2, endpoint_meets 3]
  exact Endpoint.joinedAnchored _ _ _ _ _ _

/-- The three actual final side readings retain the same shared initial and terminal endpoint observations. -/
private def final_three : NamedEquivalent
    (CoherentNamed.add (readings 1)
      (CoherentNamed.add (readings 2) (readings 3))).name
    (CoherentNamed.add (subtractName (firstEndpoints 0).1 (firstEndpoints 1).1)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        (coefficient 1 + (coefficient 2 + coefficient 3))) canonicalFolds.1)).name := by
  let tail := CoherentNamed.add (subtractName (firstEndpoints 0).1 (firstEndpoints 2).1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (coefficient 2 + coefficient 3)) canonicalFolds.1)
  have before := Congruence.coherentAdd_respects (readings 1) (readings 1)
    (CoherentNamed.add (readings 2) (readings 3)) tail (NamedEquivalent.refl _) final_pair
  have joined : NamedEquivalent (CoherentNamed.add (readings 1) tail).name
      (CoherentNamed.add (subtractName (firstEndpoints 0).1 (firstEndpoints 1).1)
        (CoherentNamed.mul (CoherentNamed.Coherence.exact
          (coefficient 1 + (coefficient 2 + coefficient 3))) canonicalFolds.1)).name := by
    rewrite [reading_original 1, endpoint_meets 1]
    exact Endpoint.joinedAnchored _ _ _ _ _ _
  exact before.trans joined

/-- Four cyclic side readings cancel their original endpoint discrepancy and retain every signed count. -/
private def closed_readings : NamedEquivalent
    (CoherentNamed.add (readings 0) (CoherentNamed.add (readings 1)
      (CoherentNamed.add (readings 2) (readings 3)))).name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (coefficient 0 + (coefficient 1 + (coefficient 2 + coefficient 3)))) canonicalFolds.1).name := by
  let tail := CoherentNamed.add (subtractName (firstEndpoints 0).1 (firstEndpoints 1).1)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (coefficient 1 + (coefficient 2 + coefficient 3))) canonicalFolds.1)
  let increment := CoherentNamed.mul (CoherentNamed.Coherence.exact
    (coefficient 0 + (coefficient 1 + (coefficient 2 + coefficient 3)))) canonicalFolds.1
  have before := Congruence.coherentAdd_respects (readings 0) (readings 0)
    (CoherentNamed.add (readings 1) (CoherentNamed.add (readings 2) (readings 3))) tail
    (NamedEquivalent.refl _) final_three
  have joined : NamedEquivalent (CoherentNamed.add (readings 0) tail).name
      (CoherentNamed.add
        (subtractName (firstEndpoints 0).1 (firstEndpoints 0).1) increment).name := by
    rewrite [reading_original 0, endpoint_meets 0]
    exact Endpoint.joinedAnchored _ _ _ _ _ _
  have zero : NamedEquivalent (subtractName (firstEndpoints 0).1 (firstEndpoints 0).1).name
      (CoherentNamed.Coherence.exact 0).name := Neg.coherentAdd_neg_right _
  have cancel := Congruence.coherentAdd_respects _ _ increment increment zero (NamedEquivalent.refl _)
  exact before.trans (joined.trans (cancel.trans (Add.coherentAdd_zero_left increment)))

/-- The saved four-side source fold has the signed period reading derived from its genuine geometry. -/
public def physical_meaning : NamedEquivalent angularOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (coefficient 0 + (coefficient 1 + (coefficient 2 + coefficient 3)))) canonicalFolds.1).name := by
  let zero := CoherentNamed.Coherence.exact 0
  have last := (Congruence.coherentAdd_respects (angularObservations.get 3) (readings 3)
    zero zero (physicalCanonicalMeanings.get 3) (NamedEquivalent.refl _)).trans
      (Add.coherentAdd_zero_right (readings 3))
  have third := Congruence.coherentAdd_respects (angularObservations.get 2) (readings 2)
    (CoherentNamed.add (angularObservations.get 3) zero) (readings 3)
    (physicalCanonicalMeanings.get 2) last
  have second := Congruence.coherentAdd_respects (angularObservations.get 1) (readings 1)
    (CoherentNamed.add (angularObservations.get 2) (CoherentNamed.add (angularObservations.get 3) zero))
    (CoherentNamed.add (readings 2) (readings 3)) (physicalCanonicalMeanings.get 1) third
  have first := Congruence.coherentAdd_respects (angularObservations.get 0) (readings 0)
    (CoherentNamed.add (angularObservations.get 1) (CoherentNamed.add (angularObservations.get 2)
      (CoherentNamed.add (angularObservations.get 3) zero)))
    (CoherentNamed.add (readings 1) (CoherentNamed.add (readings 2) (readings 3)))
    (physicalCanonicalMeanings.get 0) second
  exact first.trans closed_readings

/-- Retain the actual ordered signed sum of the four independent original scanner crossing counts. -/
@[expose] public def signedCount : Int :=
  (scans.get 0).traversal.crossings +
    ((scans.get 1).traversal.crossings +
      ((scans.get 2).traversal.crossings + (scans.get 3).traversal.crossings))

/-- Owned integer cast addition preserves every signed scanner coefficient in the canonical scalar sum. -/
public theorem coefficient_sum : (signedCount : Canonical) =
    coefficient 0 + (coefficient 1 + (coefficient 2 + coefficient 3)) := by
  dsimp only [signedCount, coefficient]
  rewrite [IntCast.add, IntCast.add, IntCast.add]
  rfl

/-- The original physical four-side output has its genuine complete signed scanner-period reading.

True source-side incidence identifies only the actual adjacent canonical
anchors. The completed comparison consumes the same retained physical
heads, whole output, Prefix observations and shared canonical period;
no seam, independent Euler, atlas or Stokes relation is supplied.
-/
@[expose] public def source_meaning : NamedEquivalent angularOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (signedCount : Canonical)) canonicalFolds.1).name :=
  Eq.ndrec (motive := fun value : Canonical => NamedEquivalent angularOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact value) canonicalFolds.1).name)
      physical_meaning coefficient_sum.symm

end Traces.Sources.Chords.Anchors.Sewing

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
