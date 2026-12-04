module

public import Purelib.Geometry.Surfaces.Triangulation.Face.Observation
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Integration.CertifiedProgram
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Turning

/-! # Face-local normalized rational turning

Each original Gram triangle determines its canonical diamond period and
three rational turning observations. The triangle's actual signed products
normalize its ordered corner sum to half a turn in that face's own period.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.Canonical.Line (segment_edge_real segment_edge_imaginary)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Topology.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {index : Fin faceCount} {data : FaceData}

/-- The original ordered canonical diamond curves. -/
private def curves := vectorOfFn diamondSide

/-- The retained differential and cleared edge on each original diamond side. -/
private def preparations :=
  DependentVector.ofFn fun entry : Fin 4 => Prepared.ofCurve (curves entry) 0 1

/-- The four actual oriented affine sides admit independent scans at a positive Gram determinant. -/
private def quarterScans (parameter : Rational) (positive : 0 < parameter) :
    DependentVector fun entry : Fin 4 => Path.Winding.Comparison (preparations.get entry).edge parameter :=
  .cons (Path.Winding.Comparison.ofAffine (preparations.get 0).edge positive ⟨1, 0⟩ ⟨0, 1⟩
    (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
    (by decide +kernel))
    (.cons (Path.Winding.Comparison.ofAffine (preparations.get 1).edge positive ⟨0, 1⟩ ⟨-1, 0⟩
      (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
      (by decide +kernel))
      (.cons (Path.Winding.Comparison.ofAffine (preparations.get 2).edge positive ⟨-1, 0⟩ ⟨0, -1⟩
        (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
        (by decide +kernel))
        (.cons (Path.Winding.Comparison.ofAffine (preparations.get 3).edge positive ⟨0, -1⟩ ⟨1, 0⟩
          (segment_edge_real _ _ _) (segment_edge_imaginary _ _ _) (Prepared.edge_start _) (Prepared.edge_stop _)
          (by decide +kernel)) .nil)))

set_option genInjectivity false in
/-- The original corner observations in the positive Gram face's own normalized units.

The original corner turns, four canonical heads, observed period and paid
divisor determine all three readings. Their retained triangle comparison
uses the original two intermediate geometric products.
-/
structure PeriodCorners (face : Face owner index data) where
  /-- The canonical diamond in the face's actual Gram determinant. -/
  source : Diamond.Source data.form.determinant
  /-- The four original canonical programme heads. -/
  outputs : VectorData CoherentNamed 4
  /-- The same original canonical programme period and its geometric view. -/
  period : CoherentNamed × GeometricApproximation
  /-- The actual original period normalization and paid denominator. -/
  inputs : source.PeriodInputs outputs period
  /-- The original three face-corner observations in their actual cyclic order. -/
  corners : face.CornerSources (canonical := source) (comparison := inputs.comparison) (outputs := outputs)
    (period := period) (denominator := inputs.denominator)
  /-- The observed original corner products and their normalized half-turn comparison. -/
  triangle : face.TriangleSources corners

/-- Observe all three original corners using a single retained period at their face's determinant.

The request initializes the original period programme. Its positive
whole-loop floor pays the divisor preparation. The three actual output
observations and their source comparison reuse those exact caches.
-/
@[noinline] def periodCorners (face : Face owner index data) (request : CertifiedProgram.Request) :
    face.PeriodCorners := by
  let parameter := data.form.determinant
  let source := Diamond.Source.ofPrepared parameter face.positive.2 curves (vectorOfFn_apply _) preparations
  let outputs := vectorOfFn fun entry : Fin 4 => (source.programs entry).output
  have original (entry : Fin 4) : outputs entry = (source.programs entry).output :=
    vectorOfFn_apply _ entry
  let output := Sum.sumList [outputs 0, outputs 1, outputs 2, outputs 3]
  have outputOriginal : output = RefinementProgram.outputSum source.word := by
    dsimp only [output]
    rewrite [original 0, original 1, original 2, original 3]
    rfl
  let period := (output, RefinementProgram.geometricSum source.word)
  let program := source.periodProgram
  let state := (program.prepare request).toState
  let inputs := source.preparePeriodInputs outputs period original outputOriginal rfl state none
  let corners := face.cornerSources source inputs.comparison outputs inputs.outputs_original period
    inputs.period_output inputs.period_geometric inputs.denominator
  let full := source.observeTurn (Lifted.integerTurns source.positive 1) inputs.comparison outputs
    inputs.outputs_original period inputs.period_output inputs.period_geometric inputs.denominator
  let diagonal := Gram.ofCoefficients 1 0 parameter
  let quarters := quarterScans parameter face.positive.2
  let triangle := face.triangleSources corners diagonal rfl quarters program rfl full
  exact ⟨source, outputs, period, inputs, corners, triangle⟩

namespace PeriodCorners

variable {face : Face owner index data}

/-- Read the same normalized original corner observation in its face-local period units. -/
def head (saved : face.PeriodCorners) (slot : Fin 3) : CoherentNamed :=
  (saved.corners.get slot).reading

/-- The retained genuine normalized readings of the original three corners sum to half a turn. -/
def half_unit (saved : face.PeriodCorners) :
    NamedEquivalent (CoherentNamed.add (CoherentNamed.add (saved.head 0) (saved.head 1)) (saved.head 2)).name
      (CoherentNamed.Coherence.exact (1 / 2)).name := by
  unfold head
  rewrite [← saved.triangle.reading_eq]
  exact saved.triangle.half_unit

end PeriodCorners

end Purelib.Geometry.Surfaces.Triangulation.Face

end
