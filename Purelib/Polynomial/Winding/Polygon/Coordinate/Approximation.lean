module

public import Purelib.Polynomial.Winding.Polygon.Coordinate.Homotopy
public import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction

/-! # Boundary winding at operationally constant geometric programs -/

public section

namespace Purelib.Polynomial.Winding.Polygon.Coordinate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence

/-- An off-boundary constant operationally equivalent to a zero-winding tail has zero winding.

One original boundary clearance is requested from the supplied operational
comparison. Its retained left index starts after the original zero floor;
the independent right sample is the supplied constant reading. Local
winding transport uses that same clearance and original anchored word.
-/
theorem vertexWordSum_zero_of_constant_equivalent_tail {vertexCount size : Nat}
    (values : Vec (Fin vertexCount) (size + 1)) (coordinates : Fin vertexCount → Canonical)
    (query : Canonical)
    (off : ∀ (edge : Fin (size + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ size)
        (fun index => coordinates (values index)) edge time ≠ query)
    (input reference : GeometricApproximation)
    (referenceSample : ∀ stage, reference.sample stage = query)
    (stageFloor : Nat)
    (zero : ∀ stage, stageFloor ≤ stage →
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (input.sample stage))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0)
    (equivalent : Equivalent input.toApproximation reference.toApproximation) :
    ((VertexWord.boundary values).map fun edge =>
      (Path.Segment.segment (Translated.translatedCoordinate query)
        (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0 := by
  let prepared := Boundary.clearance (Nat.zero_lt_succ size)
    (fun index => coordinates (values index)) query off
  let comparison := equivalent.compare stageFloor 0 prepared.val prepared.property.1
  have observed := comparison.close (Nat.le_refl comparison.leftIndex) (Nat.le_refl comparison.rightIndex)
  have sampleReading := congrArg₂ (fun first last : Canonical => Norm.Basic.normSq (first - last))
    (GeometricApproximation.toApproximation_sample input comparison.leftIndex)
    (GeometricApproximation.toApproximation_sample reference comparison.rightIndex)
  have sampled : Norm.Basic.normSq
      (input.sample comparison.leftIndex - reference.sample comparison.rightIndex) < prepared.val :=
    sampleReading.symm.trans_lt observed
  have close : Norm.Basic.normSq (input.sample comparison.leftIndex - query) < prepared.val :=
    (congrArg (fun point : Canonical => Norm.Basic.normSq
      (input.sample comparison.leftIndex - point)) (referenceSample comparison.rightIndex)).symm.trans_lt sampled
  have read := vertexWordSum_eq_of_nearby values coordinates query
    (input.sample comparison.leftIndex) prepared close
  exact read.symm.trans (zero comparison.leftIndex comparison.left_ge)

end Purelib.Polynomial.Winding.Polygon.Coordinate
