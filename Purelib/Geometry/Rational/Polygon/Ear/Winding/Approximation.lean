module

public import Purelib.Geometry.Rational.Polygon.Ear.Winding
public import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Polynomial.Winding.Polygon.Coordinate.Approximation
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Polynomial.Dense.Gaussian.Linear.Translated
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! # Operational exclusion by the original positive filling certificate -/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Winding.Polygon
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence

/-- An off-boundary point in an original filled face cannot represent a zero-winding tail.

The supplied actual constant program and the original geometric input
retain their own samples. Operational comparison transports zero winding
to the displayed rational point, where the same positive filling
certificate excludes membership in its original indexed face.
-/
theorem not_equivalent_of_zero_tail_of_off {vertexCount remaining : Nat}
    {coordinates : Fin vertexCount → Canonical}
    {values : Vec (Fin vertexCount) (remaining + 3)}
    (filled : Filling.Certificate coordinates values) (query : Canonical)
    (off : ∀ (edge : Fin (remaining + 3)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (values index)) edge time ≠ query)
    (face : Fin (remaining + 1))
    (member : Triangle.Contains (coordinates (filled.val.faces face).first)
      (coordinates (filled.val.faces face).second) (coordinates (filled.val.faces face).third) query)
    (input reference : GeometricApproximation)
    (referenceSample : ∀ stage, reference.sample stage = query)
    (stageFloor : Nat)
    (zero : ∀ stage, stageFloor ≤ stage →
      ((VertexWord.boundary values).map fun edge =>
        (Path.Segment.segment (Translated.translatedCoordinate (input.sample stage))
          (coordinates edge.start) (coordinates edge.finish)).doubledWinding).sum = 0) :
    NamedEquivalent input.toApproximation.toNamed reference.toApproximation.toNamed → False := by
  intro same
  let equivalent := GeometricApproximation.equivalent_of_named input reference same
  have atQuery := Coordinate.vertexWordSum_zero_of_constant_equivalent_tail values coordinates
    query off input reference referenceSample stageFloor zero equivalent
  exact filled.face_not_contains_of_winding_zero query off atQuery face member

end Purelib.Geometry.Rational.Polygon.Ear.Filling.Certificate
