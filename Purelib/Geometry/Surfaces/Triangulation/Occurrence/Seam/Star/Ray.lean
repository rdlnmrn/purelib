module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Star
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Ray

/-! # Closed occurrence stars based at a transported ray

The original inverse seam transport selects the base of the independent corner
scan. Its terminal ray is the reading of the supplied original vector.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.SeamPath

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence LinkOrder)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Winding.Polygon

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

/-- The original corner ray of the retained inverse image of a nonzero vector. -/
@[expose] def Star.inverseBase (matching : Matching incidence inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    {factorPositive : ∀ index, 0 < (maps.get index).factor}
    (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    (retained : Transport bank (link.closedPath closed))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Direction parameter :=
  ray matching.bank maps link.first (transform retained.map.inverse.matrix vector)
    (Purelib.Geometry.Plane.Point.Vector.transform_nonzero retained.map.inverse vector nonzero)

/-- Construct the original star at the ray of the supplied transport's inverse image.

The transport, corner scan, face period and reverse scan all belong to the
same original link and bank. The supplied vector is not assumed invariant.
-/
@[expose] def Star.ofInverse (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    (retained : Transport bank (link.closedPath closed))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    Star matching positive maps factorPositive link closed bank
      (Star.inverseBase matching maps link closed bank retained vector nonzero) :=
  Star.ofLink matching positive maps factorPositive link closed bank retained _

/-- The independent original corner scan ends at the supplied vector's actual ray. -/
theorem Star.ofInverse_endpoint (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    (retained : Transport bank (link.closedPath closed))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (Star.ofInverse matching positive maps factorPositive link closed bank retained vector nonzero).corners.terminal =
      ray matching.bank maps link.first vector nonzero :=
  Transport.cornerInverse_endpoint bank (link.closedPath closed) retained vector nonzero _

/-- The original joined scan reads the actual inverse and supplied-vector endpoint phases.

The signed crossing count is taken from the retained original corner scan; no
closure of the transported vector or its ray is assumed.
-/
theorem Star.ofInverse_raw (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    (retained : Transport bank (link.closedPath closed))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let star := Star.ofInverse matching positive maps factorPositive link closed bank retained vector nonzero
    Basic.chainRaw coordinatePolynomial (Polygon.Turning.point star.corners.terminal)
        (star.period.points ++ star.backward.targets) =
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (Star.inverseBase matching maps link closed bank retained vector nonzero)) -
      Polygon.Turning.vertexQuarterPhase coordinatePolynomial
        (Polygon.Turning.point (ray matching.bank maps link.first vector nonzero)) +
          4 * (1 - star.corners.chain.crossings) := by
  let star := Star.ofInverse matching positive maps factorPositive link closed bank retained vector nonzero
  have phase := congrArg (fun direction => Polygon.Turning.vertexQuarterPhase coordinatePolynomial
    (Polygon.Turning.point direction))
      (Star.ofInverse_endpoint matching positive maps factorPositive link closed bank retained vector nonzero)
  exact star.raw_crossings.trans (congrArg (fun value : Int =>
    Polygon.Turning.vertexQuarterPhase coordinatePolynomial
      (Polygon.Turning.point (Star.inverseBase matching maps link closed bank retained vector nonzero)) -
      value + 4 * (1 - star.corners.chain.crossings)) phase)

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.SeamPath
end
