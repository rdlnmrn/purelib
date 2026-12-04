module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Star.Ray

/-! # Inverse transport action of an original occurrence star

The retained closed-path transport acts on every supplied nonzero vector by
the direction of the same independently scanned lifted vertex contribution.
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
open Purelib.Geometry.Plane.Point.Vector (transform transform_nonzero)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

/-- The inverse original transport acts by the independently scanned star turn.

The vector and its inverse image are actual rays in the first original chart.
The phase comes from the retained period and reversed corner scans, whose full
lifted turn is the original vertex contribution; no ray closure is assumed.
-/
theorem Star.ofInverse_ray (matching : Matching incidence inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor)
    {vertex : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink vertex order) (closed : order.closed = true)
    (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    (retained : Transport bank (link.closedPath closed))
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    let star := Star.ofInverse matching positive maps factorPositive link closed bank retained vector nonzero
    ray matching.bank maps link.first (transform star.transport.map.inverse.matrix vector)
        (transform_nonzero star.transport.map.inverse vector nonzero) =
      Direction.multiply positive (Lifted.compose star.period.chain.turn star.backward.turn).direction
        (ray matching.bank maps link.first vector nonzero) := by
  let phase := (Lifted.sum positive (corner matching.bank positive maps factorPositive) order.corners).direction
  have forward := Transport.ray_path (positive := positive) bank (link.closedPath closed) retained
    (transform retained.map.inverse.matrix vector) (transform_nonzero retained.map.inverse vector nonzero)
  rewrite [closedPath_sum matching positive maps factorPositive link closed] at forward
  have recovered := ray_congr matching.bank maps (first := link.first) (last := link.first) rfl
    (Point.Vector.transform_after_inverse retained.map vector)
    (transform_nonzero retained.map (transform retained.map.inverse.matrix vector)
      (transform_nonzero retained.map.inverse vector nonzero)) nonzero
  have equation := forward.symm.trans recovered
  have cancel : Direction.multiply positive phase
      (Direction.multiply positive phase.conjugate (ray matching.bank maps link.first vector nonzero)) =
      ray matching.bank maps link.first vector nonzero :=
    (Direction.multiply_assoc positive _ _ _).symm.trans
      ((congrArg (fun direction => Direction.multiply positive direction
          (ray matching.bank maps link.first vector nonzero))
        (Direction.multiply_conjugate positive phase)).trans (Direction.one_multiply positive _))
  have inverse := Direction.multiply_left_cancel positive phase _ _ (equation.trans cancel.symm)
  let star := Star.ofInverse matching positive maps factorPositive link closed bank retained vector nonzero
  have phase_eq : (Lifted.compose star.period.chain.turn star.backward.turn).direction = phase.conjugate := by
    rewrite [star.turn]
    unfold vertexContribution
    rewrite [closed]
    exact Direction.one_multiply positive _
  exact inverse.trans (congrArg (fun direction => Direction.multiply positive direction
    (ray matching.bank maps link.first vector nonzero)) phase_eq.symm)

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.SeamPath
end
