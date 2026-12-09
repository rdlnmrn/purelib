module

import Purelib.Curves.Superelliptic.Branches.Holes.Monodromy
public import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Punctures.Boundary
import Purelib.Polynomial.Winding.Box.Walk
import Purelib.Polynomial.Geometry.Grid.CellBoundary
import Purelib.Polynomial.Dense.Gaussian.Path.Segment
import Purelib.Data.Int.Arithmetic

/-!
# Exact winding of the retained inward hole packets

The original retained inward perimeter has polynomial winding minus four.
Each stored first-return label contributes that same complete coordinate
word. The internally proved single-cycle law therefore determines every
original packet's winding from its actual sheet count.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}

/-- The same retained complete inward coordinate word has exact polynomial winding minus four.

The original hole's boundary clearance certifies all dyadic side readings.
Its retained winding-one state supplies the unsplit exterior value, and
reversing that same perimeter supplies the inward orientation.
-/
theorem winding (boundary : exteriors.HoleBoundary neighbors hole) :
    (boundary.keys.map fun edge =>
      (Dense.Gaussian.Path.Segment.segment curve.polynomial edge.1 edge.2).doubledWinding).sum = -4 := by
  let original := faces.holes[hole.val]'hole.isLt
  have perimeter := Winding.Box.Walk.inward_sum curve.polynomial original.cell.box original.clearance cells.depth
  have four := (Geometry.Grid.CellBoundary.Cell.boundaryWalk_winding original.cell original.member).symm.trans
    original.boundary_winding
  rewrite [boundary.keys_eq]
  exact perimeter.trans (congrArg Neg.neg four)

namespace Continuations.Lift.Cycle

variable {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {continuations : boundary.Continuations identified}
  {lifted : continuations.Lift} {base : Fin degree.value}

/-- The original packet's polynomial winding repeats minus four once for each actual retained return-orbit label. -/
theorem winding_eq_orbit (cycle : lifted.Cycle base) :
    (cycle.edges.map fun edge : Stokes.OrientedEdge vertices.count =>
      (Dense.Gaussian.Path.Segment.segment curve.polynomial (vertices.coordinate edge.start)
        (vertices.coordinate edge.finish)).doubledWinding).sum = (cycle.orbit.labels.length : Int) * (-4) :=
  (cycle.sum_coordinates fun edge =>
    (Dense.Gaussian.Path.Segment.segment curve.polynomial edge.1 edge.2).doubledWinding).trans
      (congrArg (fun value : Int => (cycle.orbit.labels.length : Int) * value) boundary.winding)

/-- Every original inward branch packet has polynomial winding minus four times its original positive sheet count.

The original positive sheet count gives a complete retained return cycle.
Its own orbit length therefore determines the multiplicity of the same
actual inward perimeter, without a supplied monodromy or winding witness.
-/
theorem winding (cycle : lifted.Cycle base) :
    (cycle.edges.map fun edge : Stokes.OrientedEdge vertices.count =>
      (Dense.Gaussian.Path.Segment.segment curve.polynomial (vertices.coordinate edge.start)
        (vertices.coordinate edge.finish)).doubledWinding).sum = -4 * (degree.value : Int) := by
  rewrite [cycle.winding_eq_orbit, cycle.orbit_length]
  exact Int.Arithmetic.mul_comm _ _

end Continuations.Lift.Cycle

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
