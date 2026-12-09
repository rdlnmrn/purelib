module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary.Origin
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Boundary
public import Purelib.Geometry.Rational.Triangulation.DualWalk
import Purelib.Geometry.Rational.Polygon.Ear.Filling.Connectivity
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Tactic.Ring

/-! # A path from the branch pole to an actual retained inner boundary side -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.InnerFilling

open Gaussian.Basic (Canonical)
open Geometry.Rational
open Topology.Polygon.Stokes

variable {cycle : lifted.Cycle base} {start : Nat} {overlaps : BranchOverlaps cycle start}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : Collar polygon directions}
  {values : Data.Vector (Fin polygon.joinedReadings.length) (collar.count - 3 + 3)}

open Triangulation
open Fraction.Order

/-- Travel from the located branch pole to the selected original inward seam point.

The original successful ear trace produces its own face walk. Its actual
shared edges supply the piecewise affine route, followed to the specified
clock on the retained filling face. The opposite side uses complementary time.
-/
def segmentsToBoundary (filled : InnerFilling polygon collar values)
    (located : filled.val.1.Location (0 : Canonical)) {index : Fin polygon.joinedReadings.length}
    (owner : BoundaryPreparation polygon collar filled index)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    SegmentWord (fun vertex => collar.inner vertex) filled.val.1.val (0 : Canonical)
      (innerPoint polygon collar index time) := by
  let mesh := filled.val.1.val
  let coordinates := fun vertex => collar.inner vertex
  let side := owner.2.val.first
  let edge := (mesh.faces owner.face).edge side
  let approach := (filled.val.2.dualConnection).connect located.1 owner.face
  have origin : Triangulation.FaceContains coordinates mesh located.1 0 :=
    ⟨located.2.val.1, located.2.val.2, located.2.property.1, located.2.property.2.1, located.2.property.2.2⟩
  have complementary : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  have member : edge ∈ (mesh.faces owner.face).boundary :=
    (OrientedTriangle.boundary_mem_iff _ _).mpr ⟨side, rfl⟩
  have native := Triangulation.face_contains_edge coordinates mesh owner.face edge member complementary
  have read := (edgePoint_eq polygon collar filled owner.face side (1 - time)).symm.trans
    (owner.point_eq collar rfl time)
  have endpoint := Eq.mp (congrArg (Triangulation.FaceContains coordinates mesh owner.face) read) native
  exact segmentsAlong coordinates mesh filled.val.1.property.2 approach 0
    (innerPoint polygon collar index time) origin endpoint

end ParameterPath.Polygon.Collar.InnerFilling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
