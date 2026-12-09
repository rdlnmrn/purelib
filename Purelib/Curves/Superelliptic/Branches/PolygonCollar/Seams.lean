module

public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.IndexedQuadrilaterals
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original branch-coordinate programs on retained collar seams

The same actual mesh supplies every bounded face-side occurrence. Its
indexed diagonal and radial pairs have opposite orientation and equal
reversed parameters. Each pair retains one original branch-point cache;
exact parameter transport gives its second view and identical complete
curve image programs. This constructs internal seams of the retained
rational collar without identifying its outer polygon with the curved
packet boundary.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- Read an original oriented side of the same retained bounded mesh face. -/
def faceEdge (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (face : Fin (2 * polygon.joinedReadings.length)) (side : Fin 3) :
    Stokes.OrientedEdge (2 * polygon.joinedReadings.length) := (collar.mesh.faces face).edge side

/-- Follow the original endpoints of one actual face-side occurrence at its displayed rational parameter. -/
def edgePoint (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (face : Fin (2 * polygon.joinedReadings.length)) (side : Fin 3)
    (time : Fraction.Rational) : Canonical :=
  let edge := faceEdge polygon collar face side
  Affine.line (vertex polygon collar edge.start)
    (vertex polygon collar edge.finish - vertex polygon collar edge.start) time

/-- The original side's two unit face parameters retain its exact same point reading.

One finite side decision chooses the actual face parameters. The returned
scalar equality follows the original opaque face reader's three public
readbacks, including reversal of the closing side.
-/
private def edge_parameters (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (face : Fin (2 * polygon.joinedReadings.length)) (side : Fin 3)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    {parameters : Fraction.Rational × Fraction.Rational //
      (0 ≤ parameters.1 ∧ parameters.1 ≤ 1) ∧ (0 ≤ parameters.2 ∧ parameters.2 ≤ 1) ∧
        facePoint polygon collar face parameters.1 parameters.2 = edgePoint polygon collar face side time} :=
  let zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  let oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  if first : side.val = 0 then
    ⟨(time, 0), unit, zeroUnit, by
      have same : side = 0 := Fin.ext first
      subst side
      exact facePoint_first polygon collar face time⟩
  else if middle : side.val = 1 then
    ⟨(1, time), oneUnit, unit, by
      have same : side = 1 := Fin.ext middle
      subst side
      exact facePoint_middle polygon collar face time⟩
  else
    ⟨(1 - time, 1),
      ⟨Fraction.Order.Arithmetic.sub_nonneg_direct unit.2,
        Fraction.Order.Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) unit.1⟩,
      oneUnit, by
      have same : side = 2 := Fin.ext (by have bounded := side.isLt; omega0)
      subst side
      exact (facePoint_last polygon collar face (1 - time)).trans (Affine.Segment.line_reverse _ _ time)⟩

/-- The same face table identifies each actual bounded side with its original indexed quadrilateral occurrence. -/
private theorem face_edge_eq (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (face : Fin (2 * polygon.joinedReadings.length)) (side : Fin 3) :
    faceEdge polygon collar face side = (cyclicFace polygon.joinedReadings_pos face).edge side :=
  congrArg (fun triangle => triangle.edge side) (collar.faces_eq face)

/-- Original diagonal and radial occurrences retain exactly opposite actual mesh edges. -/
private theorem seam_edges (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (seam : Fin (2 * polygon.joinedReadings.length)) :
    faceEdge polygon collar (cyclicSeamSecond polygon.joinedReadings_pos seam).1
        (cyclicSeamSecond polygon.joinedReadings_pos seam).2 =
      (faceEdge polygon collar (cyclicSeamFirst seam).1 (cyclicSeamFirst seam).2).reverse :=
  (face_edge_eq polygon collar _ _).trans
    ((cyclicSeam_opposite polygon.joinedReadings_pos seam).trans
      (congrArg Stokes.OrientedEdge.reverse (face_edge_eq polygon collar _ _)).symm)

/-- Both original face-side occurrences of every retained internal seam have equal reversed parameter readings.

The original face table and bounded side positions remain fixed. The
second reading follows exactly the opposite original edge at one minus
the first parameter, including the cyclic radial join.
-/
theorem seam_parameters (polygon : Polygon path) {directions : polygon.CornerDirections}
    (collar : Collar polygon directions) (seam : Fin (2 * polygon.joinedReadings.length))
    (time : Fraction.Rational) :
    edgePoint polygon collar (cyclicSeamFirst seam).1 (cyclicSeamFirst seam).2 time =
      edgePoint polygon collar (cyclicSeamSecond polygon.joinedReadings_pos seam).1
        (cyclicSeamSecond polygon.joinedReadings_pos seam).2 (1 - time) := by
  have opposite := congrArg (fun edge : Stokes.OrientedEdge (2 * polygon.joinedReadings.length) =>
    Affine.line (vertex polygon collar edge.start)
      (vertex polygon collar edge.finish - vertex polygon collar edge.start) (1 - time))
    (seam_edges polygon collar seam)
  exact (opposite.trans (Affine.Segment.line_reverse _ _ time)).symm

/-- A contained reading in the original face with its same branch-point cache.

The two original unit parameters determine the retained face reading. Its
contained view uses the existing point family and the original branch
neighborhood, coordinate, paired curve programs and equation procedure.
-/
abbrev FacePreparation (overlaps : BranchOverlaps cycle start) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (face : Fin (2 * polygon.joinedReadings.length)) (outer inner : Fraction.Rational) : Type 1 :=
  PSigma fun inside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (facePoint polygon collar face outer inner) =>
    Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (facePoint polygon collar face outer inner) inside

/-- Prepare an original filled-face reading in its same retained branch coordinate.

The original overlap bank remains data. Its cap, neighborhood, branch
occurrence and actual parameter are retained before one inverse coordinate
is prepared. The existing point constructor consumes those exact values
and retains its image and complete curve-equation procedure.
-/
def prepareFace (overlaps : BranchOverlaps cycle start) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (charted : ChartContains polygon collar) (face : Fin (2 * polygon.joinedReadings.length))
    (outer inner : Fraction.Rational) (outerUnit : 0 ≤ outer ∧ outer ≤ 1) (innerUnit : 0 ≤ inner ∧ inner ≤ 1) :
    FacePreparation overlaps polygon collar face outer inner :=
  let cap := overlaps.cap
  let retainedNeighborhoods := cap.neighborhoods
  let branch := (faces.holes[hole.val]'hole.isLt).index
  let parameter := facePoint polygon collar face outer inner
  have inside : (retainedNeighborhoods.box branch).Contains parameter :=
    charted face parameter ⟨outer, inner, outerUnit, innerUnit, rfl⟩
  let coordinate := retainedNeighborhoods.coordinate branch parameter inside
  ⟨inside, (Cap.Point.ofCoordinate (neighborhoods := retainedNeighborhoods) (index := branch)
    (parameter := parameter) coordinate).val⟩

/-- A contained original face-side reading with its original branch-point cache.

The containment witness belongs to the same retained branch occurrence.
The second component is the existing cap point family, with its complete
inverse coordinate, actual paired image and curve-equation procedure.
-/
abbrev EdgePreparation (overlaps : BranchOverlaps cycle start) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (face : Fin (2 * polygon.joinedReadings.length)) (side : Fin 3) (time : Fraction.Rational) : Type 1 :=
  PSigma fun inside : (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains
      (edgePoint polygon collar face side time) =>
    Cap.Point overlaps.cap.neighborhoods (faces.holes[hole.val]'hole.isLt).index
      (edgePoint polygon collar face side time) inside

/-- Read an original face-side curve program from that same face's retained coordinate preparation.

The original side determines its two face parameters once. Scalar
readback transports the resulting contained point to the exact side
reading, without preparing another inverse coordinate or image.
-/
def prepareEdge (overlaps : BranchOverlaps cycle start) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (charted : ChartContains polygon collar) (face : Fin (2 * polygon.joinedReadings.length)) (side : Fin 3)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    EdgePreparation overlaps polygon collar face side time :=
  let parameters := edge_parameters polygon collar face side time unit
  let prepared := prepareFace overlaps polygon collar charted face parameters.val.1 parameters.val.2
    parameters.property.1 parameters.property.2.1
  have inside := Eq.mp (congrArg (fun parameter =>
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains parameter)
      parameters.property.2.2) prepared.1
  ⟨inside, Cap.Point.transport (targetInside := inside) prepared.2 parameters.property.2.2⟩

set_option genInjectivity false in
/-- Both retained seam views share the same transported point cache and identical complete curve programs.

The two original face-side positions and reversed rational parameters
index their existing point families. The retained equality identifies the
second cache with exact transport of the first, while the image equality
covers both actual coherent curve channels together.
-/
structure SeamPreparation (overlaps : BranchOverlaps cycle start) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (seam : Fin (2 * polygon.joinedReadings.length)) (time : Fraction.Rational) : Type 1 where
  /-- The retained edge preparation on the first face-side occurrence of the seam. -/
  first : EdgePreparation overlaps polygon collar (cyclicSeamFirst seam).1 (cyclicSeamFirst seam).2 time
  /-- The retained edge preparation on the opposite face-side occurrence of the seam. -/
  second : EdgePreparation overlaps polygon collar
    (cyclicSeamSecond polygon.joinedReadings_pos seam).1
    (cyclicSeamSecond polygon.joinedReadings_pos seam).2 (1 - time)
  /-- The second cache equals exact transport of the first cache along the seam parameter identity. -/
  transport_eq :
    second.2 = Cap.Point.transport (targetInside := second.1) first.2 (seam_parameters polygon collar seam time)
  /-- Both seam occurrences retain identical paired curve image programs. -/
  image_eq : Cap.Point.image second.2 = Cap.Point.image first.2

/-- Construct both original internal-seam occurrences from one retained branch-point preparation.

The first occurrence prepares the coordinate once. Exact equality of the
opposite parameter reading transports that same complete cache to the
second occurrence, retaining both original faces and identical curve
programs. No second inverse or image preparation runs.
-/
def prepareSeam (overlaps : BranchOverlaps cycle start) {path : ParameterPath overlaps requested}
    (polygon : Polygon path) {directions : polygon.CornerDirections} (collar : Collar polygon directions)
    (charted : ChartContains polygon collar) (seam : Fin (2 * polygon.joinedReadings.length))
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : SeamPreparation overlaps polygon collar seam time := by
  let first := prepareEdge overlaps polygon collar charted
    (cyclicSeamFirst seam).1 (cyclicSeamFirst seam).2 time unit
  have same := seam_parameters polygon collar seam time
  have secondInside := Eq.mp (congrArg (fun parameter =>
    (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index).Contains parameter) same) first.1
  let second : EdgePreparation overlaps polygon collar (cyclicSeamSecond polygon.joinedReadings_pos seam).1
      (cyclicSeamSecond polygon.joinedReadings_pos seam).2 (1 - time) :=
    ⟨secondInside, Cap.Point.transport (targetInside := secondInside) first.2
      (seam_parameters polygon collar seam time)⟩
  exact ⟨first, second, rfl, Cap.Point.transport_image first.2 (seam_parameters polygon collar seam time)⟩

end ParameterPath.Polygon.Collar

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
