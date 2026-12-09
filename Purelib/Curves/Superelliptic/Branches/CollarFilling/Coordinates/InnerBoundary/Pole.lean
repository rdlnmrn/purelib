module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerBoundary.Source
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary.Paths
public import Purelib.Geometry.Rational.Triangulation.DualWalk
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! # Paths from the branch pole to retained annular source clocks -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Triangulation (SegmentWord)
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
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat} {overlaps : BranchOverlaps cycle start}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

set_option cleanup.letToHave false in
/-- A pole path retains the actual inner location and signed seam host.

The segment word begins at the original branch parameter zero. Every
piece is carried by its actual filling face, and the last point is the
same retained annular row's inward point at the supplied clock.
-/
abbrev PoleToInnerBoundary
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (inward : Fraction.Rational) : Type :=
  let polygon := G.polygon
  let collar := G.collar
  let index := Fin.cast collar.count_eq row
  let filled := cap.subdivisionTail.fillingTail.inner.2
  filled.val.1.Location (0 : Canonical) ×
    cap.InnerBoundarySource index ×
      SegmentWord collar.inner filled.val.1.val 0 (innerPoint polygon collar index inward)

set_option cleanup.letToHave false in
/-- Follow the actual ear-filling route from the original pole to the signed annular source.

The original winding certificate locates zero. The same cap supplies its
original inward boundary host and the opposite edge clock used by the
finite segment producer.
-/
def preparePoleToInnerBoundary
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (row : Fin G.collar.count) (inward : Fraction.Rational)
    (unit : 0 ≤ inward ∧ inward ≤ 1) (atLeastTwo : 2 ≤ sheets) :
    PoleToInnerBoundary G cap row inward :=
  let index := Fin.cast G.collar.count_eq row
  let filled := cap.subdivisionTail.fillingTail.inner.2
  let located := locateOrigin G cap atLeastTwo
  let owner := prepareInnerBoundarySource G cap index
  ⟨located, owner, InnerFilling.segmentsToBoundary filled located owner inward unit⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
