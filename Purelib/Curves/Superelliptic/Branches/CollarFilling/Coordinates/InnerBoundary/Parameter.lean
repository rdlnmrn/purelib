module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerBoundary.Source
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction

/-! # Exact parameter of the retained inner boundary host -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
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

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

namespace InnerBoundarySource

/-- The original filling parameter at the complementary clock of the retained boundary host.

The host supplies the bounded face and signed side of the same inner
filling. The source-side clock reverses that native direction.
-/
@[expose] def point
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {index : Fin polygon.joinedReadings.length} (owner : cap.InnerBoundarySource index)
    (time : Fraction.Rational) : Canonical :=
  InnerFilling.edgePoint polygon collar cap.subdivisionTail.fillingTail.inner.2 owner.face owner.2.val.first (1 - time)

/-- The retained filling host at its complementary clock reads the same exact inner point. -/
theorem point_eq
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    {index : Fin polygon.joinedReadings.length} (owner : cap.InnerBoundarySource index)
    (time : Fraction.Rational) :
    point cap owner time = innerPoint polygon collar index time :=
  InnerFilling.BoundaryPreparation.point_eq owner collar rfl time

end InnerBoundarySource

end PreparedCapAt

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
