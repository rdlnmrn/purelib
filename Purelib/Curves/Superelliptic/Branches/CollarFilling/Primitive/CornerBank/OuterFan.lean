module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries.OuterFan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Images.Readback
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.AnnularReadback

/-! # Original stored corner queries of the directed outer fan side -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank

variable
    {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Rational}
    {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

open AnnularQuery (OuterFanPoint)

/-- Read the saved query at the directed outer fan's start corner at its stationary clocks. -/
public def outerFanStart
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) :
    OuterFanPoint G cap index fan 0 unit zero :=
  FaceQuery.annular G cap index fan.castSucc 0 0 unit zero
    (queries G cap bank (cap.annularIndex index fan.castSucc) 0)

/-- The start query retains both original names of its stored fan corner. -/
public theorem outerFanStart_image
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) :
    FaceQuery.image G cap (queries G cap bank (cap.annularIndex index fan.castSucc) 0) =
      AnnularQuery.image G cap (outerFanStart G cap bank index fan unit zero) :=
  FaceQuery.annular_image G cap index fan.castSucc 0 0 unit zero
    (queries G cap bank (cap.annularIndex index fan.castSucc) 0)

/-- Read the saved query at the directed outer fan's finish corner at its stationary clocks. -/
public def outerFanFinish
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) :
    OuterFanPoint G cap index fan 1 unit zero :=
  FaceQuery.annular G cap index fan.castSucc 1 0 unit zero
    (queries G cap bank (cap.annularIndex index fan.castSucc) 1)

/-- The finish query retains both original names of its stored fan corner. -/
public theorem outerFanFinish_image
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) :
    FaceQuery.image G cap (queries G cap bank (cap.annularIndex index fan.castSucc) 1) =
      AnnularQuery.image G cap (outerFanFinish G cap bank index fan unit zero) :=
  FaceQuery.annular_image G cap index fan.castSucc 1 0 unit zero
    (queries G cap bank (cap.annularIndex index fan.castSucc) 1)

/-- The original saved start query reads the same parameter as its stored cap corner. -/
public theorem outerFanStart_sample
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) (stage : Nat) :
    (outerFanStart G cap bank index fan unit zero).2.2.input.sample stage =
      chartParameter G cap (queries G cap bank (cap.annularIndex index fan.castSucc) 0) stage :=
  (FaceQuery.chartParameter_annular G cap index fan.castSucc 0 0 unit zero
    (queries G cap bank (cap.annularIndex index fan.castSucc) 0) stage).symm

/-- The original saved finish query reads the same parameter as its stored cap corner. -/
public theorem outerFanFinish_sample
    (bank : CornerBank G cap)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    (unit : 0 ≤ (1 : Rational) ∧ (1 : Rational) ≤ 1)
    (zero : 0 ≤ (0 : Rational) ∧ (0 : Rational) ≤ 1) (stage : Nat) :
    (outerFanFinish G cap bank index fan unit zero).2.2.input.sample stage =
      chartParameter G cap (queries G cap bank (cap.annularIndex index fan.castSucc) 1) stage :=
  (FaceQuery.chartParameter_annular G cap index fan.castSucc 1 0 unit zero
    (queries G cap bank (cap.annularIndex index fan.castSucc) 1) stage).symm

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
