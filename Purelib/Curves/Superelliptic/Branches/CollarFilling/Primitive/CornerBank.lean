module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction

/-! Materialized stationary corner queries on the original retained cap faces. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable
    {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
    {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

/-- The original face-query type at one stationary corner. -/
@[expose] public def CornerQueryAt (face : Fin cap.triangles.length) (corner : Fin 3) : Type 2 :=
  let clocks := SourceEdge.cornerClocks corner corner 0
  let units := SourceEdge.cornerClocks_unit corner corner
    (show 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
  FaceQuery G cap face clocks.1 clocks.2 units.1 units.2

/-- Prepare the original cap-face query at a bounded stationary corner. -/
public def prepareCorner : CornerQueries G cap := fun face corner =>
  let clocks := SourceEdge.cornerClocks corner corner 0
  let units := SourceEdge.cornerClocks_unit corner corner
    (show 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
  prepareFace G cap face clocks.1 clocks.2 units.1 units.2

/-- The stored queries of a cap's original faces and stationary corners.

Every bounded pair retains the full original face query and its exact
identity to preparation at that face's stationary corner clocks.
-/
@[expose] public def CornerBank : Type 4 :=
  {entries : DependentVector fun face : Fin cap.triangles.length =>
    DependentVector fun corner : Fin 3 => CornerQueryAt G cap face corner //
    ∀ face corner, (entries.get face).get corner = prepareCorner G cap face corner}

/-- Materialize each of the three original queries on each saved cap face once. -/
public def prepareCornerBank : CornerBank G cap :=
  let row (face : Fin cap.triangles.length) : DependentVector (CornerQueryAt G cap face) :=
    DependentVector.ofFn (prepareCorner G cap face)
  let entries := DependentVector.ofFn row
  ⟨entries, fun face corner =>
    (congrArg (fun stored => stored.get corner) (DependentVector.ofFn_get row face)).trans
      (DependentVector.ofFn_get (prepareCorner G cap face) corner)⟩

namespace CornerBank

/-- Read the original corner-query function from the supplied stored bank. -/
public def queries (bank : CornerBank G cap) : CornerQueries G cap :=
  fun face corner => (bank.val.get face).get corner

/-- Each read returns the original preparation at the same native face and stationary clocks. -/
public theorem queries_eq_prepareFace (bank : CornerBank G cap)
    (face : Fin cap.triangles.length) (corner : Fin 3) :
    let clocks := SourceEdge.cornerClocks corner corner 0
    let units := SourceEdge.cornerClocks_unit corner corner
      (show 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 from ⟨by decide, by decide⟩)
    queries G cap bank face corner = prepareFace G cap face clocks.1 clocks.2 units.1 units.2 :=
  bank.property face corner

end CornerBank

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
