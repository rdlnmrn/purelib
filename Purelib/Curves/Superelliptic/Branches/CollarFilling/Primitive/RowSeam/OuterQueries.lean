module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.AnnularReadback
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction

/-! The two original outer corner queries on the signed row contact. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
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
    {square : Purelib.Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices}
    {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
    {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)

namespace FaceQuery

/-- The original two outer AnnularQuery types on one signed row contact. -/
@[expose] public def RowOuterQueries (index : Fin G.collar.count) : Type 2 :=
  let positive := G.polygon.joinedReadings_pos.trans_eq G.collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  AnnularQuery G cap ⟨index, Fin.last (cap.interior + 1)⟩ 0 0 zero zero ×
    AnnularQuery G cap ⟨next, (Fin.last cap.interior).castSucc⟩ 1 0 one zero

set_option cleanup.letToHave false in
/-- Read both outer annular corner queries from the supplied bank at their original signed source faces. -/
@[expose] public def rowOuterQueries (queries : CornerQueries G cap)
    (index : Fin G.collar.count) : RowOuterQueries G cap index :=
  let positive := G.polygon.joinedReadings_pos.trans_eq G.collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let before := Fin.last (cap.interior + 1)
  let after := (Fin.last cap.interior).castSucc
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  ⟨annular G cap index before 0 0 zero zero (queries (cap.annularIndex index before) 0),
    annular G cap next after 1 0 one zero (queries (cap.annularIndex next after) 1)⟩

set_option cleanup.letToHave false in
/-- Each retained outer chart parameter is its own signed row contact's actual input sample. -/
public theorem row_outer_parameters (queries : CornerQueries G cap)
    (index : Fin G.collar.count) (firstStage lastStage : Nat) :
    let contact := PreparedCapAt.rowContact G cap index
    let outer := rowOuterQueries G cap queries index
    chartParameter G cap (queries contact.left.source contact.left.last) firstStage =
        outer.1.2.2.input.sample firstStage ∧
      chartParameter G cap (queries contact.right.source contact.right.first) lastStage =
        outer.2.2.2.input.sample lastStage := by
  let positive := G.polygon.joinedReadings_pos.trans_eq G.collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let before := Fin.last (cap.interior + 1)
  let after := (Fin.last cap.interior).castSucc
  let zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  exact ⟨chartParameter_annular G cap index before 0 0 zero zero
      (queries (cap.annularIndex index before) 0) firstStage,
    chartParameter_annular G cap next after 1 0 one zero
      (queries (cap.annularIndex next after) 1) lastStage⟩

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
