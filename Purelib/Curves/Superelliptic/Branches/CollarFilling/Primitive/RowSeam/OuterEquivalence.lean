module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParametersRowSeam.Contact
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Contact
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Rat.Fraction

/-! An executable tolerance request on the two original outer row-contact sample programs. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Geometry.Rational.Polygon
open Framed (ChartDomains)
open PuncturedFaces

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

variable {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges} {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined} {neighbors : faces.HoleNeighborBank}
  {hole : Fin faces.holes.length} {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine} {cycle : lifted.Cycle base} {start : Nat}
  {requested : Fraction.Rational} {square : Purelib.Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

set_option cleanup.letToHave false in
/-- Compare the actual outer sample programs on the two saved sides of a row join.

The two stationary queries keep their original packet preparations. The
retained cap endpoint bank supplies the native seam comparison, and the
existing strip comparison reads both original inputs.
-/
public def row_outer_inputs_equivalent
    (G : SeparatedBalancedPreparation cycle overlaps requested)
      {blockSize_eq : G.collar.count = blockSizes block.val}
      (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
        blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count)
    (zero : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (first : AnnularQuery G cap ⟨index, Fin.last (cap.interior + 1)⟩ 0 0 zero zero)
    (last :
      let positive := G.polygon.joinedReadings_pos.trans_eq
        G.collar.count_eq.symm
      AnnularQuery G cap ⟨Successor.cyclicSuccessor positive index, (Fin.last cap.interior).castSucc⟩
        1 0 one zero) :
    Equivalent first.2.2.input.toApproximation last.2.2.input.toApproximation := by
  let polygon := G.polygon
  let collar := G.collar
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let firstIndex := Fin.cast collar.count_eq index
  let lastIndex := Fin.cast collar.count_eq next
  have contact := row_contact_parameters G cap index zero one first last
  exact BoundaryCurve.Preparation.StripCoordinate.inputs_equivalent_of_contact G cap.stages.bank
    firstIndex lastIndex first.2.1 last.2.1
    first.2.2 last.2.2 first.1.val.property.2 last.1.val.property.2 contact.1 contact.2

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
