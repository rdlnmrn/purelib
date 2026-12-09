module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularContact.Row
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.AnnularReadback
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Inner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.FanSeam.InnerCorner
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Geometry
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.Ring

/-! The native row-contact increment after exact cancellation of its inner corner. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Topology.Surface.Sewing
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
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

set_option cleanup.letToHave false in
/-- The two inner corners of the actual original row contact read the same exact parameter.

Fibre zero removes either outer approximation. The two original
triangle queries both read the saved inner vertex at the cyclic join.
-/
public theorem row_inner_corners (queries : CornerQueries G cap)
    (index : Fin G.collar.count) (stage : Nat) :
    let contact := PreparedCapAt.rowContact G cap index
    chartParameter G cap (queries contact.left.source contact.left.first) stage =
      chartParameter G cap (queries contact.right.source contact.right.last) stage := by
  intro contact
  let polygon := G.polygon
  let collar := G.collar
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let next := Successor.cyclicSuccessor positive index
  let before := Fin.last (cap.interior + 1)
  let after := Fin.last cap.interior
  let one : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := ⟨by decide, by decide⟩
  let first : FaceQuery G cap (cap.annularIndex index before) 1 1 one one :=
    queries (cap.annularIndex index before) 2
  let last : FaceQuery G cap (cap.annularIndex next after.castSucc) 1 1 one one :=
    queries (cap.annularIndex next after.castSucc) 2
  let firstQuery := annular G cap index before 1 1 one one first
  let lastQuery := annular G cap next after.castSucc 1 1 one one last
  have firstSample := (chartParameter_annular G cap index before 1 1 one one first stage).trans
    (AnnularQuery.second_inner_sample G cap index 1 one one firstQuery stage)
  have lastSample := (chartParameter_annular G cap next after.castSucc 1 1 one one last stage).trans
    (AnnularQuery.fan_anchor_sample G cap next after one lastQuery stage)
  have castNext {m n : Nat} (same : m = n) (posM : 0 < m) (posN : 0 < n) (i : Fin m) :
      Fin.cast same (Successor.cyclicSuccessor posM i) =
        Successor.cyclicSuccessor posN (Fin.cast same i) := by
    cases same
    rfl
  let source := Fin.cast collar.count_eq index
  let target := Fin.cast collar.count_eq next
  have successor : target = Successor.cyclicSuccessor polygon.joinedReadings_pos source :=
    castNext collar.count_eq positive polygon.joinedReadings_pos index
  have finish := (Collar.inner_point_eq polygon collar source 1).trans (Affine.line_one _ _)
  have start := (Collar.inner_point_eq polygon collar target 0).trans (Affine.line_zero _ _)
  change chartParameter G cap first stage = chartParameter G cap last stage
  exact firstSample.trans
    (finish.trans ((congrArg collar.inner successor.symm).trans (start.symm.trans lastSample.symm)))

set_option cleanup.letToHave false in
/-- The two native row increments of one fixed primitive equal the signed outer residual at any common sample stage.

The old second-face increment runs from inner to outer. The successor
fan's increment runs from outer to inner. The exact shared inner
parameter cancels and the two actual outer readings keep their signs.
-/
public theorem row_increment_at_eq_outer {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (index : Fin G.collar.count) (sampleStage : Nat) :
    let contact := PreparedCapAt.rowContact G cap index
    let values := cornerValuesAt G cap primitive queries sampleStage
    contact.left.increment values + contact.right.increment values =
      values contact.left.source contact.left.last - values contact.right.source contact.right.first := by
  intro contact values
  have inner : values contact.left.source contact.left.first = values contact.right.source contact.right.last :=
    (cornerValuesAt_get G cap primitive queries sampleStage contact.left.source contact.left.first).trans
      ((congrArg primitive.value.eval (row_inner_corners G cap queries index sampleStage)).trans
        (cornerValuesAt_get G cap primitive queries sampleStage contact.right.source contact.right.last).symm)
  change (values contact.left.source contact.left.last - values contact.left.source contact.left.first) +
    (values contact.right.source contact.right.last - values contact.right.source contact.right.first) =
    values contact.left.source contact.left.last - values contact.right.source contact.right.first
  rw [inner]
  ring1

set_option cleanup.letToHave false in
/-- The same-stage increments across a native row cut equal its signed outer residual.

The old second-face increment runs from inner to outer. The successor
fan's increment runs from outer to inner. The exact shared inner
parameter cancels and the two actual outer readings keep their signs.
-/
public theorem row_increment_eq_outer {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {stage : Nat}
    {model : rows.BranchPolynomial overlaps.cap.center.coordinate stage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    (queries : CornerQueries G cap) (index : Fin G.collar.count) :
    let contact := PreparedCapAt.rowContact G cap index
    let values := cornerValues G cap primitive queries
    contact.left.increment values + contact.right.increment values =
      values contact.left.source contact.left.last - values contact.right.source contact.right.first := by
  intro contact values
  change (values contact.left.source contact.left.last - values contact.left.source contact.left.first) +
    (values contact.right.source contact.right.last - values contact.right.source contact.right.first) =
    values contact.left.source contact.left.last - values contact.right.source contact.right.first
  dsimp only [values]
  rw [cornerValues_at_model_stage, cornerValues_at_model_stage]
  exact row_increment_at_eq_outer G cap primitive queries index stage

end FaceQuery

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
