module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Parameters.Fibre
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
import Purelib.Data.Fin.Product.Code

/-!
# Signed primitive increments on the retained annular outer wall

The actual saved cap queries use its zero-to-one face clocks. Their branch
observations lie in the same original cap square. The selected fine host
uses the reverse clock, so its native ordinary increment enters with the
opposite orientation.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive

set_option cleanup.letToHave false in
/-- Closed statement comparing original primitive increments at two observations of the shared outer wall edge. -/
@[expose] public def outer_primitive_errorStatement : Prop :=
  ∀ {sheets : Nat} {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
    {requested : Fraction.Rational} {overlaps : BranchOverlaps cycle start}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (index : Fin G.collar.count) (fan : Fin (cap.interior + 1))
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} (model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage)
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {ordinaryCoefficient : Basic.CanonicalCoefficients.CoefficientPolynomial} {ordinaryBox : Box}
    (ordinary : DensePrimitive ordinaryCoefficient ordinaryBox)
    (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
    (oneUnit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
    (first : AnnularQuery G cap ⟨index, fan.castSucc⟩ 0 0 zeroUnit zeroUnit)
    (last : AnnularQuery G cap ⟨index, fan.castSucc⟩ 1 0 oneUnit zeroUnit)
    (firstStage lastStage pointStage : Nat),
    centerStage ≤ pointStage →
    let outer := cap.subdivisionTail
    let entry := OuterSubdivision.entryAtCode G.polygon
      G.collar.count G.collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    let ordinaryStart := entry.hostPoint fine outer.spatial outer.words 0
    let ordinaryStop := entry.hostPoint fine outer.spatial outer.words 1
    let firstPoint := first.2.2.input.sample firstStage
    let lastPoint := last.2.2.input.sample lastStage
    let coordinate := first.2.2.coordinateAt firstStage
    ordinaryBox.Contains ordinaryStart → ordinaryBox.Contains ordinaryStop →
    normSq ((primitive.value.eval lastPoint - primitive.value.eval firstPoint) +
      (ordinary.value.eval ordinaryStop - ordinary.value.eval ordinaryStart)) ≤
      signedPullbackError primitive ordinary firstPoint lastPoint ordinaryStart ordinaryStop
        (coordinate.paidSlope.sample pointStage) (model.readingAt coordinate pointStage)
        (model.errorBound overlaps.cap.box)

set_option cleanup.letToHave false in
/-- Compare original primitive increments at two observations of the same native shared cap and ordinary edge.

The cap endpoint queries and their inverse caches remain original. The
ordinary evaluations use the selected fine host's native endpoints.
The retained cap-width error and both finite pullback defects remain
in the resulting squared-error estimate.
-/
public theorem outer_primitive_error : outer_primitive_errorStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested overlaps _fineIdentified _blockCount _blockSizes
    _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan _coefficients _rows _centerStage model primitive
    _ordinaryCoefficient _ordinaryBox ordinary zeroUnit oneUnit first last firstStage lastStage pointStage later
    _outer _entry _ordinaryStart _ordinaryStop firstPoint lastPoint coordinate ordinaryFirstInside ordinaryLastInside
  have firstClock : (parameters G cap first).2 = 1 :=
    fan_outer_fibre G cap index fan 0 zeroUnit zeroUnit first
  have lastClock : (parameters G cap last).2 = 1 :=
    fan_outer_fibre G cap index fan 1 oneUnit zeroUnit last
  have firstInside : overlaps.cap.box.Contains firstPoint := first.2.2.outer_inside firstClock firstStage
  have lastInside : overlaps.cap.box.Contains lastPoint := last.2.2.outer_inside lastClock lastStage
  exact model.signed_pullback_error primitive ordinary coordinate firstInside lastInside
    ordinaryFirstInside ordinaryLastInside pointStage later

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
