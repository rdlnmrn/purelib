module

import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Pullback
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.AnnularQueries
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Observations
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive.Pullback
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates.Primitive
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Data.Fin.Product.Code

open Purelib.Approximation

open Purelib.Roots.Continuation

/-!
# Signed increments against the paid ordinary leaf primitives
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Roots
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

open BoundaryCurve
open Purelib.Data.Fin.Product
open Purelib.Geometry.Rational.Polygon.Collar
open Purelib.Polynomial.Dense.Gaussian

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Purelib.Integration.Polynomial.Gaussian.Cell.Primitive
open CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements LeafPrimitives)

attribute [local irreducible]
  LeafModels
  LeafRefinements
  LeafRefinements.stage
  LeafPrimitives
  Curve.RowPolynomials.BoundaryPrimitive
  Curve.RowPolynomials.BoundaryPrimitive.primitive
  Curve.RowPolynomials.BoundaryPrimitive.polynomial
  RefinedEntry.hostPrimitive
  RefinedEntry.hostPoint
  signedPullbackError

set_option cleanup.letToHave false in
/-- Closed statement comparing the cap primitive with the paid ordinary primitive of the same fine host. -/
@[expose] public def outer_leaf_primitive_errorStatement : Prop :=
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
    {coordinates : CellMeshes.Refinement.Coordinates fine}
    {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {current ordinarySeed : Nat}
    {models : LeafModels coordinates sources current ordinarySeed}
    {tolerance : Fraction.Rational}
    {paid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models tolerance}
    (primitives : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models paid.stage),
    sources.depth ≤ cells.depth + common →
    ∀ (zeroUnit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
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
      let firstPoint := first.2.2.input.sample firstStage
      let lastPoint := last.2.2.input.sample lastStage
      let coordinate := first.2.2.coordinateAt firstStage
      normSq ((primitive.value.eval lastPoint - primitive.value.eval firstPoint) +
        entry.hostPrimitiveIncrement outer.spatial outer.words primitives) ≤
        entry.hostPullbackError outer.spatial outer.words primitives primitive
          firstPoint lastPoint (coordinate.paidSlope.sample pointStage)
          (model.readingAt coordinate pointStage) (model.errorBound overlaps.cap.box)

set_option cleanup.letToHave false in
/-- Compare the cap primitive with the paid ordinary primitive of the same original fine host.

The saved host owner selects the original ordinary cell, leaf and sheet.
The endpoints are its exact native clocks and both lie in that saved
primitive's domain. The estimate retains the branch width error and
both finite pullback defects.
-/
public theorem outer_leaf_primitive_error : outer_leaf_primitive_errorStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap index fan _coefficients _rows _centerStage
    model primitive _coordinates _savedPolynomial _constants _ceiling _sources _current _ordinarySeed models
    _tolerance _paid primitives ordered zeroUnit oneUnit first last firstStage lastStage pointStage later outer
    entry _firstPoint _lastPoint _coordinate
  have inside := entry.host_primitive_ends_inside outer.spatial outer.words models ordered
  exact outer_primitive_error G cap index fan model primitive
    (entry.hostPrimitive outer.spatial outer.words primitives).primitive zeroUnit oneUnit first last
    firstStage lastStage pointStage later inside.1 inside.2

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.AnnularQuery

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
