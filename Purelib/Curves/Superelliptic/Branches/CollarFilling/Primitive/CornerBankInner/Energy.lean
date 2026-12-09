module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankInner.Orientation
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
public import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox.Taylor
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Data.Gaussian.Norm.Basic

/-! # Cubic signed loss at the original retained inner cap corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Energy
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

set_option cleanup.letToHave false in
/-- Closed statement that the three stationary primitive values of an inner cap face obey the cubic loss bound. -/
@[expose] public def inner_corner_primitive_energy_cubicStatement : Prop :=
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
    (bank : CornerBank G cap) (face : Fin (G.collar.count - 3 + 1))
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (span : Fraction.Rational),
      0 ≤ span →
      (1 + 2 * (primitive.onBox envelope).remainderBound) * span ≤ 1 →
      let taylor := primitive.onBox envelope
      let native := cap.innerFaceIndex face
      let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
      let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage native
      normSq (point 1 - point 0) ≤ span ^ 2 →
      normSq (point 2 - point 0) ≤ span ^ 2 →
      -((1 + 2 * taylor.remainderBound) *
          (2 * Bounds.Box.denseEvalNormMajorant model.polynomial envelope + 3) * span ^ 3) ≤
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))

set_option cleanup.letToHave false in
/-- The three stationary primitive values of an actual inner cap face satisfy the cubic signed loss bound.

The stored orientation and named support are properties of the original
query bank. The original primitive is certified on the containing box with
its same value polynomial and a box-specific remainder that pays the
three actual original parameter samples.
-/
public theorem inner_corner_primitive_energy_cubic :
    inner_corner_primitive_energy_cubicStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank face _coefficients _rows _centerStage
    model primitive _support envelope strict gap refines sampleStage span nonnegative unit taylor native point
    values secondSpan thirdSpan
  have same : primitive.value = taylor.value := (primitive.onBox_value envelope).symm
  have contained (corner : Fin 3) : envelope.Contains (point corner) :=
    refines.contains (chartParameter_inside_support G cap (queries G cap bank native corner) strict gap sampleStage)
  have observed (corner : Fin 3) : values corner = taylor.value.eval (point corner) :=
    (cornerValuesAt_get G cap (model := model) primitive (queries G cap bank) sampleStage native corner).trans
      (congrArg (fun polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial => polynomial.eval (point corner))
        same)
  have oriented := (inner_corner_area_positive G cap bank face sampleStage).le
  exact AffineTriangle.primitive_energy_lower_cubic taylor (contained 0) (contained 1) (contained 2)
    (observed 0) (observed 1) (observed 2) span nonnegative secondSpan thirdSpan oriented unit

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
