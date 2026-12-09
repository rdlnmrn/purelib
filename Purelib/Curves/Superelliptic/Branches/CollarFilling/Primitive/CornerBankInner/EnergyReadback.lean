module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Inner
public import Purelib.Integration.Energy.AffineTriangle
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial

/-! # Exact energy of the retained inner cap triangle -/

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
open Purelib.Integration.Energy
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

set_option cleanup.letToHave false in
/-- Statement that the native inner-corner polynomial energy equals the retained filling triangle's energy. -/
@[expose] public def inner_corner_polynomial_energy_eq_triangleStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (face : Fin (G.collar.count - 3 + 1))
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial) (stage : Nat),
    let collar := G.collar
    let filled := cap.subdivisionTail.fillingTail.inner.2
    let points := fun vertex => Polygon.energyPrimitivePoint (polynomial.eval (collar.inner vertex))
    show Prop from polynomialCornerEnergy G cap bank polynomial stage (cap.innerFaceIndex face) =
      AffineTriangle.triangleEnergy points (filled.val.1.val.faces face)

set_option cleanup.letToHave false in
/-- The native inner-corner energy is the same retained filling triangle's energy.

The dependent corner bank reads the original stationary coordinates in
their stored orientation. They give the same primitive values at every
observation stage.
-/
public theorem inner_corner_polynomial_energy_eq_triangle :
    inner_corner_polynomial_energy_eq_triangleStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap bank face polynomial stage
    collar filled _points
  let point := fun corner => chartParameter G cap (queries G cap bank (cap.innerFaceIndex face) corner) stage
  let polygon := G.polygon
  let triangle := filled.val.1.val.faces face
  let a := collar.inner triangle.first
  let b := collar.inner triangle.second
  let c := collar.inner triangle.third
  have first := (chartParameter_inner G cap bank face (0 : Fin 3) stage).trans
    (InnerFilling.facePoint_eq polygon collar filled face 0 0)
  have second := (chartParameter_inner G cap bank face (1 : Fin 3) stage).trans
    (InnerFilling.facePoint_eq polygon collar filled face 1 0)
  have third := (chartParameter_inner G cap bank face (2 : Fin 3) stage).trans
    (InnerFilling.facePoint_eq polygon collar filled face 1 1)
  have firstRead : point 0 = a := first.trans (Affine.line_zero _ _)
  have secondRead : point 1 = b := second.trans
    ((Affine.Triangle.point_one a b c 0).trans (Affine.line_zero _ _))
  have thirdRead : point 2 = c := third.trans
    ((Affine.Triangle.point_one a b c 1).trans (Affine.line_one b c))
  let energy (x y z : Data.Gaussian.Basic.Canonical) := AffineTriangle.primitiveTriangleEnergy
    (Polygon.energyPrimitivePoint x) (Polygon.energyPrimitivePoint y) (Polygon.energyPrimitivePoint z)
  change energy (polynomial.eval (point 0)) (polynomial.eval (point 1)) (polynomial.eval (point 2)) =
    energy (polynomial.eval a) (polynomial.eval b) (polynomial.eval c)
  have firstValue := congrArg polynomial.eval firstRead
  have secondValue := congrArg polynomial.eval secondRead
  have thirdValue := congrArg polynomial.eval thirdRead
  calc
    _ = energy (polynomial.eval a) (polynomial.eval (point 1)) (polynomial.eval (point 2)) :=
      congrArg (fun x => energy x (polynomial.eval (point 1)) (polynomial.eval (point 2))) firstValue
    _ = energy (polynomial.eval a) (polynomial.eval b) (polynomial.eval (point 2)) :=
      congrArg (fun y => energy (polynomial.eval a) y (polynomial.eval (point 2))) secondValue
    _ = _ := congrArg (energy (polynomial.eval a) (polynomial.eval b)) thirdValue

set_option cleanup.letToHave false in
/-- Statement that the native inner-corner energy equals the retained filling triangle's energy. -/
@[expose] public def inner_corner_energy_eq_triangleStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (face : Fin (G.collar.count - 3 + 1))
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box) (stage : Nat),
    let collar := G.collar
    let filled := cap.subdivisionTail.fillingTail.inner.2
    let values :=
      cornerValuesAt G cap (model := model) primitive (queries G cap bank) stage (cap.innerFaceIndex face)
    let points := fun vertex => Polygon.energyPrimitivePoint (primitive.value.eval (collar.inner vertex))
    show Prop from AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
      (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) =
      AffineTriangle.triangleEnergy points (filled.val.1.val.faces face)

set_option cleanup.letToHave false in
/-- The native inner-corner energy is the same retained filling triangle's energy.

The dependent corner bank reads the original stationary coordinates in
their stored orientation. They give the same primitive values at every
observation stage.
-/
public theorem inner_corner_energy_eq_triangle : inner_corner_energy_eq_triangleStatement := by
  intro sheets DegreeShape curve neighborhoods higher original domains faces frames edges cells refined
    exteriors neighbors hole sewing vertices identified boundary continuations lifted base common fine
    fineExteriors fineSewing fineVertices cycle start requested square overlaps fineIdentified
    blockCount blockSizes blockTotal blockTotal_eq block G blockSize_eq cap bank face
    coefficients rows centerStage model primitive stage
  exact (primitiveCornerEnergy_eq G cap bank (model := model) primitive stage (cap.innerFaceIndex face)).trans
    (inner_corner_polynomial_energy_eq_triangle G cap bank face primitive.value stage)

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
