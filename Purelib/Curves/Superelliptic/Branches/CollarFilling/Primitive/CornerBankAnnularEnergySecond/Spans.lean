module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.Annular
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Inner
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Integration.Energy.AffineTriangle.StarSubdivision
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankEnergy.Polynomial

/-! # Signed energy of the actual second strip face -/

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

/-- Zero lies in the unit interval. -/
private theorem zero_mem_unit : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1 := by
  decide

/-- One lies in the unit interval. -/
private theorem one_mem_unit : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1 := by
  decide

set_option cleanup.letToHave false in
/-- Closed statement that the unchanged second strip triangle pays the length of its actual inner side. -/
@[expose] public def second_corner_polynomial_energy_lower_of_spansStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    (polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long →
      let slope := Bounds.Box.denseLipschitzBound polynomial envelope
      let native := cap.annularIndex index (Fin.last (cap.interior + 1))
      let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
      normSq (point 0 - point 1) ≤ long ^ 2 →
      show Prop from -(slope * G.innerSecantScale * long) ≤
        polynomialCornerEnergy G cap bank polynomial sampleStage native

set_option cleanup.letToHave false in
/-- The unchanged second strip triangle pays the length of its actual inner side.

The two inner corner samples are the original retained endpoints at every
observation stage. The cyclic order is carried through the same primitive
triangle. The remaining side uses its supplied span.
-/
public theorem second_corner_polynomial_energy_lower_of_spans :
    second_corner_polynomial_energy_lower_of_spansStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index polynomial support envelope strict
    supportGap refines sampleStage _long longNonnegative _slope native point longSpan
  let polygon := G.polygon
  let collar := G.collar
  let position := Fin.cast collar.count_eq index
  let face := Fin.last (cap.interior + 1)
  let first := prepareAnnular G cap ⟨index, face⟩ 1 0 one_mem_unit zero_mem_unit
  let last := prepareAnnular G cap ⟨index, face⟩ 1 1 one_mem_unit one_mem_unit
  have firstRead : point 1 = Collar.innerPoint polygon collar position 0 :=
    (chartParameter_annular G cap bank index face 1 sampleStage).trans
      (AnnularQuery.second_inner_sample G cap index 0 one_mem_unit zero_mem_unit first sampleStage)
  have lastRead : point 2 = Collar.innerPoint polygon collar position 1 :=
    (chartParameter_annular G cap bank index face 2 sampleStage).trans
      (AnnularQuery.second_inner_sample G cap index 1 one_mem_unit one_mem_unit last sampleStage)
  have shortSpan : normSq (point 2 - point 1) ≤ G.innerSecantScale ^ 2 :=
    (congrArg₂ (fun target source => normSq (target - source)) lastRead firstRead).trans_le
      (G.innerSecant_normSq position)
  have inside (corner : Fin 3) : support.Contains (point corner) :=
    chartParameter_inside_support G cap (queries G cap bank native corner) strict supportGap sampleStage
  have signed := AffineTriangle.polynomial_energy_lower_of_squared_spans polynomial envelope
    (refines.contains (inside 1)) (refines.contains (inside 2)) (refines.contains (inside 0))
    G.innerSecantScale_nonnegative longNonnegative shortSpan longSpan
  change _ ≤ polynomialCornerEnergy G cap bank polynomial sampleStage native
  exact signed.trans_eq (AffineTriangle.primitiveTriangleEnergy_rotate _ _ _)

set_option cleanup.letToHave false in
/-- Closed statement that the unchanged primitive second strip triangle pays the length of its actual inner side. -/
@[expose] public def second_corner_primitive_energy_lower_of_spansStatement : Prop :=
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
    {requested : Fraction.Rational} {square : Box} {overlaps : BranchOverlaps cycle start square}
    {fineIdentified : fineSewing.Vertices fineVertices} {blockCount : Nat} {blockSizes : Nat → Nat}
    {blockTotal : Nat} {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
    (G : SeparatedBalancedPreparation cycle overlaps requested)
    {blockSize_eq : G.collar.count = blockSizes block.val}
    (cap : PreparedCap G common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long →
      let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
      let native := cap.annularIndex index (Fin.last (cap.interior + 1))
      let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage native
      let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
      normSq (point 0 - point 1) ≤ long ^ 2 →
      show Prop from -(slope * G.innerSecantScale * long) ≤
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))

set_option cleanup.letToHave false in
/-- The unchanged second strip triangle pays the length of its actual inner side.

The two inner corner samples are the original retained endpoints at every
observation stage. The cyclic order is carried through the same primitive
triangle. The remaining side uses its supplied span.
-/
public theorem second_corner_primitive_energy_lower_of_spans :
    second_corner_primitive_energy_lower_of_spansStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index _coefficients _rows _centerStage model
    primitive _support _envelope strict supportGap refines sampleStage long longNonnegative _slope native _values
    _point longSpan
  have paid := second_corner_polynomial_energy_lower_of_spans G cap bank index primitive.value
    strict supportGap refines sampleStage long longNonnegative longSpan
  exact paid.trans_eq (primitiveCornerEnergy_eq G cap bank (model := model) primitive sampleStage native).symm

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
