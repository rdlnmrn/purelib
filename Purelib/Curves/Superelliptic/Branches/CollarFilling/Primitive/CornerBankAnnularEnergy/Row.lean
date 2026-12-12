module
public import Purelib.Integration.Energy.AffineTriangle

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankAnnularEnergy.Fan
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.AnnularParameters.FanClock
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Support
import Purelib.Tactic.Ring

/-! # Count-independent signed loss of the actual annular row -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin
open Primitive.Certificate (DensePrimitive)
open Framed (ChartDomains)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace FaceQuery.CornerBank

/-- Combine a fan lower bound and final-slot lower bound into the full `(n + 1)`-slot sum bound. -/
private theorem sumFin_split_lower {n : Nat} {energy : Fin (n + 1) → Fraction.Rational}
    {firstBound secondBound : Fraction.Rational}
    (fanLoss : -firstBound ≤ sumFin (fun fan : Fin n => energy fan.castSucc))
    (secondLoss : -secondBound ≤ energy (Fin.last n)) :
    -(firstBound + secondBound) ≤ sumFin energy := by
  have split : sumFin energy = sumFin (fun fan : Fin n => energy fan.castSucc) + energy (Fin.last n) := by
    have partition := sumFin_split (left := n) (right := 1) energy
    have fanValues : sumFin (fun fan : Fin n => energy (Fin.castAdd 1 fan)) =
        sumFin (fun fan : Fin n => energy fan.castSucc) :=
      sumFin_congr (fun _ => rfl)
    have lastValue : sumFin (fun slot : Fin 1 => energy (Fin.natAdd n slot)) = energy (Fin.last n) := by
      rewrite [sumFin_succ]
      change energy (Fin.last n) + (0 : Fraction.Rational) = energy (Fin.last n)
      ring1
    exact partition.trans (congrArg₂ (· + ·) fanValues lastValue)
  calc
    -(firstBound + secondBound) = -firstBound + -secondBound := by ring1
    _ ≤ sumFin (fun fan : Fin n => energy fan.castSucc) + energy (Fin.last n) :=
      Arithmetic.add_le_add_direct fanLoss secondLoss
    _ = sumFin energy := split.symm

/-- Transport a primitive triangle energy lower bound along three equal corner values. -/
private theorem primitiveTriangleEnergy_lower_of_eq {bound : Fraction.Rational}
    {a0 a1 a2 b0 b1 b2 : Canonical}
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (lower : bound ≤ AffineTriangle.primitiveTriangleEnergy
      (Polygon.energyPrimitivePoint b0) (Polygon.energyPrimitivePoint b1) (Polygon.energyPrimitivePoint b2)) :
    bound ≤ AffineTriangle.primitiveTriangleEnergy
      (Polygon.energyPrimitivePoint a0) (Polygon.energyPrimitivePoint a1) (Polygon.energyPrimitivePoint a2) := by
  rw [h0, h1, h2]
  exact lower

set_option cleanup.letToHave false in
/-- Closed statement that the full native annular row has a signed loss independent of its fan child count. -/
@[expose] public def annular_row_primitive_energy_lowerStatement : Prop :=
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
    (bank : CornerBank G cap) (index : Fin G.collar.count)
    {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
    {centerStage : Nat} {model : rows.BranchPolynomial overlaps.cap.center.coordinate centerStage}
    (primitive : DensePrimitive model.polynomial overlaps.cap.box)
    {support envelope : Box},
    overlaps.cap.box.StrictInterior support →
    overlaps.cap.radius ≤ Box.Interior.strictBoxGap overlaps.cap.box support →
    support.Refines envelope →
    ∀ (sampleStage : Nat) (long : Fraction.Rational),
      0 ≤ long → support.diagonalSq ≤ long ^ 2 →
      let position := Fin.cast G.collar.count_eq index
      let short := BoundaryCurve.Preparation.StripCoordinate.outerSecantScale G position
      let slope := Bounds.Box.denseLipschitzBound primitive.value envelope
      let values := cornerValuesAt G cap (model := model) primitive (queries G cap bank) sampleStage
      let energy (slot : Fin (cap.interior + 2)) :=
        let ordered := values (cap.annularIndex index slot)
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (ordered 0))
          (Polygon.energyPrimitivePoint (ordered 1)) (Polygon.energyPrimitivePoint (ordered 2))
      let entry := AnnularQuery.fanEntry G cap index
      let point (fan : Fin (cap.interior + 1)) (corner : Fin 3) :=
        chartParameter G cap (queries G cap bank (cap.annularIndex index fan.castSucc) corner) sampleStage
      (∀ fan, normSq (point fan 1 - point fan 0) ≤ (short * ((entry fan).right - (entry fan).left)) ^ 2) →
      -(slope * short * long + slope * support.diagonalSq) ≤ sumFin energy

set_option cleanup.letToHave false in
/-- The full native annular row has a signed loss independent of its number of fan children.

The fan terms use the exact reversed child clock partition and the same
original corner table at the paid sample stage. The unchanged second
strip face adds one box-diagonal term.
-/
public theorem annular_row_primitive_energy_lower :
    annular_row_primitive_energy_lowerStatement := by
  intro _sheets _DegreeShape _curve _neighborhoods _higher _original _domains _faces _frames _edges _cells _refined
    _exteriors _neighbors _hole _sewing _vertices _identified _boundary _continuations _lifted _base _common _fine
    _fineExteriors _fineSewing _fineVertices _cycle _start _requested _square _overlaps _fineIdentified _blockCount
    _blockSizes _blockTotal _blockTotal_eq _block G _blockSize_eq cap bank index _coefficients _rows _centerStage model
    primitive support envelope strict supportGap refines sampleStage long longNonnegative diagonal _position _short
    slope values energy _entry _fanPoint shortSpans
  let final := Fin.last (cap.interior + 1)
  let native := cap.annularIndex index final
  let point := fun corner => chartParameter G cap (queries G cap bank native corner) sampleStage
  have inSupport (corner : Fin 3) : support.Contains (point corner) :=
    chartParameter_inside_support G cap (queries G cap bank native corner) strict supportGap sampleStage
  have reading (corner : Fin 3) : values native corner = primitive.value.eval (point corner) :=
    cornerValuesAt_get G cap (model := model) primitive (queries G cap bank) sampleStage native corner
  have secondLoss : -(slope * support.diagonalSq) ≤ energy final :=
    primitiveTriangleEnergy_lower_of_eq (reading 0) (reading 1) (reading 2)
      (AffineTriangle.polynomial_energy_lower_of_span primitive.value envelope
        (refines.contains (inSupport 0)) (refines.contains (inSupport 1)) (refines.contains (inSupport 2))
        (support.normSq_sub_le_diagonalSq (inSupport 1) (inSupport 0))
        (support.normSq_sub_le_diagonalSq (inSupport 2) (inSupport 0)))
  exact sumFin_split_lower
    (annular_fan_primitive_energy_lower G cap bank index (model := model) primitive strict supportGap refines
      sampleStage long longNonnegative diagonal shortSpans)
    secondLoss

end FaceQuery.CornerBank
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
