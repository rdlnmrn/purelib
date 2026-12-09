module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant.Total
public import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation.InnerEdge
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Tactic.Ring
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions.Balanced
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Exact signed charge of the original annular row weights -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Rational.Order
open Purelib.Data.Rat.Fraction.Order

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

open BoundaryCurve.Preparation.StripCoordinate

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

set_option cleanup.letToHave false in
/-- Sum the actual annular short-side charges over the original joined row positions.

The two short weights use the same row and dyadic step. Their ordered
packet sums cancel the common subdivision count exactly.
-/
public theorem sum_annular_edge_charges
    (G : SeparatedBalancedPreparation cycle overlaps requested) (slope long : Fraction.Rational) :
    let collar := G.collar
    let charge (row : Fin collar.count) :=
      -(slope * outerSecantScale G (Fin.cast collar.count_eq row) * long + slope * G.innerSecantScale * long)
    let perimeter := sumFin (outerPacketScale cycle) +
      (cycle.edges.length : Fraction.Rational) * G.innerSecantCoefficient
    show Prop from sumFin charge = -(slope * long * perimeter) := by
  intro collar charge perimeter
  let outer := fun position => outerSecantScale G position
  have outerSum : sumFin (fun row : Fin collar.count => outer (Fin.cast collar.count_eq row)) =
      sumFin (outerPacketScale cycle) :=
    (sumFin_cast collar.count_eq outer).trans (sum_outerSecantScale G)
  have innerSum : sumFin (fun _ : Fin collar.count => G.innerSecantScale) =
      (cycle.edges.length : Fraction.Rational) * G.innerSecantCoefficient :=
    (sumFin_cast collar.count_eq (fun _ => G.innerSecantScale)).trans
      (sum_joinedHalfStep_mul G G.innerSecantCoefficient)
  calc
    _ = sumFin (fun row : Fin collar.count =>
        ((-slope) * long) * (outer (Fin.cast collar.count_eq row) + G.innerSecantScale)) :=
      sumFin_congr (fun _ => by dsimp only [charge]; ring1)
    _ = ((-slope) * long) * sumFin (fun row : Fin collar.count =>
        outer (Fin.cast collar.count_eq row) + G.innerSecantScale) := sumFin_mul_left _ _
    _ = ((-slope) * long) * perimeter :=
      congrArg (fun width => ((-slope) * long) * width) ((sumFin_add _ _).trans
        (congrArg₂ (· + ·) outerSum innerSum))
    _ = _ := by ring1

set_option cleanup.letToHave false in
/-- The original common direction coefficient pays every ordered coarse packet.

The bound uses the same retained coefficient fold before the local
dyadic depth. Each signed packet's original movement and inverse
margin are already included in that direction coefficient.
-/
public theorem outerPacketScale_sum_le_coefficient
    (G : SeparatedBalancedPreparation cycle overlaps requested) :
    let coefficient := G.localPreparation.balanced.1.val
    sumFin (outerPacketScale cycle) ≤ (cycle.edges.length : Fraction.Rational) * (coefficient + 1) := by
  intro coefficient
  let prepared := G.localPreparation.balanced.2.2.val
  have nonnegative : 0 ≤ coefficient := G.localPreparation.balanced.1.property.1.le
  have one : 1 ≤ coefficient + 1 :=
    ((Fraction.Field.zero_add 1).symm.le).trans (Arithmetic.add_le_add_right_direct nonnegative 1)
  have pointwise (packet : Fin cycle.edges.length) : outerPacketScale cycle packet ≤ coefficient + 1 :=
    Basic.max_le one (movement_le_coefficient_add_one prepared nonnegative
      (G.localPreparation.balanced.coefficient_le) packet)
  exact (IndexedBudget.sumFin_le pointwise).trans_eq
    (Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant _ _)

set_option cleanup.letToHave false in
/-- Squared inner edge scales retain one dyadic factor after summing the entire original row word. -/
public theorem sum_innerSecantScale_sq (G : SeparatedBalancedPreparation cycle overlaps requested) :
    let step := (1 / 2 : Fraction.Rational) ^ G.retainedPath.sampling.depth
    sumFin (fun _ : Fin G.polygon.joinedReadings.length => G.innerSecantScale ^ 2) =
      (cycle.edges.length : Fraction.Rational) * (G.innerSecantCoefficient ^ 2 * step) := by
  intro step
  let inner := G.innerSecantCoefficient
  have scalar : G.innerSecantScale ^ 2 = (inner ^ 2 * step) * step := by
    change (inner * step) ^ 2 = _
    ring1
  exact (sumFin_congr fun _ => scalar).trans (sum_joinedHalfStep_mul G (inner ^ 2 * step))

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
