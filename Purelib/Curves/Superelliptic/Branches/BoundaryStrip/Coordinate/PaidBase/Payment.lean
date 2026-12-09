module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.PaidBase
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # A shared stage for exact-host and inverse readings of the original strip -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Fraction.Order.Arithmetic
open Fraction.Order.Field
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Framed (ChartDomains)
variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.Polygon.BoundaryCurve

namespace Preparation

namespace StripCoordinate

variable {G : Collar.SeparatedBalancedPreparation cycle overlaps requested}
  {index : Fin G.polygon.joinedReadings.length}
  {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
  {prepared : Preparation G.polygon index time unit} {fibreTime : Fraction.Rational}

/-- The exact-host comparison and paid reading tails at one requested base tolerance. -/
@[expose] public def ExactBasePayment (retained : StripCoordinate G prepared fibreTime)
    (host : Canonical) (inputStart hostStart : Nat) (target : Fraction.Rational) : Type :=
  (compared : Comparison retained.coordinate.geometric.toApproximation
    (GeometricApproximation.exact host).toApproximation inputStart hostStart (target / 4)) ×
    Selection (4 * retained.coordinate.geometric.errorScale) compared.leftIndex (target / 2)

/-- Choose the original exact-host comparison once and pay the two coordinate reading tails. -/
public def prepareExactBasePayment (retained : StripCoordinate G prepared fibreTime)
    {host : Canonical} (matched : NamedEquivalent retained.image.1.name (Named.exact host))
    (inputStart hostStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    ExactBasePayment retained host inputStart hostStart target :=
  let compared := retained.compareExactBase matched inputStart hostStart (target / 4)
    (div_pos_direct positive (by decide))
  let scale := retained.coordinate.geometric.errorScale
  ⟨compared, Selection.build (4 * scale) (mul_nonneg_direct (by decide) retained.coordinate.geometric.errorScale_nonneg)
    compared.leftIndex (target / 2) (div_pos_direct positive (by decide))⟩

/-- The two inverse-coordinate reading tails have one linear quarter-radius scale. -/
private theorem paired_reading_scale (scale : Fraction.Rational) (stage : Nat) :
    2 * (scale * (quarterRadius 1 stage + quarterRadius 1 stage)) = quarterRadius (4 * scale) stage := by
  rw [quarterRadius_eq_mul_pow,
    quarterRadius_eq_mul_pow]
  ring1

/-- At every stage beyond the saved base payment the original strip reading pays its requested tolerance. -/
public theorem exactBasePayment_reading_lt (retained : StripCoordinate G prepared fibreTime)
    {host : Canonical} {inputStart hostStart stage : Nat} {target : Fraction.Rational}
    (paid : ExactBasePayment retained host inputStart hostStart target) (later : paid.2.stage ≤ stage) :
    normSq ((retained.coordinateAt stage).paidReading stage - host) < target := by
  have observed := retained.paid_reading_near_exact_base paid.1 (paid.2.lower.trans later) stage
  have accurate := paid.2.later_accurate later
  let scale := retained.coordinate.geometric.errorScale
  have read : 2 * (scale * (quarterRadius 1 stage + quarterRadius 1 stage) + target / 4) =
      quarterRadius (4 * scale) stage + target / 2 := by
    have half : 2 * (target / 4) = target / 2 := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      calc
        _ = target * (2 * (4 : Fraction.Rational)⁻¹) := by ring1
        _ = _ := congrArg (target * ·) (by decide)
    calc
      _ = 2 * (scale * (quarterRadius 1 stage + quarterRadius 1 stage)) + 2 * (target / 4) := by ring1
      _ = _ := congrArg₂ (· + ·) (paired_reading_scale scale stage) half
  have halves : target / 2 + target / 2 = target :=
    (show target / 2 + target / 2 = (target / 2) * 2 by ring1).trans
      (Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  exact observed.trans_lt (read.trans_lt ((add_lt_add_right_direct accurate (target / 2)).trans_eq halves))

end StripCoordinate
end Preparation
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
