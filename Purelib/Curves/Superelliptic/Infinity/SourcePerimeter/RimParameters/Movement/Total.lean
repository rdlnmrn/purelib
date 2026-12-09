module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Length
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.Refinement
import Purelib.Tactic.Ring

/-! # The radius-independent sum of the actual original native spatial length rates -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentPoint.NativeSteps.Chords (movementRate)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- The actual spatial rate sum over the original signed base word is independent of the radius.

The bound reads every saved original occurrence, and the original
square length cancels the inverse radius in the native movement rate.
-/
public theorem sum_movementRate (saved : BoundaryGrid retained neighborhoods higher movementStart) :
    sumFin (movementRate saved) = 512 := by
  let bank := saved.framed.bank
  let weight := fun source : Fin saved.sources.positions.length =>
    let key := (saved.occurrences.get source).key
    coordinateLength (key.2 - key.1)
  let factor : Rational := 64 * bank.radius⁻¹
  have whole := sumFin_mul_left factor weight
  have native := saved.occurrences.sum_key_coordinateLength
  have inverse := Fraction.Field.inv_mul_cancel bank.radius bank.radius_positive.ne'
  calc
    sumFin (movementRate saved) = factor * sumFin weight := whole
    _ = factor * (8 * bank.radius) := congrArg (factor * ·) native
    _ = (64 * 8) * (bank.radius⁻¹ * bank.radius) := by dsimp only [factor]; ring1
    _ = 512 := (congrArg ((64 * 8 : Rational) * ·) inverse).trans (by decide +kernel)

/-- The spatial charge of every original temporal child on one complete signed source word.

The finite double sum uses the saved outer occurrences and the exact
ordered original unit intervals at the selected refinement depth.
Each original source contributes its full affine span once.
-/
public theorem sum_dyadicMovementRates (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (depth : Nat) :
    let intervals := Subdivision.dyadicEdges depth .first .last
    sumFin (fun source : Fin saved.sources.positions.length =>
      sumFin (fun child : Fin intervals.length =>
        2 * (movementRate saved source * ((intervals.get child).right.parameter -
          (intervals.get child).left.parameter)))) = 1024 := by
  intro intervals
  let width (child : Fin intervals.length) :=
    (intervals.get child).right.parameter - (intervals.get child).left.parameter
  have unit : sumFin width = (1 : Rational) := by
    exact (Subdivision.dyadicEdges_sum_widths depth .first .last).trans (by decide +kernel)
  have row (source : Fin saved.sources.positions.length) :
      sumFin (fun child => 2 * (movementRate saved source * width child)) = 2 * movementRate saved source :=
    (sumFin_mul_left (2 : Rational) (fun child => movementRate saved source * width child)).trans
      (congrArg (2 * ·) ((sumFin_mul_left (movementRate saved source) width).trans
        ((congrArg (movementRate saved source * ·) unit).trans
          (by ring1))))
  exact (sumFin_congr row).trans
    ((sumFin_mul_left (2 : Rational) (movementRate saved)).trans
      ((congrArg (2 * ·) (sum_movementRate saved)).trans (by decide +kernel)))

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
