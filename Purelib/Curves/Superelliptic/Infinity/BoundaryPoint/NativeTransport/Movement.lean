module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Span
public import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # An executable strict comparison budget on the held native trace -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
namespace ComponentPoint

open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Rational.Budget
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}

namespace NativeTransport.WithChords

/-- The original finite count allocation strictly pays a linear trace remainder. -/
public theorem countError_lt (reserve : Rational) (positive : 0 < reserve) (count : Nat) :
    2 * ((count : Rational) * Aggregate.perTerm (reserve / 2) count) < reserve := by
  cases count with
  | zero =>
      exact (show 2 * ((0 : Rational) * Aggregate.perTerm (reserve / 2) 0) = 0 by ring1).trans_lt positive
  | succ count =>
      let size := ((count + 1 : Nat) : Rational)
      let share := Aggregate.perTerm (reserve / 2) (count + 1)
      have halfPositive := Field.div_pos_direct positive (by decide : (0 : Rational) < 2)
      have sizeOne : 1 ≤ size := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_succ (Nat.zero_le count))
      have sharePositive := Aggregate.perTerm_positive halfPositive (count + 1)
      have nonnegative := Arithmetic.mul_nonneg_direct ((by decide : (0 : Rational) ≤ 1).trans sizeOne)
        sharePositive.le
      have bounded : size * share ≤ size * (size * share) :=
        (Fraction.Field.one_mul _).symm.trans_le (Arithmetic.mul_le_mul_of_nonneg_right_direct sizeOne nonnegative)
      have paid := bounded.trans_lt (Aggregate.count_mul_perTerm_lt halfPositive (count + 1))
      exact (Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 2) paid).trans_eq
        ((Fraction.Field.mul_comm 2 (reserve / 2)).trans (Fraction.Field.div_mul_cancel_of_ne reserve 2 (by decide)))

set_option cleanup.letToHave false in
/-- Pay the exact original endpoint movement below its spatial charge plus the requested strict remainder.

The builder derives a finite observation allowance from the actual trace
count, pays the original comparison spine once, and retains the common
stage. The returned inequality uses the original affine span and the
native first and last W programs of that same retained point word.
-/
public def prepareEndpointMovement
    (anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first)
    (degree : Nat.Positive.RootDegree) (degree_eq : anchor.roots.degree.val = degree)
    (rightPoint : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.last)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (parameterAt : Rational → Canonical)
    (parameterRead : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (targets : List Subdivision.Endpoint)
    (points : WordEntries (saved := saved) (payment := payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) targets)
    (allowance tolerance : Rational) (firstStart sourceStart continuedStart lastStart : Nat)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt parameterRead
      targets points allowance)
    (held : NativeTransport.WithChords anchor degree degree_eq rightPoint budget parameterAt parameterRead
      targets points allowance actual tolerance firstStart sourceStart continuedStart lastStart)
    (reserve : Rational) (positive : 0 < reserve) :
    let trace := actual.2.2.2.2.2.1
    let entries := castWord trace.property.1.symm points
    let first := Subdivision.Endpoint.first
    let last := lastBoundaryParameter first anchor trace.val.targets entries
    let rate := NativeSteps.Chords.movementRate saved source
    {floor : Nat // ∀ stage, floor ≤ stage →
      coordinateLength (anchor.boundaryParameter.sample stage - last.sample stage) <
        2 * (rate * (trace.val.endpoint.parameter - first.parameter)) + reserve} := by
  dsimp only
  let first := Subdivision.Endpoint.first
  let fibre := actual.2.2.2.2.1.val
  let trace := actual.2.2.2.2.2.1
  let entries := castWord trace.property.1.symm points
  let error := Aggregate.perTerm (reserve / 2) trace.val.length
  let errorPositive : 0 < error := Aggregate.perTerm_positive (Field.div_pos_direct positive (by decide)) _
  let paid := NativeSteps.Chords.prepareMovement anchor degree degree_eq budget parameterAt parameterRead actual.1
    tolerance error errorPositive firstStart sourceStart continuedStart lastStart
    first anchor fibre trace.val entries held.1.1 held.2
  exact ⟨paid.val, fun stage later => by
    let rate := NativeSteps.Chords.movementRate saved source
    let spatial := rate * (trace.val.endpoint.parameter - first.parameter)
    let count := (trace.val.length : Rational)
    have measured := NativeSteps.Chords.endpointMovement_le degree budget parameterAt actual.1 rate error stage
      first anchor fibre trace.val entries (paid.property stage later)
    have remainder := countError_lt reserve positive trace.val.length
    have combined := (Arithmetic.add_lt_add_right_direct remainder (2 * spatial))
    have rearranged : 2 * (spatial + count * error) = 2 * (count * error) + 2 * spatial := by ring1
    have commuted : reserve + 2 * spatial = 2 * spatial + reserve := Fraction.Field.add_comm _ _
    exact (measured.trans_eq rearranged).trans_lt (combined.trans_eq commuted)⟩

end NativeTransport.WithChords
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
