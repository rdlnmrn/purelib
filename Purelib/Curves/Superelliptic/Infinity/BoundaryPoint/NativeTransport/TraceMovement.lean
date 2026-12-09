module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeSteps.Chords.Movement
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.TracePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord

/-! # Read and repay the complete original native-word movement at a common stage -/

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

set_option cleanup.letToHave false in
/-- The chosen floor pays a prescribed movement error across the actual complete native word. -/
@[expose] public def TraceMovement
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
    (allowance : Rational)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt parameterRead
      targets points allowance)
    (error : Rational) : Type :=
  let trace := actual.2.2.2.2.2.1
  let entries := castWord trace.property.1.symm points
  {floor : Nat // ∀ stage, floor ≤ stage →
    NativeSteps.Chords.MovementAt degree budget parameterAt actual.1 (NativeSteps.Chords.movementRate saved source)
      error stage Subdivision.Endpoint.first anchor actual.2.2.2.2.1.val trace.val entries}

set_option cleanup.letToHave false in
/-- Repay the original native endpoint comparisons once at a shared observation stage.

The selected stage certifies every retained original native step in the
same q trace. It uses the supplied saved payment and exact chord spine.
-/
public def prepareTraceMovement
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
    (allowance : Rational)
    (actual : ParameterTransport anchor rightPoint degree degree_eq budget parameterAt parameterRead
      targets points allowance)
    (value : NativeTransport anchor degree degree_eq rightPoint budget parameterAt parameterRead
      targets points allowance actual)
    (tolerance : Rational) (firstStart sourceStart continuedStart lastStart : Nat)
    (chords : NativeTransport.ChordSpine anchor degree degree_eq rightPoint budget parameterAt parameterRead
      targets points allowance actual value tolerance firstStart sourceStart continuedStart lastStart)
    (error : Rational) (positive : 0 < error) :
    TraceMovement anchor degree degree_eq rightPoint budget parameterAt parameterRead targets points allowance
      actual error :=
  let first := Subdivision.Endpoint.first
  let fibre := actual.2.2.2.2.1
  let trace := actual.2.2.2.2.2.1
  let entries := castWord trace.property.1.symm points
  NativeSteps.Chords.prepareMovement anchor degree degree_eq budget parameterAt parameterRead actual.1 tolerance error
    positive firstStart sourceStart continuedStart lastStart first anchor fibre.val trace.val entries value.1 chords

end NativeTransport.WithChords
end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
