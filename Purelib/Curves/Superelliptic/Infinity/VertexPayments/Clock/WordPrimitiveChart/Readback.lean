module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitive.Chart
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Tactic.Ring

/-! # Read the paired parameter and signed primitive increments at two actual clocks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint)

namespace BoundaryGrid.SourceVertexPayments.ClockWord

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BoundaryGrid.SourceComponentSampling.BranchPayments retained saved.radius}
  {bank : BoundaryGrid.Fibres.ParameterBank saved requested}

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

/-- Read the original clock Point's reciprocal program in its selected component chart. -/
public def chartParameterAt {endpoints : List Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) : ChartParameter retained payments.values.endpoints.val.1.component :=
  ((pointAt payments word index).boundaryParameterIn (pointAt_component payments word index)).val

/-- The chart reader retains the original Point's full reciprocal program. -/
public theorem chartParameterAt_program {endpoints : List Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) :
    (chartParameterAt payments word index).val = (pointAt payments word index).boundaryParameter :=
  ((pointAt payments word index).boundaryParameterIn (pointAt_component payments word index)).property

/-- The chart reader keeps the actual stage sample of the signed word. -/
public theorem chartParameterAt_sample {endpoints : List Endpoint} (word : ClockWord payments endpoints)
    (index : Fin endpoints.length) (stage : Nat) :
    (chartParameterAt payments word index).val.sample stage = reciprocalAt payments word stage index :=
  congrArg (fun parameter : GeometricApproximation => parameter.sample stage)
    (chartParameterAt_program payments word index)

/-- Read the signed increment as the actual reciprocal reversal and ordinary forward increment.

The two selected positions read the original cached Points from the
same word. Both reciprocal evaluations use the same explicit stage.
-/
public theorem signed_increment_eq {endpoints : List Endpoint} (word : ClockWord payments endpoints)
    (first finish : Fin endpoints.length) (ordinary reciprocal : CoefficientPolynomial) (stage : Nat) :
    let value := signedPrimitiveReading payments word ordinary reciprocal stage
    let firstQ := (chartParameterAt payments word first).val.sample stage
    let finishQ := (chartParameterAt payments word finish).val.sample stage
    value finish - value first = (reciprocal.eval firstQ - reciprocal.eval finishQ) +
      (ordinary.eval (ordinaryAt payments word finish) - ordinary.eval (ordinaryAt payments word first)) := by
  intro value firstQ finishQ
  let x₀ : Canonical := ordinary.eval (ordinaryAt payments word first)
  let x₁ : Canonical := ordinary.eval (ordinaryAt payments word finish)
  let q₀ : Canonical := reciprocal.eval firstQ
  let q₁ : Canonical := reciprocal.eval finishQ
  have firstRead : value first = x₀ - q₀ :=
    congrArg (x₀ - reciprocal.eval ·) (chartParameterAt_sample payments word first stage).symm
  have finishRead : value finish = x₁ - q₁ :=
    congrArg (x₁ - reciprocal.eval ·) (chartParameterAt_sample payments word finish stage).symm
  have reorder (a b c d : Canonical) : (b - d) - (a - c) = (c - d) + (b - a) := by ring1
  exact (congrArg₂ (fun a b : Canonical => a - b) finishRead firstRead).trans (reorder x₀ x₁ q₀ q₁)

end BoundaryGrid.SourceVertexPayments.ClockWord
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
