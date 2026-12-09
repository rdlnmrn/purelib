module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header

/-! # The original mixed disk model's error at an actual moving boundary sample -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open Purelib.Data.Gaussian.Norm.Basic (normSq)

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- Evaluate the original infinity row polynomials on this signed Point's synchronized parameter and unit sample.

The retained position selects the same q input and progressive inverse
output as the original paired affine names. All denominator powers use
one actual reading of that unit program at the supplied stage.
-/
@[expose] public def mixedBoundaryReading
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) : Canonical :=
  let position := entry.position.val
  let unit := (Inputs.get entry.inputs position.1 position.2).geometric.sample stage
  let parameter := entry.boundaryParameter.sample stage
  sumFin fun row => (retained.weighted.val row).eval parameter * (unit⁻¹) ^ (row.val + 1)

set_option cleanup.letToHave false in
/-- Pay the disk model coefficient against the actual synchronized moving q and unit reading of the signed Point.

The model and sampling stages retain their independent error scales.
The actual selected position supplies the same original progressive unit,
and the Point's retained parameter-domain law pays the numerical input.
-/
public theorem mixedBoundaryReading_error
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    {modelStage : Nat} (mixed : retained.Mixed entry.position.val.1 modelStage)
    (stage : Nat) (paid : (retained.request entry.position.val.1).stage ≤ stage) :
    normSq (mixed.polynomial.eval (entry.boundaryParameter.sample stage) - entry.mixedBoundaryReading stage) ≤
      quarterRadius (retained.modelScale entry.position.val.1) modelStage +
        quarterRadius (retained.readingScale entry.position.val.1) stage := by
  let position := entry.position.val
  let component := position.1
  let label := entry.roots.nativeIndex component position.2
  let input := Inputs.parameter entry.inputs label
  let output := Inputs.get entry.inputs component position.2
  let domain := (retained.seed component).domain
  have inputRead : entry.boundaryParameter = input :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  let owned := entry.boundaryParameterIn entry.position_component.symm
  have sampleRead : owned.val.val.sample stage = input.sample stage :=
    congrArg (fun value : GeometricApproximation => value.sample stage) (owned.property.trans inputRead)
  have inside : domain.Contains (input.sample stage) :=
    (congrArg domain.Contains sampleRead).mp (owned.val.property stage)
  have bound := retained.mixed_uniform_error component modelStage mixed output stage paid inside
  have scalarRead := congrArg (fun value : GeometricApproximation => value.sample stage) inputRead
  let unit := output.geometric.sample stage
  let law (parameter : Canonical) :=
    normSq (mixed.polynomial.eval parameter -
      sumFin (fun row => (retained.weighted.val row).eval parameter * (unit⁻¹) ^ (row.val + 1))) ≤
      quarterRadius (retained.modelScale component) modelStage +
        quarterRadius (retained.readingScale component) stage
  exact (congrArg law scalarRead).mpr bound

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
