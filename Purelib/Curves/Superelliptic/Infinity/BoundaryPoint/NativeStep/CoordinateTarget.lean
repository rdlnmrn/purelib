module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterFrames.Selected
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates

/-! # The same coordinate inverse at the signed target of a native move -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power (Frame)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Data.Gaussian.Norm.Basic (normSq)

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

/-- Read the actual constant-displacement inverse output at the native signed target Point.

The native step identifies the move's target label with the supplied
last Point. The same cached inverse bank and original target fibre
therefore give the last Point's selected parameter name at the paid
displacement. The inverse output remains available for finite samples.
-/
public def NativeStep.prepareCoordinateTarget
    {anchor : ComponentPoint saved payment source coordinates sheet requested Subdivision.Endpoint.first}
    {degree : Nat.Positive.RootDegree} {degree_eq : anchor.roots.degree.val = degree}
    {first : ComponentPoint saved payment source coordinates sheet requested firstEndpoint}
    {last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint}
    {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree}
    {parameterAt : Rational → Canonical}
    {parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹}
    {parameterLower : ∀ time, 0 ≤ time ∧ time ≤ 1 →
      saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time)}
    {firstFibre : ParameterBudget.Fibre budget parameterAt parameterLower firstEndpoint}
    {lastFibre : ParameterBudget.Fibre budget parameterAt parameterLower lastEndpoint}
    {moving : Frame.Move firstFibre.frame lastFibre.frame}
    (step : NativeStep anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving)
    (lastOriginal : OriginalFrame anchor degree degree_eq last budget parameterAt parameter_eq parameterLower lastFibre)
    (inverse : ParameterBudget.FibreAt.Coordinates firstFibre)
    (small : normSq (parameterAt lastEndpoint.parameter - parameterAt firstEndpoint.parameter) ≤ inverse.radius ^ 2) :
    (output : GeometricApproximation) × NamedEquivalent output.toApproximation.toNamed
      last.boundaryParameter.toApproximation.toNamed := by
  let firstSame := (first.roots.degree_eq anchor.roots).trans degree_eq
  let lastSame := (last.roots.degree_eq anchor.roots).trans degree_eq
  let sourceIndex := first.nativeIndex degree firstSame
  let targetIndex := last.nativeIndex degree lastSame
  have selected : moving.targetIndex sourceIndex = targetIndex := step.target_eq.symm.trans step.native_eq
  let sampled := inverse.prepareConstantMove moving sourceIndex small
  let output := sampled.2.2.2.1.val
  let named := sampled.2.2.2.2
  have actual := last.preparedParameter_equivalent degree lastSame (parameterAt lastEndpoint.parameter)
    (parameter_eq lastEndpoint.parameter) lastFibre lastOriginal
  have frame := congrArg (fun index : Fin degree.value =>
    ((lastFibre.frame.owners index).value lastFibre.original.1).name) selected
  exact ⟨output, named.trans (actual.transport frame.symm rfl)⟩

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
