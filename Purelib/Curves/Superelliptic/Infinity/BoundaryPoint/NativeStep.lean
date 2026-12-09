module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Fields
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Native steps of signed boundary points

A native step retains the paid tail, its comparison, and the index
equations of one actual move between the original endpoint points.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace ComponentPoint

section NativeResult

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {firstEndpoint lastEndpoint : Subdivision.Endpoint}

section NativeStepMetadata

attribute [local irreducible] NativeStep.TailEquation NativeStep.TailInside NativeStep.ValueAgreement
  NativeStep.NamesRead NativeStep.Comparison
  NativeStep.TargetEquation NativeStep.NativeEquation
  NativeStep.PointAt NativeStep.DegreeRead NativeStep.BudgetAt
  NativeStep.ParameterLower NativeStep.EndpointFibre NativeStep.MoveBetween NativeStep.Index

set_option genInjectivity false in
/-- The actual moved target's saved quotient tail, physical comparison and native-index readback.

The original edge owns its same paid floor, contained geometric tail,
named comparison and actual native index. Its exact field equations
retain the original target matching, signed output, move and last Point;
no root, input, sample, comparison or continuation is prepared here.
-/
structure NativeStep
    (anchor : NativeStep.PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : NativeStep.DegreeRead anchor degree)
    (first : NativeStep.PointAt saved payment source coordinates sheet requested firstEndpoint)
    (last : NativeStep.PointAt saved payment source coordinates sheet requested lastEndpoint)
    (budget : NativeStep.BudgetAt saved degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : NativeStep.ParameterLower saved parameterAt)
    (firstFibre : NativeStep.EndpointFibre saved degree budget parameterAt parameterLower firstEndpoint)
    (lastFibre : NativeStep.EndpointFibre saved degree budget parameterAt parameterLower lastEndpoint)
    (moving : NativeStep.MoveBetween saved degree budget parameterAt parameterLower firstEndpoint lastEndpoint
      firstFibre lastFibre) where
  private mk ::
  /-- The same retained eventual sampling floor. -/
  floor : Nat
  /-- The same retained geometric target tail. -/
  tail : GeometricApproximation
  /-- This tail is the original moved candidate's tail at the saved floor. -/
  tail_eq : NativeStep.TailEquation anchor degree degree_eq first last budget parameterAt parameterLower
    firstFibre lastFibre moving floor tail
  /-- Every retained tail sample lies in the original physical source box. -/
  contained : NativeStep.TailInside (saved := saved) (source := source)
    (coordinates := coordinates) (sheet := sheet) tail
  /-- The same original candidate and signed output names, retained as actual values. -/
  names : Name.Basic.Named × Name.Basic.Named
  /-- The retained pair belongs to the original candidate and signed sample owners. -/
  names_eq : NativeStep.NamesRead anchor degree degree_eq first last budget parameterAt parameterLower
    firstFibre lastFibre moving names
  /-- The same operational comparison, indexed by the two retained name values. -/
  comparison : NativeStep.Comparison names
  /-- The same retained target native index. -/
  actual : NativeStep.Index degree
  /-- The saved index is the actual original move target. -/
  target_eq : NativeStep.TargetEquation anchor degree degree_eq first budget parameterAt parameterLower
    firstFibre lastFibre moving actual
  /-- The saved index is the last Point's original native index. -/
  native_eq : NativeStep.NativeEquation anchor degree degree_eq last actual

constructive_injectivity NativeStep

end NativeStepMetadata

namespace NativeStep

/-- Read the original candidate-to-physical agreement from its same retained comparison.

Only the two exact name readbacks change the comparison indices. The
original finite-request procedure and all of its selected indices are
returned unchanged; no program preparation or comparison request occurs.
-/
private def agreement
    {anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩}
    {degree : Nat.Positive.RootDegree}
    {degree_eq : DegreeRead anchor degree}
    {first : PointAt saved payment source coordinates sheet requested firstEndpoint}
    {last : PointAt saved payment source coordinates sheet requested lastEndpoint}
    {budget : BudgetAt saved degree}
    {parameterAt : Rational → Canonical}
    {parameterLower : ParameterLower saved parameterAt}
    {firstFibre : EndpointFibre saved degree budget parameterAt parameterLower firstEndpoint}
    {lastFibre : EndpointFibre saved degree budget parameterAt parameterLower lastEndpoint}
    {moving : MoveBetween saved degree budget parameterAt parameterLower firstEndpoint lastEndpoint
      firstFibre lastFibre}
    (value : ComponentPoint.NativeStep anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving) :
    ValueAgreement anchor degree degree_eq first last budget parameterAt parameterLower firstFibre lastFibre moving :=
  NamedEquivalent.transport
    (congrArg (fun names : Name.Basic.Named × Name.Basic.Named => names.1) value.names_eq)
    (congrArg (fun names : Name.Basic.Named × Name.Basic.Named => names.2) value.names_eq)
    value.comparison

/-- Assemble NativeStep from its same retained field values and original certificates.

The supplied floor, geometric tail, named comparison and actual finite
index are forwarded directly into the original tuple. All component and
program computations occur only in the exact field types; the constructor
calls no matching, continuation, sampling or numerical producer.
-/
def ofValues
    (anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : DegreeRead anchor degree)
    (first : PointAt saved payment source coordinates sheet requested firstEndpoint)
    (last : PointAt saved payment source coordinates sheet requested lastEndpoint)
    (budget : BudgetAt saved degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ParameterLower saved parameterAt)
    (firstFibre : EndpointFibre saved degree budget parameterAt parameterLower firstEndpoint)
    (lastFibre : EndpointFibre saved degree budget parameterAt parameterLower lastEndpoint)
    (moving : MoveBetween saved degree budget parameterAt parameterLower firstEndpoint lastEndpoint
      firstFibre lastFibre)
    (floor : Nat) (tail : GeometricApproximation)
    (tail_eq : TailEquation anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving
      floor tail)
    (contained : TailInside (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) tail)
    (names : Name.Basic.Named × Name.Basic.Named)
    (names_eq : NamesRead anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving names)
    (valueAgreement : NamedEquivalent names.1 names.2)
    (actual : Index degree)
    (target_eq : TargetEquation anchor degree degree_eq first budget parameterAt parameterLower
      firstFibre lastFibre moving actual)
    (native_eq : NativeEquation anchor degree degree_eq last actual) :
    ComponentPoint.NativeStep anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving :=
  { floor := floor
    tail := tail
    tail_eq := tail_eq
    contained := contained
    names := names
    names_eq := names_eq
    comparison := valueAgreement
    actual := actual
    target_eq := target_eq
    native_eq := native_eq }

/-- Read the exact supplied sampling floor from the assembled native step. -/
def ofValuesWithFloor
    (anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : DegreeRead anchor degree)
    (first : PointAt saved payment source coordinates sheet requested firstEndpoint)
    (last : PointAt saved payment source coordinates sheet requested lastEndpoint)
    (budget : BudgetAt saved degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ParameterLower saved parameterAt)
    (firstFibre : EndpointFibre saved degree budget parameterAt parameterLower firstEndpoint)
    (lastFibre : EndpointFibre saved degree budget parameterAt parameterLower lastEndpoint)
    (moving : MoveBetween saved degree budget parameterAt parameterLower firstEndpoint lastEndpoint
      firstFibre lastFibre)
    (floor : Nat) (tail : GeometricApproximation)
    (tail_eq : TailEquation anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving
      floor tail)
    (contained : TailInside (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) tail)
    (names : Name.Basic.Named × Name.Basic.Named)
    (names_eq : NamesRead anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving names)
    (valueAgreement : NamedEquivalent names.1 names.2)
    (actual : Index degree)
    (target_eq : TargetEquation anchor degree degree_eq first budget parameterAt parameterLower
      firstFibre lastFibre moving actual)
    (native_eq : NativeEquation anchor degree degree_eq last actual) :
    {step : ComponentPoint.NativeStep anchor degree degree_eq first last budget parameterAt parameterLower
      firstFibre lastFibre moving // step.floor = floor} :=
  ⟨ofValues anchor degree degree_eq first last budget parameterAt parameterLower firstFibre lastFibre moving
    floor tail tail_eq contained names names_eq valueAgreement actual target_eq native_eq, rfl⟩

end NativeStep

end NativeResult

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
