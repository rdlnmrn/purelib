module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Move
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Geometric
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Process.Apart.Possible
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Nat.Positive
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation.OuterRadius
open Purelib.Polynomial

/-!
# Native step fields for signed boundary points

These field types identify the original endpoint points, retained fibres,
move and value readbacks of one native boundary step.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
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

namespace NativeStep

/-- The same retained Point value at one original signed-source endpoint. -/
@[expose] def PointAt
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source))
    (sheet : Fin sheets) (requested : Nat) (endpoint : Subdivision.Endpoint) :=
  ComponentPoint saved payment source coordinates sheet requested endpoint

/-- The anchor's original degree readback at the supplied common positive degree. -/
@[expose] def DegreeRead
    (anchor : PointAt saved payment source coordinates sheet requested ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree) : Prop :=
  anchor.roots.degree.val = degree

/-- The original q budget under the same retained boundary quadrance bounds. -/
@[expose] def BudgetAt (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (degree : Nat.Positive.RootDegree) :=
  ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹ (saved.framed.bank.radius ^ 2)⁻¹ degree

/-- The original pointwise lower bound on the supplied retained parameter program. -/
@[expose] def ParameterLower (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (parameterAt : Rational → Canonical) : Prop :=
  ∀ time, 0 ≤ time ∧ time ≤ 1 → saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq (parameterAt time)

/-- The same whole prepared q fibre at an original endpoint of the supplied program. -/
@[expose] def EndpointFibre (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (degree : Nat.Positive.RootDegree) (budget : BudgetAt saved degree)
    (parameterAt : Rational → Canonical) (parameterLower : ParameterLower saved parameterAt)
    (endpoint : Subdivision.Endpoint) :=
  ParameterBudget.Fibre budget parameterAt parameterLower endpoint

/-- The actual positive move between the same two retained endpoint-fibre frames. -/
@[expose] def MoveBetween (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (degree : Nat.Positive.RootDegree) (budget : BudgetAt saved degree)
    (parameterAt : Rational → Canonical) (parameterLower : ParameterLower saved parameterAt)
    (firstEndpoint lastEndpoint : Subdivision.Endpoint)
    (firstFibre : EndpointFibre saved degree budget parameterAt parameterLower firstEndpoint)
    (lastFibre : EndpointFibre saved degree budget parameterAt parameterLower lastEndpoint) :=
  Frame.Move firstFibre.frame lastFibre.frame

/-- The original native label type at the same retained positive q degree. -/
@[expose] def Index (degree : Nat.Positive.RootDegree) := Fin degree.value

/-- The exact original candidate-tail equation for one retained native move.

This proposition is the original NativeStep tail field, including the same
component/native-position casts and cached candidate entry. It introduces
no geometric value or preparation.
-/
@[expose] def TailEquation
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
    (floor : Nat) (tail : GeometricApproximation) : Prop :=
  let component := anchor.position.val.1
  let firstSame := (first.roots.degree_eq anchor.roots).trans degree_eq
  let lastSame := (last.roots.degree_eq anchor.roots).trans degree_eq
  let target := moving.targetIndex (first.nativeIndex degree firstSame)
  let actualTarget := Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) lastSame.symm) target
  let position := Fin.cast (last.roots.degree.property.trans
    (prepared.components.component_length component).symm) actualTarget
  let label := Matching.labelAt last.matched ⟨component, position⟩
  let candidate := (Matching.get last.matched label).samples.val
  tail = candidate.tail floor

/-- The exact original physical source-box condition on the supplied retained tail. -/
@[expose] def TailInside (tail : GeometricApproximation) : Prop :=
  ∀ stage, (Occurrence.Coordinates.sourceBox (saved.occurrences.get source) coordinates sheet).Contains
    (tail.sample stage)

/-- The exact retained q-fibre frame identity at one original Point endpoint.

The canonical degree comparison and parameter equality are specialized
inside this proposition. Its arguments are only the original retained
owners, functions and fibre; no frame or proof argument is recomputed by
a caller applying this type view.
-/
@[expose] def OriginalFrame {endpoint : Subdivision.Endpoint}
    (anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : DegreeRead anchor degree)
    (entry : PointAt saved payment source coordinates sheet requested endpoint)
    (budget : BudgetAt saved degree)
    (parameterAt : Rational → Canonical)
    (parameter_eq : ∀ time, parameterAt time = ((saved.occurrences.get source).point time)⁻¹)
    (parameterLower : ParameterLower saved parameterAt)
    (fibre : EndpointFibre saved degree budget parameterAt parameterLower endpoint) : Prop :=
  fibre.original = entry.frameAt degree
    ((entry.roots.degree_eq anchor.roots).trans degree_eq)
      (parameterAt endpoint.parameter) (parameter_eq endpoint.parameter)

/-- The original native-index readback at one retained source Point position.

This is the same scalar finite-index equality, with its canonical degree
comparison and cast proof computed inside the exact proposition type.
-/
private def SourceIndexRead {endpoint : Subdivision.Endpoint}
    (anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : DegreeRead anchor degree)
    (entry : PointAt saved payment source coordinates sheet requested endpoint)
    (position : Fin (prepared.components.component anchor.position.val.1).2.labels.length) : Prop :=
  entry.nativeIndex degree ((entry.roots.degree_eq anchor.roots).trans degree_eq) =
    Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value)
      ((entry.roots.degree_eq anchor.roots).trans degree_eq)) (entry.roots.nativeIndex anchor.position.val.1 position)

/-- The original target-position readback for the same retained q move.

The proposition retains both original Points and fibres and the actual
move. Its two canonical degree comparisons and finite-index cast remain
inside this view rather than nested in a consumer's binder type.
-/
private def TargetIndexRead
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
    (position : Fin (prepared.components.component anchor.position.val.1).2.labels.length) : Prop :=
  Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value)
    ((last.roots.degree_eq anchor.roots).trans degree_eq)) (last.roots.nativeIndex anchor.position.val.1 position) =
      moving.targetIndex (first.nativeIndex degree ((first.roots.degree_eq anchor.roots).trans degree_eq))

/-- The original progressive unit-output type over supplied actual parameter input values.

All original polynomial, site, ambient, track and neighborhood parents are
retained. The input and its original box-membership proof are supplied
values, so no Point selector, output cast or preparation is required.
-/
@[expose] def UnitOutput
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    (inside : ∀ stage, (charts.coordinates component).box.Contains (input.sample stage)) : Type 1 :=
  RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
    (polynomial := curve.infinityPolynomial curve.infinityBasePower) (degree := curve.rootDegree)
    (count := 0) (site := charts.site.val) (ambient := (charts.realization component).val.1)
    (track := (charts.realization component).val.2.1) (neighborhood := (charts.realization component).val.2.2)
    (charts.coordinates component) input inside

/-- The same synchronized quotient identity over the supplied actual input, apartness and unit output.

This exact proposition retains the complete original Progressive parents
and actual geometric output. It adds no stream, certificate or output
transport; the original caller supplies those same saved values directly.
-/
@[expose] def UnitValueEquation
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (input : GeometricApproximation)
    (inside : ∀ stage, (charts.coordinates component).box.Contains (input.sample stage))
    (output : UnitOutput charts component input inside)
    (apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (value : GeometricApproximation) : Prop :=
  let actual := RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.geometric
    (polynomial := curve.infinityPolynomial curve.infinityBasePower) (degree := curve.rootDegree)
    (count := 0) (site := charts.site.val) (ambient := (charts.realization component).val.1)
    (track := (charts.realization component).val.2.1) (neighborhood := (charts.realization component).val.2.2)
    (coordinates := charts.coordinates component) (input := input) (inside := inside) output
  value = Infinity.valueSamples (sheets := sheets) curve input apart actual

/-- The supplied unit margin is the original component neighborhood's retained separation margin. -/
@[expose] def UnitMarginRead
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (margin : Rational) : Prop :=
  margin = (charts.realization component).val.2.2.sourceSeparation.margin

/-- The supplied spatial coefficient reads the original unit boxes and actual balanced polynomial value. -/
@[expose] def SpatialRead
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    (charts : ComponentCoordinates prepared)
    (component : Fin prepared.components.components.length) (balanced : CoefficientPolynomial)
    (floor margin spatial : Rational) : Prop :=
  let lower := min 1 (floor / 4)
  let unit := charts.coordinates component
  spatial = 2 *
    (inverseSlope unit.box.normSqBound lower curve.infinityRootPower * unit.inverse.state.box.normSqBound +
      16 * (lower ^ curve.infinityRootPower)⁻¹ * denseLipschitzBound balanced unit.box / margin)

/-- The supplied residual coefficient has the same retained floor, root power and unit margin. -/
@[expose] def ResidualRead (power : Nat) (floor margin residual : Rational) : Prop :=
  let lower := min 1 (floor / 4)
  residual = 32 * (lower ^ power)⁻¹ / margin

/-- The supplied bound is the same original signed inverse's retained boundary value. -/
@[expose] def SourceBoundRead
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {source : Fin saved.sources.positions.length}
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (bound : Rational) : Prop :=
  let occurrence := saved.occurrences.get source
  let inverse := coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)
  bound = inverse.state.localOwner.clearance.bound

/-- The supplied slope is the original physical power polynomial's bound on that same inverse box. -/
@[expose] def SourceSlopeRead
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {source : Fin saved.sources.positions.length}
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (slope : Rational) : Prop :=
  let occurrence := saved.occurrences.get source
  let inverse := coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)
  slope = denseLipschitzBound
    (Power.Gaussian.rootPolynomial (curve.polynomial.eval occurrence.entry.1.first) curve.rootDegree)
    inverse.state.box

/-- The original paid scalar cost fits the same supplied physical bound and slope values. -/
@[expose] def SourcePaymentRead (spatial residual margin allowance bound slope : Rational) : Prop :=
  (256 * spatial / margin + 12 * spatial + 2 * residual + 2) * allowance < (bound / 16) / slope

/-- The exact floor and contained quotient-tail fields of the original native-step result.

The supplied value is the same retained target quotient program. This
view names only the existing tuple prefix and its original physical
source-box predicate; it adds no sample, comparison or preparation.
-/
@[expose] def ValueTail (value : GeometricApproximation) :=
  (floor : Nat) × {tail : GeometricApproximation // tail = value.tail floor ∧
    TailInside (saved := saved) (source := source) (coordinates := coordinates) (sheet := sheet) tail}

/-- The original candidate and signed physical output names of the same retained native move.

The source position, actual move target and matching select the same
cached candidate program. The second program is read from the original
signed samples; neither program is prepared or sampled by this view.
-/
@[expose] def valueNames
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
      firstFibre lastFibre) : Name.Basic.Named × Name.Basic.Named :=
  let component := anchor.position.val.1
  let firstSame := (first.roots.degree_eq anchor.roots).trans degree_eq
  let lastSame := (last.roots.degree_eq anchor.roots).trans degree_eq
  let target := moving.targetIndex (first.nativeIndex degree firstSame)
  let actualTarget := Fin.cast (congrArg (fun degree : Nat.Positive.RootDegree => degree.value) lastSame.symm) target
  let position := Fin.cast (last.roots.degree.property.trans
    (prepared.components.component_length component).symm) actualTarget
  let label := Matching.labelAt last.matched ⟨component, position⟩
  let candidate := (Matching.get last.matched label).samples.val
  let output := Occurrence.Samples.geometric (time := lastEndpoint.parameter) (inside := lastEndpoint.inside)
    last.readings
  ⟨candidate.toApproximation.toNamed, output.toApproximation.toNamed⟩

/-- The original candidate-to-physical named agreement of one retained native move.

Both names are those of NativeStep itself. This exact field type adds no
comparison, request, sample function or cache.
-/
@[expose] def ValueAgreement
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
      firstFibre lastFibre) :=
  let names := valueNames anchor degree degree_eq first last budget parameterAt parameterLower
    firstFibre lastFibre moving
  NamedEquivalent names.1 names.2

/-- The retained name pair is exactly the original candidate and signed physical output pair. -/
@[expose] def NamesRead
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
    (names : Name.Basic.Named × Name.Basic.Named) : Prop :=
  names = valueNames anchor degree degree_eq first last budget parameterAt parameterLower
    firstFibre lastFibre moving

/-- The original operational comparison over the two retained native-step name values.

This exact field type retains the same finite-request procedure and both
name owners. It adds no data, request or conversion of the comparison.
-/
@[expose] def Comparison (names : Name.Basic.Named × Name.Basic.Named) :=
  NamedEquivalent names.1 names.2

/-- The actual target index is the one computed by the same original move. -/
@[expose] def TargetEquation
    (anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : DegreeRead anchor degree)
    (first : PointAt saved payment source coordinates sheet requested firstEndpoint)
    (budget : BudgetAt saved degree)
    (parameterAt : Rational → Canonical)
    (parameterLower : ParameterLower saved parameterAt)
    (firstFibre : EndpointFibre saved degree budget parameterAt parameterLower firstEndpoint)
    (lastFibre : EndpointFibre saved degree budget parameterAt parameterLower lastEndpoint)
    (moving : MoveBetween saved degree budget parameterAt parameterLower firstEndpoint lastEndpoint
      firstFibre lastFibre)
    (actual : Index degree) : Prop :=
  actual = moving.targetIndex
    (first.nativeIndex degree ((first.roots.degree_eq anchor.roots).trans degree_eq))

/-- The actual target index is the last Point's original native index. -/
@[expose] def NativeEquation
    (anchor : PointAt saved payment source coordinates sheet requested
      ⟨0, by constructor <;> decide⟩)
    (degree : Nat.Positive.RootDegree)
    (degree_eq : DegreeRead anchor degree)
    (last : PointAt saved payment source coordinates sheet requested lastEndpoint)
    (actual : Index degree) : Prop :=
  actual = last.nativeIndex degree ((last.roots.degree_eq anchor.roots).trans degree_eq)

end NativeStep

end NativeResult

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
