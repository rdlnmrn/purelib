module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive

/-! # Radial interpolation of a retained infinity point on the signed perimeter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors
  (Occurrence)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- The parameter program used by the actual selected affine image pair. -/
@[expose] public def boundaryParameter
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    GeometricApproximation :=
  let position := Matching.position entry.matched entry.label
  Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots position.1 position.2)

/-- The radial parameter from the original component center to the same retained boundary point.

The selected signed match determines the exact original parameter program.
Each stage interpolates its sample in the same closed chart box, without
preparing another boundary parameter or choosing a different root label.
-/
public def radialParameter (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (radial : Rational) : GeometricApproximation :=
  let center := GeometricApproximation.exact charts.site.val.center
  let difference := entry.boundaryParameter.sub center
  center.add ((GeometricApproximation.exact (⟨radial, 0⟩ : Canonical)).mul difference)

/-- The radial parameter reads the same selected boundary sample at every original stage. -/
private theorem radialParameter_sample
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (radial : Rational) (stage : Nat) :
    (entry.radialParameter radial).sample stage =
      Affine.line charts.site.val.center (entry.boundaryParameter.sample stage - charts.site.val.center) radial :=
  rfl

/-- At every stage radial interpolation scales the same selected native parameter sample from zero. -/
public theorem radialParameter_scale_sample
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (radial : Rational) (stage : Nat) :
    let position := Matching.position entry.matched entry.label
    let original := Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots position.1 position.2)
    (entry.radialParameter radial).sample stage = Scale.scale radial (original.sample stage) := by
  let rim := entry.boundaryParameter.sample stage
  have center : charts.site.val.center = 0 := (congrArg (fun site => site.center) charts.site.property).trans rfl
  have affine : Affine.line 0 (rim - 0) radial = Scale.scale radial rim := by
    change (0 : Canonical) + (⟨radial, 0⟩ : Canonical) * (rim - 0) = _
    rw [Basic.sub_zero, Basic.zero_add]
    exact Scale.scalar_mul_eq_scale radial rim
  exact (entry.radialParameter_sample radial stage).trans
    ((congrArg (fun value => Affine.line value (rim - value) radial) center).trans affine)

/-- The apex reads the original retained component center at every sample stage. -/
public theorem radialParameter_zero_sample
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    (entry.radialParameter 0).sample stage = charts.site.val.center :=
  (entry.radialParameter_sample 0 stage).trans (Affine.line_zero _ _)

/-- The rim reads the same selected infinity parameter program used by the original paired affine images. -/
public theorem radialParameter_one_sample
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    let position := Matching.position entry.matched entry.label
    (entry.radialParameter 1).sample stage =
      (Inputs.parameter entry.inputs (Roots.nativeIndex entry.roots position.1 position.2)).sample stage :=
  (entry.radialParameter_sample 1 stage).trans (Affine.line_one _ _)

/-- The full radial segment stays in the inverse box of the same retained infinity component. -/
public theorem radialParameter_inside (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (radial : Rational) (inside : 0 ≤ radial ∧ radial ≤ 1) (stage : Nat) :
    (charts.coordinates entry.component).box.Contains ((entry.radialParameter radial).sample stage) := by
  let position := Matching.position entry.matched entry.label
  have componentRead : position.1 = entry.component :=
    (congrArg (fun value => value.1) entry.selected_position).trans entry.position_component
  have membership := Inputs.inside entry.inputs
    (Roots.nativeIndex entry.roots position.1 position.2) position.1 stage
  have finish : (charts.coordinates entry.component).box.Contains (entry.boundaryParameter.sample stage) :=
    Eq.mp (congrArg (fun component => (charts.coordinates component).box.Contains
      (entry.boundaryParameter.sample stage)) componentRead) membership
  have segment := Box.contains_line (charts.coordinates entry.component).center_inside finish inside
  exact Eq.mpr (congrArg (charts.coordinates entry.component).box.Contains (entry.radialParameter_sample radial stage))
    segment

/-- Prepare an interior radial point with the original infinity component's inverse bank.

Both radial endpoints already have their saved unit programs. A strictly
interior clock retains one interpolated parameter and one native inverse
input preparation before any stage is read from that same component.
-/
public def prepareRadialInterior (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (radial : Rational) (inside : 0 < radial ∧ radial < 1) :
    (parameter : {value : GeometricApproximation // value = entry.radialParameter radial}) ×
      Coordinates.Progressive.InputPreparation (charts.coordinates entry.component) parameter.val (fun stage =>
        Eq.mpr (congrArg (fun value : GeometricApproximation =>
          (charts.coordinates entry.component).box.Contains (value.sample stage)) parameter.property)
          (entry.radialParameter_inside radial ⟨inside.1.le, inside.2.le⟩ stage)) :=
  let parameter := entry.radialParameter radial
  let component := entry.component
  let actual := charts.realization component
  let polynomial := retained.polynomial
  let samples := Coordinates.Progressive.prepareInput polynomial.val polynomial.property curve.rootDegree
    charts.site.val actual.val.1 (charts.coordinates component) parameter
    (entry.radialParameter_inside radial ⟨inside.1.le, inside.2.le⟩)
  ⟨⟨parameter, rfl⟩, samples⟩

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
