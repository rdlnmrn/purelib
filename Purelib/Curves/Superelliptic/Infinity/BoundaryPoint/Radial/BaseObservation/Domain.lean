module

public import Purelib.Curves.Superelliptic.Infinity.Coordinates
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.BaseObservation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Named.Domain
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.InverseModel
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Square.Centered

/-! # A retained boundary observation pays both endpoints of an affine chord in the same inverse domain -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_zero normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Geometry.Rational.Box.Square.Centered (centeredBox_contains_of_normSq_sub_le)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Overlap (AtPoint)
open Overlap.Neighborhood (AtCoordinates)
open Overlap.Neighborhood.AtCoordinates (Inverse)
open Overlap.Neighborhood.AtCoordinates.Inverse (Domain)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- The original paid boundary sample lies strictly in its selected component coordinate square. -/
public theorem boundaryParameter_strict_coordinates
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    (charts.coordinates entry.component).box.StrictContains (entry.boundaryParameter.sample stage) :=
  let strict := payment.inside_seed entry.component (entry.boundaryParameter_commonBox stage)
  let refines := (retained.seed entry.component).domain_refines
  ⟨refines.1.trans_lt strict.1, strict.2.1.trans_le refines.2.1,
    refines.2.2.1.trans_lt strict.2.2.1, strict.2.2.2.trans_le refines.2.2.2⟩

/-- The same lower quadrance payment makes the original boundary sample nonzero. -/
public theorem boundaryParameter_nonzero
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) :
    entry.boundaryParameter.sample stage ≠ 0 :=
  let paid := entry.boundaryParameter_base_error stage
  fun zero => (paid.1.trans_le paid.2.1).ne' ((congrArg normSq zero).trans normSq_zero)

/-- Prepare an affine inverse domain at the same original paid boundary parameter sample.

The signed point determines the component and actual parameter program.
Its outer request supplies strict containment, and its original lower
quadrance proves the exact sample is nonzero before selecting the inverse.
-/
public def prepareBoundaryInverseDomain
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage floor : Nat) :
    let bank := charts.coordinates entry.component
    let point := entry.boundaryParameter.sample stage
    let strict := entry.boundaryParameter_strict_coordinates stage
    let nonzero := entry.boundaryParameter_nonzero stage
    (anchor : {value : AtPoint.PreparedCoordinates curve bank point strict.contains nonzero //
      floor ≤ value.2.floor}) ×
      (region : AtCoordinates curve bank anchor.val) ×
      (inverse : Inverse region) × Domain inverse :=
  let strict := entry.boundaryParameter_strict_coordinates stage
  charts.prepareInverseDomain entry.component (entry.boundaryParameter.sample stage) strict.contains
    (entry.boundaryParameter_nonzero stage) strict floor

/-- The same paid boundary observation and a short spatial chord give both actual domain endpoint memberships.

The inverse domain is centered at the affine image of this exact retained
parameter sample. Its original base error and the directed chord's
squared width are both charged before deriving the two containments.
-/
public theorem inverseDomain_chord_ends
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (stage : Nat)
    {inside : (charts.coordinates entry.component).box.Contains (entry.boundaryParameter.sample stage)}
    {nonzero : entry.boundaryParameter.sample stage ≠ 0}
    {anchor : AtPoint.PreparedCoordinates curve (charts.coordinates entry.component)
      (entry.boundaryParameter.sample stage) inside nonzero}
    {region : AtCoordinates curve (charts.coordinates entry.component) anchor} {inverse : Inverse region}
    (domain : Domain inverse) (last : Canonical)
    (paid : 2 * (normSq (last - entry.point.val) + quarterRadius (2 * (entry.boundaryBaseErrorScale + 1)) stage)
      ≤ domain.radius ^ 2) :
    domain.box.Contains entry.point.val ∧ domain.box.Contains last := by
  let first := entry.point.val
  let center := inverse.center
  let error := quarterRadius (2 * (entry.boundaryBaseErrorScale + 1)) stage
  let width := normSq (last - first)
  have firstNear : normSq (first - center) ≤ error :=
    (normSq_sub_symm first center).trans_le (entry.boundaryParameter_base_error stage).2.2
  have contained (point : Canonical) (widthBound : normSq (point - first) ≤ width) :
      domain.box.Contains point :=
    centeredBox_contains_of_normSq_sub_le domain.radius_positive.le
      ((normSq_sub_le_via point first center).trans
        ((mul_le_mul_of_nonneg_left_direct (add_le_add_direct widthBound firstNear) (by decide)).trans paid))
  have firstWidth : normSq (first - first) ≤ width :=
    ((congrArg normSq (Purelib.Data.Gaussian.Basic.sub_self first)).trans normSq_zero).trans_le (normSq_nonneg _)
  exact ⟨contained first firstWidth, contained last (Purelib.Data.Rat.Fraction.Order.Basic.le_refl _)⟩

/-- The original moving parameter tail lies in the same overlap region when its retained error pays the radius.

The centered region belongs to the exact retained parameter sample at the
same numerical stage. The clamp reads only original later samples, and
the original quarter allowance pays every one of them.
-/
public theorem inverseRegion_boundaryTail_inside
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (stage : Nat)
    {inside : (charts.coordinates entry.component).box.Contains (entry.boundaryParameter.sample stage)}
    {nonzero : entry.boundaryParameter.sample stage ≠ 0}
    {anchor : AtPoint.PreparedCoordinates curve (charts.coordinates entry.component)
      (entry.boundaryParameter.sample stage) inside nonzero}
    (region : AtCoordinates curve (charts.coordinates entry.component) anchor)
    (paid : quarterRadius entry.boundaryParameter.errorScale stage ≤ region.radius ^ 2) :
    ∀ index, region.box.Contains ((entry.boundaryParameter.tail stage).sample index) := by
  intro index
  let parameter := entry.boundaryParameter
  have ordered : stage ≤ max stage index :=
    (Purelib.Data.Nat.Order.max_eq_natMax stage index).symm ▸ Purelib.Data.Nat.Order.le_max_left stage index
  have distance := (parameter.later_close ordered).trans paid
  exact centeredBox_contains_of_normSq_sub_le region.radius_positive.le
    ((congrArg (fun value => normSq (value - parameter.sample stage))
      (GeometricApproximation.tail_sample parameter stage index)).trans_le distance)

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
