module

public import Purelib.RootIsolation.Power.Mesh.Sewing.Queries
public import Purelib.RootIsolation.Power.MeshCoords.InverseModel.Boundary
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Common domains for retained seam models

The paired query supplies two independently prepared boundary models. Their
saved centers agree, and the smaller of their original radii determines a
common square contained in both original domains.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Seam

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Box.Square
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}

namespace QueriesAt

variable {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
  {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
  {lastCoordinates : Mesh.Coordinates otherMesh}
  {firstLocation : EntryLocation firstCoordinates seam.first.1}
  {lastLocation : EntryLocation lastCoordinates seam.last.1}
  {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- The two original actual-query boundary preparations with their independent original parents.

This exact product stores the two original existing preparation values.
The source query pair, sheets, clocks, coordinate banks and comparison
channels remain the original QueriesAt value; no second Model datatype,
atlas or analytic matching certificate is introduced.
-/
@[expose] def BoundaryPreparation
    (queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit)
    (firstCurrent firstStart lastCurrent lastStart : Nat) : Type :=
  QueryAt.BoundaryPreparation queries.firstQuery firstCurrent firstStart ×
    QueryAt.BoundaryPreparation queries.lastQuery lastCurrent lastStart

/-- Prepare each original saved Y query's open-domain Model once and retain both results.

The two programs, coordinate caches, sheets and scalar requests are kept
independent. Their actual returned values feed the two original boundary
factories directly. Neither the seam nor either query is prepared again.
-/
def prepareBoundary
    (queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit)
    (firstCurrent firstStart lastCurrent lastStart : Nat) :
    BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart :=
  let first := QueryAt.prepareBoundary queries.firstQuery firstCurrent firstStart
  let last := QueryAt.prepareBoundary queries.lastQuery lastCurrent lastStart
  ⟨first, last⟩

namespace BoundaryPreparation

variable {queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
    firstLocation lastLocation sheet time unit}
  {firstCurrent firstStart lastCurrent lastStart : Nat}

/-- The two saved centers agree by the actual retained x comparison channel.

Only the Gaussian base point is identified. Both original Y programs,
source/sheet labels, inverse banks and boundary Models remain independent.
-/
theorem centers_eq
    (prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart) :
    prepared.1.center = prepared.2.center :=
  prepared.1.center_eq.trans (queries.input_point_eq.trans prepared.2.center_eq.symm)

/-- The actual common centered square and scalar radius derived from both original boundary Models. -/
@[expose] def CommonDomain
    (prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart) : Type :=
    (radius : {value : Fraction.Rational //
      value = min prepared.1.aligned.domain.1.val prepared.2.aligned.domain.1.val ∧ 0 < value}) ×
    {box : Box // box = Centered.Affine.centeredSquare prepared.1.center
      radius.val radius.property.2.le ∧ box.Proper ∧
      box.Refines prepared.1.aligned.domain.2.val ∧ box.Refines prepared.2.aligned.domain.2.val ∧
      box.Contains prepared.1.center}

/-- The centered square refines both saved domains when its radius fits their two radii.

The original domain readbacks and the equality of their centers transfer the
scalar radius comparisons to the same retained boxes.
-/
private theorem commonSquareBounds (center otherCenter : Canonical)
    (radius firstRadius lastRadius : Fraction.Rational)
    (positive : 0 < radius) (firstPositive : 0 < firstRadius) (lastPositive : 0 < lastRadius)
    (firstBound : radius ≤ firstRadius) (lastBound : radius ≤ lastRadius) (firstBox lastBox : Box)
    (first_eq : firstBox = Centered.Affine.centeredSquare center firstRadius firstPositive.le)
    (last_eq : lastBox = Centered.Affine.centeredSquare otherCenter lastRadius lastPositive.le)
    (centers : center = otherCenter) :
    let box := Centered.Affine.centeredSquare center radius positive.le
    box.Proper ∧ box.Refines firstBox ∧ box.Refines lastBox ∧ box.Contains center := by
  subst otherCenter
  subst firstBox
  subst lastBox
  let box := Centered.Affine.centeredSquare center radius positive.le
  have nested {outerRadius : Fraction.Rational} (nonnegative : 0 ≤ outerRadius) (bound : radius ≤ outerRadius) :
      box.Refines (Centered.Affine.centeredSquare center outerRadius nonnegative) :=
    ⟨Arithmetic.sub_le_sub_left_direct bound _, Arithmetic.add_le_add_direct (Basic.le_refl _) bound,
      Arithmetic.sub_le_sub_left_direct bound _, Arithmetic.add_le_add_direct (Basic.le_refl _) bound⟩
  exact ⟨Centered.centeredSquare_proper center positive, nested firstPositive.le firstBound,
    nested lastPositive.le lastBound, Centered.centeredSquare_contains_center center radius positive.le⟩

/-- Materialize one positive common square from the two actual saved Model radii.

The original x channel supplies exact center agreement. Both domain
containments are derived from their original centered-square readbacks;
no caller supplies a common-domain or analytic matching certificate.
The two original Y preparations and Model values are read, not rebuilt.
-/
def prepareCommonBox
    (prepared : BoundaryPreparation queries firstCurrent firstStart lastCurrent lastStart) :
    CommonDomain prepared := by
  let first := prepared.1
  let last := prepared.2
  let firstDomain := first.aligned.domain
  let lastDomain := last.aligned.domain
  let radius := min firstDomain.1.val lastDomain.1.val
  have positive : 0 < radius := Basic.lt_min firstDomain.1.property.2 lastDomain.1.property.2
  let box := Centered.Affine.centeredSquare first.center radius positive.le
  have bounds := commonSquareBounds first.center last.center radius firstDomain.1.val lastDomain.1.val
    positive firstDomain.1.property.2 lastDomain.1.property.2 (Basic.min_le_left _ _) (Basic.min_le_right _ _)
    firstDomain.2.val lastDomain.2.val firstDomain.2.property.1 lastDomain.2.property.1 (centers_eq prepared)
  exact ⟨⟨radius, rfl, positive⟩, ⟨box, rfl, bounds⟩⟩

end BoundaryPreparation

end QueriesAt

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Seam
