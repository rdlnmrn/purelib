module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialProjective
import Purelib.Data.Fin.Check
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Separation

/-! # Assign whole original radial observations to exact target atom indices -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open GaussMap (NormalSecants originalNormal)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.List (mem_flatten_of_mem)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover separated_of_meetsCover_false)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter}

set_option genInjectivity false in
/-- A whole original radial cell's placement in the supplied ordered target atoms.

Both pivot signs use the same list of target atoms in a given projective
axis. The retained chart records the sample's original ray sign. A
failed placement retains its reason and the computed image data.
-/
public inductive TargetLocation {row column : Fin original.cells.length}
    (image : ProjectiveImage original row column) (axis : Fin 3) (targets : List Box)
  /-- This cell's selected chart uses a different original axis. -/
  | otherAxis (different : image.chart.axis ≠ axis)
  /-- The computed original pivot bound does not separate it from zero. -/
  | pivotUnresolved (possible : image.pivotFloor ≤ 0)
  /-- The complete source image belongs strictly to the actual target occurrence. -/
  | interior (same : image.chart.axis = axis) (positive : 0 < image.pivotFloor)
      (index : Fin targets.length) (inside : (image.imageBox positive).StrictInterior (targets.get index))
  /-- No checked target atom strictly contains the whole computed source enclosure. -/
  | boundaryUnresolved (same : image.chart.axis = axis) (positive : 0 < image.pivotFloor)
      (missing : ∀ index : Fin targets.length, ¬ (image.imageBox positive).StrictInterior (targets.get index))

namespace TargetLocation

variable {row column : Fin original.cells.length} {image : ProjectiveImage original row column}
  {axis : Fin 3} {targets : List Box}

/-- Read the exact selected target index, when the whole source cell was certified inside it. -/
public def target : TargetLocation image axis targets → Option (Fin targets.length)
  | .interior _ _ index _ => some index
  | .otherAxis _ | .pivotUnresolved _ | .boundaryUnresolved _ _ _ => none

/-- A retained target index certifies all original adequately refined lifts in that same atom. -/
public theorem target_contains (location : TargetLocation image axis targets) {targetIndex : Fin targets.length}
    (chosen : location.target = some targetIndex) {point : Point Rational}
    (inside : (original.parameterBox row column).Contains ⟨point.x, point.y⟩)
    {depth : Nat} (query : (original.cellLift row column point inside).CrossingSample depth)
    (enough : spatialDepth ≤ depth) :
    let projected := image.chart.read (originalNormal original.first query.point)
    (targets.get targetIndex).StrictContains ⟨projected.x, projected.y⟩ := by
  cases location with
  | otherAxis _ => cases (show none = some targetIndex from chosen)
  | pivotUnresolved _ => cases (show none = some targetIndex from chosen)
  | boundaryUnresolved _ _ _ => cases (show none = some targetIndex from chosen)
  | interior _ positive assigned within =>
    have same : assigned = targetIndex := Option.some.inj chosen
    cases same
    have paid := image.contains positive inside query enough
    exact ⟨within.left.trans_le paid.1, paid.2.1.trans_lt within.right,
      within.bottom.trans_le paid.2.2.1, paid.2.2.2.trans_lt within.top⟩

/-- Inspect the actual signed chart and find the first original target that contains its entire enclosure. -/
public def locate (image : ProjectiveImage original row column) (axis : Fin 3) (targets : List Box) :
    TargetLocation image axis targets :=
  if same : image.chart.axis = axis then
    if positive : 0 < image.pivotFloor then
      let envelope := image.imageBox positive
      let inside := fun index : Fin targets.length => envelope.StrictInterior (targets.get index)
      letI : DecidablePred inside := fun index =>
        Box.strictInteriorDecidable envelope (targets.get index)
      match FiniteCheck.check (fun index => ¬ inside index) with
      | .valid missing => .boundaryUnresolved same positive missing
      | .invalid found existsInside =>
        .interior same positive found (by
          if paid : inside found then exact paid else exact (existsInside paid).elim)
    else .pivotUnresolved (Arithmetic.le_of_not_gt_direct positive)
  else .otherAxis same

end TargetLocation

/-- One materialized whole-cell placement at every original row and column, in their original order. -/
public abbrev TargetScan (original : CurvatureObservation seed spatialDepth extraDepth quarter) (axis : Fin 3)
    (targets : List Box) :=
  DependentVector (fun row : Fin original.cells.length =>
    DependentVector (fun column : Fin original.cells.length =>
      Σ image : ProjectiveImage original row column, TargetLocation image axis targets))

/-- Each unresolved occurrence contributes its own unchanged original parameter box. -/
private def missingBox (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    {atom : Type} (choose : Fin original.cells.length → Fin original.cells.length → Option atom)
    (row column : Fin original.cells.length) :
    List Box :=
  match choose row column with
  | none => [original.parameterBox row column]
  | some _ => []

/-- The retained cover contains the actual original unresolved source cells.

The closed cover may also meet adjacent cells. The boundary reader's
actual hit decisions determine the final omissions and their payments.
-/
public def missingCover (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    {atom : Type} (choose : Fin original.cells.length → Fin original.cells.length → Option atom) : List Box :=
  (List.ofFn fun row : Fin original.cells.length =>
    (List.ofFn fun column : Fin original.cells.length => missingBox original choose row column).flatten).flatten

/-- An unassigned original cell belongs to the exact finite cover at its original row and column. -/
private theorem mem_missingCover {atom : Type}
    (choose : Fin original.cells.length → Fin original.cells.length → Option atom)
    (row column : Fin original.cells.length) (missing : choose row column = none) :
    original.parameterBox row column ∈ original.missingCover choose := by
  have localMember : original.parameterBox row column ∈ missingBox original choose row column := by
    unfold missingBox
    rw [missing]
    exact .head _
  have columnMember := (mem_ofFn (value := missingBox original choose row column)).mpr ⟨column, rfl⟩
  let rows := fun index : Fin original.cells.length =>
    (List.ofFn fun col : Fin original.cells.length => missingBox original choose index col).flatten
  have rowMember := (mem_ofFn (function := rows) (value := rows row)).mpr ⟨row, rfl⟩
  exact mem_flatten_of_mem rowMember (mem_flatten_of_mem columnMember localMember)

/-- Every unassigned original cell is selected by the checked closed cover. -/
public theorem covered_of_unassignedCell {atom : Type}
    (choose : Fin original.cells.length → Fin original.cells.length → Option atom)
    (row column : Fin original.cells.length) (missing : choose row column = none) :
    meetsCover (original.parameterBox row column) (original.missingCover choose) = true := by
  let cell := original.parameterBox row column
  have member := mem_missingCover choose row column missing
  cases found : meetsCover cell (original.missingCover choose)
  · have apart := separated_of_meetsCover_false cell found member
    rcases apart with left | right | below | above
    · exact (left.2 cell.x_valid).elim
    · exact (right.2 cell.x_valid).elim
    · exact (below.2 cell.y_valid).elim
    · exact (above.2 cell.y_valid).elim
  · rfl


namespace TargetScan

variable {axis : Fin 3} {targets : List Box}

/-- Compute one image per actual original source cell and consume that exact image in its placement. -/
public def build (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (secants : NormalSecants original.first) (early : spatialDepth ≤ extraDepth) (axis : Fin 3)
    (targets : List Box) : TargetScan original axis targets :=
  DependentVector.ofFn fun row => DependentVector.ofFn fun column =>
    let image := ProjectiveImage.build original secants early row column
    ⟨image, TargetLocation.locate image axis targets⟩

/-- Read the exact retained target index at an original radial cell occurrence. -/
public def target (scan : TargetScan original axis targets) (row column : Fin original.cells.length) :
    Option (Fin targets.length) :=
  ((scan.get row).get column).2.target

/-- The original unassigned parameter cells determine the retained closed cover. -/
public def cover (scan : TargetScan original axis targets) : List Box :=
  original.missingCover scan.target

/-- An unassigned original cell belongs to the exact finite cover at its original row and column. -/
public theorem mem_cover_of_unassigned (scan : TargetScan original axis targets)
    (row column : Fin original.cells.length) (missing : scan.target row column = none) :
    original.parameterBox row column ∈ scan.cover :=
  mem_missingCover scan.target row column missing

/-- Every unassigned original cell is selected by the checked closed cover. -/
public theorem covered_of_unassigned (scan : TargetScan original axis targets)
    (row column : Fin original.cells.length) (missing : scan.target row column = none) :
    meetsCover (original.parameterBox row column) scan.cover = true :=
  covered_of_unassignedCell scan.target row column missing

end TargetScan
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
