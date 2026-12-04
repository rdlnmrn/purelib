module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Target
import Purelib.Data.Fin

/-! # Assign each original radial cell to its own retained projective chart -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation

open GaussMap (NormalSecants)
open Purelib.Data.Fin (divNat divNat_mkDivMod modNat modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh (meetsCover)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
variable {seed : FaceLift prepared index weights} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureObservation seed spatialDepth extraDepth quarter} {targets : List Box}

/-- Each original radial cell retains one normal image and its own dominant-chart location.

The chosen axis is that of the original normal observation. Both signs on
that axis share the same ordered target rectangles. Each original source
occurrence has at most one selected axis and rectangle.
-/
public abbrev AtlasTargetScan
    (original : CurvatureObservation seed spatialDepth extraDepth quarter) (targets : List Box) :=
  DependentVector (fun row : Fin original.cells.length =>
    DependentVector (fun column : Fin original.cells.length =>
      Σ image : ProjectiveImage original row column, TargetLocation image image.chart.axis targets))

namespace AtlasTargetScan

/-- Compute each original normal image once, then inspect the target atoms on its own axis. -/
public def build (original : CurvatureObservation seed spatialDepth extraDepth quarter)
    (secants : NormalSecants original.first) (early : spatialDepth ≤ extraDepth)
    (targets : List Box) : AtlasTargetScan original targets :=
  DependentVector.ofFn fun row => DependentVector.ofFn fun column =>
    let image := ProjectiveImage.build original secants early row column
    ⟨image, TargetLocation.locate image image.chart.axis targets⟩

/-- The row-major target index remembers both the actual selected axis and the actual target rectangle. -/
public def target (scan : AtlasTargetScan original targets) (row column : Fin original.cells.length) :
    Option (Fin (3 * targets.length)) :=
  let found := (scan.get row).get column
  found.2.target.map (Fin.mkDivMod found.1.chart.axis)

/-- Reading a selected index returns both original choices. -/
public theorem target_components (scan : AtlasTargetScan original targets) (row column : Fin original.cells.length)
    {axis : Fin 3} {rectangle : Fin targets.length}
    (selected : scan.target row column = some (Fin.mkDivMod axis rectangle)) :
    let found := (scan.get row).get column
    found.1.chart.axis = axis ∧ found.2.target = some rectangle := by
  let found := (scan.get row).get column
  change found.2.target.map (Fin.mkDivMod found.1.chart.axis) = some (Fin.mkDivMod axis rectangle) at selected
  cases location : found.2.target with
  | none =>
    rw [location] at selected
    cases selected
  | some actual =>
    rw [location] at selected
    have same := Option.some.inj selected
    have first := congrArg divNat same
    have last := congrArg modNat same
    rw [divNat_mkDivMod, divNat_mkDivMod] at first
    rw [modNat_mkDivMod, modNat_mkDivMod] at last
    exact ⟨first, location.trans (congrArg some last)⟩

/-- The source cover uses each original cell that missed its own axis's grid. -/
public def cover (scan : AtlasTargetScan original targets) : List Box :=
  original.missingCover scan.target

/-- Each omitted source cell is selected by the same closed cover used by the editor. -/
public theorem covered_of_unassigned (scan : AtlasTargetScan original targets)
    (row column : Fin original.cells.length) (missing : scan.target row column = none) :
    meetsCover (original.parameterBox row column) scan.cover = true :=
  covered_of_unassignedCell scan.target row column missing

end AtlasTargetScan

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation
