module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Target
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.TargetAtlas
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin

/-! # Fold original signed curvature over all dominant normal charts without duplicating source cells -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift (CurvatureObservation)
open FaceLift.CurvatureObservation (AtlasTargetScan)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_product)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureReading prepared spatialDepth extraDepth quarter} {targets : List Box}

/-- Whole-image placements in the original face and original radial cell order. -/
public abbrev AtlasTargetScans (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (targets : List Box) :=
  DependentVector (fun face : Fin prepared.flat.faceCount =>
    AtlasTargetScan (original.faces.get face).2 targets)

namespace AtlasTargetScans

/-- The retained misses of each face determine its original boundary editor cover. -/
public def covers (scans : AtlasTargetScans original targets) : Fin prepared.flat.faceCount → List Box :=
  fun face => (scans.get face).cover

end AtlasTargetScans

set_option genInjectivity false in
/-- The actual all-chart assignment and boundary editing of one original curvature reading.

Each source cell is examined in its own dominant chart. Only cells
meeting a cover generated from misses can be discarded. The same original
signed terms are used by the boundary payment and the target atom fold.
-/
public structure AtlasTargetBank (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (targets : List Box) where
  /-- Source placement outcomes, including every original unresolved cell. -/
  scans : AtlasTargetScans original targets
  /-- The retained depth permits the original period denominator used for omissions. -/
  refined : 0 < extraDepth
  /-- The original edited reading for the actual cover of misses on all axes. -/
  edited : Boundary original scans.covers
  /-- The retained edit uses the same original period magnitudes and spatial weights. -/
  edited_eq : edited = Boundary.discardPeriod original scans.covers refined

namespace AtlasTargetBank

/-- Choose the dominant axis from each actual source cell and consume its normal image once. -/
public def build (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (early : spatialDepth ≤ extraDepth) (refined : 0 < extraDepth)
    (targets : List Box) : AtlasTargetBank original targets :=
  let scans : AtlasTargetScans original targets := original.readWithNormalSecants fun face secants =>
    AtlasTargetScan.build (original.faces.get face).2 secants early targets
  ⟨scans, refined, Boundary.discardPeriod original scans.covers refined, rfl⟩

/-- The actual selected axis and rectangle for each original source occurrence. -/
public def selection (bank : AtlasTargetBank original targets) : CellAssignment original (3 * targets.length) :=
  fun face row column => (bank.scans.get face).target row column

/-- Every missed original source cell has zero reading in the retained edit. -/
public theorem unassigned_reading_zero (bank : AtlasTargetBank original targets) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) (missing : bank.selection face row column = none) :
    (bank.edited.decision face row column).reading = 0 := by
  have covered := (bank.scans.get face).covered_of_unassigned row column missing
  rw [bank.edited_eq, Boundary.decision_eq, Boundary.discardPeriod_get]
  exact CurvatureObservation.Boundary.discardPeriod_reading_zero bank.refined row column covered

/-- Read the signed original retained terms in one exact chart rectangle, in full turns. -/
public def atom (bank : AtlasTargetBank original targets) (axis : Fin 3) (rectangle : Fin targets.length) : Rational :=
  bank.edited.atom bank.selection (Fin.mkDivMod axis rectangle)

private def ambientLeaf (face : Fin prepared.flat.faceCount)
    (_row _column : Fin (original.faces.get face).2.cells.length) : Fin input.partition.leaves.length :=
  divNat (original.faces.get face).1.cell

/-- The signed original source read for one axis, target rectangle, and original ambient leaf. -/
public def leafAtom (bank : AtlasTargetBank original targets) (axis : Fin 3) (rectangle : Fin targets.length)
    (leaf : Fin input.partition.leaves.length) : Rational :=
  bank.edited.atom (bank.selection.split ambientLeaf) (Fin.mkDivMod (Fin.mkDivMod axis rectangle) leaf)

/-- Grouping the original source terms by their actual ambient leaf preserves each atlas atom. -/
public theorem atom_eq_sum_leaves (bank : AtlasTargetBank original targets) (axis : Fin 3)
    (rectangle : Fin targets.length) :
    bank.atom axis rectangle = sumFin (fun leaf => bank.leafAtom axis rectangle leaf) :=
  (bank.edited.sum_splitAtoms_eq bank.selection ambientLeaf (Fin.mkDivMod axis rectangle)).symm

/-- Every edited original contribution appears exactly once across the axes and grid rectangles. -/
public theorem sum_atoms_eq (bank : AtlasTargetBank original targets) :
    (sumFin fun axis => sumFin (bank.atom axis)) = bank.edited.value :=
  (sumFin_product 3 targets.length (bank.edited.atom bank.selection)).symm.trans
    (bank.edited.sum_atoms_eq bank.selection bank.unassigned_reading_zero)

/-- The omitted source area and its signed period bounds pay the error for the complete atlas fold. -/
public theorem abs_residual_le (bank : AtlasTargetBank original targets) :
    Fraction.abs (original.value - (sumFin fun axis => sumFin (bank.atom axis))) ≤ bank.edited.residual.magnitude := by
  rw [bank.sum_atoms_eq]
  exact bank.edited.abs_residual_le

end AtlasTargetBank

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
