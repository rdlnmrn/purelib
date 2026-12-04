module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.BoundaryRegroup
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Target
import Purelib.Algebra.FiniteSum.Fin

/-! # Exact target regrouping of the retained section curvature after certified omissions -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open FaceLift (CurvatureObservation)
open FaceLift.CurvatureObservation (TargetScan)
open GaussMap (NormalSecants)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
variable {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}
variable {original : CurvatureReading prepared spatialDepth extraDepth quarter} {axis : Fin 3} {targets : List Box}

/-- Preserve the original face and both original radial indices in the placement bank. -/
public abbrev TargetScans (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (axis : Fin 3) (targets : List Box) :=
  DependentVector (fun face : Fin prepared.flat.faceCount =>
    TargetScan (original.faces.get face).2 axis targets)

/-- Each original face retains the exact omitted parameter boxes from its checked target scan. -/
public def TargetScans.covers (scans : TargetScans original axis targets) :
    Fin prepared.flat.faceCount → List Box :=
  fun face => (scans.get face).cover

/-- Reading an original face cover returns its own retained unresolved section cells. -/
public theorem TargetScans.covers_get (scans : TargetScans original axis targets)
    (face : Fin prepared.flat.faceCount) :
    scans.covers face = (scans.get face).cover := (rfl)

/-- Assemble the original face readings with one ambient normal-secant bank and a selected schedule. -/
private def readWithNormalSecantsUsing (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    {family : Fin prepared.flat.faceCount → Type u} (parallel : Bool)
    (read : ∀ face : Fin prepared.flat.faceCount, NormalSecants (original.faces.get face).2.first → family face) :
    DependentVector family :=
  let secants := DependentVector.ofFn (fun leaf : Fin input.partition.leaves.length =>
    NormalSecants.prepare (original.jets.get leaf).1)
  (curvatureFaces parallel fun face => by
    let observed := original.faces.get face
    let leaf := divNat observed.1.cell
    have owner : observed.2.first = (original.jets.get leaf).1 :=
      congrArg Sigma.fst (original.usesJet face)
    let saved : NormalSecants observed.2.first :=
      Eq.mp (congrArg (fun first => NormalSecants first) owner.symm) (secants.get leaf)
    exact read face saved).val

/-- Read every original face with the saved normal secants of its own ambient leaf.

The ambient table is produced once, including when a leaf contributes
more than one original radial face.
-/
public def readWithNormalSecants (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    {family : Fin prepared.flat.faceCount → Type u}
    (read : ∀ face : Fin prepared.flat.faceCount, NormalSecants (original.faces.get face).2.first → family face) :
    DependentVector family :=
  original.readWithNormalSecantsUsing false read

/-- Read the same original face entries using the ordinary bounded ordered curvature workers. -/
public def readWithNormalSecantsParallel (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    {family : Fin prepared.flat.faceCount → Type u}
    (read : ∀ face : Fin prepared.flat.faceCount, NormalSecants (original.faces.get face).2.first → family face) :
    DependentVector family :=
  original.readWithNormalSecantsUsing true read

/-- The bounded face workers retain exactly the sequential normal-secant readings in their original order. -/
public theorem readWithNormalSecantsParallel_eq (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    {family : Fin prepared.flat.faceCount → Type u}
    (read : ∀ face : Fin prepared.flat.faceCount, NormalSecants (original.faces.get face).2.first → family face) :
    original.readWithNormalSecantsParallel read = original.readWithNormalSecants read := by
  unfold readWithNormalSecantsParallel readWithNormalSecants readWithNormalSecantsUsing
  exact congrArg Subtype.val (curvatureFaces_eq _)

set_option genInjectivity false in
/-- The original radial placements and the original certified boundary edits of a whole section reading.

Each omitted cell is paid using its own original signed period and
radial weight. The actual result still retains cells that meet a
generated cover from a neighboring original source cell.
-/
public structure TargetBank (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (axis : Fin 3) (targets : List Box) where
  /-- Every original face has a placement for each of its original radial cells. -/
  scans : TargetScans original axis targets
  /-- The original crossing depth permits the period denominator used for omissions. -/
  refined : 0 < extraDepth
  /-- The original edited reading using precisely the supplied face covers. -/
  edited : Boundary original scans.covers
  /-- The stored edits use the original period magnitude and the original radial weights. -/
  edited_eq : edited = Boundary.discardPeriod original scans.covers refined

namespace TargetBank

/-- Build the source bank using one original derivative-secant table per original ambient leaf. -/
public def build (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (early : spatialDepth ≤ extraDepth) (refined : 0 < extraDepth) (axis : Fin 3)
    (targets : List Box) : TargetBank original axis targets := by
  let scans : TargetScans original axis targets := original.readWithNormalSecants fun face saved =>
    TargetScan.build (original.faces.get face).2 saved early axis targets
  exact ⟨scans, refined, Boundary.discardPeriod original scans.covers refined, rfl⟩

/-- An unassigned original cell is edited out of the section reading at its original indices. -/
public theorem unassigned_reading_zero (bank : TargetBank original axis targets) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length)
    (missing : (bank.scans.get face).target row column = none) :
    (bank.edited.decision face row column).reading = 0 := by
  have covered := (bank.scans.get face).covered_of_unassigned row column missing
  have hit := (bank.scans.covers_get face).symm ▸ covered
  rw [bank.edited_eq, Boundary.decision_eq, Boundary.discardPeriod_get]
  exact CurvatureObservation.Boundary.discardPeriod_reading_zero bank.refined row column hit

/-- The original finite atom choice retained at every face, row and column. -/
public def selection (bank : TargetBank original axis targets) : CellAssignment original targets.length :=
  fun face row column => (bank.scans.get face).target row column

/-- Read the signed original contribution at one original radial cell after the actual boundary edit. -/
public def term (bank : TargetBank original axis targets) (face : Fin prepared.flat.faceCount)
    (row column : Fin (original.faces.get face).2.cells.length) : Rational :=
  bank.edited.term face row column

/-- Fold the original remaining signed area over one exact target atom index, in full-turn units. -/
public def atom (bank : TargetBank original axis targets) (target : Fin targets.length) : Rational :=
  bank.edited.atom bank.selection target

/-- Regrouping preserves the signed edited total, including all actual omissions. -/
public theorem sum_atoms_eq (bank : TargetBank original axis targets) :
    sumFin bank.atom = bank.edited.value :=
  bank.edited.sum_atoms_eq bank.selection bank.unassigned_reading_zero

/-- The omitted original source area and original period magnitudes pay the actual target regrouped discrepancy. -/
public theorem abs_residual_le (bank : TargetBank original axis targets) :
    Fraction.abs (original.value - sumFin bank.atom) ≤ bank.edited.residual.magnitude := by
  rw [bank.sum_atoms_eq]
  exact bank.edited.abs_residual_le

end TargetBank
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
