module

public import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Probes
import Purelib.RootIsolation.Power.MeshCoords.Evaluation.Bounds
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Separation.Family
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.Map
import Init.Data.List.Lemmas

/-! # Common source-box bounds for the original fixed probe readings -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.List
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Polynomial

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh} {count : Nat}

/-- Every original fixed probe sheet sample lies within the saved leaf's common sheet radius. -/
public theorem sample_radius (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (probe : Fin count) (sheet : Fin degree.value)
    (stage : Nat) : normSq ((queries.get probe sheet).geometric.sample stage) ≤ bounds.radius := by
  have inside := (queries.get probe sheet).geometric_inside stage
  let index := Fin.cast bounds.length.symm sheet
  have sheetRead : Fin.cast bounds.length index = sheet := Fin.ext rfl
  have boxRead := (bounds.box_at index).trans (congrArg (Evaluations.sourceBox mesh coordinates) sheetRead)
  have member : Evaluations.sourceBox mesh coordinates sheet ∈ bounds.boxes.val :=
    boxRead ▸ List.get_mem bounds.boxes.val index
  have normMember : (Evaluations.sourceBox mesh coordinates sheet).normSqBound ∈
      bounds.boxes.val.map Box.normSqBound :=
    Map.mem_map.mpr ⟨_, member, rfl⟩
  exact (Box.normSq_le_normSqBound inside).trans
    ((Maximum.le_nonnegativeMaximum_of_mem normMember).trans_eq bounds.2.2.property.1.symm)

/-- Increasing sheet occurrences retain the saved original common separation at every probe and stage. -/
public theorem sample_separated (queries : ProbeQueries mesh coordinates count)
    (bounds : Evaluations.Bounds mesh coordinates) (probe : Fin count) (stage : Nat)
    (first last : Fin degree.value) (ordered : first < last) :
    bounds.separation ≤ normSq ((queries.get probe first).geometric.sample stage -
      (queries.get probe last).geometric.sample stage) := by
  let nodes := fun index : Fin bounds.boxes.val.length =>
    (queries.get probe (Fin.cast bounds.length index)).geometric.sample stage
  have inside (index : Fin bounds.boxes.val.length) :
      (bounds.boxes.val.get index).Contains (nodes index) :=
    (bounds.box_at index).symm ▸ (queries.get probe (Fin.cast bounds.length index)).geometric_inside stage
  let a := Fin.cast bounds.length.symm first
  let b := Fin.cast bounds.length.symm last
  have increasing : a < b := ordered
  have gap := Box.Separation.Certificates.floor_lower bounds.boxes.val bounds.family.certificates
    nodes inside a b increasing
  have left : Fin.cast bounds.length a = first := Fin.ext rfl
  have right : Fin.cast bounds.length b = last := Fin.ext rfl
  change Box.Separation.Certificates.floor bounds.boxes.val bounds.family.certificates ≤
    normSq ((queries.get probe (Fin.cast bounds.length a)).geometric.sample stage -
      (queries.get probe (Fin.cast bounds.length b)).geometric.sample stage) at gap
  rw [left, right, ← bounds.family.bound_eq] at gap
  exact gap

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.ProbeQueries
