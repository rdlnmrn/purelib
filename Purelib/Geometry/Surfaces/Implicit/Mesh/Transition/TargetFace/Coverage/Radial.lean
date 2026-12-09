module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Coverage
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Observation.Boundary
public import Purelib.Geometry.Triangles.Radial.Cell
import Purelib.Integration.Partition.Interval.Dyadic

/-! # Original radial cell ownership in an already checked native face cover -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Triangles
open BoxRefinement (HalfspaceClip FaceContains FaceInterior)
open BoxRefinement.RectangleCover (VerticesIn)
open Crossing.Chain (point)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (CurvatureObservation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {mesh : Prepared input equation} {index : Fin mesh.flat.faceCount}
  {count : Nat} {children : Fin count → Fin 3 → Vector3 Rational}
  {rows : ∀ child, TargetFaceRows mesh index (children child)}
  {weights : Fin 3 → Rational} {seed : FaceLift mesh index weights}
  {spatial extra : Nat} {quarter : QuarterPeriod.Quadrature}
  {original : CurvatureObservation seed spatial extra quarter} {row column : Fin original.cells.length}

/-- Intersect each actual native cover atom with the same original radial cell.

The intervals and original curvature observation remain the row and
column indices. The native cover's already checked atom placement is
the original child owner of every clipped piece of that atom.
-/
public abbrev RadialClips (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter)
    (row column : Fin original.cells.length) :=
  DependentVector fun atom : Fin saved.cover.work.leaves.length =>
    HalfspaceClip (Radial.cellLines (original.parameterBox row column)) (saved.cover.work.leaves.get atom)

/-- Materialize the clips on the retained atoms, without rechecking their original overlay placement. -/
public def clipRadial (saved : Coverage rows) (original : CurvatureObservation seed spatial extra quarter)
    (row column : Fin original.cells.length) : RadialClips saved original row column := by
  let leavesList := saved.cover.work.leavesFast
  have hleaves : leavesList = saved.cover.work.leaves := saved.cover.work.leavesFast_eq
  let leaves := leavesList.toArray
  let lines := Radial.cellLines (original.parameterBox row column)
  let clips : DependentVector (fun atom : Fin leavesList.length =>
      HalfspaceClip lines (leavesList.get atom)) :=
    DependentVector.ofFn fun atom => HalfspaceClip.build lines (leaves[atom.val]'atom.isLt)
  unfold RadialClips
  exact hleaves ▸ clips

/-- Read the exact existing original child assignment of this retained cover atom. -/
public def radialAtomOwner (saved : Coverage rows) (atom : Fin saved.cover.work.leaves.length) :
    {owner : Fin count // VerticesIn (saved.cover.work.leaves.get atom) (triangle (rows owner))} :=
  (saved.cover.placements.get atom).sourceIndex (saved.covered atom)

/-- The retained atom owner reads the placement's source index directly. -/
public theorem radialAtomOwner_eq (saved : Coverage rows) (atom : Fin saved.cover.work.leaves.length) :
    saved.radialAtomOwner atom = (saved.cover.placements.get atom).sourceIndex (saved.covered atom) := by
  rfl

/-- The original dyadic parameter rectangle is inside the same original unit radial square. -/
private theorem parameter_inside {coordinate : Point Rational}
    (inside : (original.parameterBox row column).Contains ⟨coordinate.x, coordinate.y⟩) :
    QuarterPeriod.span.Contains coordinate.x ∧ QuarterPeriod.span.Contains coordinate.y := by
  have intervals := (original.parameterBox_contains_iff row column _).mp inside
  have first := Cell.dyadic_contained QuarterPeriod.span spatial (interval := original.cells.get row)
    (original.cells_eq ▸ List.getElem_mem row.isLt)
  have last := Cell.dyadic_contained QuarterPeriod.span spatial (interval := original.cells.get column)
    (original.cells_eq ▸ List.getElem_mem column.isLt)
  exact ⟨⟨first.1.1.trans intervals.1.1, intervals.1.2.trans first.2.2⟩,
    ⟨last.1.1.trans intervals.2.1, intervals.2.2.trans last.2.2⟩⟩

/-- The retained original lower radial scale is nonnegative even at the collapsed edge. -/
private theorem scale_nonneg :
    0 ≤ (original.parameterBox row column).xLower := by
  rw [(original.parameterBox_endpoints row column).1]
  exact (Cell.dyadic_contained QuarterPeriod.span spatial (interval := original.cells.get row)
    (original.cells_eq ▸ List.getElem_mem row.isLt)).1.1

/-- The complete bank of original owned clips covers the exact whole radial cell image.

Every rational point of that original cell image is read by a retained
atom and its own selected leaf. Conversely, selected points always use
a parameter in the original dyadic rectangle, including all contacts.
-/
public theorem radialClips_cover (saved : Coverage rows) (clips : RadialClips saved original row column)
    (query : Canonical) :
    (∃ parameter : Point Rational, (original.parameterBox row column).Contains ⟨parameter.x, parameter.y⟩ ∧
      Radial.map.eval parameter = point query) ↔
        ∃ atom, ∃ leaf, ((clips.get atom).cells.get leaf).Contains (point query) := by
  let region := original.parameterBox row column
  have radial := Radial.cellLines_image_iff region (scale_nonneg (original := original) (row := row)
    (column := column)) (point query)
  constructor
  · rintro ⟨parameter, inside, read⟩
    have ranges := parameter_inside inside
    have native := Radial.contains parameter ranges.1.1 ranges.1.2 ranges.2.1 ranges.2.2
    have face : FaceContains reference (point query) := read ▸ native
    obtain ⟨atom, member⟩ := saved.cover.existsChild query face
    obtain ⟨leaf, selected⟩ := ((clips.get atom).cover (point query)).mp
      ⟨member, radial.mpr ⟨parameter, inside, read⟩⟩
    exact ⟨atom, leaf, selected⟩
  · rintro ⟨atom, leaf, selected⟩
    exact radial.mp (((clips.get atom).cover (point query)).mpr ⟨leaf, selected⟩).2

/-- Every selected radial piece remains in the same exact originally retained overlay child. -/
public theorem radialClip_owner (saved : Coverage rows) (clips : RadialClips saved original row column)
    (atom : Fin saved.cover.work.leaves.length) (leaf : Fin (clips.get atom).work.leaves.length)
    (query : Canonical) (member : ((clips.get atom).cells.get leaf).Contains (point query)) :
    FaceContains (triangle (rows (saved.radialAtomOwner atom).val)) (point query) :=
  (saved.radialAtomOwner atom).property.contains (((clips.get atom).cover (point query)).mpr ⟨leaf, member⟩).1

/-- A strict original overlay interior determines the unique original owner of every retained radial piece there. -/
public theorem radialClip_owner_eq_of_strict (saved : Coverage rows) (clips : RadialClips saved original row column)
    (atom : Fin saved.cover.work.leaves.length) (leaf : Fin (clips.get atom).work.leaves.length) (owner : Fin count)
    (strict : FaceInterior (triangle (rows owner))) (query : Canonical) (same : strict.point = point query)
    (member : ((clips.get atom).cells.get leaf).Contains (point query)) :
    owner = (saved.radialAtomOwner atom).val :=
  saved.strictIndex_eq owner (saved.radialAtomOwner atom).val strict
    (same.symm ▸ saved.radialClip_owner clips atom leaf query member)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.TargetFaceRows.Coverage
