module

public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Sweep
public import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Triangle

/-! # Exact whole-cut coordinate acceptance and nondegeneracy -/

namespace Purelib.Geometry.Surfaces.Triangulation.AffineCut

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing Incidence)
open Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior (Schedule)

variable {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces} {gluing : Gluing owner}
  {points : Fin vertices → Vector3 Rational}

/-- The actual three ordered corners of every source face have nonzero spatial area. -/
public abbrev RegularFaces (owner : Stokes.Triangulation vertices faces) (points : Fin vertices → Vector3 Rational) :=
  ∀ face, let corners := faceCorners owner points face
    Nondegenerate (corners 0) (corners 1) (corners 2)

/-- Each current vertex retains an actual convex representation in its original parent. -/
private def InParent (corners : Fin 3 → Vector3 Rational) (first last opposite : Vector3 Rational) : Prop :=
  Nondegenerate first last opposite ∧ Nonempty (Coordinates corners first) ∧
    Nonempty (Coordinates corners last) ∧ Nonempty (Coordinates corners opposite)

/-- Rotating to the actual selected edge preserves all spatial and original-coordinate evidence. -/
private theorem InParent.rotate {corners : Fin 3 → Vector3 Rational} {first last opposite : Vector3 Rational}
    (before : InParent corners first last opposite) : InParent corners last opposite first :=
  ⟨fun zero => before.1 ((areaVector_rotate first last opposite).symm.trans zero),
    before.2.2.1, before.2.2.2, before.2.1⟩

/-- An actual strict edge sample preserves both geometry and original-parent coordinates on each child. -/
private theorem InParent.divide {corners : Fin 3 → Vector3 Rational}
    {first last opposite sample : Vector3 Rational} (before : InParent corners first last opposite)
    (inside : StrictEdgePoint first last sample) :
    InParent corners first sample opposite ∧ InParent corners sample last opposite := by
  have regular := before.1.split inside
  obtain ⟨clock, strict, read⟩ := inside
  obtain ⟨left⟩ := before.2.1
  obtain ⟨right⟩ := before.2.2.1
  have inserted : Nonempty (Coordinates corners sample) :=
    read.symm ▸ ⟨left.segment right clock strict.1.le strict.2.le⟩
  exact ⟨⟨regular.1, before.2.1, inserted, before.2.2.2⟩, ⟨regular.2, inserted, before.2.2.1, before.2.2.2⟩⟩

/-- The actual completed cut preserves nondegeneracy and certifies every child's original convex coordinates.

The predicate follows the existing scheduler through its precise split occurrence and oriented sample clock.
Each final coordinate is in the exact parent recorded by that same schedule.
-/
public theorem cut_geometry (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) (regular : RegularFaces owner points) :
    let saved := cut checked points plane
    RegularFaces saved.2.triangulation.2.2 saved.2.point ∧
      ∀ child slot, Nonempty (Coordinates (faceCorners owner points (saved.2.faceParent child))
        (faceCorners saved.2.triangulation.2.2 saved.2.point child slot)) := by
  let saved := cut checked points plane
  let original := faceCorners owner points
  let property := fun parent => InParent (original parent)
  have initial (face : Fin faces) :
      property face (original face 0) (original face 1) (original face 2) :=
    ⟨regular face, ⟨Coordinates.atCorner _ 0⟩, ⟨Coordinates.atCorner _ 1⟩, ⟨Coordinates.atCorner _ 2⟩⟩
  have result := Schedule.Whole.run_faces checked points saved.1.sample property StrictEdgePoint initial
    (fun _ _ _ _ prior => prior.rotate)
    (fun index sample requested => by
      obtain ⟨clock, edge, read, _⟩ := saved.1.sample_onPlane index sample requested
      exact ⟨clock, edge, read⟩)
    StrictEdgePoint.reverse (fun _ _ _ _ _ prior inside => prior.divide inside)
  have final (child : Fin saved.2.triangulation.2.1) :
      let corners := faceCorners saved.2.triangulation.2.2 saved.2.point child
      property (saved.2.faceParent child) (corners 0) (corners 1) (corners 2) := by
    revert child
    change ∀ child : Fin (cut checked points plane).2.triangulation.2.1,
      let corners := faceCorners ((cut checked points plane).2.triangulation.2.2)
        ((cut checked points plane).2.point) child
      property ((cut checked points plane).2.faceParent child) (corners 0) (corners 1) (corners 2)
    rw [cut_run]
    exact result
  refine ⟨fun child => (final child).1, fun child slot => ?_⟩
  have casesPosition : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide +kernel
  rcases casesPosition slot with rfl | rfl | rfl
  · exact (final child).2.1
  · exact (final child).2.2.1
  · exact (final child).2.2.2

/-- The existing chart and convex coordinate test on the exact cut endpoint has a successful row for every child. -/
public theorem inspect_cut_coordinates (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) (regular : RegularFaces owner points) :
    let saved := cut checked points plane
    ∀ child, ((inspect saved.2 plane).coordinates.get child).Ready := by
  let saved := cut checked points plane
  change ∀ child : Fin saved.2.triangulation.2.1, ((inspect saved.2 plane).coordinates.get child).Ready
  intro child
  rw [inspect_coordinates, checkChildren_get]
  let parent := faceCorners owner points (saved.2.faceParent child)
  let corners := faceCorners saved.2.triangulation.2.2 saved.2.point child
  change (checkChildCoordinates parent corners (triangleChart parent)).Ready
  cases tested : checkChildCoordinates parent corners (triangleChart parent) with
  | located _ => exact True.intro
  | degenerate violation => exact (regular (saved.2.faceParent child) violation).elim
  | outside slot failed =>
    obtain ⟨found⟩ := (cut_geometry checked points plane regular).2 child slot
    exact (failed found).elim

/-- The actual cut of a regular closed spatial triangulation passes both original endpoint checks. -/
public theorem inspect_cut_accepted (checked : Incidence gluing) (points : Fin vertices → Vector3 Rational)
    (plane : Plane3 Rational) (closed : owner.boundary.length = 0) (regular : RegularFaces owner points) :
    let attempt := inspect (cut checked points plane).2 plane
    ∃ ready, attempt.outcome = .accepted ready := by
  let attempt := inspect (cut checked points plane).2 plane
  change ∃ ready, attempt.outcome = .accepted ready
  cases tested : attempt.outcome with
  | straddles child failed => exact (failed (cut_conforms checked points plane closed child)).elim
  | coordinates child failed => exact (failed (inspect_cut_coordinates checked points plane regular child)).elim
  | accepted ready => exact ⟨ready, rfl⟩

end Purelib.Geometry.Surfaces.Triangulation.AffineCut
