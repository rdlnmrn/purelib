module

public import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Rectangle
import Purelib.Geometry.Triangles.Containment.Decision

/-! # Check triangle and rectangle coverage by a finite indexed bank of planar triangles -/

namespace Purelib.Geometry.Triangles.BoxRefinement.RectangleCover

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {count : Nat} {source : Fin count → CoordinateTriangle} {target : Box}

/-- Use the two original closed diagonal triangles of the input rectangle. -/
@[expose] public def half (box : Box) (upper : Bool) : CoordinateTriangle :=
  let lowerLeft : Canonical := ⟨box.xLower, box.yLower⟩
  let upperRight : Canonical := ⟨box.xUpper, box.yUpper⟩
  if upper then ⟨lowerLeft, upperRight, ⟨box.xLower, box.yUpper⟩⟩
  else ⟨lowerLeft, ⟨box.xUpper, box.yLower⟩, upperRight⟩

/-- Every original reference point belongs to one of the two exact target triangles. -/
public theorem half_contains (proper : target.Proper) (query : Canonical) (inside : target.Contains query) :
    FaceContains (half target true) (point query) ∨ FaceContains (half target false) (point query) :=
  (Rectangle.coverage target proper rfl (point query)).mp inside

/-- List all three original oriented supporting lines for each original source face occurrence. -/
public def sourceLines (source : Fin count → CoordinateTriangle) : List (Canonical × Canonical) :=
  (List.ofFn source).flatMap fun face =>
    [(face.first, face.second), (face.second, face.third), (face.third, face.first)]

/-- All three actual vertices of the cut child belong to the same original source face. -/
@[expose] public def VerticesIn (child original : CoordinateTriangle) : Prop :=
  FaceContains original (point child.first) ∧ FaceContains original (point child.second) ∧
    FaceContains original (point child.third)

/-- Each original containing face is tested by its same three constructive barycentric decisions. -/
private def containsDecision (face : CoordinateTriangle) (query : Canonical) :
    Decidable (FaceContains face (point query)) :=
  match LiesOnTriangle.decideMembership (point query) (point face.first) (point face.second) (point face.third) with
  | .inside weights => .isTrue weights.contains
  | .outside excluded => .isFalse excluded

/-- The three vertex tests are sufficient for all rational points of the corresponding cut child. -/
public theorem VerticesIn.contains {child original : CoordinateTriangle} (vertices : VerticesIn child original)
    {query : Canonical} (inside : FaceContains child (point query)) :
    FaceContains original (point query) :=
  LiesOnTriangle.trans inside vertices.1 vertices.2.1 vertices.2.2

set_option genInjectivity false in
/-- The exact geometric result of assigning one retained cut child to an original indexed triangle.

Failure records that no displayed single source triangle contains the
three child vertices. The original child and every rejected source
occurrence remain indices of the result.
-/
public inductive ChildPlacement (source : Fin count → CoordinateTriangle) (child : CoordinateTriangle) where
  /-- The exact original source index contains all three original child vertices. -/
  | placed (index : Fin count) (checked : VerticesIn child (source index))
  /-- None of the original faces passes the three original vertex tests. -/
  | unresolved (missing : ∀ index, ¬ VerticesIn child (source index))

namespace ChildPlacement

variable {child : CoordinateTriangle}

/-- Check the retained ordered source occurrences for one actual cut child. -/
public def inspect (source : Fin count → CoordinateTriangle) (child : CoordinateTriangle) :
    ChildPlacement source child :=
  let accepts := fun i => VerticesIn child (source i)
  letI : DecidablePred accepts := fun i => by
    letI := containsDecision (source i) child.first
    letI := containsDecision (source i) child.second
    letI := containsDecision (source i) child.third
    unfold accepts VerticesIn
    infer_instance
  match FiniteCheck.check (fun index => ¬ accepts index) with
  | .valid missing => .unresolved missing
  | .invalid index nonempty =>
    .placed index (by if h : accepts index then exact h else exact (nonempty h).elim)

/-- Distinguish an actual original assignment from an unresolved geometric check. -/
@[expose] public def Complete : ChildPlacement source child → Prop
  | .placed _ _ => True
  | .unresolved _ => False

/-- Completeness is decided directly from the retained construction. -/
public instance (checked : ChildPlacement source child) : Decidable checked.Complete := by
  cases checked
  · exact isTrue True.intro
  · exact isFalse id

/-- Read back the exact original geometric assignment only when the same stored check is complete. -/
public def sourceIndex (checked : ChildPlacement source child) (complete : checked.Complete) :
    {index : Fin count // VerticesIn child (source index)} :=
  match checked, complete with
  | .placed index assigns, _ => ⟨index, assigns⟩
  | .unresolved _, impossible => False.elim impossible

end ChildPlacement

set_option genInjectivity false in
/-- The exact target triangle and all of its retained cut children, with their actual source decisions. -/
public structure TriangleScan (source : Fin count → CoordinateTriangle) (original : CoordinateTriangle) where
  /-- The two-dimensional cut work uses the exact original source supporting lines. -/
  work : LineSequence (sourceLines source) [original]
  /-- Each final original child occurrence has its own actual placement result. -/
  placements : DependentVector (fun child : Fin work.leaves.length =>
    ChildPlacement source (work.leaves.get child))

namespace TriangleScan

variable {original : CoordinateTriangle}

/-- Cut the original target triangle and check its retained children once in their original order. -/
public def inspect (source : Fin count → CoordinateTriangle) (original : CoordinateTriangle) :
    TriangleScan source original := by
  let work := LineSequence.build (sourceLines source) [original]
  let leavesList := work.leavesFast
  have hleaves : leavesList = work.leaves := work.leavesFast_eq
  let leaves := leavesList.toArray
  let placements : DependentVector (fun child : Fin leavesList.length =>
      ChildPlacement source (leavesList.get child)) :=
    DependentVector.ofFn fun child => ChildPlacement.inspect source (leaves[child.val]'child.isLt)
  exact ⟨work, hleaves ▸ placements⟩

/-- The existing exact cutting refinements preserve coverage of every original target triangle point. -/
public theorem existsChild (scan : TriangleScan source original) (query : Canonical)
    (inside : FaceContains original (point query)) :
    ∃ index : Fin scan.work.leaves.length, FaceContains (scan.work.leaves.get index) (point query) := by
  have refinement : Refinement original scan.work.leaves := by
    have initial : Refinement original ([] ++ [original] ++ []) := .original
    have built := scan.work.refine [] [] initial
    simpa only [List.nil_append, List.append_nil] using built
  obtain ⟨face, belongs, covers⟩ := (refinement.cover (point query)).mp inside
  obtain ⟨index, chosen⟩ := List.mem_iff_get.mp belongs
  exact ⟨index, chosen.symm ▸ covers⟩

/-- Locate a point of the original target triangle using the retained child placements. -/
public def locate (scan : TriangleScan source original)
    (complete : ∀ child, (scan.placements.get child).Complete)
    (query : Canonical) (inside : FaceContains original (point query)) :
    {index : Fin count // FaceContains (source index) (point query)} :=
  let has := fun index => FaceContains (scan.work.leaves.get index) (point query)
  letI : DecidablePred has := fun index => containsDecision (scan.work.leaves.get index) query
  match FiniteCheck.check (fun index => ¬ has index) with
  | .valid excluded => False.elim (by
      obtain ⟨index, known⟩ := scan.existsChild query inside
      exact excluded index known)
  | .invalid index notExcluded =>
    let selected := (scan.placements.get index).sourceIndex (complete index)
    ⟨selected.val, selected.property.contains (by
      if belongs : has index then exact belongs else exact (notExcluded belongs).elim)⟩

set_option genInjectivity false in
/-- The verification result for the actual cut work and its retained source assignments. -/
public inductive Outcome (scan : TriangleScan source original) where
  /-- Every original cut child has an actual containing face. -/
  | covered (complete : ∀ child, (scan.placements.get child).Complete)
  /-- The indicated original cut child has no accepted placement. -/
  | unresolved (child : Fin scan.work.leaves.length) (missing : ¬ (scan.placements.get child).Complete)

/-- Verify every cached placement in one linear pass along the dependent vector spine. -/
private def checkPlacements {n : Nat} {children : Fin n → CoordinateTriangle}
    (placements : DependentVector (fun child : Fin n => ChildPlacement source (children child))) :
    FiniteCheck (fun child => (placements.get child).Complete) :=
  match placements with
  | .nil => .valid fun child => Fin.elim0 child
  | .cons head tail =>
      match head with
      | .placed index checked =>
          match checkPlacements tail with
          | .valid rest => .valid fun child => Fin.cases (by change True; trivial) rest child
          | .invalid child missing => .invalid child.succ missing
      | .unresolved missing => .invalid 0 (by intro h; exact h)

/-- Check the existing cached placements, retaining the first unresolved original cut child. -/
public def verify (scan : TriangleScan source original) : Outcome scan :=
  match checkPlacements scan.placements with
  | .valid complete => .covered complete
  | .invalid child missing => .unresolved child missing

end TriangleScan


set_option genInjectivity false in
/-- The exact target half and all of its retained cut children, with their actual source decisions. -/
public structure HalfScan (source : Fin count → CoordinateTriangle) (target : Box) (upper : Bool) where
  /-- The two-dimensional cut work uses the exact original source supporting lines. -/
  work : LineSequence (sourceLines source) [half target upper]
  /-- Each final original child occurrence has its own actual placement result. -/
  placements : DependentVector (fun child : Fin work.leaves.length =>
    ChildPlacement source (work.leaves.get child))

namespace HalfScan

variable {upper : Bool}

/-- Use the unchanged rectangle half as the original target of the triangular coverage check. -/
private def asTriangle (scan : HalfScan source target upper) : TriangleScan source (half target upper) :=
  ⟨scan.work, scan.placements⟩

/-- Cut the original target half and check its retained children once in their original order. -/
public def inspect (source : Fin count → CoordinateTriangle) (target : Box) (upper : Bool) :
    HalfScan source target upper :=
  let scan := TriangleScan.inspect source (half target upper)
  ⟨scan.work, scan.placements⟩

/-- The existing exact cutting refinements preserve coverage of every original target triangle point. -/
public theorem existsChild (scan : HalfScan source target upper) (query : Canonical)
    (inside : FaceContains (half target upper) (point query)) :
    ∃ index : Fin scan.work.leaves.length, FaceContains (scan.work.leaves.get index) (point query) :=
  scan.asTriangle.existsChild query inside

/-- Reuse the actual child placements to locate any point of the original target half in its original source bank. -/
public def locate (scan : HalfScan source target upper)
    (complete : ∀ child, (scan.placements.get child).Complete)
    (query : Canonical) (inside : FaceContains (half target upper) (point query)) :
    {index : Fin count // FaceContains (source index) (point query)} :=
  scan.asTriangle.locate complete query inside

end HalfScan

/-- Both original cut halves of the target retain their actual placement decisions. -/
public abbrev Scans (source : Fin count → CoordinateTriangle) (target : Box) :=
  (upper : Bool) → HalfScan source target upper

/-- Materialize both actual original halves and preserve their separate exact coverage checks. -/
public def inspect (source : Fin count → CoordinateTriangle) (target : Box) : Scans source target :=
  let lower := HalfScan.inspect source target false
  let upper := HalfScan.inspect source target true
  fun | false => lower | true => upper

set_option genInjectivity false in
/-- Decide that every cut child of the two original target halves has a certified original source face. -/
public inductive Outcome (scans : Scans source target) where
  /-- Both actual complete placement tables are retained. -/
  | covered (all : ∀ upper child, ((scans upper).placements.get child).Complete)
  /-- Preserve the actual unresolved child index and its failed placement. -/
  | unresolved (upper : Bool) (child : Fin (scans upper).work.leaves.length)
      (missing : ¬ ((scans upper).placements.get child).Complete)

/-- Verify both cached halves and retain the first unresolved original occurrence if there is one. -/
public def verify (scans : Scans source target) : Outcome scans :=
  match TriangleScan.checkPlacements (scans false).placements with
  | .invalid child missing => .unresolved false child missing
  | .valid lower =>
    match TriangleScan.checkPlacements (scans true).placements with
    | .invalid child missing => .unresolved true child missing
    | .valid upper => .covered (fun | false => lower | true => upper)

/-- The certified cut cover gives the original indexed covering function used by planar area normalization. -/
public def locate (scans : Scans source target) (proper : target.Proper)
    (complete : ∀ upper child, ((scans upper).placements.get child).Complete)
    (query : Canonical) (inside : target.Contains query) :
    {index : Fin count // FaceContains (source index) (point query)} :=
  match containsDecision (half target true) query with
  | .isTrue upper => (scans true).locate (complete true) query upper
  | .isFalse notUpper => (scans false).locate (complete false) query
      ((half_contains proper query inside).elim (fun contradiction => (notUpper contradiction).elim) id)

end Purelib.Geometry.Triangles.BoxRefinement.RectangleCover
