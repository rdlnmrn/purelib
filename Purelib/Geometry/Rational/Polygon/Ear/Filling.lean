module

public import Purelib.Geometry.Rational.Polygon.Ear.Triangulation
import Purelib.Geometry.Rational.Polygon.Ear
import Purelib.Geometry.Rational.Polygon.Boundary
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Remove
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Remove
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Topology.Polygon.Stokes.Family
import Purelib.Topology.Polygon.Stokes.VertexWord
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Finite recursive filling of retained original vertex words

Each level retains its actual checked search result, selected original
candidate and clipped word. Successful meshes reuse the original
triangulation owner with exact anchored boundary and positive face proofs.
Inconclusive traces retain every attempted word, complete rejection family
and the selected history leading to that finite stopping criterion. They
make no global geometric impossibility or ear-completeness claim.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear.Filling

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon

variable {vertexCount size remaining : Nat}

/-- Retain the exact original search value with its defining identity to the same finite procedure. -/
abbrev Prepared (coordinates : Fin vertexCount → Canonical) (vertices : Vec (Fin vertexCount) size) :=
  {result : (entries : Attempts coordinates vertices) × DependentVector.Selection entries //
    result = search size coordinates vertices}

/-- The selected original bounded occurrence and its exact payload identity in the retained bank. -/
abbrev Selected {coordinates : Fin vertexCount → Canonical} {vertices : Vec (Fin vertexCount) size}
    (prepared : Prepared coordinates vertices) :=
  (position : Fin size) × {candidate : Candidate coordinates vertices position //
    prepared.val.1.get position = .inl candidate}

/-- Every original rejected corner retains its actual obstruction and pointwise identity to the same bank. -/
abbrev Rejected {coordinates : Fin vertexCount → Canonical} {vertices : Vec (Fin vertexCount) size}
    (prepared : Prepared coordinates vertices) :=
  {rejections : DependentVector (fun position => Obstruction coordinates vertices position) //
    ∀ position, prepared.val.1.get position = .inr (rejections.get position)}

namespace Prepared

/-- A positive empty original corner identifies an accepted payload in the same retained search bank.

The original bounded row either contains its actual candidate or an
obstruction. Exact corner readbacks contradict nonpositive orientation
and blocked original vertices, so the accepted witness retains that row's
original candidate and defining equation without rebuilding its bank.
-/
theorem selected_of_empty_corner {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) size} (prepared : Prepared coordinates vertices)
    (position : Fin size) (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (empty : ∀ index, ¬IsCorner position index →
      ¬Triangle.Contains corner.triangle.first corner.triangle.second corner.triangle.third
        (coordinates (vertices index))) :
    ∃ selected : Selected prepared, selected.1 = position := by
  cases found : prepared.val.1.get position with
  | inl candidate => exact ⟨⟨position, ⟨candidate, found⟩⟩, rfl⟩
  | inr obstruction =>
      cases obstruction with
      | orientation original nonpositive =>
          have translated := Eq.mp (congrArg (fun value => value ≤ (0 : Fraction.Rational))
            (original.area_eq_of_same corner)) nonpositive
          exact (positive.2 translated).elim
      | vertex original originalPositive blocked =>
          have member := (Obstruction.vertex_contains original originalPositive blocked).2
          rewrite [original.triangle_eq corner] at member
          exact (empty blocked.1 blocked.2.property member).elim

/-- Every occurrence of a three-vertex word has the same cyclic signed corner area. -/
private theorem triangle_corner_area (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) 3) (position : Fin 3) :
    (Corner.ofVertices 3 coordinates vertices position).area =
      Triangle.determinant (coordinates (vertices 0)) (coordinates (vertices 1)) (coordinates (vertices 2)) := by
  have cases : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2 := by decide
  rcases cases position with rfl | rfl | rfl
  · rewrite [Corner.ofVertices_area]
    change Triangle.determinant (coordinates (vertices 2)) (coordinates (vertices 0))
      (coordinates (vertices 1)) = _
    unfold Triangle.determinant
    ring1
  · rewrite [Corner.ofVertices_area]
    rfl
  · rewrite [Corner.ofVertices_area]
    change Triangle.determinant (coordinates (vertices 1)) (coordinates (vertices 2))
      (coordinates (vertices 0)) = _
    unfold Triangle.determinant
    ring1

/-- A positive three-vertex word has an actual accepted search row away from either endpoint of any edge.

All three cyclic corners have the same original signed area. The third
occurrence is therefore positive and has no unprotected vertex to test.
Its accepted payload comes from the retained original search bank.
-/
theorem selected_away_from_edge_of_triangle {coordinates : Fin vertexCount → Canonical}
    {vertices : Vec (Fin vertexCount) 3} (prepared : Prepared coordinates vertices)
    {position : Fin 3} (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (edge : Fin 3) :
    ∃ selected : Selected prepared,
      selected.1 ≠ edge ∧ selected.1 ≠ Successor.cyclicSuccessor (by decide) edge := by
  let cyclePositive : 0 < 3 := by decide
  let tip := Successor.cyclicSuccessor cyclePositive (Successor.cyclicSuccessor cyclePositive edge)
  let target := Corner.ofVertices 3 coordinates vertices tip
  have sameArea : corner.area = target.area :=
    (corner.area_eq_of_same (Corner.ofVertices 3 coordinates vertices position)).trans
      ((triangle_corner_area coordinates vertices position).trans
        (triangle_corner_area coordinates vertices tip).symm)
  have targetPositive : 0 < target.area :=
    Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value) sameArea) positive
  have everyCorner : ∀ (tip index : Fin 3), IsCorner tip index := by decide
  obtain ⟨selected, selectedTip⟩ := prepared.selected_of_empty_corner tip target targetPositive
    (fun index unprotected => (unprotected (everyCorner tip index)).elim)
  have different : ∀ edge : Fin 3,
      Successor.cyclicSuccessor cyclePositive (Successor.cyclicSuccessor cyclePositive edge) ≠ edge ∧
        Successor.cyclicSuccessor cyclePositive (Successor.cyclicSuccessor cyclePositive edge) ≠
          Successor.cyclicSuccessor cyclePositive edge := by decide
  exact ⟨selected, fun same => (different edge).1 (selectedTip.symm.trans same),
    fun same => (different edge).2 (selectedTip.symm.trans same)⟩

end Prepared

/-- A checked view of the original triangulation owner with its same anchored boundary and positive faces.

This certificate records finite incidence and scalar orientation. It does
not assert geometric disjointness, embeddedness or completeness of the
finite corner criterion on arbitrary input words.
-/
abbrev Certificate (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (remaining + 3)) :=
  {mesh : Stokes.Triangulation vertexCount (remaining + 1) //
    mesh.boundary = Stokes.VertexWord.boundary vertices ∧
      ∀ index, 0 < Triangle.determinant (coordinates (mesh.faces index).first)
        (coordinates (mesh.faces index).second) (coordinates (mesh.faces index).third)}

set_option genInjectivity false in
/-- One retained original clipping step with its checked search, actual selected payload and stored reduced word.

The request word remains a value in the cache. Selection belongs to its
actual search result, and deletion creates the reduced word once with its
original-label identity. Both successful and stopped executions reuse this
same cache and branch logic.
-/
structure Clip (coordinates : Fin vertexCount → Canonical) (remaining : Nat) where
  /-- The same original active word before this deletion. -/ vertices : Vec (Fin vertexCount) (remaining + 4)
  /-- The actual complete search value for that same original word. -/ prepared : Prepared coordinates vertices
  /-- The actual bounded selected occurrence and original candidate cache. -/ selected : Selected prepared
  /-- The retained search chose exactly this original candidate payload. -/ decision_eq : prepared.val.2 = .inl selected
  /-- The original surviving vertex labels materialized once in their same order. -/ reduced : Vec (Fin vertexCount)
    (remaining + 3)
  /-- The reduced cache is the actual deletion of the selected original occurrence. -/ reduced_eq :
    reduced = Data.Vector.Remove.erase vertices selected.1

constructive_injectivity Clip

/-- The terminal mesh retains exactly its original three-label face and no internal seam. -/
abbrev TerminalReadback {coordinates : Fin vertexCount → Canonical} (vertices : Vec (Fin vertexCount) 3)
    (filled : Certificate coordinates vertices) : Prop :=
  (∀ index, filled.val.faces index = ⟨vertices 0, vertices 1, vertices 2⟩) ∧ filled.val.internalEdges = []

/-- A reconstructed mesh retains the computed new face, exact child face tail and original internal seam tail. -/
abbrev Reinserted {coordinates : Fin vertexCount → Canonical} (step : Clip coordinates remaining)
    (child : Certificate coordinates step.reduced) (filled : Certificate coordinates step.vertices) : Prop :=
  filled.val.faces 0 =
      ⟨(Stokes.VertexWord.eraseSplit step.vertices step.selected.1).edge.finish,
        (Stokes.VertexWord.eraseSplit step.vertices step.selected.1).edge.start, step.vertices step.selected.1⟩ ∧
    (∀ index, filled.val.faces index.succ = child.val.faces index) ∧
      filled.val.internalEdges = (Stokes.VertexWord.eraseSplit step.vertices step.selected.1).edge ::
        child.val.internalEdges

set_option genInjectivity false in
/-- Retained execution evidence for a successful mesh or the actual finite criterion where filling stopped.

Every search and branch is linked to its original procedure. Successful
steps keep their exact child and reconstructed mesh values with face and
seam readbacks. Stopped steps preserve the same clipping caches and all
original terminal obstructions; no failed attempt proves nonexistence of
another geometric triangulation.
-/
inductive Trace (coordinates : Fin vertexCount → Canonical) : {remaining : Nat} →
    (vertices : Vec (Fin vertexCount) (remaining + 3)) → Option (Certificate coordinates vertices) → Type 2 where
  /-- The actual finite search rejected every corner of this retained word. -/ | exhausted
    (remaining : Nat) (vertices : Vec (Fin vertexCount) (remaining + 3))
    (prepared : Prepared coordinates vertices) (rejections : Rejected prepared)
    (decision_eq : prepared.val.2 = .inr rejections) : Trace coordinates vertices none
  /-- An actual selected terminal corner certifies this retained original one-face mesh. -/ | terminal
    (vertices : Vec (Fin vertexCount) 3) (prepared : Prepared coordinates vertices) (selected : Selected prepared)
    (decision_eq : prepared.val.2 = .inl selected) (filled : Certificate coordinates vertices)
    (readback : TerminalReadback vertices filled) : Trace coordinates vertices (some filled)
  /-- The same checked clipping step and successful child reconstruct the retained original mesh. -/ | reinsert
    (remaining : Nat) (step : Clip coordinates remaining) (childFilled : Certificate coordinates step.reduced)
    (child : Trace coordinates step.reduced (some childFilled)) (filled : Certificate coordinates step.vertices)
    (readback : Reinserted step childFilled filled) : Trace coordinates step.vertices (some filled)
  /-- The actual selected clipping step retains the child word and its complete stopped execution. -/ | halted
    (remaining : Nat) (step : Clip coordinates remaining) (child : Trace coordinates step.reduced none) :
      Trace coordinates step.vertices none

constructive_injectivity Trace

/-- Successful execution retains its exact checked original mesh and the trace producing those same cached faces. -/
abbrev Success (coordinates : Fin vertexCount → Canonical) (vertices : Vec (Fin vertexCount) (remaining + 3)) :=
  (filled : Certificate coordinates vertices) × Trace coordinates vertices (some filled)

/-- A finite inconclusive execution retains every actual clipping step and all obstructions at its stopped word. -/
abbrev Inconclusive (coordinates : Fin vertexCount → Canonical) (vertices : Vec (Fin vertexCount) (remaining + 3)) :=
  Trace coordinates vertices none

/-- The public finite filling outcome contains a checked mesh or the full actual inconclusive execution. -/
abbrev Result (coordinates : Fin vertexCount → Canonical) (vertices : Vec (Fin vertexCount) (remaining + 3)) :=
  PSum (Success coordinates vertices) (Inconclusive coordinates vertices)

/-- Run and retain the original search once, with a defining identity to that same actual result. -/
@[expose] def checkedSearch (size : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) size) : Prepared coordinates vertices :=
  let result := search size coordinates vertices
  ⟨result, rfl⟩

namespace Clip

/-- Materialize one actual deletion from the retained accepted search without rerunning its original producer. -/
@[expose] def ofPrepared (remaining : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (remaining + 4)) (prepared : Prepared coordinates vertices)
    (selected : Selected prepared) (decision_eq : prepared.val.2 = .inl selected) : Clip coordinates remaining :=
  let reduced := Data.Vector.Remove.erase vertices selected.1
  ⟨vertices, prepared, selected, decision_eq, reduced, rfl⟩

/-- The actual retained reduced word preserves embeddedness through its same selected original candidate cache. -/
theorem reduced_embedded {coordinates : Fin vertexCount → Canonical} (step : Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) :
    Boundary.Embedded (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (step.reduced index)) := by
  have long : 3 < remaining + 4 :=
    Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ remaining)))
  have erased := step.selected.2.val.erase_embedded (Nat.zero_lt_succ (remaining + 2)) long embedded
  exact Eq.mp (congrArg (fun vertices : Vec (Fin vertexCount) (remaining + 3) =>
    Boundary.Embedded (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (vertices index)))
      step.reduced_eq.symm) erased

/-- The same retained selected triangle meets each surviving original boundary edge only at its two protected vertices.

The original candidate cache provides positivity and all outside readings.
The step retains the same active word and selected occurrence, so the
complete triangle intersection law consumes the original embedding without
another geometric check or reconstruction of the selected triangle.
-/
theorem triangle_boundary_meeting {coordinates : Fin vertexCount → Canonical} (step : Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) (edge : Fin (remaining + 4))
    (notPrevious : edge ≠ Predecessor.cyclicPredecessor (Nat.zero_lt_succ (remaining + 3)) step.selected.1)
    (notSelected : edge ≠ step.selected.1) {time : Data.Rat.Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    Triangle.Contains step.selected.2.val.corner.triangle.first step.selected.2.val.corner.triangle.second
        step.selected.2.val.corner.triangle.third
        (Boundary.point (Nat.zero_lt_succ (remaining + 3)) (fun index => coordinates (step.vertices index)) edge time) ↔
      (Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) edge =
          Predecessor.cyclicPredecessor (Nat.zero_lt_succ (remaining + 3)) step.selected.1 ∧ time = 1) ∨
        (edge = Successor.cyclicSuccessor (Nat.zero_lt_succ (remaining + 3)) step.selected.1 ∧ time = 0) := by
  have long : 3 < remaining + 4 :=
    Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ remaining)))
  exact step.selected.2.val.triangle_boundary_meeting long embedded edge notPrevious notSelected unit

/-- The stored child boundary meets the same removed ear precisely on its retained closing chord.

The selected candidate and original embedding supply the geometric law.
Only the stored reduced-word identity is transported, so the statement
uses the exact child cache consumed by recursive filling, with unchanged
original labels and independent unit parameters.
-/
theorem reduced_triangle_meeting {coordinates : Fin vertexCount → Canonical} (step : Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) (edge : Fin (remaining + 3))
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Triangle.Contains step.selected.2.val.corner.triangle.first step.selected.2.val.corner.triangle.second
        step.selected.2.val.corner.triangle.third
        (Boundary.point (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (step.reduced index)) edge time) ↔
      ∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
        Boundary.point (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (step.reduced index)) edge time =
          line step.selected.2.val.corner.triangle.first
            (step.selected.2.val.corner.triangle.third - step.selected.2.val.corner.triangle.first) sideTime := by
  have long : 3 < remaining + 4 :=
    Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ remaining)))
  have erased := step.selected.2.val.erase_triangle_meeting (Nat.zero_lt_succ (remaining + 2)) long embedded
    edge unit
  rewrite [← step.reduced_eq] at erased
  exact erased

/-- A filled-ear query strictly above its closing chord is off the same retained child boundary.

The original selected candidate confines child-boundary contact with the
removed triangle to that chord. Its strictly positive closing-side reading
excludes every such contact, including the two original incident sides.
-/
theorem reduced_off_in_ear {coordinates : Fin vertexCount → Canonical}
    (step : Clip coordinates remaining)
    (embedded : Boundary.Embedded (Nat.zero_lt_succ (remaining + 3))
      (fun index => coordinates (step.vertices index))) (query : Canonical)
    (sides : let triangle := step.selected.2.val.corner.triangle
      0 ≤ Triangle.determinant triangle.first triangle.second query ∧
        0 ≤ Triangle.determinant triangle.second triangle.third query ∧
          0 < Triangle.determinant triangle.third triangle.first query)
    (edge : Fin (remaining + 3)) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    Boundary.point (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (step.reduced index)) edge time ≠ query := by
  let triangle := step.selected.2.val.corner.triangle
  have positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third :=
    step.selected.2.val.positive.trans_eq step.selected.2.val.corner.area_eq
  have inside := Triangle.contains_of_determinants_nonnegative triangle.first triangle.second triangle.third
    query positive sides.1 sides.2.1 sides.2.2.1
  intro same
  have boundaryInside : Triangle.Contains triangle.first triangle.second triangle.third
      (Boundary.point (Nat.zero_lt_succ (remaining + 2))
        (fun index => coordinates (step.reduced index)) edge time) :=
    Eq.mp (congrArg (Triangle.Contains triangle.first triangle.second triangle.third) same.symm) inside
  obtain ⟨sideTime, _, closing⟩ := (step.reduced_triangle_meeting embedded edge unit).mp boundaryInside
  have vanished : Triangle.determinant triangle.third triangle.first query = 0 := by
    rewrite [←same, closing, Triangle.determinant_line]
    simp only [-eq_self, -iff_self, Triangle.determinant]
    ring1
  exact sides.2.2.ne' vanished

/-- A query outside the removed triangle and off the parent boundary is off the same retained child boundary.

Every child edge reads its unchanged original parent edge or the selected
corner's closing chord. The original query exclusion handles unchanged
edges, while that closing chord lies in the removed triangle. Transport
uses the step's exact reduced-word cache without reconstructing deletion.
-/
theorem reduced_off_of_parent_off_of_outside {coordinates : Fin vertexCount → Canonical}
    (step : Clip coordinates remaining) (query : Canonical)
    (parentOff : ∀ (edge : Fin (remaining + 4)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → Boundary.point (Nat.zero_lt_succ (remaining + 3))
        (fun index => coordinates (step.vertices index)) edge time ≠ query)
    (outside : ¬Triangle.Contains step.selected.2.val.corner.triangle.first
      step.selected.2.val.corner.triangle.second step.selected.2.val.corner.triangle.third query)
    (edge : Fin (remaining + 3)) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    Boundary.point (Nat.zero_lt_succ (remaining + 2))
      (fun index => coordinates (step.reduced index)) edge time ≠ query := by
  have wordRead := congrArg
    (fun vertices : Vec (Fin vertexCount) (remaining + 3) =>
      Boundary.point (Nat.zero_lt_succ (remaining + 2)) (fun index => coordinates (vertices index)) edge time)
    step.reduced_eq
  have reading := wordRead.trans
    (step.selected.2.val.corner.erase_boundary_point (Nat.zero_lt_succ (remaining + 2)) edge time)
  intro same
  by_cases previous : Data.Fin.Remove.restoreFinIndex step.selected.1 edge =
      Predecessor.cyclicPredecessor (Nat.zero_lt_succ (remaining + 3)) step.selected.1
  · rewrite [ite_eq_left previous] at reading
    apply outside
    exact Eq.mp (congrArg (fun point : Canonical => Triangle.Contains
      step.selected.2.val.corner.triangle.first step.selected.2.val.corner.triangle.second
        step.selected.2.val.corner.triangle.third point) (reading.symm.trans same))
      (Triangle.contains_lastSide _ _ _ unit)
  · rewrite [ite_eq_right previous] at reading
    exact parentOff _ time unit (reading.symm.trans same)

end Clip

/-- Construct the retained original terminal face from its actual selected positive corner cache.

The selected corner provides orientation through its scalar area law. Its
bank and exact candidate remain in the trace; the mesh keeps the same
original three labels rather than creating another coordinate owner.
-/
@[expose] def finishTriangle (coordinates : Fin vertexCount → Canonical) (vertices : Vec (Fin vertexCount) 3)
    (prepared : Prepared coordinates vertices) (selected : Selected prepared)
    (decision_eq : prepared.val.2 = .inl selected) : Success coordinates vertices :=
  let face : Stokes.OrientedTriangle vertexCount := ⟨vertices 0, vertices 1, vertices 2⟩
  let mesh := Stokes.Triangulation.triangle face
  let filled : Certificate coordinates vertices :=
    ⟨mesh, (Stokes.Triangulation.triangle_boundary face).trans (Stokes.VertexWord.boundary_three vertices),
      selected.2.val.triangle_positive⟩
  ⟨filled, .terminal vertices prepared selected decision_eq filled
    ⟨Stokes.Triangulation.triangle_faces face, Stokes.Triangulation.triangle_internalEdges face⟩⟩

/-- Reconstruct one original clipped word using the exact retained child mesh and selected candidate cache.

The reduced-word identity transports the child's boundary. Reconstruction
runs once, retaining its original face and seam tails; its scalar positive
proof consumes the same selected corner cache. The trace binds both mesh
values through their complete pointwise face and internal-edge readbacks.
-/
@[expose] def reinsert {coordinates : Fin vertexCount → Canonical} (step : Clip coordinates remaining)
    (child : Success coordinates step.reduced) : Success coordinates step.vertices :=
  let boundary_eq := child.1.property.1.trans (congrArg Stokes.VertexWord.boundary step.reduced_eq)
  let mesh := Stokes.VertexWord.reinsert step.vertices step.selected.1 child.1.val boundary_eq
  let filled : Certificate coordinates step.vertices :=
    ⟨mesh, Stokes.VertexWord.reinsert_boundary step.vertices step.selected.1 child.1.val boundary_eq,
      step.selected.2.val.reinsert_positive child.1.val boundary_eq child.1.property.2⟩
  ⟨filled, .reinsert remaining step child.1 child.2 filled
    ⟨Stokes.VertexWord.reinsert_zero step.vertices step.selected.1 child.1.val boundary_eq,
      Stokes.VertexWord.reinsert_succ step.vertices step.selected.1 child.1.val boundary_eq,
      Stokes.VertexWord.reinsert_internalEdges step.vertices step.selected.1 child.1.val boundary_eq⟩⟩

/-- Continue finite filling from the same already retained checked search value.

Both accepted and rejected branches use that exact original result. Each
accepted step materializes its reduced word once before preparing the
child's own search; the root search is never rerun by this entry point.
-/
@[expose] def fromPrepared : (remaining : Nat) → (coordinates : Fin vertexCount → Canonical) →
    (vertices : Vec (Fin vertexCount) (remaining + 3)) → Prepared coordinates vertices → Result coordinates vertices
  | 0, coordinates, vertices, prepared =>
      match decision_eq : prepared.val.2 with
      | .inl selected => .inl (finishTriangle coordinates vertices prepared selected decision_eq)
      | .inr rejections => .inr (.exhausted 0 vertices prepared rejections decision_eq)
  | remaining + 1, coordinates, vertices, prepared =>
      match decision_eq : prepared.val.2 with
      | .inl selected =>
          let step := Clip.ofPrepared remaining coordinates vertices prepared selected decision_eq
          let next := checkedSearch (remaining + 3) coordinates step.reduced
          match fromPrepared remaining coordinates step.reduced next with
          | .inl child => .inl (reinsert step child)
          | .inr child => .inr (.halted remaining step child)
      | .inr rejections => .inr (.exhausted (remaining + 1) vertices prepared rejections decision_eq)
termination_by structural remaining _ _ _ => remaining

/-- Recursively construct a positive incidence mesh from the original coordinate owner and active vertex word.

The original finite search is prepared once, then the same recursive worker
reuses it. Success returns the exact original boundary and positive faces;
exhaustion retains every original attempted word and rejection, without a
caller triangulation, ear or orientation certificate.
-/
@[expose] def prepare (remaining : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Vec (Fin vertexCount) (remaining + 3)) : Result coordinates vertices :=
  let prepared := checkedSearch (remaining + 3) coordinates vertices
  fromPrepared remaining coordinates vertices prepared

namespace Trace

/-- Count the actual retained original clipping steps, stopping at the terminal search outcome. -/
@[expose] def depth {coordinates : Fin vertexCount → Canonical} : {remaining : Nat} →
    {vertices : Vec (Fin vertexCount) (remaining + 3)} → {result : Option (Certificate coordinates vertices)} →
      Trace coordinates vertices result → Nat
  | _, _, _, .exhausted _ _ _ _ _ => 0
  | _, _, _, .terminal _ _ _ _ _ _ => 0
  | _, _, _, .reinsert _ _ _ child _ _ => depth child + 1
  | _, _, _, .halted _ _ child => depth child + 1

/-- Read the actual further cut budget of the same word where the finite search stopped. -/
@[expose] def unspent {coordinates : Fin vertexCount → Canonical} : {budget : Nat} →
    {vertices : Vec (Fin vertexCount) (budget + 3)} → Trace coordinates vertices none → Nat
  | _, _, .exhausted budget _ _ _ _ => budget
  | _, _, .halted _ _ child => unspent child

/-- The actual selected steps and stopped word account for the complete original finite cut budget. -/
theorem depth_add_unspent {coordinates : Fin vertexCount → Canonical} : {budget : Nat} →
    {vertices : Vec (Fin vertexCount) (budget + 3)} → (trace : Trace coordinates vertices none) →
      trace.depth + trace.unspent = budget
  | budget, _, .exhausted _ _ _ _ _ => by
      cases budget <;> exact Nat.zero_add _
  | budget + 1, _, .halted _ _ child => by
      change (child.depth + 1) + child.unspent = budget + 1
      calc
        _ = (child.depth + child.unspent) + 1 := by
          rewrite [Nat.add_assoc, Nat.add_comm 1 child.unspent, ← Nat.add_assoc]
          rfl
        _ = budget + 1 := congrArg Nat.succ (depth_add_unspent child)
termination_by structural budget _ _ => budget

/-- A successful trace performs exactly the original available cuts before its retained terminal triangle. -/
theorem depth_eq {coordinates : Fin vertexCount → Canonical} : {budget : Nat} →
    {vertices : Vec (Fin vertexCount) (budget + 3)} → {filled : Certificate coordinates vertices} →
      (trace : Trace coordinates vertices (some filled)) → trace.depth = budget
  | _, _, _, .terminal _ _ _ _ _ _ => rfl
  | budget + 1, _, _, .reinsert _ _ _ child _ _ => congrArg Nat.succ (depth_eq child)
termination_by structural budget _ _ _ => budget

/-- Every retained successful face uses three occurrences of its original active word.

The terminal readback supplies its original three positions. Each clipping
step retains its selected neighboring positions and restores the child
positions through the same original deletion cache.
-/
theorem face_vertices_supported {coordinates : Fin vertexCount → Canonical} :
    {budget : Nat} →
    {vertices : Vec (Fin vertexCount) (budget + 3)} →
    {filled : Certificate coordinates vertices} →
    (trace : Trace coordinates vertices (some filled)) →
    (face : Fin (budget + 1)) →
      ∃ first second third : Fin (budget + 3),
        filled.val.faces face =
          ⟨vertices first, vertices second, vertices third⟩
  | _, _, _, .terminal _ _ _ _ _ readback, face =>
      ⟨0, 1, 2, readback.1 face⟩
  | budget + 1, _, _, .reinsert _ step _ child _ readback, face => by
      refine Fin.cases ?_ (fun index => ?_) face
      · refine ⟨
          Successor.cyclicSuccessor
            (Nat.zero_lt_succ (budget + 3)) step.selected.1,
          Predecessor.cyclicPredecessor
            (Nat.zero_lt_succ (budget + 3)) step.selected.1,
          step.selected.1, ?_⟩
        exact readback.1.trans
          (congrArg
            (fun edge : Stokes.OrientedEdge vertexCount =>
              (⟨edge.finish, edge.start, step.vertices step.selected.1⟩ :
                Stokes.OrientedTriangle vertexCount))
            (Stokes.VertexWord.eraseSplit_edge
              step.vertices step.selected.1
              (Nat.zero_lt_succ (budget + 3))))
      · obtain ⟨first, second, third, childFace⟩ :=
          face_vertices_supported child index
        let restore :=
          Data.Fin.Remove.restoreFinIndex step.selected.1
        have reducedRead (position : Fin (budget + 3)) :
            step.reduced position = step.vertices (restore position) :=
          (congrArg
            (fun word : Vec (Fin vertexCount) (budget + 3) =>
              word position)
            step.reduced_eq).trans
            (Data.Vector.Remove.erase_apply
              step.vertices step.selected.1 position)
        refine ⟨restore first, restore second, restore third, ?_⟩
        exact (readback.2.1 index).trans
          (childFace.trans (by
            rewrite [reducedRead first, reducedRead second,
              reducedRead third]
            rfl))
termination_by structural budget _ _ _ _ => budget

end Trace

end Purelib.Geometry.Rational.Polygon.Ear.Filling
