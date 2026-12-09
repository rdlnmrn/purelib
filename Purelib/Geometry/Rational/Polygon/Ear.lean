module

public import Purelib.Geometry.Rational.Affine.Triangle
public import Purelib.Geometry.Rational.Polygon.Boundary
public import Purelib.Data.Vector.Remove
import Purelib.Data.Fin.Remove.Cyclic
import Purelib.Data.Fin.Remove
import Purelib.Data.Fin.Cyclic.Bijection
public import Purelib.Topology.Mesh.CoordinateTriangulation
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Cyclic.Predecessor
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Computed positive empty corners of retained rational polygons

Every candidate keeps its original active vertex word and coordinate owner.
Its neighbor triangle and determinant are cached before testing intervening
vertices. Negative directed-side readings certify exclusion from that filled
triangle. Exhaustion retains one explicit violated finite criterion per
original corner; it makes no global impossibility claim about triangulation.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Ear

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {vertexCount size : Nat}

/-- The original previous, selected and next active positions are the three protected corner occurrences. -/
abbrev IsCorner (position index : Fin size) : Prop :=
  index = Predecessor.cyclicPredecessor (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position ∨
    index = position ∨
      index = Successor.cyclicSuccessor (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position

/-- One negative original side reading retains its bounded side and computed rational value. -/
abbrev Gap (triangle : CoordinateTriangle) (point : Canonical) :=
  {reading : Fin 3 × Fraction.Rational //
    reading.2 = Triangle.sideReading triangle.first triangle.second triangle.third point reading.1 ∧ reading.2 < 0}

/-- Three nonnegative original side readings obstruct the strict empty-corner criterion at this same point. -/
abbrev Blocked (triangle : CoordinateTriangle) (point : Canonical) :=
  {readings : Fraction.Rational × Fraction.Rational × Fraction.Rational //
    readings.1 = Triangle.determinant triangle.first triangle.second point ∧
      readings.2.1 = Triangle.determinant triangle.second triangle.third point ∧
        readings.2.2 = Triangle.determinant triangle.third triangle.first point ∧
          0 ≤ readings.1 ∧ 0 ≤ readings.2.1 ∧ 0 ≤ readings.2.2}

namespace Gap

/-- The same retained negative scalar proves negativity of its actual original side reading. -/
theorem negative {triangle : CoordinateTriangle} {point : Canonical} (gap : Gap triangle point) :
    Triangle.sideReading triangle.first triangle.second triangle.third point gap.val.1 < 0 :=
  Eq.mp (congrArg (fun value => value < (0 : Fraction.Rational)) gap.property.1) gap.property.2

end Gap

namespace Blocked

/-- Every original side reading is nonnegative in the retained three-reading obstruction. -/
theorem side_nonnegative {triangle : CoordinateTriangle} {point : Canonical}
    (blocked : Blocked triangle point) (side : Fin 3) :
    0 ≤ Triangle.sideReading triangle.first triangle.second triangle.third point side := by
  have cases : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases cases side with rfl | rfl | rfl
  · exact Eq.mp (congrArg (fun value => (0 : Fraction.Rational) ≤ value) blocked.property.1)
      blocked.property.2.2.2.1
  · exact Eq.mp (congrArg (fun value => (0 : Fraction.Rational) ≤ value) blocked.property.2.1)
      blocked.property.2.2.2.2.1
  · exact Eq.mp (congrArg (fun value => (0 : Fraction.Rational) ≤ value) blocked.property.2.2.1)
      blocked.property.2.2.2.2.2

/-- The retained nonnegative side readings prove actual membership in this same positively oriented triangle. -/
theorem contains {triangle : CoordinateTriangle} {point : Canonical} (blocked : Blocked triangle point)
    (positive : 0 < Triangle.determinant triangle.first triangle.second triangle.third) :
    Triangle.Contains triangle.first triangle.second triangle.third point :=
  Triangle.contains_of_determinants_nonnegative _ _ _ _ positive
    (blocked.side_nonnegative 0) (blocked.side_nonnegative 1) (blocked.side_nonnegative 2)

/-- Normalize the actual cached area and side scalars with certified unit parameters and original point readback.

The operation consumes the retained numerical fields directly. Their
original defining equalities identify the same triangle and tested point;
the proof does not require a new geometric membership witness from a caller.
-/
theorem parameters_spec {triangle : CoordinateTriangle} {point : Canonical} (blocked : Blocked triangle point)
    {area : Fraction.Rational} (area_eq : area =
      Triangle.determinant triangle.first triangle.second triangle.third) (positive : 0 < area) :
    let times := Triangle.parameters area blocked.val.1 blocked.val.2.2
    (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
      Triangle.point triangle.first triangle.second triangle.third times.1 times.2 = point := by
  have actualPositive := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value) area_eq) positive
  have spec := Triangle.parameters_spec triangle.first triangle.second triangle.third point actualPositive
    (blocked.side_nonnegative 0) (blocked.side_nonnegative 1) (blocked.side_nonnegative 2)
  change (0 ≤ (Triangle.parameters area blocked.val.1 blocked.val.2.2).1 ∧
      (Triangle.parameters area blocked.val.1 blocked.val.2.2).1 ≤ 1) ∧
    (0 ≤ (Triangle.parameters area blocked.val.1 blocked.val.2.2).2 ∧
      (Triangle.parameters area blocked.val.1 blocked.val.2.2).2 ≤ 1) ∧ _
  rewrite [area_eq, blocked.property.1, blocked.property.2.2.1]
  exact spec

end Blocked

/-- Compute retained side readings and return either their common nonnegativity or an explicit negative side.

Each returned rational is the actual compared reading. A blocked result
states the finite closed-side condition; it does not assume a separate
inverse parametrization or a global polygon-inside theorem.
-/
@[expose] def checkPoint (triangle : CoordinateTriangle) (point : Canonical) :
    PSum (Blocked triangle point) (Gap triangle point) :=
  let first := Triangle.determinant triangle.first triangle.second point
  let middle := Triangle.determinant triangle.second triangle.third point
  let last := Triangle.determinant triangle.third triangle.first point
  let negative : ∀ value : Fraction.Rational, (¬0 ≤ value) → value < 0 := fun value rejected =>
    match Basic.le_total value 0 with
    | .inl below => ⟨below, rejected⟩
    | .inr above => (rejected above).elim
  if firstNonnegative : 0 ≤ first then
    if middleNonnegative : 0 ≤ middle then
      if lastNonnegative : 0 ≤ last then
        .inl ⟨(first, middle, last), rfl, rfl, rfl, firstNonnegative, middleNonnegative, lastNonnegative⟩
      else .inr ⟨(2, last), rfl, negative last lastNonnegative⟩
    else .inr ⟨(1, middle), rfl, negative middle middleNonnegative⟩
  else .inr ⟨(0, first), rfl, negative first firstNonnegative⟩

set_option genInjectivity false in
/-- A retained original polygon corner with its computed neighbor triangle and signed determinant.

The three coordinate readbacks belong to the same original active word.
The determinant is numerical cached data, with its defining equality; it
is prepared before any intervening-vertex producer runs.
-/
structure Corner (coordinates : Fin vertexCount → Canonical) (vertices : Data.Vector (Fin vertexCount) size)
    (position : Fin size) where
  /-- Cached actual Gaussian coordinates of the three neighboring original occurrences. -/ triangle : CoordinateTriangle
  /-- The first point reads the original preceding active vertex. -/ first_eq : triangle.first = coordinates
    (vertices (Predecessor.cyclicPredecessor (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position))
  /-- The second point reads the original selected active vertex. -/ second_eq : triangle.second = coordinates
    (vertices position)
  /-- The third point reads the original following active vertex. -/ third_eq : triangle.third = coordinates
    (vertices (Successor.cyclicSuccessor (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position))
  /-- Cached exact signed coordinate determinant. -/ area : Fraction.Rational
  /-- The retained area belongs to this same original triangle. -/ area_eq : area =
    Triangle.determinant triangle.first triangle.second triangle.third

constructive_injectivity Corner

namespace Corner

section

variable {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
  {position : Fin size} {targetSize : Nat}
  (corner : Corner coordinates vertices position) (targetVertices : Data.Vector (Fin vertexCount) targetSize)
  (targetPosition : Fin targetSize)
  (first : corner.triangle.first = coordinates (targetVertices
    (Predecessor.cyclicPredecessor (Nat.lt_of_le_of_lt (Nat.zero_le targetPosition.val) targetPosition.isLt)
      targetPosition)))
  (second : corner.triangle.second = coordinates (targetVertices targetPosition))
  (third : corner.triangle.third = coordinates (targetVertices
    (Successor.cyclicSuccessor (Nat.lt_of_le_of_lt (Nat.zero_le targetPosition.val) targetPosition.isLt)
      targetPosition)))

/-- Retain a corner's exact cached triangle and area at another word's identified neighboring occurrence.

The target word keeps the original coordinate owner. Three scalar
coordinate readbacks identify its predecessor, selected occurrence and
successor; no point coordinates or signed determinant are recomputed.
-/
def reindex : Corner coordinates targetVertices targetPosition :=
  ⟨corner.triangle, first, second, third, corner.area, corner.area_eq⟩

/-- Reindexing retains the same original cached triangle value. -/
theorem reindex_triangle :
    (reindex corner targetVertices targetPosition first second third).triangle = corner.triangle := by
  unfold reindex
  rfl

/-- Reindexing retains the same original cached signed area value. -/
theorem reindex_area :
    (reindex corner targetVertices targetPosition first second third).area = corner.area := by
  unfold reindex
  rfl

end

/-- Prepare the same original neighbor coordinates and determinant once from the retained active vertex word. -/
@[expose] def ofVertices (size : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Data.Vector (Fin vertexCount) size)
    (position : Fin size) : Corner coordinates vertices position :=
  let previous := Predecessor.cyclicPredecessor (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position
  let following := Successor.cyclicSuccessor (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position
  let triangle : CoordinateTriangle :=
    ⟨coordinates (vertices previous), coordinates (vertices position), coordinates (vertices following)⟩
  let area := Triangle.determinant triangle.first triangle.second triangle.third
  ⟨triangle, rfl, rfl, rfl, area, rfl⟩

/-- The retained original word computes the same exact neighboring signed area. -/
theorem ofVertices_area (coordinates : Fin vertexCount → Canonical) (vertices : Data.Vector (Fin vertexCount) size)
    (position : Fin size) :
    (ofVertices size coordinates vertices position).area =
      Triangle.determinant
        (coordinates (vertices (Predecessor.cyclicPredecessor
          (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position)))
        (coordinates (vertices position))
        (coordinates (vertices (Successor.cyclicSuccessor
          (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position))) := rfl

/-- Two retained corners of the same original occurrence have identical complete neighbor triangles. -/
theorem triangle_eq {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (first last : Corner coordinates vertices position) : first.triangle = last.triangle := by
  have firstEq := first.first_eq.trans last.first_eq.symm
  have secondEq := first.second_eq.trans last.second_eq.symm
  have thirdEq := first.third_eq.trans last.third_eq.symm
  calc
    _ = (⟨first.triangle.first, first.triangle.second, first.triangle.third⟩ : CoordinateTriangle) := rfl
    _ = ⟨last.triangle.first, first.triangle.second, first.triangle.third⟩ :=
      congrArg (fun point => (⟨point, first.triangle.second, first.triangle.third⟩ : CoordinateTriangle)) firstEq
    _ = ⟨last.triangle.first, last.triangle.second, first.triangle.third⟩ :=
      congrArg (fun point => (⟨last.triangle.first, point, first.triangle.third⟩ : CoordinateTriangle)) secondEq
    _ = ⟨last.triangle.first, last.triangle.second, last.triangle.third⟩ :=
      congrArg (fun point => (⟨last.triangle.first, last.triangle.second, point⟩ : CoordinateTriangle)) thirdEq
    _ = _ := rfl

/-- The original corner's exact defining law fixes its retained signed area. -/
theorem area_eq_of_same {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (first last : Corner coordinates vertices position) : first.area = last.area :=
  first.area_eq.trans ((congrArg (fun triangle : CoordinateTriangle =>
    Triangle.determinant triangle.first triangle.second triangle.third) (first.triangle_eq last)).trans
      last.area_eq.symm)

/-- Every boundary point after deletion reads the unchanged old edge or the same corner's closing chord.

Restoration preserves each surviving original label. Only the edge whose
restored source is the old predecessor skips the deleted occurrence; its
coordinates are the retained first and third corner coordinates. The same
affine parameter is preserved in both branches, including a deleted anchor.
-/
theorem erase_boundary_point {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (corner : Corner coordinates vertices position) (positive : 0 < size) (edge : Fin size)
    (time : Fraction.Rational) :
    Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index)) edge time =
      if Remove.restoreFinIndex position edge = Predecessor.cyclicPredecessor (Nat.succ_pos size) position then
        line corner.triangle.first (corner.triangle.third - corner.triangle.first) time
      else Boundary.point (Nat.succ_pos size) (fun index => coordinates (vertices index))
        (Remove.restoreFinIndex position edge) time := by
  have coordinateRead (index : Fin size) : coordinates (Vector.Remove.erase vertices position index) =
      coordinates (vertices (Remove.restoreFinIndex position index)) :=
    congrArg coordinates (Vector.Remove.erase_apply vertices position index)
  have target := Remove.restoreFinIndex_cyclicSuccessor positive position edge
  unfold Boundary.point
  dsimp only
  rewrite [coordinateRead, coordinateRead, target]
  by_cases previous : Remove.restoreFinIndex position edge =
      Predecessor.cyclicPredecessor (Nat.succ_pos size) position
  · rewrite [ite_eq_left previous]
    have skipped : Successor.cyclicSuccessor (Nat.succ_pos size) (Remove.restoreFinIndex position edge) =
        position := (congrArg (Successor.cyclicSuccessor (Nat.succ_pos size)) previous).trans
          (Successor.successor_predecessor (Nat.succ_pos size) position)
    rewrite [ite_eq_left skipped, previous, ← corner.first_eq, ← corner.third_eq]
    rfl
  · rewrite [ite_eq_right previous]
    have survives : Successor.cyclicSuccessor (Nat.succ_pos size) (Remove.restoreFinIndex position edge) ≠
        position := by
      intro same
      have back := congrArg (Predecessor.cyclicPredecessor (Nat.succ_pos size)) same
      rewrite [Successor.predecessor_successor] at back
      exact previous back
    rewrite [ite_eq_right survives]
    rfl

end Corner

/-- One active occurrence is a protected original corner or has an actual retained negative side reading. -/
abbrev Allowed {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (corner : Corner coordinates vertices position) (index : Fin size) :=
  PSum (IsCorner position index) (Gap corner.triangle (coordinates (vertices index)))

/-- An unprotected original occurrence has three actual nonnegative side readings. -/
abbrev VertexFailure {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (corner : Corner coordinates vertices position) (index : Fin size) :=
  {_readings : Blocked corner.triangle (coordinates (vertices index)) // ¬IsCorner position index}

/-- Classify an actual active occurrence against the same retained corner triangle.

Protected positions need no geometric test. Every other position consumes
that corner's cached triangle as a value and retains the exact point-side
outcome, including its original bounded vertex position.
-/
@[expose] def checkVertex (size : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Data.Vector (Fin vertexCount) size)
    (position : Fin size) (corner : Corner coordinates vertices position) (index : Fin size) :
    PSum (VertexFailure corner index) (Allowed corner index) :=
  if atCorner : IsCorner position index then .inr (.inl atCorner)
  else
    match checkPoint corner.triangle (coordinates (vertices index)) with
    | .inl readings => .inl ⟨readings, atCorner⟩
    | .inr gap => .inr (.inr gap)

set_option genInjectivity false in
/-- A computed positively oriented corner whose other original active vertices have strict outside certificates.

The retained corner owns the actual coordinate and area caches. The
complete original active index family stores one protected-position or
negative-side certificate per occurrence, rather than supplied emptiness.
-/
structure Candidate (coordinates : Fin vertexCount → Canonical) (vertices : Data.Vector (Fin vertexCount) size)
    (position : Fin size) where
  /-- Original retained corner and its coordinate caches. -/ corner : Corner coordinates vertices position
  /-- Its actual cached area is strictly positive. -/ positive : 0 < corner.area
  /-- Every original occurrence retains its actual protected or outside evidence. -/ outside : DependentVector
    (Allowed corner)

constructive_injectivity Candidate

namespace Candidate

/-- Every unprotected original active vertex is excluded from the same actual filled corner triangle. -/
theorem excludes {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (candidate : Candidate coordinates vertices position) (index : Fin size)
    (different : ¬IsCorner position index) :
    ¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
      candidate.corner.triangle.third (coordinates (vertices index)) := by
  rcases candidate.outside.get index with atCorner | gap
  · exact (different atCorner).elim
  · have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) ≤ value)
      candidate.corner.area_eq) candidate.positive.1
    have negative := Eq.mp (congrArg (fun value => value < (0 : Fraction.Rational))
      gap.property.1) gap.property.2
    exact Triangle.not_contains_of_negative_side _ _ _ _ orientation gap.val.1 negative

/-- A candidate's closing diagonal avoids a segment between two unprotected original occurrences.

The segment must have no interior meeting with either original incident
side. The candidate's retained outside certificates then exclude every
closed meeting with the new diagonal, including its two endpoints.
-/
theorem diagonal_disjoint {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (candidate : Candidate coordinates vertices position) (sourceIndex finishIndex : Fin size)
    (sourceDifferent : ¬IsCorner position sourceIndex) (finishDifferent : ¬IsCorner position finishIndex) :
    let triangle := candidate.corner.triangle
    let source := coordinates (vertices sourceIndex)
    let finish := coordinates (vertices finishIndex)
    (∀ time sideTime : Fraction.Rational, (0 < time ∧ time < 1) → (0 ≤ sideTime ∧ sideTime ≤ 1) →
      line triangle.first (triangle.second - triangle.first) sideTime ≠ line source (finish - source) time) →
    (∀ time sideTime : Fraction.Rational, (0 < time ∧ time < 1) → (0 ≤ sideTime ∧ sideTime ≤ 1) →
      line triangle.second (triangle.third - triangle.second) sideTime ≠ line source (finish - source) time) →
    ∀ time sideTime : Fraction.Rational, (0 ≤ time ∧ time ≤ 1) → (0 ≤ sideTime ∧ sideTime ≤ 1) →
      line source (finish - source) time ≠ line triangle.first (triangle.third - triangle.first) sideTime := by
  intro triangle source finish firstDisjoint middleDisjoint time sideTime timeUnit sideUnit meeting
  have positive := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value)
    candidate.corner.area_eq) candidate.positive
  obtain ⟨crossingTime, crossingInterior, crossings⟩ := Triangle.segment_meets_first_or_middleSide
    triangle.first triangle.second triangle.third source finish positive
    (candidate.excludes sourceIndex sourceDifferent) (candidate.excludes finishIndex finishDifferent)
    timeUnit (by
      rewrite [meeting]
      exact Triangle.contains_lastSide _ _ _ sideUnit)
  rcases crossings with ⟨edgeTime, edgeUnit, same⟩ | ⟨edgeTime, edgeUnit, same⟩
  · exact firstDisjoint crossingTime edgeTime crossingInterior edgeUnit same
  · exact middleDisjoint crossingTime edgeTime crossingInterior edgeUnit same

/-- A nonselected occurrence is outside the retained triangle or one of its two diagonal vertices. -/
private theorem endpoint_or_outside {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) size} {position : Fin size}
    (candidate : Candidate coordinates vertices position) (index : Fin size) (different : index ≠ position) :
    (¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
      candidate.corner.triangle.third (coordinates (vertices index))) ∨
      coordinates (vertices index) = candidate.corner.triangle.first ∨
        coordinates (vertices index) = candidate.corner.triangle.third := by
  by_cases previous : index = Predecessor.cyclicPredecessor
      (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position
  · exact .inr (.inl ((congrArg (fun index => coordinates (vertices index)) previous).trans
      candidate.corner.first_eq.symm))
  · by_cases following : index = Successor.cyclicSuccessor
        (Nat.lt_of_le_of_lt (Nat.zero_le position.val) position.isLt) position
    · exact .inr (.inr ((congrArg (fun index => coordinates (vertices index)) following).trans
        candidate.corner.third_eq.symm))
    · exact .inl (candidate.excludes index (fun corner => corner.elim previous
        (fun other => other.elim different following)))

/-- Every retained nonincident edge has an outside endpoint when the original cycle has more than three occurrences. -/
private theorem edge_outside {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) size} {position : Fin size} {positive : 0 < size}
    (candidate : Candidate coordinates vertices position) (long : 3 < size) (edge : Fin size)
    (notPrevious : edge ≠ Predecessor.cyclicPredecessor positive position) (notSelected : edge ≠ position) :
    (¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
      candidate.corner.triangle.third (coordinates (vertices edge))) ∨
      ¬Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
        candidate.corner.triangle.third (coordinates (vertices (Successor.cyclicSuccessor positive edge))) := by
  by_cases sourceCorner : IsCorner position edge
  · rcases sourceCorner with previous | selected | following
    · exact False.elim (notPrevious previous)
    · exact False.elim (notSelected selected)
    · apply Or.inr
      apply candidate.excludes
      intro targetCorner
      rcases targetCorner with previous | selected | next
      · have twoSteps := (congrArg (Successor.cyclicSuccessor positive) following).symm.trans previous
        exact Successor.successor_successor_ne_predecessor positive long position twoSteps
      · have back := congrArg (Predecessor.cyclicPredecessor positive) selected
        rewrite [Successor.predecessor_successor] at back
        exact notPrevious back
      · have back := congrArg (Predecessor.cyclicPredecessor positive) next
        rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at back
        exact notSelected back
  · exact .inl (candidate.excludes edge sourceCorner)

/-- The selected filled triangle meets each surviving old boundary edge only at its two retained closing vertices.

Every other endpoint carries the original candidate’s outside evidence.
A triangle point away from the protected vertices forces an interior
crossing of an original incident side, contradicting the same independent
parameter embedding law. Both permitted contacts retain their old indices.
-/
theorem triangle_boundary_meeting {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) size} {position : Fin size} {positive : 0 < size}
    (candidate : Candidate coordinates vertices position) (long : 3 < size)
    (embedded : Boundary.Embedded positive (fun index => coordinates (vertices index))) (edge : Fin size)
    (notPrevious : edge ≠ Predecessor.cyclicPredecessor positive position) (notSelected : edge ≠ position)
    {time : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1) :
    Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second candidate.corner.triangle.third
        (Boundary.point positive (fun index => coordinates (vertices index)) edge time) ↔
      (Successor.cyclicSuccessor positive edge = Predecessor.cyclicPredecessor positive position ∧ time = 1) ∨
        (edge = Successor.cyclicSuccessor positive position ∧ time = 0) := by
  have targetNotSelected : Successor.cyclicSuccessor positive edge ≠ position := by
    intro same
    have back := congrArg (Predecessor.cyclicPredecessor positive) same
    rewrite [Successor.predecessor_successor] at back
    exact notPrevious back
  constructor
  · intro member
    by_cases zero : time = 0
    · rewrite [zero, Boundary.point_zero] at member
      rcases candidate.endpoint_or_outside edge notSelected with outside | first | third
      · exact (outside member).elim
      · exact (notPrevious (embedded.vertex_injective (first.trans candidate.corner.first_eq))).elim
      · exact .inr ⟨embedded.vertex_injective (third.trans candidate.corner.third_eq), zero⟩
    · by_cases one : time = 1
      · rewrite [one, Boundary.point_one] at member
        rcases candidate.endpoint_or_outside _ targetNotSelected with outside | first | third
        · exact (outside member).elim
        · exact .inl ⟨embedded.vertex_injective (first.trans candidate.corner.first_eq), one⟩
        · have back := congrArg (Predecessor.cyclicPredecessor positive)
            (embedded.vertex_injective (third.trans candidate.corner.third_eq))
          rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at back
          exact (notSelected back).elim
      · have notVertex (vertex : Fin size) :
            Boundary.point positive (fun index => coordinates (vertices index)) edge time ≠
              coordinates (vertices vertex) := by
          intro same
          rcases (embedded.vertex_meeting edge vertex timeUnit).mp same with first | last
          · exact zero first.2
          · exact one last.2
        have notFirst : Boundary.point positive (fun index => coordinates (vertices index)) edge time ≠
            candidate.corner.triangle.first :=
          fun same => notVertex _ (same.trans candidate.corner.first_eq)
        have notThird : Boundary.point positive (fun index => coordinates (vertices index)) edge time ≠
            candidate.corner.triangle.third :=
          fun same => notVertex _ (same.trans candidate.corner.third_eq)
        have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value)
          candidate.corner.area_eq) candidate.positive
        obtain ⟨crossingTime, crossingInterior, crossings⟩ :=
          Triangle.segment_meets_first_or_middleSide_of_endpoints
            candidate.corner.triangle.first candidate.corner.triangle.second candidate.corner.triangle.third
            (coordinates (vertices edge)) (coordinates (vertices (Successor.cyclicSuccessor positive edge))) orientation
            (candidate.endpoint_or_outside edge notSelected)
            (candidate.endpoint_or_outside _ targetNotSelected)
            (candidate.edge_outside long edge notPrevious notSelected) timeUnit member notFirst notThird
        rcases crossings with ⟨edgeTime, edgeUnit, same⟩ | ⟨edgeTime, edgeUnit, same⟩
        · have firstReading : Boundary.point positive (fun index => coordinates (vertices index))
              (Predecessor.cyclicPredecessor positive position) edgeTime =
              line candidate.corner.triangle.first
                (candidate.corner.triangle.second - candidate.corner.triangle.first) edgeTime := by
            unfold Boundary.point
            rewrite [Successor.successor_predecessor, candidate.corner.first_eq, candidate.corner.second_eq]
            rfl
          exact False.elim (embedded.no_interior_meeting edge _ notPrevious crossingInterior edgeUnit
            (same.symm.trans firstReading.symm))
        · have middleReading : Boundary.point positive (fun index => coordinates (vertices index)) position edgeTime =
              line candidate.corner.triangle.second
                (candidate.corner.triangle.third - candidate.corner.triangle.second) edgeTime := by
            unfold Boundary.point
            rewrite [candidate.corner.second_eq, candidate.corner.third_eq]
            rfl
          exact False.elim (embedded.no_interior_meeting edge position notSelected crossingInterior edgeUnit
            (same.symm.trans middleReading.symm))
  · intro contact
    rcases contact with ⟨next, timeEq⟩ | ⟨same, timeEq⟩
    · rewrite [timeEq, Boundary.point_one, next, ← candidate.corner.first_eq]
      exact Triangle.contains_first _ _ _
    · rewrite [timeEq, Boundary.point_zero, same, ← candidate.corner.third_eq]
      exact Triangle.contains_third _ _ _

/-- A retained embedded boundary edge away from the selected corner cannot meet the open new diagonal.

The two original incident edges are excluded by their original positions.
All remaining endpoints are outside the selected triangle or one of its
closing vertices. The cycle length guarantees an actual outside endpoint;
the exact original boundary intersection law excludes the resulting strict
interior meeting with either incident side.
-/
theorem diagonal_no_interior_meeting {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) size} {position : Fin size} {positive : 0 < size}
    (candidate : Candidate coordinates vertices position) (long : 3 < size)
    (embedded : Boundary.Embedded positive (fun index => coordinates (vertices index))) (edge : Fin size)
    (notPrevious : edge ≠ Predecessor.cyclicPredecessor positive position) (notSelected : edge ≠ position)
    {time sideTime : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (sideInterior : 0 < sideTime ∧ sideTime < 1) :
    Boundary.point positive (fun index => coordinates (vertices index)) edge time ≠
      line candidate.corner.triangle.first (candidate.corner.triangle.third - candidate.corner.triangle.first)
        sideTime := by
  intro meeting
  have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value)
    candidate.corner.area_eq) candidate.positive
  have different := Triangle.lastSide_ne_vertices candidate.corner.triangle.first candidate.corner.triangle.second
    candidate.corner.triangle.third orientation sideInterior
  have member : Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
      candidate.corner.triangle.third
      (Boundary.point positive (fun index => coordinates (vertices index)) edge time) := by
    rewrite [meeting]
    exact Triangle.contains_lastSide _ _ _ ⟨sideInterior.1.1, sideInterior.2.1⟩
  rcases (candidate.triangle_boundary_meeting long embedded edge notPrevious notSelected timeUnit).mp member with
      ⟨next, timeEq⟩ | ⟨same, timeEq⟩
  · have atFirst : Boundary.point positive (fun index => coordinates (vertices index)) edge time =
        candidate.corner.triangle.first := by
      rewrite [timeEq, Boundary.point_one, next]
      exact candidate.corner.first_eq.symm
    exact different.1 (meeting.symm.trans atFirst)
  · have atThird : Boundary.point positive (fun index => coordinates (vertices index)) edge time =
        candidate.corner.triangle.third := by
      rewrite [timeEq, Boundary.point_zero, same]
      exact candidate.corner.third_eq.symm
    exact different.2 (meeting.symm.trans atThird)

/-- The new diagonal meets every retained original boundary edge exactly at its prescribed cyclic endpoints.

The previous and selected edges are the two removed incident occurrences.
For each remaining original edge, a meeting is either its final endpoint
at the diagonal's first vertex or its initial endpoint at the diagonal's
last vertex. Both original affine parameters and original positions are
retained; there are no additional meetings along the open diagonal.
-/
theorem diagonal_boundary_meeting {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) size} {position : Fin size} {positive : 0 < size}
    (candidate : Candidate coordinates vertices position) (long : 3 < size)
    (embedded : Boundary.Embedded positive (fun index => coordinates (vertices index))) (edge : Fin size)
    (notPrevious : edge ≠ Predecessor.cyclicPredecessor positive position) (notSelected : edge ≠ position)
    {time sideTime : Fraction.Rational} (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (sideUnit : 0 ≤ sideTime ∧ sideTime ≤ 1) :
    Boundary.point positive (fun index => coordinates (vertices index)) edge time =
        line candidate.corner.triangle.first (candidate.corner.triangle.third - candidate.corner.triangle.first)
          sideTime ↔
      (Successor.cyclicSuccessor positive edge = Predecessor.cyclicPredecessor positive position ∧
        time = 1 ∧ sideTime = 0) ∨
      (edge = Successor.cyclicSuccessor positive position ∧ time = 0 ∧ sideTime = 1) := by
  constructor
  · intro meeting
    by_cases zero : sideTime = 0
    · have atVertex := meeting.trans ((congrArg
        (line candidate.corner.triangle.first (candidate.corner.triangle.third - candidate.corner.triangle.first))
        zero).trans ((line_zero _ _).trans candidate.corner.first_eq))
      rcases (embedded.vertex_meeting edge _ timeUnit).mp atVertex with same | next
      · exact False.elim (notPrevious same.1)
      · exact .inl ⟨next.1, next.2, zero⟩
    · by_cases one : sideTime = 1
      · have atVertex := meeting.trans ((congrArg
          (line candidate.corner.triangle.first (candidate.corner.triangle.third - candidate.corner.triangle.first))
          one).trans ((line_one _ _).trans candidate.corner.third_eq))
        rcases (embedded.vertex_meeting edge _ timeUnit).mp atVertex with same | next
        · exact .inr ⟨same.1, same.2, one⟩
        · have back := congrArg (Predecessor.cyclicPredecessor positive) next.1
          rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at back
          exact False.elim (notSelected back)
      · have interior : 0 < sideTime ∧ sideTime < 1 :=
          ⟨⟨sideUnit.1, fun reverse => zero (Fraction.Order.Basic.le_antisymm _ _ reverse sideUnit.1)⟩,
            ⟨sideUnit.2, fun reverse => one (Fraction.Order.Basic.le_antisymm _ _ sideUnit.2 reverse)⟩⟩
        exact False.elim (candidate.diagonal_no_interior_meeting long embedded edge notPrevious notSelected
          timeUnit interior meeting)
  · intro contact
    rcases contact with ⟨next, timeEq, sideEq⟩ | ⟨same, timeEq, sideEq⟩
    · rewrite [timeEq, sideEq, Boundary.point_one, line_zero]
      exact (congrArg (fun index => coordinates (vertices index)) next).trans candidate.corner.first_eq.symm
    · rewrite [timeEq, sideEq, Boundary.point_zero, line_one]
      exact (congrArg (fun index => coordinates (vertices index)) same).trans candidate.corner.third_eq.symm

/-- The smaller boundary meets the removed filled ear exactly on its original closing chord.

Every unchanged edge retains its original parameter and can touch the ear
only at a protected endpoint. The one replacement edge is that same
closing chord. Thus a point on the actual smaller boundary belongs to the
removed triangle precisely when it has a unit reading on the chord.
-/
theorem erase_triangle_meeting {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (candidate : Candidate coordinates vertices position) (positive : 0 < size) (long : 3 < size + 1)
    (embedded : Boundary.Embedded (Nat.succ_pos size) (fun index => coordinates (vertices index)))
    (edge : Fin size) {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second candidate.corner.triangle.third
        (Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index)) edge time) ↔
      ∃ sideTime : Fraction.Rational, (0 ≤ sideTime ∧ sideTime ≤ 1) ∧
        Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index)) edge time =
          line candidate.corner.triangle.first (candidate.corner.triangle.third - candidate.corner.triangle.first)
            sideTime := by
  constructor
  · intro member
    have reading := candidate.corner.erase_boundary_point positive edge time
    by_cases previous : Remove.restoreFinIndex position edge =
        Predecessor.cyclicPredecessor (Nat.succ_pos size) position
    · exact ⟨time, unit, reading.trans (ite_eq_left previous)⟩
    · have oldPoint := reading.trans (ite_eq_right previous)
      have oldMember := Eq.mp (congrArg
        (Triangle.Contains candidate.corner.triangle.first candidate.corner.triangle.second
          candidate.corner.triangle.third) oldPoint) member
      rcases (candidate.triangle_boundary_meeting long embedded (Remove.restoreFinIndex position edge)
        previous (Remove.restoreFinIndex_ne position edge) unit).mp oldMember with
          ⟨next, timeOne⟩ | ⟨source, timeZero⟩
      · refine ⟨0, by decide, oldPoint.trans ?_⟩
        rewrite [timeOne, Boundary.point_one, next, line_zero]
        exact candidate.corner.first_eq.symm
      · refine ⟨1, by decide, oldPoint.trans ?_⟩
        rewrite [timeZero, Boundary.point_zero, source, line_one]
        exact candidate.corner.third_eq.symm
  · rintro ⟨sideTime, sideUnit, same⟩
    rewrite [same]
    exact Triangle.contains_lastSide _ _ _ sideUnit

/-- Deleting an accepted ear preserves the full embeddedness of the same original cyclic boundary.

All surviving occurrences retain their original coordinate owner and
restored indices. The preceding edge becomes the selected corner's cached
diagonal; every other edge is its unchanged original edge. Its exact
intersection law and the diagonal's injectivity preserve both independent
parameters and precisely the smaller cycle's endpoint identifications.
-/
theorem erase_embedded {coordinates : Fin vertexCount → Canonical}
    {vertices : Data.Vector (Fin vertexCount) (size + 1)} {position : Fin (size + 1)}
    (candidate : Candidate coordinates vertices position) (positive : 0 < size) (long : 3 < size + 1)
    (embedded : Boundary.Embedded (Nat.succ_pos size) (fun index => coordinates (vertices index))) :
    Boundary.Embedded positive (fun index => coordinates (Vector.Remove.erase vertices position index)) := by
  let originalPositive := Nat.succ_pos size
  let restore := Remove.restoreFinIndex position
  have previousDifferent : Predecessor.cyclicPredecessor originalPositive position ≠ position := by
    intro same
    have next := congrArg (Successor.cyclicSuccessor originalPositive) same
    rewrite [Successor.successor_predecessor] at next
    apply (Successor.bijection_isSingleCycle originalPositive).no_early_return position 1 (by decide)
      (Nat.succ_lt_succ positive)
    change Successor.cyclicSuccessor originalPositive position = position
    exact next.symm
  let cut := Remove.removeFinIndex position (Predecessor.cyclicPredecessor originalPositive position)
    previousDifferent
  have cutSource : restore cut = Predecessor.cyclicPredecessor originalPositive position :=
    Remove.restoreFinIndex_removeFinIndex position _ previousDifferent
  have sourceDifferent (edge : Fin size) (different : edge ≠ cut) :
      restore edge ≠ Predecessor.cyclicPredecessor originalPositive position := by
    intro same
    exact different (Remove.restoreFinIndex_injective position (same.trans cutSource.symm))
  have oldTarget (edge : Fin size) (different : edge ≠ cut) :
      restore (Successor.cyclicSuccessor positive edge) =
        Successor.cyclicSuccessor originalPositive (restore edge) := by
    have survives : Successor.cyclicSuccessor originalPositive (restore edge) ≠ position := by
      intro same
      have back := congrArg (Predecessor.cyclicPredecessor originalPositive) same
      rewrite [Successor.predecessor_successor] at back
      exact sourceDifferent edge different back
    exact (Remove.restoreFinIndex_cyclicSuccessor positive position edge).trans (ite_eq_right survives)
  have cutTarget : restore (Successor.cyclicSuccessor positive cut) =
      Successor.cyclicSuccessor originalPositive position := by
    have skipped : Successor.cyclicSuccessor originalPositive (restore cut) = position :=
      (congrArg (Successor.cyclicSuccessor originalPositive) cutSource).trans
        (Successor.successor_predecessor originalPositive position)
    exact (Remove.restoreFinIndex_cyclicSuccessor positive position cut).trans (ite_eq_left skipped)
  have oldPoint (edge : Fin size) (different : edge ≠ cut) (time : Fraction.Rational) :
      Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index)) edge time =
        Boundary.point originalPositive (fun index => coordinates (vertices index)) (restore edge) time := by
    exact (candidate.corner.erase_boundary_point positive edge time).trans
      (ite_eq_right (sourceDifferent edge different))
  have cutPoint (time : Fraction.Rational) :
      Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index)) cut time =
        line candidate.corner.triangle.first (candidate.corner.triangle.third - candidate.corner.triangle.first)
          time := by
    exact (candidate.corner.erase_boundary_point positive cut time).trans (ite_eq_left cutSource)
  have diagonalContact (edge : Fin size) (different : edge ≠ cut)
      {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
      (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
      (same : Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index))
          cut firstTime =
        Boundary.point positive (fun index => coordinates (Vector.Remove.erase vertices position index))
          edge lastTime) : Boundary.Contact positive cut edge firstTime lastTime := by
    have original := (oldPoint edge different lastTime).symm.trans (same.symm.trans (cutPoint firstTime))
    have contacts := (candidate.diagonal_boundary_meeting long embedded (restore edge)
      (sourceDifferent edge different) (Remove.restoreFinIndex_ne position edge) lastUnit firstUnit).mp original
    rcases contacts with ⟨next, lastOne, firstZero⟩ | ⟨source, lastZero, firstOne⟩
    · have newNext : Successor.cyclicSuccessor positive edge = cut :=
        Remove.restoreFinIndex_injective position
          ((oldTarget edge different).trans (next.trans cutSource.symm))
      exact .inr (.inr ⟨newNext, firstZero, lastOne⟩)
    · have newNext : Successor.cyclicSuccessor positive cut = edge :=
        Remove.restoreFinIndex_injective position (cutTarget.trans source.symm)
      exact .inr (.inl ⟨newNext, firstOne, lastZero⟩)
  intro first last firstTime lastTime firstUnit lastUnit
  constructor
  · intro same
    by_cases firstCut : first = cut
    · subst first
      by_cases lastCut : last = cut
      · subst last
        have orientation := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value)
          candidate.corner.area_eq) candidate.positive
        have times := Triangle.lastSide_injective _ _ _ orientation
          ((cutPoint firstTime).symm.trans (same.trans (cutPoint lastTime)))
        exact .inl ⟨rfl, times⟩
      · exact diagonalContact last lastCut firstUnit lastUnit same
    · by_cases lastCut : last = cut
      · subst last
        exact Boundary.Contact.symm (diagonalContact first firstCut lastUnit firstUnit same.symm)
      · have original := (oldPoint first firstCut firstTime).symm.trans
          (same.trans (oldPoint last lastCut lastTime))
        rcases (embedded (restore first) (restore last) firstTime lastTime firstUnit lastUnit).mp original with
          sameEdge | nextEdge | previousEdge
        · exact .inl ⟨Remove.restoreFinIndex_injective position sameEdge.1, sameEdge.2⟩
        · have newNext : Successor.cyclicSuccessor positive first = last :=
            Remove.restoreFinIndex_injective position ((oldTarget first firstCut).trans nextEdge.1)
          exact .inr (.inl ⟨newNext, nextEdge.2⟩)
        · have newNext : Successor.cyclicSuccessor positive last = first :=
            Remove.restoreFinIndex_injective position ((oldTarget last lastCut).trans previousEdge.1)
          exact .inr (.inr ⟨newNext, previousEdge.2⟩)
  · exact Boundary.point_eq_of_contact positive
      (fun index => coordinates (Vector.Remove.erase vertices position index))

end Candidate

set_option genInjectivity false in
/-- An explicit violation of one original corner's positive strict-empty-triangle criterion.

Nonpositive orientation retains that actual corner cache. A blocked vertex
retains the same positive corner, original unprotected position and all
three computed nonnegative readings. Neither case proves impossibility
of a different triangulation or a differently oriented polygon.
-/
inductive Obstruction (coordinates : Fin vertexCount → Canonical) (vertices : Data.Vector (Fin vertexCount) size)
    (position : Fin size) where
  /-- The actual retained triangle fails strict positive orientation. -/ | orientation
    (corner : Corner coordinates vertices position) (nonpositive : corner.area ≤ 0) :
      Obstruction coordinates vertices position
  /-- An unprotected original vertex fails the strict outside-side test. -/ | vertex
    (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (blocked : (index : Fin size) × VertexFailure corner index) : Obstruction coordinates vertices position

constructive_injectivity Obstruction

namespace Obstruction

/-- A retained obstruction excludes every certificate satisfying this same original finite corner criterion.

The original coordinate readbacks identify both corner triangles and their
areas. A blocked original vertex has nonnegative readings on every side,
contradicting the negative side retained by any proposed candidate.
-/
theorem rejects {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (obstruction : Obstruction coordinates vertices position) :
    ¬Nonempty (Candidate coordinates vertices position) := by
  rintro ⟨candidate⟩
  cases obstruction with
  | orientation corner nonpositive =>
      have nonpositive := Eq.mp (congrArg (fun value => value ≤ (0 : Fraction.Rational))
        (corner.area_eq_of_same candidate.corner)) nonpositive
      exact candidate.positive.2 nonpositive
  | vertex corner _positive blocked =>
      rcases candidate.outside.get blocked.1 with atCorner | gap
      · exact blocked.2.property atCorner
      · have nonnegative := blocked.2.val.side_nonnegative gap.val.1
        have same := congrArg (fun triangle : CoordinateTriangle =>
          Triangle.sideReading triangle.first triangle.second triangle.third
            (coordinates (vertices blocked.1)) gap.val.1) (corner.triangle_eq candidate.corner)
        have translated := Eq.mp (congrArg (fun value => (0 : Fraction.Rational) ≤ value) same) nonnegative
        exact gap.negative.2 translated

/-- A blocked original occurrence is an actual unprotected point of the same positive corner triangle.

The retained corner's area equality supplies orientation. The original
blocked readings then construct its unit affine parameters internally,
so this rejection identifies a geometric violation of corner emptiness.
-/
theorem vertex_contains {coordinates : Fin vertexCount → Canonical} {vertices : Data.Vector (Fin vertexCount) size}
    {position : Fin size} (corner : Corner coordinates vertices position) (positive : 0 < corner.area)
    (blocked : (index : Fin size) × VertexFailure corner index) :
    ¬IsCorner position blocked.1 ∧ Triangle.Contains corner.triangle.first corner.triangle.second
      corner.triangle.third (coordinates (vertices blocked.1)) :=
  ⟨blocked.2.property, blocked.2.val.contains
    (Eq.mp (congrArg (fun value => (0 : Fraction.Rational) < value) corner.area_eq) positive)⟩

end Obstruction

/-- Compute one original corner's positive empty-triangle certificate or its exact failed finite condition.

The original coordinate cache is created once before testing the stored
area. Positive corners materialize their point outcomes once; selection
consumes that same bank and reuses either its blocking entry or all of its
actual outside payloads.
-/
@[expose] def prepareCandidate (size : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Data.Vector (Fin vertexCount) size) (position : Fin size) :
    PSum (Candidate coordinates vertices position) (Obstruction coordinates vertices position) :=
  let corner := Corner.ofVertices size coordinates vertices position
  if nonpositive : corner.area ≤ 0 then .inr (.orientation corner nonpositive)
  else
    have positive : 0 < corner.area :=
      match Basic.le_total 0 corner.area with
      | .inl above => ⟨above, nonpositive⟩
      | .inr below => (nonpositive below).elim
    let points := DependentVector.ofFn (checkVertex size coordinates vertices position corner)
    match points.selectLeft with
    | .inl blocked => .inr (.vertex corner positive ⟨blocked.1, blocked.2.val⟩)
    | .inr separated => .inl ⟨corner, positive, separated.val⟩

/-- The retained original candidate outcomes, with their complete index-dependent certificates. -/
abbrev Attempts (coordinates : Fin vertexCount → Canonical) (vertices : Data.Vector (Fin vertexCount) size) :=
  DependentVector (fun position => PSum (Candidate coordinates vertices position)
    (Obstruction coordinates vertices position))

/-- Materialize each original active corner's complete candidate result once, retaining its same bounded occurrence. -/
@[expose] def prepare (size : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Data.Vector (Fin vertexCount) size) :
    Attempts coordinates vertices := DependentVector.ofFn (prepareCandidate size coordinates vertices)

/-- Prepare the complete finite candidate bank and select its first accepted original occurrence.

The returned bank is the actual parent of the selection's stored-value
identities. Exhaustion retains one actual obstruction at every original
position. It is failure of this finite criterion, not a global geometric
nonexistence result or a completed triangulation.
-/
@[expose] def search (size : Nat) (coordinates : Fin vertexCount → Canonical)
    (vertices : Data.Vector (Fin vertexCount) size) :
    (entries : Attempts coordinates vertices) × DependentVector.Selection entries :=
  let entries := prepare size coordinates vertices
  ⟨entries, entries.selectLeft⟩

end Purelib.Geometry.Rational.Polygon.Ear
