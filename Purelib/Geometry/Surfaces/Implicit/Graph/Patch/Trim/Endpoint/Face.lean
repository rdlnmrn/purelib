module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Endpoint
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Seam
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Orientation
import Purelib.Data.Fin.Check

/-! # Common original wall enclosures of two certified implicit trim endpoints -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim

open Purelib.Data.Fin (Check)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation trim : Sparse Rational 3}
variable {box nextBox : Box} {normal nextNormal : Fin 3}
variable {patch : Patch equation box normal} {nextPatch : Patch equation nextBox nextNormal}

set_option genInjectivity false in
/-- One original finite joint endpoint on a literal physical face of its parent graph chart.

The retained slice gives the original varying trim coordinate and the
two-polynomial sign bracket. The remaining clock is fixed by the selected
parent face. This does not require a rational common zero of the equations.
-/
public structure FaceEndpoint (patch : Patch equation box normal) (trim : Sparse Rational 3) where
  /-- The original physical face normal. -/
  clock : Fin 3
  /-- The original lower or upper side of the parent box. -/
  upper : Bool
  /-- The original transverse fiber of the two-polynomial reading. -/
  fiber : Fiber box
  /-- The certified original trim secants on that fiber. -/
  slice : Slice patch trim fiber
  /-- The face clock is distinct from the height coordinate. -/
  clock_ne_normal : clock ≠ normal
  /-- The face clock is distinct from the selected trim coordinate. -/
  clock_ne_trim : clock ≠ fiber.direction
  /-- The fiber has the original face coordinate. -/
  clock_eq : fiber.base clock = box.endpoint clock upper
  /-- The original finite transverse enclosure and its signed endpoints. -/
  span : Bounds
  /-- The signed endpoints belong to the same retained slice. -/
  bracket : slice.TransverseBracket span

namespace FaceEndpoint

variable (endpoint : FaceEndpoint patch trim)

/-- The actual whole original rectangular face supporting this endpoint. -/
@[expose] public def face : Box := box.face endpoint.clock endpoint.upper

/-- Membership in the literal original face gives membership in the parent chart box. -/
public theorem inside_of_on_face {point : Fin 3 → Rational} (inside : endpoint.face.Contains point) :
    box.Contains point :=
  ((box.face_contains_iff endpoint.clock endpoint.upper point).mp inside).1

/-- The physical plane key has the original ambient axis and coordinate. -/
@[expose] public def key : Fin 3 × Rational := (endpoint.clock, box.endpoint endpoint.clock endpoint.upper)

/-- The original orientation of this face's ambient clock for the retained trim side. -/
public def clockAscending : Bool :=
  Orientation.clockAscending patch endpoint.fiber.direction endpoint.slice.orientation

/-- The orientation selects motion into the chart from the original physical wall. -/
public def enters : Bool :=
  if endpoint.upper then !endpoint.clockAscending else endpoint.clockAscending

/-- The original directed ambient tangent component along this wall's fixed clock axis. -/
public def clockTangent (point : Fin 3 → Rational) : Rational :=
  Orientation.clockTangent equation trim normal endpoint.fiber.direction point

/-- The wall tangent is the original projected ambient tangent read at the face clock. -/
public theorem clockTangent_eq (point : Fin 3 → Rational) :
    endpoint.clockTangent point = Orientation.clockTangent equation trim normal endpoint.fiber.direction point := (rfl)

/-- The signed direction read at an endpoint is the strict sign of the original tangent. -/
public theorem clockTangent_signed {point : Fin 3 → Rational} (inside : box.Contains point) :
    if endpoint.clockAscending then 0 < endpoint.clockTangent point else endpoint.clockTangent point < 0 :=
  Orientation.clockTangent_signed patch endpoint.slice.ranges endpoint.fiber.direction endpoint.slice.transverse
    endpoint.slice.orientation inside

/-- The three distinct original axes exhaust the ambient coordinate inventory. -/
private theorem exhaust : ∀ (clock trim normal other : Fin 3),
    clock ≠ trim → clock ≠ normal → trim ≠ normal → other = clock ∨ other = trim ∨ other = normal := by decide +kernel

/-- The original fixed clock is the only ambient coordinate off both solving axes. -/
public theorem eq_clock_of_off_axes (coordinate : Fin 3) (offTrim : coordinate ≠ endpoint.fiber.direction)
    (offHeight : coordinate ≠ normal) : coordinate = endpoint.clock := by
  rcases exhaust endpoint.clock endpoint.fiber.direction normal coordinate endpoint.clock_ne_trim
      endpoint.clock_ne_normal endpoint.slice.transverse with clock | trimAxis | height
  · exact clock
  · exact (offTrim trimAxis).elim
  · exact (offHeight height).elim

/-- An exact solution of the face slice is an original two-equation level point on the literal face. -/
public theorem jointRoot_on_face {point : Fin 3 → Rational} (root : endpoint.slice.JointRoot point) :
    endpoint.face.Contains point :=
  (box.face_contains_iff endpoint.clock endpoint.upper point).mpr
    ⟨root.1, (root.2.2.2 endpoint.clock endpoint.clock_ne_trim endpoint.clock_ne_normal).trans endpoint.clock_eq⟩

/-- A common level point on the literal face qualifies for the original slice's root contracts. -/
public theorem jointRoot_of_face {point : Fin 3 → Rational} (inside : endpoint.face.Contains point)
    (equationZero : equation.eval point = 0) (trimZero : trim.eval point = 0) : endpoint.slice.JointRoot point := by
  have located := (box.face_contains_iff endpoint.clock endpoint.upper point).mp inside
  refine ⟨located.1, equationZero, trimZero, ?_⟩
  intro other offTrim offNormal
  rcases exhaust endpoint.clock endpoint.fiber.direction normal other endpoint.clock_ne_trim
      endpoint.clock_ne_normal endpoint.slice.transverse with clock | selected | height
  · exact clock.symm ▸ (located.2.trans endpoint.clock_eq.symm)
  · exact (offTrim selected).elim
  · exact (offNormal height).elim

/-- Two exact solutions on the same original admitted face have identical ambient coordinates. -/
public theorem unique {first last : Fin 3 → Rational} (before : endpoint.slice.JointRoot first)
    (after : endpoint.slice.JointRoot last) : ∀ coordinate, first coordinate = last coordinate :=
  patch.trim_level_unique endpoint.slice.ranges endpoint.fiber.direction endpoint.slice.transverse before.1 after.1
    (before.2.1.trans after.2.1.symm) (before.2.2.1.trans after.2.2.1.symm)
    (fun coordinate offTrim offNormal =>
      (before.2.2.2 coordinate offTrim offNormal).trans (after.2.2.2 coordinate offTrim offNormal).symm)
    endpoint.slice.orientation

/-- Every retained finite graph-height observation still lies on the literal original face. -/
public theorem reading_on_face {time : Rational} (reading : endpoint.slice.Reading time) :
    endpoint.face.Contains reading.point := by
  have read := endpoint.slice.height_transverse time reading.inside reading.height.interval.lower
    endpoint.clock endpoint.clock_ne_normal
  exact (box.face_contains_iff endpoint.clock endpoint.upper reading.point).mpr
    ⟨reading.point_inside, read.trans ((endpoint.fiber.point_transverse time endpoint.clock
      endpoint.clock_ne_trim).trans endpoint.clock_eq)⟩

end FaceEndpoint

namespace FaceEndpoint

variable (exit : FaceEndpoint patch trim) (entry : FaceEndpoint nextPatch trim)

/-- Two original endpoints have the same physical clock plane and compatible graph and trim axes.

The side labels differ, and the full face intervals agree in every
ambient coordinate. This exact supported case also admits comparison
of every finite sample from either original chart.
-/
public structure SameFace where
  /-- Both records refer to the literal same coordinate plane. -/
  key_eq : exit.key = entry.key
  /-- The original incidences use opposite sides of that plane. -/
  opposite : exit.upper ≠ entry.upper
  /-- The shared exact enclosure uses the same original height coordinate. -/
  normal_eq : normal = nextNormal
  /-- The shared exact enclosure uses the same original trim coordinate. -/
  trim_eq : exit.fiber.direction = entry.fiber.direction
  /-- Each original physical face interval agrees, including its fixed coordinate. -/
  bounds_eq (coordinate : Fin 3) : (exit.face.axis coordinate) = (entry.face.axis coordinate)

variable {exit entry} (same : SameFace exit entry)
include same

/-- Every physical point on the arriving original face also lies on the departing face. -/
public theorem SameFace.inside_exit {point : Fin 3 → Rational} (inside : entry.face.Contains point) :
    exit.face.Contains point := fun coordinate => (same.bounds_eq coordinate).symm ▸ inside coordinate

/-- Every physical point on the departing original face also lies on the arriving face. -/
public theorem SameFace.inside_entry {point : Fin 3 → Rational} (inside : exit.face.Contains point) :
    entry.face.Contains point := fun coordinate => same.bounds_eq coordinate ▸ inside coordinate

/-- The same-original wall identities preserve both original exact common-root predicates. -/
public theorem SameFace.roots_iff (point : Fin 3 → Rational) :
    exit.slice.JointRoot point ↔ entry.slice.JointRoot point :=
  ⟨fun root => entry.jointRoot_of_face (same.inside_entry (exit.jointRoot_on_face root)) root.2.1 root.2.2.1,
    fun root => exit.jointRoot_of_face (same.inside_exit (entry.jointRoot_on_face root)) root.2.1 root.2.2.1⟩

/-- Whenever exact two-equation roots are supplied, this face matches their full ambient positions. -/
public theorem SameFace.roots_agree {first last : Fin 3 → Rational} (before : exit.slice.JointRoot first)
    (after : entry.slice.JointRoot last) : ∀ coordinate, first coordinate = last coordinate :=
  exit.unique before ((same.roots_iff last).mpr after)

omit same

set_option genInjectivity false in
/-- The two retained original endpoint brackets share a checked finite transverse enclosure. -/
public structure Join (exit : FaceEndpoint patch trim) (entry : FaceEndpoint nextPatch trim) where
  /-- The exact physical original wall and opposite incidences. -/
  wall : SameFace exit entry
  /-- The actual cached common transverse enclosure. -/
  span : Bounds
  /-- The retained lower endpoint is the later of the two original lower endpoints. -/
  lower_eq : span.lower = max exit.span.lower entry.span.lower
  /-- The retained upper endpoint is the earlier of the two original upper endpoints. -/
  upper_eq : span.upper = min exit.span.upper entry.span.upper

variable (joined : Join exit entry)

/-- The actual common enclosure is contained in both original transverse brackets. -/
public theorem Join.refines : joined.span.Refines exit.span ∧ joined.span.Refines entry.span :=
  ⟨⟨(Basic.le_max_left _ _).trans_eq joined.lower_eq.symm, joined.upper_eq.trans_le (Basic.min_le_left _ _)⟩,
    ⟨(Basic.le_max_right _ _).trans_eq joined.lower_eq.symm, joined.upper_eq.trans_le (Basic.min_le_right _ _)⟩⟩

/-- The actual common enclosure contains the trim coordinate of every same-face common solution. -/
public theorem Join.covers {point : Fin 3 → Rational} (root : exit.slice.JointRoot point) :
    joined.span.Contains (point exit.fiber.direction) := by
  have before := exit.bracket.covers root
  have after := entry.bracket.covers ((joined.wall.roots_iff point).mp root)
  rw [← joined.wall.trim_eq] at after
  exact ⟨joined.lower_eq.trans_le (Basic.max_le before.1 after.1),
    (Basic.le_min before.2 after.2).trans_eq joined.upper_eq.symm⟩

/-- The two finite chart samples lie in the same comparison chart at the same hard face coordinate. -/
private theorem readInComparison (same : SameFace exit entry) {first last : Rational}
    (before : exit.slice.Reading first) (after : entry.slice.Reading last) :
    box.Contains before.point ∧ box.Contains after.point ∧
      ∀ coordinate, coordinate ≠ exit.fiber.direction → coordinate ≠ normal →
        before.point coordinate = after.point coordinate := by
  have here := exit.reading_on_face before
  have there := same.inside_exit (entry.reading_on_face after)
  have firstRead := (box.face_contains_iff exit.clock exit.upper before.point).mp here
  have lastRead := (box.face_contains_iff exit.clock exit.upper after.point).mp there
  refine ⟨firstRead.1, lastRead.1, ?_⟩
  intro coordinate offTrim offNormal
  rcases exhaust exit.clock exit.fiber.direction normal coordinate exit.clock_ne_trim exit.clock_ne_normal
      exit.slice.transverse with clock | along | height
  · exact clock.symm ▸ (firstRead.2.trans lastRead.2.symm)
  · exact (offTrim along).elim
  · exact (offNormal height).elim

/-- Difference of the two original rational endpoint samples is paid by their actual two-polynomial residuals.

Both samples are in the same certified comparison chart. A finite
agreement does not identify either of the rational samples with a
hypothetical exact nonrational root.
-/
public theorem Join.trim_gap_le (joined : Join exit entry) {first last : Rational} (before : exit.slice.Reading first)
    (after : entry.slice.Reading last) :
    Fraction.abs (after.point exit.fiber.direction - before.point exit.fiber.direction) ≤
      (Fraction.abs (trim.eval after.point - trim.eval before.point) +
        Fraction.abs (equation.eval after.point - equation.eval before.point) *
          (patch.trimResidualRange exit.slice.ranges).magnitude) / exit.slice.orientation.margin := by
  have both := readInComparison joined.wall before after
  exact patch.abs_trimAxisGap_le exit.slice.ranges exit.slice.transverse exit.slice.orientation
    both.1 both.2.1 both.2.2

/-- The original normal coordinate gap is paid by both retained surface residuals and the same trim displacement. -/
public theorem Join.normal_gap_le (joined : Join exit entry) {first last : Rational} (before : exit.slice.Reading first)
    (after : entry.slice.Reading last) :
    let slip := (Fraction.abs (trim.eval after.point - trim.eval before.point) +
      Fraction.abs (equation.eval after.point - equation.eval before.point) *
        (patch.trimResidualRange exit.slice.ranges).magnitude) / exit.slice.orientation.margin
    Fraction.abs (after.point normal - before.point normal) ≤
      (Fraction.abs (equation.eval after.point) + Fraction.abs (equation.eval before.point) +
        slip * (patch.tests.secants exit.fiber.direction).range.magnitude) / patch.orientation.margin := by
  have both := readInComparison joined.wall before after
  exact patch.abs_trimNormalGap_le exit.slice.ranges exit.slice.transverse exit.slice.orientation
    both.1 both.2.1 both.2.2

set_option genInjectivity false in
/-- An endpoint join either keeps a common exact face enclosure or the first unpaid geometry. -/
public inductive JoinOutcome (exit : FaceEndpoint patch trim) (entry : FaceEndpoint nextPatch trim)
  /-- The two selected planes differ. -/
  | differentKey (failure : exit.key ≠ entry.key)
  /-- Both occurrences choose the same side of the shared plane. -/
  | sameSide (failure : exit.upper = entry.upper)
  /-- The original graph heights use different ambient coordinates. -/
  | differentNormals (failure : normal ≠ nextNormal)
  /-- The original transverse trim coordinates differ. -/
  | differentTrimAxes (failure : exit.fiber.direction ≠ entry.fiber.direction)
  /-- The shared plane does not have the same full supported face interval in this coordinate. -/
  | differentFace (coordinate : Fin 3) (failure : exit.face.axis coordinate ≠ entry.face.axis coordinate)
  /-- These finite signed observations do not provide a common transverse enclosure. -/
  | unresolved (wall : SameFace exit entry)
      (failure : ¬ max exit.span.lower entry.span.lower ≤ min exit.span.upper entry.span.upper)
  /-- Both actual original samples use the same face and keep a common bracket. -/
  | joined (actual : Join exit entry)

/-- Decide equality of one actual face interval from precisely its two original endpoints. -/
private def decideInterval (left right : Bounds) : Decidable (left = right) :=
  if low : left.lower = right.lower then
    if high : left.upper = right.upper then isTrue (by
      cases left
      cases right
      cases low
      cases high
      rfl)
    else isFalse (fun same => high (congrArg Bounds.upper same))
  else isFalse (fun same => low (congrArg Bounds.lower same))

/-- Check the literal original return incidence and both independently retained finite brackets. -/
public def checkJoin (exit : FaceEndpoint patch trim) (entry : FaceEndpoint nextPatch trim) :
    JoinOutcome exit entry :=
  if key : exit.key = entry.key then
    if same : exit.upper = entry.upper then .sameSide same
    else
      if normals : normal = nextNormal then
        if trims : exit.fiber.direction = entry.fiber.direction then
          match @Check.check _ (fun axis => exit.face.axis axis = entry.face.axis axis)
              (fun axis => decideInterval (exit.face.axis axis) (entry.face.axis axis)) with
          | .invalid axis failure => .differentFace axis failure
          | .valid bounds =>
            let wall : SameFace exit entry := ⟨key, same, normals, trims, bounds⟩
            let lower := max exit.span.lower entry.span.lower
            let upper := min exit.span.upper entry.span.upper
            if overlap : lower ≤ upper then
              .joined ⟨wall, ⟨lower, upper, overlap⟩, rfl, rfl⟩
            else .unresolved wall overlap
        else .differentTrimAxes trims
      else .differentNormals normals
  else .differentKey key

end FaceEndpoint

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim
