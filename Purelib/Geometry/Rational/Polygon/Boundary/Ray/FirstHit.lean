module

public import Purelib.Geometry.Rational.Polygon.Boundary.Ray
import Purelib.Geometry.Rational.Affine.Segment.Graph
import Purelib.Data.Rat.List.Minimum.Attainment
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Filter
import Purelib.Data.List.Search
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Data.Gaussian.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.List.OfFn.Basic

/-!
# First positive intersections with a retained rational ray

Opposite endpoint determinants select original bounded edge labels. Their
exact intersection parameters give a finite table of actual ray times.
An attained positive minimum either excludes every positive meeting or
retains a first meeting with a strict interior point of its original edge.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Data.Rat.List
open Purelib.Data.Fin.Cyclic
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Geometry.Rational.Affine

variable {count : Nat}

/-- A unit-real ray whose positive meetings cross strictly has an attained first interior meeting.

Every candidate remains an original bounded edge label. Its two original
determinants compute the exact edge parameter, and the intersection's real
displacement computes its actual ray time. The positive minimum excludes
all smaller positive times on every original closed edge.
-/
private theorem first_positive_ray_hit_of_crossings (positive : 0 < count) (coordinates : Fin count → Canonical)
    (query direction : Canonical) (realOne : direction.re = 1)
    (crosses : ∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        point positive coordinates edge sourceTime = line query direction rayTime →
          (0 < Triangle.determinant query (query + direction) (coordinates edge) ∧
            Triangle.determinant query (query + direction)
              (coordinates (Successor.cyclicSuccessor positive edge)) < 0) ∨
          (Triangle.determinant query (query + direction) (coordinates edge) < 0 ∧
            0 < Triangle.determinant query (query + direction)
              (coordinates (Successor.cyclicSuccessor positive edge)))) :
    (∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        point positive coordinates edge sourceTime ≠ line query direction rayTime) ∨
      ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
        (0 < sourceTime ∧ sourceTime < 1) ∧ 0 < rayTime ∧
          point positive coordinates edge sourceTime = line query direction rayTime ∧
          ∀ (other : Fin count) (otherSource otherRay : Fraction.Rational),
            (0 ≤ otherSource ∧ otherSource ≤ 1) → 0 < otherRay → otherRay < rayTime →
              point positive coordinates other otherSource ≠ line query direction otherRay := by
  let reading := fun vertex => Triangle.determinant query (query + direction) (coordinates vertex)
  let opposite := fun edge : Fin count =>
    (0 < reading edge ∧ reading (Successor.cyclicSuccessor positive edge) < 0) ∨
      (reading edge < 0 ∧ 0 < reading (Successor.cyclicSuccessor positive edge))
  let parameter := fun edge : Fin count =>
    reading edge / (reading edge - reading (Successor.cyclicSuccessor positive edge))
  let weight := fun edge : Fin count => (point positive coordinates edge (parameter edge)).re - query.re
  let candidates := (List.ofFn fun edge : Fin count => edge).filter fun edge => decide (opposite edge)
  have retained (edge : Fin count) : edge ∈ candidates ↔ opposite edge := by
    constructor
    · intro member
      exact of_decide_eq_true (Filter.mem_filter.mp member).2
    · intro crossing
      exact Filter.mem_filter.mpr ⟨mem_ofFn.mpr ⟨edge, rfl⟩, decide_eq_true crossing⟩
  have meeting_read (edge : Fin count) (sourceTime rayTime : Fraction.Rational)
      (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (rayPositive : 0 < rayTime)
      (meeting : point positive coordinates edge sourceTime = line query direction rayTime) :
      opposite edge ∧ sourceTime = parameter edge ∧ rayTime = weight edge := by
    have crossing := crosses edge sourceTime rayTime sourceUnit rayPositive meeting
    have exactParameters := Segment.parameters_of_meeting query direction (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge)) realOne crossing sourceTime rayTime meeting
    exact ⟨crossing, exactParameters.1, exactParameters.2⟩
  rcases Minimum.nonpositive_or_exists_positive_minimizer weight candidates with nonpositive | first
  · left
    intro edge sourceTime rayTime sourceUnit rayPositive meeting
    have original := meeting_read edge sourceTime rayTime sourceUnit rayPositive meeting
    apply rayPositive.2
    rewrite [original.2.2]
    exact nonpositive edge ((retained edge).mpr original.1)
  · right
    obtain ⟨edge, member, rayPositive, minimal⟩ := first
    have crossing := (retained edge).mp member
    have exactCrossing := Segment.crossing_of_opposite_sides query direction (coordinates edge)
      (coordinates (Successor.cyclicSuccessor positive edge)) realOne crossing
    refine ⟨edge, parameter edge, weight edge, ⟨exactCrossing.1, exactCrossing.2.1⟩,
      rayPositive, exactCrossing.2.2, ?_⟩
    intro other otherSource otherRay sourceUnit otherPositive earlier meeting
    have original := meeting_read other otherSource otherRay sourceUnit otherPositive meeting
    have positiveWeight : 0 < weight other := original.2.2 ▸ otherPositive
    apply earlier.2
    rewrite [original.2.2]
    exact minimal other ((retained other).mpr original.1) positiveWeight

/-- A vertex-avoiding unit-real ray has no positive meeting or an attained first interior edge meeting.

Every candidate remains an original bounded edge label. Its two original
determinants compute the exact edge parameter, and the intersection's real
displacement computes its actual ray time. The positive minimum excludes
all smaller positive times on every original closed edge.
-/
theorem first_positive_ray_hit (positive : 0 < count) (coordinates : Fin count → Canonical)
    (query direction : Canonical) (realOne : direction.re = 1)
    (vertexApart : ∀ vertex, Triangle.determinant query (query + direction) (coordinates vertex) ≠ 0) :
    (∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        point positive coordinates edge sourceTime ≠ line query direction rayTime) ∨
      ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
        (0 < sourceTime ∧ sourceTime < 1) ∧ 0 < rayTime ∧
          point positive coordinates edge sourceTime = line query direction rayTime ∧
          ∀ (other : Fin count) (otherSource otherRay : Fraction.Rational),
            (0 ≤ otherSource ∧ otherSource ≤ 1) → 0 < otherRay → otherRay < rayTime →
              point positive coordinates other otherSource ≠ line query direction otherRay :=
  first_positive_ray_hit_of_crossings positive coordinates query direction realOne
    (fun edge sourceTime rayTime sourceUnit _rayPositive meeting =>
      Segment.opposite_sides_of_meeting query direction (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge)) (vertexApart edge)
        (vertexApart (Successor.cyclicSuccessor positive edge)) sourceTime rayTime sourceUnit meeting)

/-- A positive unit-real ray meeting cannot use a collinear endpoint lying behind its source. -/
private theorem meeting_first_ne_zero (query direction first last : Canonical) (realOne : direction.re = 1)
    (firstBehind : Triangle.determinant query (query + direction) first = 0 → first.re ≤ query.re)
    (lastBehind : Triangle.determinant query (query + direction) last = 0 → last.re ≤ query.re)
    (sourceTime rayTime : Fraction.Rational) (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1)
    (rayPositive : 0 < rayTime)
    (meeting : line first (last - first) sourceTime = line query direction rayTime) :
    Triangle.determinant query (query + direction) first ≠ 0 := by
  intro firstZero
  have rayReal : (line query direction rayTime).re = query.re + rayTime := by
    change query.re + (rayTime * direction.re - 0 * direction.im) = query.re + rayTime
    rewrite [realOne]
    ring1
  have ahead : query.re < (line query direction rayTime).re :=
    ((by ring1 : query.re = query.re + 0).trans_lt
      (Fraction.Order.Arithmetic.add_lt_add_left_direct rayPositive query.re)).trans_eq rayReal.symm
  by_cases lastZero : Triangle.determinant query (query + direction) last = 0
  · have bound := Box.coordinate_between
      ⟨Fraction.Order.Basic.min_le_left first.re last.re, firstBehind firstZero⟩
      ⟨Fraction.Order.Basic.min_le_right first.re last.re, lastBehind lastZero⟩ sourceUnit
    have segmentReal : (line first (last - first) sourceTime).re =
        first.re + sourceTime * (last.re - first.re) := by
      simp only [line, Basic.add_re, Basic.mul_re, Basic.sub_re,
        Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1
    exact ahead.2 (((congrArg Canonical.re meeting).symm.trans segmentReal).trans_le bound.2)
  · have graphZero : Triangle.determinant query (query + direction) (line query direction rayTime) = 0 := by
      simp only [Triangle.determinant, line, Basic.add_re, Basic.add_im,
        Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im]
      ring1
    have scalar := (Triangle.determinant_line query (query + direction) first last sourceTime).symm.trans
      ((congrArg (Triangle.determinant query (query + direction)) meeting).trans graphZero)
    rewrite [firstZero] at scalar
    have product : sourceTime * Triangle.determinant query (query + direction) last = 0 := by
      calc
        _ = 0 + sourceTime * (Triangle.determinant query (query + direction) last - 0) := by ring1
        _ = 0 := scalar
    have timeZero : sourceTime = 0 := Fraction.Field.mul_right_cancel_of_ne lastZero
      (product.trans (by ring1 : (0 : Fraction.Rational) =
        0 * Triangle.determinant query (query + direction) last))
    have atFirst : line first (last - first) sourceTime = first :=
      (congrArg (line first (last - first)) timeZero).trans (line_zero _ _)
    exact ahead.2 (((congrArg Canonical.re meeting).symm.trans
      (congrArg Canonical.re atFirst)).trans_le (firstBehind firstZero))

/-- Any unit-real ray either misses every positive boundary point or meets an original closed edge.

The finite vertex search first retains an actual positive collinear vertex.
When there is none, every positive meeting crosses an edge strictly, and
its witness comes from the same attained-intersection scanner. Endpoint
and collinear cases require no vertex-avoidance premise.
-/
theorem positive_ray_hit_cases (positive : 0 < count) (coordinates : Fin count → Canonical)
    (query direction : Canonical) (realOne : direction.re = 1) :
    (∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        point positive coordinates edge sourceTime ≠ line query direction rayTime) ∨
      ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
        (0 ≤ sourceTime ∧ sourceTime ≤ 1) ∧ 0 < rayTime ∧
          point positive coordinates edge sourceTime = line query direction rayTime := by
  let vertices := List.ofFn fun vertex : Fin count => vertex
  let accepts := fun vertex : Fin count => decide
    (Triangle.determinant query (query + direction) (coordinates vertex) = 0 ∧ query.re < (coordinates vertex).re)
  cases found : vertices.find? accepts with
  | some vertex =>
    have selected : Triangle.determinant query (query + direction) (coordinates vertex) = 0 ∧
        query.re < (coordinates vertex).re :=
      of_decide_eq_true (Search.find?_eq_some_accepts_certificate (predicate := accepts) found)
    exact .inr ⟨vertex, 0, (coordinates vertex).re - query.re, by constructor <;> decide,
      Fraction.Order.Arithmetic.sub_pos_direct selected.2,
      (point_zero positive coordinates vertex).trans
        (Segment.line_of_determinant_zero_of_real_one query direction (coordinates vertex) realOne selected.1).symm⟩
  | none =>
    have behind (vertex : Fin count)
        (collinear : Triangle.determinant query (query + direction) (coordinates vertex) = 0) :
        (coordinates vertex).re ≤ query.re := by
      have rejected := Search.find?_eq_none.mp found vertex (mem_ofFn.mpr ⟨vertex, rfl⟩)
      apply Fraction.Order.Arithmetic.le_of_not_gt_direct
      intro ahead
      have accepted : accepts vertex = true := decide_eq_true ⟨collinear, ahead⟩
      exact Bool.noConfusion (accepted.symm.trans rejected)
    have crossing (edge : Fin count) (sourceTime rayTime : Fraction.Rational)
        (sourceUnit : 0 ≤ sourceTime ∧ sourceTime ≤ 1) (rayPositive : 0 < rayTime)
        (meeting : point positive coordinates edge sourceTime = line query direction rayTime) := by
      have reverseUnit : 0 ≤ 1 - sourceTime ∧ 1 - sourceTime ≤ 1 :=
        ⟨Fraction.Order.Arithmetic.sub_nonneg_direct sourceUnit.2,
          (Fraction.Order.Arithmetic.sub_le_sub_left_direct sourceUnit.1 1).trans_eq (by ring1)⟩
      have firstNonzero := meeting_first_ne_zero query direction (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge)) realOne
        (behind edge) (behind (Successor.cyclicSuccessor positive edge))
        sourceTime rayTime sourceUnit rayPositive meeting
      have lastNonzero := meeting_first_ne_zero query direction
        (coordinates (Successor.cyclicSuccessor positive edge)) (coordinates edge) realOne
        (behind (Successor.cyclicSuccessor positive edge)) (behind edge)
        (1 - sourceTime) rayTime reverseUnit rayPositive
        ((Segment.line_reverse _ _ sourceTime).trans meeting)
      exact Segment.opposite_sides_of_meeting query direction (coordinates edge)
        (coordinates (Successor.cyclicSuccessor positive edge)) firstNonzero lastNonzero
        sourceTime rayTime sourceUnit meeting
    rcases first_positive_ray_hit_of_crossings positive coordinates query direction realOne crossing with
      missing | ⟨edge, sourceTime, rayTime, interior, rayPositive, meeting, _before⟩
    · exact .inl missing
    · exact .inr ⟨edge, sourceTime, rayTime, ⟨interior.1.le, interior.2.le⟩, rayPositive, meeting⟩

/-- The automatically selected rational ray has no positive meeting or a first original interior edge meeting.

Only apartness of the query from the original vertices is supplied. The
same retained finite coordinate function computes its vertex-avoiding
direction and the attained first positive intersection, without a caller
supplied direction or intersection certificate.
-/
theorem rayDirection_first_hit (positive : 0 < count) (coordinates : Fin count → Canonical)
    (query : Canonical) (apart : ∀ vertex, coordinates vertex ≠ query) :
    (∀ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
      (0 ≤ sourceTime ∧ sourceTime ≤ 1) → 0 < rayTime →
        point positive coordinates edge sourceTime ≠ line query (rayDirection coordinates query) rayTime) ∨
      ∃ (edge : Fin count) (sourceTime rayTime : Fraction.Rational),
        (0 < sourceTime ∧ sourceTime < 1) ∧ 0 < rayTime ∧
          point positive coordinates edge sourceTime = line query (rayDirection coordinates query) rayTime ∧
          ∀ (other : Fin count) (otherSource otherRay : Fraction.Rational),
            (0 ≤ otherSource ∧ otherSource ≤ 1) → 0 < otherRay → otherRay < rayTime →
              point positive coordinates other otherSource ≠ line query (rayDirection coordinates query) otherRay :=
  first_positive_ray_hit positive coordinates query (rayDirection coordinates query)
    (rayDirection_re coordinates query) (rayDirection_determinant_ne_zero coordinates query apart)

end Purelib.Geometry.Rational.Polygon.Boundary
