module

public import Purelib.Geometry.Rational.Polygon.Vertical.Triangulation
public import Purelib.Geometry.Triangles.InteriorPoint
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Rational separation certificates for generated polygon faces -/

public section

namespace Purelib.Geometry.Rational.Polygon.Vertical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {loops : List (List (Point Rational))} {saved : Prepared loops} {triangles : Triangles saved}

/-- A retained strict barycentric point of one original affine face. -/
abbrev faceInterior (face : CoordinateTriangle) :=
  InteriorPoint (point face.first) (point face.second) (point face.third)

/-- A parallel face projection lies entirely below the near supporting line or beyond the far supporting line. -/
@[expose] def EdgeSeparates (first last opposite : Point Rational) (other : CoordinateTriangle) : Prop :=
  (side (point other.first) first last ≤ 0 ∧ side (point other.second) first last ≤ 0 ∧
    side (point other.third) first last ≤ 0) ∨
  (side opposite first last ≤ side (point other.first) first last ∧
    side opposite first last ≤ side (point other.second) first last ∧
    side opposite first last ≤ side (point other.third) first last)

/-- Decide the exact perpendicular projections of the other face's three actual vertices. -/
instance (first last opposite : Point Rational) (other : CoordinateTriangle) :
    Decidable (EdgeSeparates first last opposite other) := by
  unfold EdgeSeparates
  infer_instance

/-- A projection normal to any one of the first face's three sides separates the two faces. -/
@[expose] def FaceSeparates (first last : CoordinateTriangle) : Prop :=
  EdgeSeparates (point first.first) (point first.second) (point first.third) last ∨
  EdgeSeparates (point first.second) (point first.third) (point first.first) last ∨
  EdgeSeparates (point first.third) (point first.first) (point first.second) last

/-- Decide separation along the three original edge directions of the first face. -/
instance (first last : CoordinateTriangle) : Decidable (FaceSeparates first last) := by
  unfold FaceSeparates
  infer_instance

/-- Side projection composes with the original normalized affine weights. -/
private theorem side_affine (start finish first second third : Point Rational) (a b c : Rational)
    (normalized : a + b + c = 1) :
    side (Point.Affine.affineCombinationThree a first b second c third) start finish =
      a * side first start finish + b * side second start finish + c * side third start finish := by
  have thirdEq : c = 1 - a - b := by
    calc
      _ = (a + b + c) - a - b := by ring1
      _ = _ := by rewrite [normalized]; rfl
  rewrite [thirdEq]
  unfold side Point.Vector.displacement Point.Determinant.positionDeterminant Point.Affine.affineCombinationThree
  ring1

/-- A strictly interior point reads strictly between the parallel support lines of its own face. -/
private theorem interior_between {first last opposite : Point Rational}
    (inside : InteriorPoint first last opposite) (positive : 0 < side opposite first last) :
    0 < side inside.point first last ∧ side inside.point first last < side opposite first last := by
  have affine := side_affine first last first last opposite _ _ _ inside.normalized
  have weightUpper : inside.thirdWeight < 1 := by
    have firstTwo := Arithmetic.add_lt_add_direct inside.firstPositive inside.secondPositive
    have positive : 0 < inside.firstWeight + inside.secondWeight :=
      (show (0 : Rational) = 0 + 0 by ring1).trans_lt firstTwo
    have exactWeight : 1 - inside.thirdWeight = inside.firstWeight + inside.secondWeight := by
      rewrite [← inside.normalized]
      ring1
    exact Arithmetic.lt_of_sub_pos_direct (exactWeight.symm ▸ positive)
  have firstZero : side first first last = 0 := by
    unfold side Point.Vector.displacement Point.Determinant.positionDeterminant
    ring1
  have lastZero : side last first last = 0 := by
    unfold side Point.Vector.displacement Point.Determinant.positionDeterminant
    ring1
  rewrite [inside.point_eq, affine, firstZero, lastZero, mul_zero, mul_zero, zero_add, zero_add]
  exact ⟨Arithmetic.mul_pos_direct inside.thirdPositive positive,
    (Arithmetic.mul_lt_mul_of_pos_right_direct weightUpper positive).trans_eq (by ring1)⟩

/-- A separating face projection excludes intersection of both original strict interiors. -/
private theorem EdgeSeparates.disjoint {first last opposite : Point Rational} {other : CoordinateTriangle}
    (separated : EdgeSeparates first last opposite other) (positive : 0 < side opposite first last)
    (inside : InteriorPoint first last opposite) (otherInside : faceInterior other) :
    inside.point ≠ otherInside.point := by
  intro same
  have actual := interior_between inside positive
  have affine := side_affine first last (point other.first) (point other.second) (point other.third)
    _ _ _ otherInside.normalized
  rw [← otherInside.point_eq] at affine
  rcases separated with before | after
  · have weak := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct before.1 otherInside.firstPositive.le)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct before.2.1 otherInside.secondPositive.le))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct before.2.2 otherInside.thirdPositive.le)
    rw [mul_zero, mul_zero, mul_zero, zero_add, zero_add] at weak
    exact lt_irrefl _ (actual.1.trans_le ((congrArg (fun point => side point first last) same).trans_le
      (affine.trans_le weak)))
  · have weak := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct after.1 otherInside.firstPositive.le)
        (Arithmetic.mul_le_mul_of_nonneg_left_direct after.2.1 otherInside.secondPositive.le))
      (Arithmetic.mul_le_mul_of_nonneg_left_direct after.2.2 otherInside.thirdPositive.le)
    have oppositeRead :
        side opposite first last = otherInside.firstWeight * side opposite first last +
          otherInside.secondWeight * side opposite first last + otherInside.thirdWeight * side opposite first last :=
      calc
        _ = (otherInside.firstWeight + otherInside.secondWeight + otherInside.thirdWeight) *
            side opposite first last := by rewrite [otherInside.normalized]; ring1
        _ = _ := by ring1
    have bound := oppositeRead.trans_le (weak.trans_eq affine.symm)
    exact lt_irrefl _ (actual.2.trans_le (bound.trans_eq
      (congrArg (fun point => side point first last) same).symm))

/-- Cyclic order preserves the original signed double area. -/
private theorem side_cycle (point first last : Point Rational) :
    side first last point = side point first last := by
  unfold side Point.Vector.displacement Point.Determinant.positionDeterminant
  ring1

/-- A checked projection between the two original faces prevents any strict overlap. -/
theorem FaceSeparates.disjoint {first last : CoordinateTriangle} (separated : FaceSeparates first last)
    (positive : 0 < signedArea first) (firstInside : faceInterior first) (lastInside : faceInterior last) :
    firstInside.point ≠ lastInside.point := by
  rewrite [signedArea_eq] at positive
  rcases separated with initial | middle | terminal
  · exact initial.disjoint positive firstInside lastInside
  · have middlePositive := positive.trans_eq (side_cycle _ _ _).symm
    exact fun equal => middle.disjoint middlePositive firstInside.rotate lastInside equal
  · have terminalPositive := positive.trans_eq (((side_cycle _ _ _).trans (side_cycle _ _ _)).symm)
    exact fun equal => terminal.disjoint terminalPositive firstInside.rotate.rotate lastInside equal

/-- Two actual face positions coincide, or an original edge direction of one face separates their interiors. -/
@[expose] def Triangles.Separated (triangles : Triangles saved)
    (pair : Fin triangles.faces.length × Fin triangles.faces.length) : Prop :=
  let first := triangles.faces[pair.1.val]'pair.1.isLt
  let last := triangles.faces[pair.2.val]'pair.2.isLt
  pair.1 = pair.2 ∨ FaceSeparates first last ∨ FaceSeparates last first

/-- Decide exact separation along the six original edge directions. -/
instance (pair : Fin triangles.faces.length × Fin triangles.faces.length) :
    Decidable (triangles.Separated pair) := by
  unfold Triangles.Separated
  infer_instance

/-- Every pair of distinct retained occurrences has disjoint original strict interiors. -/
abbrev Triangles.Disjoint (triangles : Triangles saved) :=
  ∀ (first last : Fin triangles.faces.length), first ≠ last →
    (firstInside : faceInterior (triangles.faces[first.val]'first.isLt)) →
    (lastInside : faceInterior (triangles.faces[last.val]'last.isLt)) → firstInside.point ≠ lastInside.point

set_option genInjectivity false in
/-- The finite pair scan retains its certificate or one original unresolved separator. -/
inductive Triangles.Separation (triangles : Triangles saved) where
  /-- Every original face pair has its effective rational separator certificate. -/
  | clear (checked : Triangles.Disjoint triangles)
  /-- The bounded original pair fails all six tested directions. -/
  | unresolved (pair : Fin triangles.faces.length × Fin triangles.faces.length)
      (violation : ¬ triangles.Separated pair)

constructive_injectivity Triangles.Separation

/-- Cache one original coordinate triangle together with its bounded occurrence. -/
private abbrev IndexedFace (triangles : Triangles saved) :=
  (index : Fin triangles.faces.length) × {face : CoordinateTriangle // face = triangles.faces[index.val]'index.isLt}

/-- The same original axes, read directly from the two cached coordinate triangles. -/
private abbrev SeparatesPair (first last : IndexedFace triangles) : Prop :=
  first.1 = last.1 ∨ FaceSeparates first.2.val last.2.val ∨ FaceSeparates last.2.val first.2.val

/-- The cached coordinate test has the exact original indexed meaning. -/
private theorem separatesPair_iff (first last : IndexedFace triangles) :
    SeparatesPair first last ↔ triangles.Separated (first.1, last.1) := by
  change (_ ∨ FaceSeparates first.2.val last.2.val ∨ FaceSeparates last.2.val first.2.val) ↔
    (_ ∨ FaceSeparates (triangles.faces[first.1.val]'first.1.isLt) (triangles.faces[last.1.val]'last.1.isLt) ∨
      FaceSeparates (triangles.faces[last.1.val]'last.1.isLt) (triangles.faces[first.1.val]'first.1.isLt))
  rw [first.2.property, last.2.property]

/-- Return the same actual indexed pair when none of its original directions separates. -/
private def unseparatedPair (first last : IndexedFace triangles) :
    Option {pair : Fin triangles.faces.length × Fin triangles.faces.length // ¬ triangles.Separated pair} :=
  if separated : SeparatesPair first last then none
  else some ⟨(first.1, last.1), fun original => separated ((separatesPair_iff first last).mpr original)⟩

/-- An accepted cached pair pays its full original indexed test. -/
private theorem separated_of_check {first last : IndexedFace triangles} (checked : unseparatedPair first last = none) :
    triangles.Separated (first.1, last.1) := by
  unfold unseparatedPair at checked
  split at checked
  · rename_i separated
    exact (separatesPair_iff first last).mp separated
  · cases checked

/-- An exhausted search of a finite list found no result at any of its original entries. -/
private theorem findSome_allNone {Entry Value : Type} (read : Entry → Option Value) :
    (entries : List Entry) → entries.findSome? read = none →
    ∀ entry ∈ entries, read entry = none
  | [], _, _, member => nomatch member
  | head :: tail, checked, entry, member => by
    cases found : read head with
    | none =>
      have rest : tail.findSome? read = none := by
        rw [List.findSome?_cons, found] at checked
        exact checked
      cases member with
      | head => exact found
      | tail _ present => exact findSome_allNone read tail rest entry present
    | some _ =>
      rw [List.findSome?_cons, found] at checked
      cases checked

/-- Check the original compact mesh in face order with one cached face bank.

Both scans traverse the original occurrences directly. This preserves the
first unresolved pair and checks the same six rational directions.
-/
def Triangles.checkDisjoint (surface : triangles.Surface) : triangles.Separation :=
  let cached (index : Fin triangles.faces.length) : IndexedFace triangles :=
    ⟨index, ⟨triangles.faces[index.val]'index.isLt, rfl⟩⟩
  let faces := List.ofFn cached
  let row (first : IndexedFace triangles) := faces.findSome? (unseparatedPair first)
  match scanned : faces.findSome? row with
  | some failure => .unresolved failure.val failure.property
  | none =>
    .clear (fun first last different firstInside lastInside => by
      have contains (index : Fin triangles.faces.length) : cached index ∈ faces :=
        OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
      have completed := findSome_allNone row faces scanned (cached first) (contains first)
      have checked := findSome_allNone (unseparatedPair (cached first)) faces completed (cached last) (contains last)
      have separated : triangles.Separated (first, last) := separated_of_check checked
      rcases separated with same | separated | separated
      · exact (different same).elim
      · exact separated.disjoint (surface.positive first) firstInside lastInside
      · exact fun equality => separated.disjoint (surface.positive last) lastInside firstInside equality.symm)

end Purelib.Geometry.Rational.Polygon.Vertical

end
