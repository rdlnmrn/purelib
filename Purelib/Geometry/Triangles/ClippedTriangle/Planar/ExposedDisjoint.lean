module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedSupport
import Purelib.Geometry.Triangles.BoxRefinement.StrictCrossing
import Purelib.Geometry.Triangles.BoxRefinement.InteriorDisjoint.LineCuts
import Purelib.Geometry.Triangles.InteriorPoint.SideOverlap
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Overlapping selected original sides -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval
open Purelib.Geometry.Plane
open Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

attribute [local instance high] Purelib.Algebra.Group.Negation.subNegZeroMonoid

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- Common strict points in two original cyclic faces identify their original indices. -/
private theorem indices_of_shared {box : Box} {original : CoordinateTriangle}
    (i j : Fin (boxLineSequence box original).leaves.length)
    {a b c d e f : Canonical}
    (firstCycle : CyclicFace ((boxLineSequence box original).leaves.get i) a b c)
    (secondCycle : CyclicFace ((boxLineSequence box original).leaves.get j) d e f)
    (firstArea : coordinateTriangleArea ((boxLineSequence box original).leaves.get i).first
      ((boxLineSequence box original).leaves.get i).second
      ((boxLineSequence box original).leaves.get i).third ≠ 0)
    (secondArea : coordinateTriangleArea ((boxLineSequence box original).leaves.get j).first
      ((boxLineSequence box original).leaves.get j).second
      ((boxLineSequence box original).leaves.get j).third ≠ 0)
    (shared : ∃ first : InteriorPoint (point a) (point b) (point c),
      ∃ second : InteriorPoint (point d) (point e) (point f), first.point = second.point) : i = j := by
  obtain ⟨first, second, same⟩ := shared
  obtain ⟨firstOriginal, firstRead⟩ := firstCycle.fromStrictInterior first
  obtain ⟨secondOriginal, secondRead⟩ := secondCycle.fromStrictInterior second
  have unique := boxLineSequence_strictInteriorUnique box original
  dsimp only [Refinement.StrictInteriorUnique] at unique
  rw [List.append_nil] at unique
  exact unique i j firstOriginal secondOriginal firstArea secondArea
    (firstRead.trans (same.trans secondRead.symm))

/-- A nonzero cyclic triangle on a vertical edge has a distinct varying coordinate
and its opposite vertex lies off that edge. -/
private theorem vertical_geometry {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c)
    (area : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (line : a.re = b.re) : a.im ≠ b.im ∧ c.re ≠ a.re := by
  constructor
  · intro equal
    exact (cycle.nonzero_distinct area).1 (Canonical.ext line equal)
  · intro equal
    apply area
    rw [cycle.area]
    dsimp only [coordinateTriangleArea]
    rw [← line, equal]
    simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- A nonzero cyclic triangle on a horizontal edge has a distinct varying coordinate
and its opposite vertex lies off that edge. -/
private theorem horizontal_geometry {face : CoordinateTriangle} {a b c : Canonical}
    (cycle : CyclicFace face a b c)
    (area : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (line : a.im = b.im) : a.re ≠ b.re ∧ c.im ≠ a.im := by
  constructor
  · intro equal
    exact (cycle.nonzero_distinct area).1 (Canonical.ext equal line)
  · intro equal
    apply area
    rw [cycle.area]
    dsimp only [coordinateTriangleArea]
    rw [← line, equal]
    simp only [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- A vertical affine split retains the constant first coordinate. -/
private theorem vertical_split_line {p : Point Rational} {a b : Canonical} (s : Rational)
    (line : a.re = b.re)
    (split : p = Affine.affineCombination (1 - s) (point a) s (point b)) :
    a.re = p.x ∧ b.re = p.x := by
  have read := congrArg (fun q : Point Rational => q.x) split
  change p.x = (1 - s) * a.re + s * b.re at read
  rw [← line] at read
  have first : a.re = p.x := (read.trans (by ring1)).symm
  exact ⟨first, line.symm.trans first⟩

/-- A horizontal affine split retains the constant second coordinate. -/
private theorem horizontal_split_line {p : Point Rational} {a b : Canonical} (s : Rational)
    (line : a.im = b.im)
    (split : p = Affine.affineCombination (1 - s) (point a) s (point b)) :
    a.im = p.y ∧ b.im = p.y := by
  have read := congrArg (fun q : Point Rational => q.y) split
  change p.y = (1 - s) * a.im + s * b.im at read
  rw [← line] at read
  have first : a.im = p.y := (read.trans (by ring1)).symm
  exact ⟨first, line.symm.trans first⟩

/-- Strict splits of two vertical cyclic edges share an interior point when their
opposite vertices lie strictly on the same side of the common line. -/
private theorem vertical_shared {face other : CoordinateTriangle} {a b c d e f : Canonical}
    (firstCycle : CyclicFace face a b c) (secondCycle : CyclicFace other d e f)
    (firstArea : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : coordinateTriangleArea other.first other.second other.third ≠ 0)
    {p : Point Rational} (s t : Rational) (sp : 0 < s) (su : s < 1)
    (tp : 0 < t) (tu : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) (point a) s (point b))
    (secondSplit : p = Affine.affineCombination (1 - t) (point d) t (point e))
    (firstLine : a.re = b.re) (secondLine : d.re = e.re)
    (inward : (p.x < c.re ∧ p.x < f.re) ∨ (c.re < p.x ∧ f.re < p.x)) :
    ∃ first : InteriorPoint (point a) (point b) (point c),
      ∃ second : InteriorPoint (point d) (point e) (point f), first.point = second.point := by
  have al := vertical_split_line s firstLine firstSplit
  have dl := vertical_split_line t secondLine secondSplit
  have ad := (vertical_geometry firstCycle firstArea firstLine).1
  have de := (vertical_geometry secondCycle secondArea secondLine).1
  cases inward with
  | inl h =>
    exact InteriorPoint.shared_vertical_right s t sp su tp tu firstSplit secondSplit
      al.1 al.2 dl.1 dl.2 ad de h.1 h.2
  | inr h =>
    exact InteriorPoint.shared_vertical_left s t sp su tp tu firstSplit secondSplit
      al.1 al.2 dl.1 dl.2 ad de h.1 h.2

/-- Strict splits of two horizontal cyclic edges share an interior point when their
opposite vertices lie strictly on the same side of the common line. -/
private theorem horizontal_shared {face other : CoordinateTriangle} {a b c d e f : Canonical}
    (firstCycle : CyclicFace face a b c) (secondCycle : CyclicFace other d e f)
    (firstArea : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : coordinateTriangleArea other.first other.second other.third ≠ 0)
    {p : Point Rational} (s t : Rational) (sp : 0 < s) (su : s < 1)
    (tp : 0 < t) (tu : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) (point a) s (point b))
    (secondSplit : p = Affine.affineCombination (1 - t) (point d) t (point e))
    (firstLine : a.im = b.im) (secondLine : d.im = e.im)
    (inward : (p.y < c.im ∧ p.y < f.im) ∨ (c.im < p.y ∧ f.im < p.y)) :
    ∃ first : InteriorPoint (point a) (point b) (point c),
      ∃ second : InteriorPoint (point d) (point e) (point f), first.point = second.point := by
  have al := horizontal_split_line s firstLine firstSplit
  have dl := horizontal_split_line t secondLine secondSplit
  have ad := (horizontal_geometry firstCycle firstArea firstLine).1
  have de := (horizontal_geometry secondCycle secondArea secondLine).1
  cases inward with
  | inl h =>
    exact InteriorPoint.shared_horizontal_up s t sp su tp tu firstSplit secondSplit
      al.1 al.2 dl.1 dl.2 ad de h.1 h.2
  | inr h =>
    exact InteriorPoint.shared_horizontal_down s t sp su tp tu firstSplit secondSplit
      al.1 al.2 dl.1 dl.2 ad de h.1 h.2

/-- A zero rational difference identifies its two endpoints. -/
private theorem sub_zero_eq {x y : Rational} (zero : x - y = 0) : x = y := by
  calc
    x = (x - y) + y := by ring1
    _ = 0 + y := congrArg (fun value : Rational => value + y) zero
    _ = y := by ring1

/-- In a nonzero triangle, two cyclic sides supported by one box-side line have the same slot. -/
private theorem coordinateSide_slot_unique {box : Box} {face : CoordinateTriangle}
    (area : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4) (first second : Fin 3)
    (firstSupport : sideDistance box boundary (coordinateSide face first).1 = 0 ∧
      sideDistance box boundary (coordinateSide face first).2 = 0)
    (secondSupport : sideDistance box boundary (coordinateSide face second).1 = 0 ∧
      sideDistance box boundary (coordinateSide face second).2 = 0) : first = second := by
  by_cases same : first = second
  · exact same
  have opposite : sideDistance box boundary (coordinateOpposite face first) = 0 := by
    revert same firstSupport secondSupport
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) first <;>
      refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) second <;>
      intro _ support different
    · exact (different rfl).elim
    · exact support.2
    · exact support.1
    · exact support.1
    · exact (different rfl).elim
    · exact support.2
    · exact support.2
    · exact support.1
    · exact (different rfl).elim
  let cycle := CyclicFace.coordinateSide face first
  exfalso
  revert firstSupport opposite
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_
    (fun k => Fin.cases ?_ (fun empty => Fin.elim0 empty) k) k) k) boundary
  · intro support opposite
    change sideDistance box 0 (coordinateSide face first).1 = 0 ∧
      sideDistance box 0 (coordinateSide face first).2 = 0 at support
    change sideDistance box 0 (coordinateOpposite face first) = 0 at opposite
    rw [sideDistance_bottom, sideDistance_bottom] at support
    rw [sideDistance_bottom] at opposite
    exact (horizontal_geometry cycle area ((sub_zero_eq support.1).trans (sub_zero_eq support.2).symm)).2
      ((sub_zero_eq opposite).trans (sub_zero_eq support.1).symm)
  · intro support opposite
    change sideDistance box 1 (coordinateSide face first).1 = 0 ∧
      sideDistance box 1 (coordinateSide face first).2 = 0 at support
    change sideDistance box 1 (coordinateOpposite face first) = 0 at opposite
    rw [sideDistance_right, sideDistance_right] at support
    rw [sideDistance_right] at opposite
    exact (vertical_geometry cycle area ((sub_zero_eq support.1).symm.trans (sub_zero_eq support.2))).2
      ((sub_zero_eq opposite).symm.trans (sub_zero_eq support.1))
  · intro support opposite
    change sideDistance box 2 (coordinateSide face first).1 = 0 ∧
      sideDistance box 2 (coordinateSide face first).2 = 0 at support
    change sideDistance box 2 (coordinateOpposite face first) = 0 at opposite
    rw [sideDistance_top, sideDistance_top] at support
    rw [sideDistance_top] at opposite
    exact (horizontal_geometry cycle area ((sub_zero_eq support.1).symm.trans (sub_zero_eq support.2))).2
      ((sub_zero_eq opposite).symm.trans (sub_zero_eq support.1))
  · intro support opposite
    change sideDistance box 3 (coordinateSide face first).1 = 0 ∧
      sideDistance box 3 (coordinateSide face first).2 = 0 at support
    change sideDistance box 3 (coordinateOpposite face first) = 0 at opposite
    rw [sideDistance_left, sideDistance_left] at support
    rw [sideDistance_left] at opposite
    exact (vertical_geometry cycle area ((sub_zero_eq support.1).trans (sub_zero_eq support.2).symm)).2
      ((sub_zero_eq opposite).trans (sub_zero_eq support.1).symm)

/-- Two nonzero cyclic faces with strict splits on the same box side share
an interior point when their opposite vertices lie in the box. -/
theorem box_shared {box : Box} {face other : CoordinateTriangle}
    {a b c d e f : Canonical}
    (firstCycle : CyclicFace face a b c) (secondCycle : CyclicFace other d e f)
    (firstArea : coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : coordinateTriangleArea other.first other.second other.third ≠ 0)
    (cInside : box.Contains c) (fInside : box.Contains f)
    (boundary : Fin 4)
    (aSide : sideDistance box boundary a = 0) (bSide : sideDistance box boundary b = 0)
    (dSide : sideDistance box boundary d = 0) (eSide : sideDistance box boundary e = 0)
    {p : Point Rational} (s t : Rational) (sp : 0 < s) (su : s < 1)
    (tp : 0 < t) (tu : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s) (point a) s (point b))
    (secondSplit : p = Affine.affineCombination (1 - t) (point d) t (point e)) :
    ∃ first : InteriorPoint (point a) (point b) (point c),
      ∃ second : InteriorPoint (point d) (point e) (point f), first.point = second.point := by
  revert aSide bSide dSide eSide
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_
    (fun k => Fin.cases ?_ (fun empty => Fin.elim0 empty) k) k) k) boundary
  · intro ah bh dh eh
    change sideDistance box 0 a = 0 at ah
    change sideDistance box 0 b = 0 at bh
    change sideDistance box 0 d = 0 at dh
    change sideDistance box 0 e = 0 at eh
    rw [sideDistance_bottom] at ah bh dh eh
    have ar := sub_zero_eq ah
    have br := sub_zero_eq bh
    have dr := sub_zero_eq dh
    have er := sub_zero_eq eh
    have line := ar.trans br.symm
    have line' := dr.trans er.symm
    have co : c.im ≠ box.yLower := fun eq => (horizontal_geometry firstCycle firstArea line).2 (eq.trans ar.symm)
    have fo : f.im ≠ box.yLower := fun eq => (horizontal_geometry secondCycle secondArea line').2 (eq.trans dr.symm)
    have cp : box.yLower < c.im := lt_of_le_of_ne cInside.2.2.1 (Ne.symm co)
    have fp : box.yLower < f.im := lt_of_le_of_ne fInside.2.2.1 (Ne.symm fo)
    have pr := (horizontal_split_line s line firstSplit).1
    apply horizontal_shared firstCycle secondCycle firstArea secondArea s t sp su tp tu
      firstSplit secondSplit line line'
    apply Or.inl
    constructor <;> rw [← pr, ar]
    · exact cp
    · exact fp
  · intro ah bh dh eh
    change sideDistance box 1 a = 0 at ah
    change sideDistance box 1 b = 0 at bh
    change sideDistance box 1 d = 0 at dh
    change sideDistance box 1 e = 0 at eh
    rw [sideDistance_right] at ah bh dh eh
    have ar := (sub_zero_eq ah).symm
    have br := (sub_zero_eq bh).symm
    have dr := (sub_zero_eq dh).symm
    have er := (sub_zero_eq eh).symm
    have line := ar.trans br.symm
    have line' := dr.trans er.symm
    have co : c.re ≠ box.xUpper := fun eq => (vertical_geometry firstCycle firstArea line).2 (eq.trans ar.symm)
    have fo : f.re ≠ box.xUpper := fun eq => (vertical_geometry secondCycle secondArea line').2 (eq.trans dr.symm)
    have cp : c.re < box.xUpper := lt_of_le_of_ne cInside.2.1 co
    have fp : f.re < box.xUpper := lt_of_le_of_ne fInside.2.1 fo
    have pr := (vertical_split_line s line firstSplit).1
    apply vertical_shared firstCycle secondCycle firstArea secondArea s t sp su tp tu firstSplit secondSplit line line'
    apply Or.inr
    constructor <;> rw [← pr, ar]
    · exact cp
    · exact fp
  · intro ah bh dh eh
    change sideDistance box 2 a = 0 at ah
    change sideDistance box 2 b = 0 at bh
    change sideDistance box 2 d = 0 at dh
    change sideDistance box 2 e = 0 at eh
    rw [sideDistance_top] at ah bh dh eh
    have ar := (sub_zero_eq ah).symm
    have br := (sub_zero_eq bh).symm
    have dr := (sub_zero_eq dh).symm
    have er := (sub_zero_eq eh).symm
    have line := ar.trans br.symm
    have line' := dr.trans er.symm
    have co : c.im ≠ box.yUpper := fun eq => (horizontal_geometry firstCycle firstArea line).2 (eq.trans ar.symm)
    have fo : f.im ≠ box.yUpper := fun eq => (horizontal_geometry secondCycle secondArea line').2 (eq.trans dr.symm)
    have cp : c.im < box.yUpper := lt_of_le_of_ne cInside.2.2.2 co
    have fp : f.im < box.yUpper := lt_of_le_of_ne fInside.2.2.2 fo
    have pr := (horizontal_split_line s line firstSplit).1
    apply horizontal_shared firstCycle secondCycle firstArea secondArea s t sp su tp tu
      firstSplit secondSplit line line'
    apply Or.inr
    constructor <;> rw [← pr, ar]
    · exact cp
    · exact fp
  · intro ah bh dh eh
    change sideDistance box 3 a = 0 at ah
    change sideDistance box 3 b = 0 at bh
    change sideDistance box 3 d = 0 at dh
    change sideDistance box 3 e = 0 at eh
    rw [sideDistance_left] at ah bh dh eh
    have ar := sub_zero_eq ah
    have br := sub_zero_eq bh
    have dr := sub_zero_eq dh
    have er := sub_zero_eq eh
    have line := ar.trans br.symm
    have line' := dr.trans er.symm
    have co : c.re ≠ box.xLower := fun eq => (vertical_geometry firstCycle firstArea line).2 (eq.trans ar.symm)
    have fo : f.re ≠ box.xLower := fun eq => (vertical_geometry secondCycle secondArea line').2 (eq.trans dr.symm)
    have cp : box.xLower < c.re := lt_of_le_of_ne cInside.1 (Ne.symm co)
    have fp : box.xLower < f.re := lt_of_le_of_ne fInside.1 (Ne.symm fo)
    have pr := (vertical_split_line s line firstSplit).1
    apply vertical_shared firstCycle secondCycle firstArea secondArea s t sp su tp tu firstSplit secondSplit line line'
    apply Or.inl
    constructor <;> rw [← pr, ar]
    · exact cp
    · exact fp

/-- Strictly overlapping splits of two selected nonzero original sides on the
same box side identify their original face occurrence indices.

The two strict splits retain their common rational point and each side's actual
ordered endpoints. The original selected leaves and their cyclic slots are
used to construct a common strict interior point; no zero-area face or global
boundary-coverage conclusion is included.
-/
theorem FilteredIncidence.selectedSide_unique_of_splits {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (first second : IndexedSide (boxLineSequence box original).leaves)
    (firstSelected : selectedIndex work.selected.val first.val.source.val = true)
    (secondSelected : selectedIndex work.selected.val second.val.source.val = true)
    (firstArea : let face := (boxLineSequence box original).leaves.get first.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : let face := (boxLineSequence box original).leaves.get second.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4)
    (firstSupport :
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves first.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves first.val).2 = 0)
    (secondSupport :
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves second.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves second.val).2 = 0)
    (p : Point Rational) (s t : Rational) (sp : 0 < s) (su : s < 1) (tp : 0 < t) (tu : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s)
      (point (sourceCoordinates (boxLineSequence box original).leaves first.val).1) s
      (point (sourceCoordinates (boxLineSequence box original).leaves first.val).2))
    (secondSplit : p = Affine.affineCombination (1 - t)
      (point (sourceCoordinates (boxLineSequence box original).leaves second.val).1) t
      (point (sourceCoordinates (boxLineSequence box original).leaves second.val).2)) :
    first.val.source = second.val.source := by
  have firstContained := (work.selectedIndex_contained first.val.source).mp
    firstSelected
  have secondContained := (work.selectedIndex_contained second.val.source).mp
    secondSelected
  have firstOpp : box.Contains (coordinateOpposite
      ((boxLineSequence box original).leaves.get first.val.source) first.val.first) := by
    revert firstContained
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) first.val.first
    · intro contained; exact contained.2.2
    · intro contained; exact contained.1
    · intro contained; exact contained.2.1
  have secondOpp : box.Contains (coordinateOpposite
      ((boxLineSequence box original).leaves.get second.val.source) second.val.first) := by
    revert secondContained
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty))) second.val.first
    · intro contained; exact contained.2.2
    · intro contained; exact contained.1
    · intro contained; exact contained.2.1
  rw [first.coordinates] at firstSupport firstSplit
  rw [second.coordinates] at secondSupport secondSplit
  let firstCycle := CyclicFace.coordinateSide
    ((boxLineSequence box original).leaves.get first.val.source) first.val.first
  let secondCycle := CyclicFace.coordinateSide
    ((boxLineSequence box original).leaves.get second.val.source) second.val.first
  apply indices_of_shared first.val.source second.val.source firstCycle secondCycle firstArea secondArea
  exact box_shared firstCycle secondCycle firstArea secondArea firstOpp secondOpp boundary
    firstSupport.1 firstSupport.2 secondSupport.1 secondSupport.2 s t sp su tp tu firstSplit secondSplit

/-- The computed scalar parameter reconstructs a point on a vertical segment. -/
private theorem vertical_parameter_split {p : Point Rational} {a b : Canonical}
    (line : a.re = b.re) (onLine : p.x = a.re)
    (inside : min a.im b.im ≤ p.y ∧ p.y ≤ max a.im b.im) :
    p = Affine.affineCombination (1 - ConvexCombination.segmentParameter a.im b.im p.y)
      (point a) (ConvexCombination.segmentParameter a.im b.im p.y) (point b) := by
  have read := ConvexCombination.segmentParameter_interpolates a.im b.im p.y inside
  apply Point.ext
  · change p.x = (1 - ConvexCombination.segmentParameter a.im b.im p.y) * a.re +
      ConvexCombination.segmentParameter a.im b.im p.y * b.re
    rw [onLine, ← line]
    ring1
  · change p.y = (1 - ConvexCombination.segmentParameter a.im b.im p.y) * a.im +
      ConvexCombination.segmentParameter a.im b.im p.y * b.im
    calc
      _ = a.im + ConvexCombination.segmentParameter a.im b.im p.y * (b.im - a.im) := read.symm
      _ = _ := by ring1

/-- The computed scalar parameter reconstructs a point on a horizontal segment. -/
private theorem horizontal_parameter_split {p : Point Rational} {a b : Canonical}
    (line : a.im = b.im) (onLine : p.y = a.im)
    (inside : min a.re b.re ≤ p.x ∧ p.x ≤ max a.re b.re) :
    p = Affine.affineCombination (1 - ConvexCombination.segmentParameter a.re b.re p.x)
      (point a) (ConvexCombination.segmentParameter a.re b.re p.x) (point b) := by
  have read := ConvexCombination.segmentParameter_interpolates a.re b.re p.x inside
  apply Point.ext
  · change p.x = (1 - ConvexCombination.segmentParameter a.re b.re p.x) * a.re +
      ConvexCombination.segmentParameter a.re b.re p.x * b.re
    calc
      _ = a.re + ConvexCombination.segmentParameter a.re b.re p.x * (b.re - a.re) := read.symm
      _ = _ := by ring1
  · change p.y = (1 - ConvexCombination.segmentParameter a.re b.re p.x) * a.im +
      ConvexCombination.segmentParameter a.re b.re p.x * b.im
    rw [onLine, ← line]
    ring1

/-- The Cartesian coordinate varying along an original box side. -/
@[expose] def sideAxis (side : Fin 4) (value : Canonical) : Rational :=
  if side.val = 0 ∨ side.val = 2 then value.re else value.im

/-- Horizontal segments with a common interior coordinate admit strict splits at
one common point, preserving both original endpoint orders. -/
private theorem horizontal_strict_splits {a b d e : Canonical} (q : Rational)
    (ab : a.im = b.im) (ad : a.im = d.im) (de : d.im = e.im)
    (first : min a.re b.re < q ∧ q < max a.re b.re)
    (second : min d.re e.re < q ∧ q < max d.re e.re) :
    ∃ (p : Point Rational) (s t : Rational), 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      p = Affine.affineCombination (1 - s) (point a) s (point b) ∧
      p = Affine.affineCombination (1 - t) (point d) t (point e) := by
  let p : Point Rational := ⟨q, a.im⟩
  let s := ConvexCombination.segmentParameter a.re b.re q
  let t := ConvexCombination.segmentParameter d.re e.re q
  have hs := DiagonalCrossing.strict_segment_parameter a.re b.re q first
  have ht := DiagonalCrossing.strict_segment_parameter d.re e.re q second
  refine ⟨p, s, t, hs.1, hs.2, ht.1, ht.2, ?_, ?_⟩
  · exact horizontal_parameter_split ab rfl ⟨first.1.le, first.2.le⟩
  · exact horizontal_parameter_split de ad ⟨second.1.le, second.2.le⟩

/-- Vertical segments with a common interior coordinate admit strict splits at
one common point, preserving both original endpoint orders. -/
private theorem vertical_strict_splits {a b d e : Canonical} (q : Rational)
    (ab : a.re = b.re) (ad : a.re = d.re) (de : d.re = e.re)
    (first : min a.im b.im < q ∧ q < max a.im b.im)
    (second : min d.im e.im < q ∧ q < max d.im e.im) :
    ∃ (p : Point Rational) (s t : Rational), 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      p = Affine.affineCombination (1 - s) (point a) s (point b) ∧
      p = Affine.affineCombination (1 - t) (point d) t (point e) := by
  let p : Point Rational := ⟨a.re, q⟩
  let s := ConvexCombination.segmentParameter a.im b.im q
  let t := ConvexCombination.segmentParameter d.im e.im q
  have hs := DiagonalCrossing.strict_segment_parameter a.im b.im q first
  have ht := DiagonalCrossing.strict_segment_parameter d.im e.im q second
  refine ⟨p, s, t, hs.1, hs.2, ht.1, ht.2, ?_, ?_⟩
  · exact vertical_parameter_split ab rfl ⟨first.1.le, first.2.le⟩
  · exact vertical_parameter_split de ad ⟨second.1.le, second.2.le⟩

/-- Two selected nonzero original sides supported on the same box side
and sharing a strict interior coordinate have the same original face index.

The scalar lies strictly between each pair of original ordered endpoints. The
argument reconstructs a common point on the box side, including reversed
endpoint orders, and then a common strict interior point of the original faces.
Zero-area faces are outside this claim; the slot equality is derived separately.
-/
theorem FilteredIncidence.selectedSide_unique_of_between {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (first second : IndexedSide (boxLineSequence box original).leaves)
    (firstSelected : selectedIndex work.selected.val first.val.source.val = true)
    (secondSelected : selectedIndex work.selected.val second.val.source.val = true)
    (firstArea : let face := (boxLineSequence box original).leaves.get first.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : let face := (boxLineSequence box original).leaves.get second.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4)
    (firstSupport :
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves first.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves first.val).2 = 0)
    (secondSupport :
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves second.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves second.val).2 = 0)
    (q : Rational)
    (firstBetween : let ends := sourceCoordinates (boxLineSequence box original).leaves first.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2))
    (secondBetween : let ends := sourceCoordinates (boxLineSequence box original).leaves second.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2)) :
    first.val.source = second.val.source := by
  let a := (sourceCoordinates (boxLineSequence box original).leaves first.val).1
  let b := (sourceCoordinates (boxLineSequence box original).leaves first.val).2
  let d := (sourceCoordinates (boxLineSequence box original).leaves second.val).1
  let e := (sourceCoordinates (boxLineSequence box original).leaves second.val).2
  have splits : ∃ (p : Point Rational) (s t : Rational), 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
      p = Affine.affineCombination (1 - s) (point a) s (point b) ∧
      p = Affine.affineCombination (1 - t) (point d) t (point e) := by
    revert firstSupport secondSupport firstBetween secondBetween
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => Fin.cases ?_
      (fun k => Fin.cases ?_ (fun empty => Fin.elim0 empty) k) k) k) boundary
    · intro ah dh fb db
      change sideDistance box 0 a = 0 ∧ sideDistance box 0 b = 0 at ah
      change sideDistance box 0 d = 0 ∧ sideDistance box 0 e = 0 at dh
      rw [sideDistance_bottom, sideDistance_bottom] at ah dh
      change min a.re b.re < q ∧ q < max a.re b.re at fb
      change min d.re e.re < q ∧ q < max d.re e.re at db
      exact horizontal_strict_splits q ((sub_zero_eq ah.1).trans (sub_zero_eq ah.2).symm)
        ((sub_zero_eq ah.1).trans (sub_zero_eq dh.1).symm)
        ((sub_zero_eq dh.1).trans (sub_zero_eq dh.2).symm) fb db
    · intro ah dh fb db
      change sideDistance box 1 a = 0 ∧ sideDistance box 1 b = 0 at ah
      change sideDistance box 1 d = 0 ∧ sideDistance box 1 e = 0 at dh
      rw [sideDistance_right, sideDistance_right] at ah dh
      change min a.im b.im < q ∧ q < max a.im b.im at fb
      change min d.im e.im < q ∧ q < max d.im e.im at db
      exact vertical_strict_splits q ((sub_zero_eq ah.1).symm.trans (sub_zero_eq ah.2))
        ((sub_zero_eq ah.1).symm.trans (sub_zero_eq dh.1))
        ((sub_zero_eq dh.1).symm.trans (sub_zero_eq dh.2)) fb db
    · intro ah dh fb db
      change sideDistance box 2 a = 0 ∧ sideDistance box 2 b = 0 at ah
      change sideDistance box 2 d = 0 ∧ sideDistance box 2 e = 0 at dh
      rw [sideDistance_top, sideDistance_top] at ah dh
      change min a.re b.re < q ∧ q < max a.re b.re at fb
      change min d.re e.re < q ∧ q < max d.re e.re at db
      exact horizontal_strict_splits q ((sub_zero_eq ah.1).symm.trans (sub_zero_eq ah.2))
        ((sub_zero_eq ah.1).symm.trans (sub_zero_eq dh.1))
        ((sub_zero_eq dh.1).symm.trans (sub_zero_eq dh.2)) fb db
    · intro ah dh fb db
      change sideDistance box 3 a = 0 ∧ sideDistance box 3 b = 0 at ah
      change sideDistance box 3 d = 0 ∧ sideDistance box 3 e = 0 at dh
      rw [sideDistance_left, sideDistance_left] at ah dh
      change min a.im b.im < q ∧ q < max a.im b.im at fb
      change min d.im e.im < q ∧ q < max d.im e.im at db
      exact vertical_strict_splits q ((sub_zero_eq ah.1).trans (sub_zero_eq ah.2).symm)
        ((sub_zero_eq ah.1).trans (sub_zero_eq dh.1).symm)
        ((sub_zero_eq dh.1).trans (sub_zero_eq dh.2).symm) fb db
  obtain ⟨p, s, t, sp, su, tp, tu, fs, ss⟩ := splits
  exact work.selectedSide_unique_of_splits first second firstSelected secondSelected firstArea secondArea
    boundary firstSupport secondSupport p s t sp su tp tu fs ss

/-- Strictly overlapping selected original sides on one box side are the same occurrence.

Both the face index and cyclic slot are retained. The nonzero area rules out two
distinct sides of the same face lying on the common supporting line.
-/
theorem FilteredIncidence.selectedSide_eq_of_between {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (first second : IndexedSide (boxLineSequence box original).leaves)
    (firstSelected : selectedIndex work.selected.val first.val.source.val = true)
    (secondSelected : selectedIndex work.selected.val second.val.source.val = true)
    (firstArea : let face := (boxLineSequence box original).leaves.get first.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : let face := (boxLineSequence box original).leaves.get second.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4)
    (firstSupport :
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves first.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves first.val).2 = 0)
    (secondSupport :
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves second.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves second.val).2 = 0)
    (q : Rational)
    (firstBetween : let ends := sourceCoordinates (boxLineSequence box original).leaves first.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2))
    (secondBetween : let ends := sourceCoordinates (boxLineSequence box original).leaves second.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2)) :
    first = second := by
  have sameFace := work.selectedSide_unique_of_between first second firstSelected secondSelected
    firstArea secondArea boundary firstSupport secondSupport q firstBetween secondBetween
  rw [first.coordinates] at firstSupport
  rw [second.coordinates, ← sameFace] at secondSupport
  have sameSlot := coordinateSide_slot_unique firstArea boundary first.val.first second.val.first
    firstSupport secondSupport
  exact Subtype.ext (indexedSide_eq_of_indices first second sameFace sameSlot)

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
