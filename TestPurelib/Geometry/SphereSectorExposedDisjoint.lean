module
import Purelib.Geometry.Triangles.BoxRefinement.FlipIndexed

import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedDisjoint
import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import check for original exposed-side occurrence uniqueness. -/

namespace TestPurelib.Geometry.SphereSectorExposedDisjoint

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane
open Point
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar

private abbrev triangle : CoordinateTriangle := ⟨⟨2, -1⟩, ⟨0, 2⟩, ⟨1, 1 / 2⟩⟩

/-- The consumer retains the actual unit-box cut indices and split points. -/
example (first second : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (firstMember : first ∈ (filteredIncidence Box.unit triangle).exposedSides)
    (secondMember : second ∈ (filteredIncidence Box.unit triangle).exposedSides)
    (firstArea : let face := (boxLineSequence Box.unit triangle).leaves.get first.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : let face := (boxLineSequence Box.unit triangle).leaves.get second.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4)
    (firstSupport :
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).1 = 0 ∧
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).2 = 0)
    (secondSupport :
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).1 = 0 ∧
      sideDistance Box.unit boundary (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).2 = 0)
    (p : Point Rational) (s t : Rational) (sp : 0 < s) (su : s < 1) (tp : 0 < t) (tu : t < 1)
    (firstSplit : p = Affine.affineCombination (1 - s)
      (point (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).1) s
      (point (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).2))
    (secondSplit : p = Affine.affineCombination (1 - t)
      (point (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).1) t
      (point (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).2)) :
    first.val.source = second.val.source :=
  (filteredIncidence Box.unit triangle).selectedSide_unique_of_splits first second
    ((filteredIncidence Box.unit triangle).exposedSide_selected first firstMember).1
    ((filteredIncidence Box.unit triangle).exposedSide_selected second secondMember).1
    firstArea secondArea boundary firstSupport secondSupport p s t sp su tp tu firstSplit secondSplit

/-- A shared bottom-side scalar identifies the original source indices even
when the second original side has the opposite endpoint order. -/
example (first second : IndexedSide (boxLineSequence Box.unit triangle).leaves)
    (firstMember : first ∈ (filteredIncidence Box.unit triangle).exposedSides)
    (secondMember : second ∈ (filteredIncidence Box.unit triangle).exposedSides)
    (firstArea : let face := (boxLineSequence Box.unit triangle).leaves.get first.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (secondArea : let face := (boxLineSequence Box.unit triangle).leaves.get second.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (firstSupport :
      sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).1 = 0 ∧
      sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).2 = 0)
    (secondSupport :
      sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).1 = 0 ∧
      sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).2 = 0)
    (q : Rational)
    (forward : (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).1.re < q ∧
      q < (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).2.re)
    (reverse : (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).2.re < q ∧
      q < (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).1.re) :
    first.val.source = second.val.source := by
  apply (filteredIncidence Box.unit triangle).selectedSide_unique_of_between first second
    ((filteredIncidence Box.unit triangle).exposedSide_selected first firstMember).1
    ((filteredIncidence Box.unit triangle).exposedSide_selected second secondMember).1
    firstArea secondArea 0 firstSupport secondSupport q
  · change min (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).1.re
      (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).2.re < q ∧
      q < max (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).1.re
        (sourceCoordinates (boxLineSequence Box.unit triangle).leaves first.val).2.re
    rw [Basic.min_eq_left (forward.1.trans forward.2).le,
      Basic.max_eq_right (forward.1.trans forward.2).le]
    exact forward
  · change min (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).1.re
      (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).2.re < q ∧
      q < max (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).1.re
        (sourceCoordinates (boxLineSequence Box.unit triangle).leaves second.val).2.re
    rw [Basic.min_eq_right (reverse.1.trans reverse.2).le,
      Basic.max_eq_left (reverse.1.trans reverse.2).le]
    exact reverse

/-- Arbitrary selected original occurrences retain both source and cyclic slot. -/
example {box : Box} {original : CoordinateTriangle}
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
    first = second :=
  work.selectedSide_eq_of_between first second firstSelected secondSelected firstArea secondArea
    boundary firstSupport secondSupport q firstBetween secondBetween

/-- The original triangle enclosing the unit box. -/
private def enclosing : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩⟩

/-- The original box corners have explicit weights in the enclosing triangle. -/
private theorem enclosingCorners : ∀ i : Fin 4, FaceContains enclosing (point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 1 / 3, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 3, 1 / 3, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 0, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩

/-- The location is computed from the original cut sequence and enclosing corners. -/
private def bottomLocation :=
  (boxLineSequence Box.unit enclosing).locate_cornerSide Box.unit ⟨by decide, by decide⟩
    .original enclosingCorners 0 (1 / 10) (by decide)

/-- A point on the original unit-box bottom line has zero bottom distance. -/
private theorem bottom_support (a : Purelib.Data.Gaussian.Basic.Canonical)
    (onLine : Purelib.Geometry.Triangles.Crossing.side (point a)
      (point (Corners.sideStart Box.unit 0)) (point (Corners.sideFinish Box.unit 0)) = 0) :
    sideDistance Box.unit 0 a = 0 := by
  change (1 - 0) * (a.im - 0) - (a.re - 0) * (0 - 0) = 0 at onLine
  rw [sideDistance_bottom]
  change a.im - 0 = 0
  calc
    _ = (1 - 0) * (a.im - 0) - (a.re - 0) * (0 - 0) := by ring1
    _ = 0 := onLine

/-- The constructed location has an actual selected cyclic side with a strict split. -/
private theorem bottom_side :
    ∃ side : IndexedSide (boxLineSequence Box.unit enclosing).leaves,
      selectedIndex (filteredIncidence Box.unit enclosing).selected.val side.val.source.val = true ∧
      (let face := (boxLineSequence Box.unit enclosing).leaves.get side.val.source;
        coordinateTriangleArea face.first face.second face.third ≠ 0) ∧
      (sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).1 = 0 ∧
       sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).2 = 0) ∧
      ∃ t : Rational, 0 < t ∧ t < 1 ∧
        point (cornerSidePoint Box.unit 0 (boxLineSequence Box.unit enclosing).leaves) =
          Affine.affineCombination (1 - t)
            (point (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).1) t
            (point (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).2) := by
  let selected := bottomLocation.2.val
  have facts := bottomLocation.2.property.2.2.2.2
  have faceRead : (boxLineSequence Box.unit enclosing).leaves.get selected.faceIndex = selected.parent :=
    selected.face_at
  have strict := (boxLineSequence Box.unit enclosing).locate_cornerSide_strict
    Box.unit ⟨by decide, by decide⟩ .original enclosingCorners 0 (1 / 10) (by decide)
  have make (slot : Fin 3)
      (h : Purelib.Geometry.Triangles.LiesOnTriangle.StrictSide
        (point (cornerSidePoint Box.unit 0 (boxLineSequence Box.unit enclosing).leaves))
        (point (coordinateSide selected.parent slot).1) (point (coordinateSide selected.parent slot).2)
        (point (Corners.sideStart Box.unit 0)) (point (Corners.sideFinish Box.unit 0))) :
    ∃ side : IndexedSide (boxLineSequence Box.unit enclosing).leaves,
      selectedIndex (filteredIncidence Box.unit enclosing).selected.val side.val.source.val = true ∧
      (let face := (boxLineSequence Box.unit enclosing).leaves.get side.val.source;
        coordinateTriangleArea face.first face.second face.third ≠ 0) ∧
      (sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).1 = 0 ∧
       sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).2 = 0) ∧
      ∃ t : Rational, 0 < t ∧ t < 1 ∧
        point (cornerSidePoint Box.unit 0 (boxLineSequence Box.unit enclosing).leaves) =
          Affine.affineCombination (1 - t)
            (point (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).1) t
            (point (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val).2) := by
    let side := indexedSideAt selected.faceIndex slot
    have coords : sourceCoordinates (boxLineSequence Box.unit enclosing).leaves side.val =
        coordinateSide selected.parent slot := by
      rw [side.coordinates]
      change coordinateSide ((boxLineSequence Box.unit enclosing).leaves.get selected.faceIndex) slot = _
      rw [faceRead]
    have chosen : selectedIndex (filteredIncidence Box.unit enclosing).selected.val side.val.source.val = true := by
      apply ((filteredIncidence Box.unit enclosing).selectedIndex_contained selected.faceIndex).mpr
      rw [selected.face_at]
      exact facts.1
    have area : (let face := (boxLineSequence Box.unit enclosing).leaves.get side.val.source;
        coordinateTriangleArea face.first face.second face.third ≠ 0) := by
      change coordinateTriangleArea ((boxLineSequence Box.unit enclosing).leaves.get selected.faceIndex).first
        ((boxLineSequence Box.unit enclosing).leaves.get selected.faceIndex).second
        ((boxLineSequence Box.unit enclosing).leaves.get selected.faceIndex).third ≠ 0
      rw [faceRead]
      exact facts.2.1
    obtain ⟨t, tp, tu, split⟩ := h.parameter
    refine ⟨side, chosen, area, ?_, t, tp, tu, ?_⟩
    · rw [coords]
      exact ⟨bottom_support _ h.first_on, bottom_support _ h.second_on⟩
    · rw [coords]
      exact split.symm
  rcases strict with h | h | h
  · exact make 0 h
  · exact make 1 h
  · exact make 2 h

/-- The constructed selected side identifies any other original selected side sharing its strict split. -/
example (other : IndexedSide (boxLineSequence Box.unit enclosing).leaves)
    (chosen : selectedIndex (filteredIncidence Box.unit enclosing).selected.val other.val.source.val = true)
    (area : let face := (boxLineSequence Box.unit enclosing).leaves.get other.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (support : sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves other.val).1 = 0 ∧
      sideDistance Box.unit 0 (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves other.val).2 = 0)
    (t : Rational) (tp : 0 < t) (tu : t < 1)
    (split : point (cornerSidePoint Box.unit 0 (boxLineSequence Box.unit enclosing).leaves) =
      Affine.affineCombination (1 - t)
        (point (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves other.val).1) t
        (point (sourceCoordinates (boxLineSequence Box.unit enclosing).leaves other.val).2)) :
    ∃ side : IndexedSide (boxLineSequence Box.unit enclosing).leaves,
      selectedIndex (filteredIncidence Box.unit enclosing).selected.val side.val.source.val = true ∧
      side.val.source = other.val.source := by
  obtain ⟨side, selected, nonzero, supported, s, sp, su, firstSplit⟩ := bottom_side
  exact ⟨side, selected, (filteredIncidence Box.unit enclosing).selectedSide_unique_of_splits
    side other selected chosen nonzero area 0 supported support _ s t sp su tp tu firstSplit split⟩

end TestPurelib.Geometry.SphereSectorExposedDisjoint
