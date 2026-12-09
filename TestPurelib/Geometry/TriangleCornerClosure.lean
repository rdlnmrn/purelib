module

import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
meta import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
import Purelib.Geometry.Triangles.SignedArea

/-! Ordinary-import checks for the finite clearance of original face occurrences. -/

namespace TestPurelib.Geometry.TriangleCornerClosure

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing.Chain (point)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)

/-- The original triangle in positive orientation. -/
private def forward : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
/-- The same coordinates in negative orientation. -/
private def reverse : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩
/-- An original degenerate face occurrence. -/
private def collapsed : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
/-- An exterior point on an edge extension. -/
private def query : Point Rational := ⟨2, 0⟩

/-- info: [true, true] -/
#guard_msgs in
#eval [((exteriorFloor query []).val == (1 : Rational)),
  ((exteriorFloor query [collapsed, forward, reverse, forward]).val == (1 / 12 : Rational))]

/-- The retained minimum is positive for the actual ordered list. -/
example : 0 < (exteriorFloor query [collapsed, forward, reverse, forward]).val :=
  (exteriorFloor query [collapsed, forward, reverse, forward]).property.1

/-- A nearby point in the selected occurrence forces membership of the same original query. -/
example (p : Point Rational)
    (hx : Purelib.Data.Rat.Fraction.abs (p.x - query.x) <
      (exteriorFloor query [collapsed, forward, reverse, forward]).val)
    (hy : Purelib.Data.Rat.Fraction.abs (p.y - query.y) <
      (exteriorFloor query [collapsed, forward, reverse, forward]).val)
    (inside : FaceContains reverse p) : FaceContains reverse query :=
  (exteriorFloor query [collapsed, forward, reverse, forward]).property.2 reverse
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) p
    (by decide) hx hy inside

/-- Original triangle containing all four unit-box corners. -/
private def enclosing : CoordinateTriangle := ⟨⟨0, 0⟩, ⟨3, 0⟩, ⟨0, 3⟩⟩

/-- The original box corners have explicit weights in the same triangle. -/
private theorem enclosingCorners : ∀ i : Fin 4, FaceContains enclosing (point (Corners.sideStart Box.unit i)) := by
  intro i
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) i
  · exact ⟨1, 0, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 1 / 3, 0, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨1 / 3, 1 / 3, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨2 / 3, 0, 1 / 3, by decide, by decide, by decide, by decide, by decide⟩

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [cornerSidePoint Box.unit 0 [] == ⟨1 / 4, 0⟩,
  cornerSidePoint Box.unit 1 [] == ⟨1, 1 / 4⟩,
  cornerSidePoint Box.unit 2 [] == ⟨3 / 4, 1⟩,
  cornerSidePoint Box.unit 3 [] == ⟨0, 3 / 4⟩]

/-- Every computed side point belongs to the original enclosing triangle. -/
example (side : Fin 4) : FaceContains enclosing (point (cornerSidePoint Box.unit side [])) :=
  cornerSidePoint_contains Box.unit ⟨by decide, by decide⟩ enclosingCorners side []

/-- The exact point retains the original corner-gap reading on each side. -/
example (side : Fin 4) : cornerGap Box.unit side (cornerSidePoint Box.unit side []) =
    cornerStep Box.unit side [] := cornerSidePoint_gap Box.unit side []

/-- info: [true, true, true, true] -/
#guard_msgs in
#eval [((cornerSideWindow Box.unit ⟨by decide, by decide⟩ 0 [] (1 / 10) (by decide)).val.xLower ==
    (3 / 20 : Rational)),
  ((cornerSideWindow Box.unit ⟨by decide, by decide⟩ 1 [] (1 / 10) (by decide)).val.yLower ==
    (3 / 20 : Rational)),
  ((cornerSideWindow Box.unit ⟨by decide, by decide⟩ 2 [] (1 / 10) (by decide)).val.xUpper ==
    (17 / 20 : Rational)),
  ((cornerSideWindow Box.unit ⟨by decide, by decide⟩ 3 [] (1 / 10) (by decide)).val.yUpper ==
    (17 / 20 : Rational))]

/-- The actual four-line sequence on the original enclosing triangle. -/
private def originalCuts : LineSequence (boxLines Box.unit) [enclosing] :=
  LineSequence.build (boxLines Box.unit) [enclosing]

/-- The original sequence, previous refinement and fixed accuracy select a retained sample and location. -/
private def sideLocation (side : Fin 4) :=
  originalCuts.locate_cornerSide Box.unit ⟨by decide, by decide⟩ .original enclosingCorners side (1 / 10) (by decide)

/-- The original located occurrence retains its nonzero area, box containment and original side point. -/
example (side : Fin 4) :
    let result := sideLocation side
    let selected := result.2.val
    (Box.unit.Contains selected.parent.first ∧ Box.unit.Contains selected.parent.second ∧
      Box.unit.Contains selected.parent.third) ∧
    coordinateTriangleArea selected.parent.first selected.parent.second selected.parent.third ≠ 0 ∧
    FaceContains selected.parent (point (cornerSidePoint Box.unit side originalCuts.leaves)) :=
  (sideLocation side).2.property.2.2.2.2

/-- The returned original split supplies the exact bounded face index and parent readback. -/
example (side : Fin 4) :
    let selected := (sideLocation side).2.val
    originalCuts.leaves[selected.faceIndex.val]'selected.faceIndex.isLt = selected.parent ∧
      selected.faceIndex.val = selected.before.length :=
  ⟨(sideLocation side).2.val.face_at, (sideLocation side).2.val.faceIndex_val⟩

/-- Every indexed original leaf vertex differs from the same retained side point. -/
example (side : Fin 4) (index : Fin originalCuts.leaves.length)
    (vertex : Purelib.Data.Gaussian.Basic.Canonical)
    (atFace : VertexAt (originalCuts.leaves[index.val]'index.isLt) vertex) :
    cornerSidePoint Box.unit side originalCuts.leaves ≠ vertex :=
  cornerSidePoint_ne_indexedVertex Box.unit ⟨by decide, by decide⟩ side originalCuts.leaves index vertex atFace

/-- The excluded vertices include those of the exact located original occurrence. -/
example (side : Fin 4) (vertex : Purelib.Data.Gaussian.Basic.Canonical)
    (atFace : VertexAt (sideLocation side).2.val.parent vertex) :
    cornerSidePoint Box.unit side originalCuts.leaves ≠ vertex := by
  apply cornerSidePoint_ne_indexedVertex Box.unit ⟨by decide, by decide⟩ side
    originalCuts.leaves (sideLocation side).2.val.faceIndex vertex
  rw [(sideLocation side).2.val.face_at]
  exact atFace

/-- The exact returned location has an original cyclic side and its reverse at the same point. -/
example (index : Fin 4) :
    let selected := (sideLocation index).2.val
    let q := point (cornerSidePoint Box.unit index originalCuts.leaves)
    let a := point (Corners.sideStart Box.unit index)
    let b := point (Corners.sideFinish Box.unit index)
    (LiesOnTriangle.StrictSide q (point selected.parent.first) (point selected.parent.second) a b ∧
      LiesOnTriangle.StrictSide q (point selected.parent.second) (point selected.parent.first) a b) ∨
    (LiesOnTriangle.StrictSide q (point selected.parent.second) (point selected.parent.third) a b ∧
      LiesOnTriangle.StrictSide q (point selected.parent.third) (point selected.parent.second) a b) ∨
    (LiesOnTriangle.StrictSide q (point selected.parent.third) (point selected.parent.first) a b ∧
      LiesOnTriangle.StrictSide q (point selected.parent.first) (point selected.parent.third) a b) := by
  have strict := originalCuts.locate_cornerSide_strict Box.unit ⟨by decide, by decide⟩
    .original enclosingCorners index (1 / 10) (by decide)
  rcases strict with first | second | third
  · exact Or.inl ⟨first, first.reverse⟩
  · exact Or.inr (Or.inl ⟨second, second.reverse⟩)
  · exact Or.inr (Or.inr ⟨third, third.reverse⟩)

/-- The same retained avoidance point is strict in the box, near its corner and near the side point. -/
example (side : Fin 4) :
    let result := sideLocation side
    Box.unit.StrictContains result.1.point ∧
    cornerGap Box.unit side result.1.point < cornerFloor Box.unit side originalCuts.leaves ∧
    Purelib.Data.Rat.Fraction.abs (result.1.point.re -
      (cornerSidePoint Box.unit side originalCuts.leaves).re) < (1 / 10 : Rational) ∧
    Purelib.Data.Rat.Fraction.abs (result.1.point.im -
      (cornerSidePoint Box.unit side originalCuts.leaves).im) < (1 / 10 : Rational) := by
  have facts := (sideLocation side).2.property
  exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1⟩

end TestPurelib.Geometry.TriangleCornerClosure
