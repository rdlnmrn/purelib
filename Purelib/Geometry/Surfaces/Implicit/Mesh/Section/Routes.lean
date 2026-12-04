module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Transposition
-- The finite directed diagonal check reduces the original composition's forward map.
import Purelib.Data.Fin.Bijection.Basic
public import Purelib.Topology.Surface.Triangulation.Corner

/-!
# Original corner slots of the oriented section faces

The coordinate routes follow the same cyclic order as the original
edge keys. The quadrilateral route keeps the omitted off-diagonal slot
after the three displayed triangle slots.
-/

namespace Purelib.Geometry.Surfaces.Implicit.EdgeRoot

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.Transposition (transposition)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Tetrahedron (TriangleSection Quadrilateral)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {ambientCount : Nat} {values : Fin ambientCount → Rational}

/-- The actual cyclic route of a triangle, including its reversed order. -/
public def triangleOrder (forward : Bool) : Bijection 3 3 :=
  if forward then transposition 0 0 else transposition 1 2

/-- The three retained slots of a triangular section follow its cyclic direction. -/
private theorem triangleOrder_read (forward : Bool) :
    (triangleOrder forward).forward 0 = 0 ∧
      (triangleOrder forward).forward 1 = (if forward then 1 else 2) ∧
      (triangleOrder forward).forward 2 = (if forward then 2 else 1) := by
  cases forward <;> exact ⟨rfl, rfl, rfl⟩

/-- Every original triangle corner is one of its three displayed slots. -/
private theorem three (slot : Fin 3) : slot = 0 ∨ slot = 1 ∨ slot = 2 :=
  (show ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 by decide +kernel) slot

/-- Each negative-apex key uses the same original slot as the oriented coordinate route. -/
public theorem triangleFace_key (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => values (tetrahedron index))) (forward : Bool) (slot : Fin 3) :
    triangleFace tetrahedron cut forward slot = triangle tetrahedron cut ((triangleOrder forward).forward slot) := by
  have keys := triangleFace_keys tetrahedron cut forward
  have route := triangleOrder_read forward
  rcases three slot with rfl | rfl | rfl
  · exact keys.1.trans (congrArg (triangle tetrahedron cut) route.1).symm
  · exact keys.2.1.trans (congrArg (triangle tetrahedron cut) route.2.1).symm
  · exact keys.2.2.trans (congrArg (triangle tetrahedron cut) route.2.2).symm

/-- Each positive-apex key uses the same original slot as its oriented coordinate route. -/
public theorem positiveTriangleFace_key (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : TriangleSection (fun index => -values (tetrahedron index))) (forward : Bool) (slot : Fin 3) :
    positiveTriangleFace tetrahedron cut forward slot =
      positiveTriangle tetrahedron cut ((triangleOrder forward).forward slot) := by
  have keys := positiveTriangleFace_keys tetrahedron cut forward
  have route := triangleOrder_read forward
  rcases three slot with rfl | rfl | rfl
  · exact keys.1.trans (congrArg (positiveTriangle tetrahedron cut) route.1).symm
  · exact keys.2.1.trans (congrArg (positiveTriangle tetrahedron cut) route.2.1).symm
  · exact keys.2.2.trans (congrArg (positiveTriangle tetrahedron cut) route.2.2).symm

/-- The first three entries read the chosen triangle and the final entry is the omitted quadrilateral corner. -/
public def quadrilateralOrder (forward : Bool) (face : Fin 2) : Bijection 4 4 :=
  let diagonal := if face.val = 0 then transposition 2 3 else transposition 1 3
  if forward then diagonal else Bijection.comp (transposition 1 2) diagonal

/-- The first diagonal triangle orders its original corners and omitted slot. -/
private theorem quadrilateralOrder_first (forward : Bool) :
    (quadrilateralOrder forward 0).forward 0 = 0 ∧
      (quadrilateralOrder forward 0).forward 1 = (if forward then 1 else 2) ∧
      (quadrilateralOrder forward 0).forward 2 = 3 ∧
      (quadrilateralOrder forward 0).forward 3 = (if forward then 2 else 1) := by
  cases forward
  · exact ⟨Bijection.comp_forward (transposition 1 2) (transposition 2 3) 0,
      Bijection.comp_forward (transposition 1 2) (transposition 2 3) 1,
      Bijection.comp_forward (transposition 1 2) (transposition 2 3) 2,
      Bijection.comp_forward (transposition 1 2) (transposition 2 3) 3⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- The second diagonal triangle orders its original corners and omitted slot. -/
private theorem quadrilateralOrder_second (forward : Bool) :
    (quadrilateralOrder forward 1).forward 0 = 0 ∧
      (quadrilateralOrder forward 1).forward 1 = 3 ∧
      (quadrilateralOrder forward 1).forward 2 = (if forward then 2 else 1) ∧
      (quadrilateralOrder forward 1).forward 3 = (if forward then 1 else 2) := by
  cases forward
  · exact ⟨Bijection.comp_forward (transposition 1 2) (transposition 1 3) 0,
      Bijection.comp_forward (transposition 1 2) (transposition 1 3) 1,
      Bijection.comp_forward (transposition 1 2) (transposition 1 3) 2,
      Bijection.comp_forward (transposition 1 2) (transposition 1 3) 3⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- Both oriented triangles retain the first original quadrilateral corner in their first slot. -/
public theorem quadrilateralOrder_zero (forward : Bool) (face : Fin 2) :
    (quadrilateralOrder forward face).forward 0 = 0 := by
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases choices face with rfl | rfl
  · exact (quadrilateralOrder_first forward).1
  · exact (quadrilateralOrder_second forward).1

/-- Every original quadrilateral corner occurs in one of its two oriented triangles. -/
public theorem quadrilateralOrder_covers (forward : Bool) (corner : Fin 4) :
    ∃ (face : Fin 2) (slot : Fin 3), (quadrilateralOrder forward face).forward slot.castSucc = corner := by
  have choices : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  have first := quadrilateralOrder_first forward
  have second := quadrilateralOrder_second forward
  rcases choices corner with rfl | rfl | rfl | rfl
  · exact ⟨0, 0, first.1⟩
  · cases forward
    · exact ⟨1, 2, second.2.2.1⟩
    · exact ⟨0, 1, first.2.1⟩
  · cases forward
    · exact ⟨0, 1, first.2.1⟩
    · exact ⟨1, 2, second.2.2.1⟩
  · exact ⟨0, 2, first.2.2.1⟩

/-- Each emitted quadrilateral-face key reads the original corner selected by its coordinate route. -/
public theorem quadrilateralFaces_key (tetrahedron : Fin 4 → Fin ambientCount)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) (forward : Bool)
    (face : Fin 2) (slot : Fin 3) :
    quadrilateralFaces tetrahedron cut forward face slot =
      quadrilateral tetrahedron cut ((quadrilateralOrder forward face).forward slot.castSucc) := by
  have faces : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide +kernel
  rcases faces face with rfl | rfl
  · have keys := quadrilateralFaces_first tetrahedron cut forward
    have route := quadrilateralOrder_first forward
    rcases three slot with rfl | rfl | rfl
    · exact keys.1.trans (congrArg (quadrilateral tetrahedron cut) route.1).symm
    · exact keys.2.1.trans (congrArg (quadrilateral tetrahedron cut) route.2.1).symm
    · exact keys.2.2.trans (congrArg (quadrilateral tetrahedron cut) route.2.2.1).symm
  · have keys := quadrilateralFaces_second tetrahedron cut forward
    have route := quadrilateralOrder_second forward
    rcases three slot with rfl | rfl | rfl
    · exact keys.1.trans (congrArg (quadrilateral tetrahedron cut) route.1).symm
    · exact keys.2.1.trans (congrArg (quadrilateral tetrahedron cut) route.2.1).symm
    · exact keys.2.2.trans (congrArg (quadrilateral tetrahedron cut) route.2.2.1).symm

/-- The two oriented triangles omit the two original off-diagonal corners in complementary order. -/
public theorem quadrilateralOrder_omitted (forward : Bool) :
    (quadrilateralOrder forward 0).forward 3 = (if forward then 2 else 1) ∧
      (quadrilateralOrder forward 1).forward 3 = (if forward then 1 else 2) :=
  ⟨(quadrilateralOrder_first forward).2.2.2, (quadrilateralOrder_second forward).2.2.2⟩

/-- An ordered pair of consecutive original corners identifies its quadrilateral face and slot.

Both cyclic orientations keep the two occurrences of the diagonal in
opposite directions, and every perimeter side is listed only once.
-/
public theorem quadrilateralOrder_edge_injective (forward : Bool) (first last : Fin 2) (a b : Fin 3)
    (start : (quadrilateralOrder forward first).forward a.castSucc =
      (quadrilateralOrder forward last).forward b.castSucc)
    (finish : (quadrilateralOrder forward first).forward (Corner.nextPosition a).castSucc =
      (quadrilateralOrder forward last).forward (Corner.nextPosition b).castSucc) :
    first = last ∧ a = b :=
  (by decide +kernel : ∀ (forward : Bool) (first last : Fin 2) (a b : Fin 3),
    (quadrilateralOrder forward first).forward a.castSucc = (quadrilateralOrder forward last).forward b.castSucc →
    (quadrilateralOrder forward first).forward (Corner.nextPosition a).castSucc =
      (quadrilateralOrder forward last).forward (Corner.nextPosition b).castSucc →
    first = last ∧ a = b) forward first last a b start finish

/-- Reversed local quadrilateral edges use the two original diagonal corners. -/
public theorem quadrilateralOrder_reversed_edge (forward : Bool) (first last : Fin 2) (a b : Fin 3)
    (start : (quadrilateralOrder forward first).forward a.castSucc =
      (quadrilateralOrder forward last).forward (Corner.nextPosition b).castSucc)
    (finish : (quadrilateralOrder forward first).forward (Corner.nextPosition a).castSucc =
      (quadrilateralOrder forward last).forward b.castSucc) :
    let starts := (quadrilateralOrder forward first).forward a.castSucc
    let ends := (quadrilateralOrder forward first).forward (Corner.nextPosition a).castSucc
    (starts = 0 ∧ ends = 3) ∨ (starts = 3 ∧ ends = 0) :=
  (by decide +kernel : ∀ (forward : Bool) (first last : Fin 2) (a b : Fin 3),
    (quadrilateralOrder forward first).forward a.castSucc =
      (quadrilateralOrder forward last).forward (Corner.nextPosition b).castSucc →
    (quadrilateralOrder forward first).forward (Corner.nextPosition a).castSucc =
      (quadrilateralOrder forward last).forward b.castSucc →
    let starts := (quadrilateralOrder forward first).forward a.castSucc
    let ends := (quadrilateralOrder forward first).forward (Corner.nextPosition a).castSucc
    (starts = 0 ∧ ends = 3) ∨ (starts = 3 ∧ ends = 0)) forward first last a b start finish

/-- The outgoing occurrence of the diagonal in either original oriented quadrilateral triangle. -/
@[expose] public def quadrilateralDiagonal (face : Fin 2) : Fin 3 :=
  if face = 0 then 2 else 0

/-- The omitted original quadrilateral corner is one of the two off-diagonal corners. -/
public theorem quadrilateralOrder_omitted_side (forward : Bool) (face : Fin 2) :
    (quadrilateralOrder forward face).forward 3 = 1 ∨ (quadrilateralOrder forward face).forward 3 = 2 :=
  (by decide +kernel : ∀ (forward : Bool) (face : Fin 2),
    (quadrilateralOrder forward face).forward 3 = 1 ∨ (quadrilateralOrder forward face).forward 3 = 2) forward face

/-- Distinct original quadrilateral triangles read the same diagonal in reverse.

The opposite corner of the first directed diagonal is exactly the
quadrilateral corner omitted by the second triangle.
-/
public theorem quadrilateralOrder_diagonal (forward : Bool) (first last : Fin 2) (distinct : first ≠ last) :
    let a := quadrilateralDiagonal first
    let b := quadrilateralDiagonal last
    let left := (quadrilateralOrder forward first).forward
    let right := (quadrilateralOrder forward last).forward
    left a.castSucc = right (Corner.nextPosition b).castSucc ∧
      left (Corner.nextPosition a).castSucc = right b.castSucc ∧
      left (Corner.previousPosition a).castSucc = right 3 :=
  (by decide +kernel : ∀ (forward : Bool) (first last : Fin 2), first ≠ last →
    let a := quadrilateralDiagonal first
    let b := quadrilateralDiagonal last
    let left := (quadrilateralOrder forward first).forward
    let right := (quadrilateralOrder forward last).forward
    left a.castSucc = right (Corner.nextPosition b).castSucc ∧
      left (Corner.nextPosition a).castSucc = right b.castSucc ∧
      left (Corner.previousPosition a).castSucc = right 3) forward first last distinct

end Purelib.Geometry.Surfaces.Implicit.EdgeRoot
