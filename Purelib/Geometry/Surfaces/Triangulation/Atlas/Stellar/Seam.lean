module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Boundary
public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Incidence
import Purelib.Geometry.Plane.Point.Segment
import Purelib.Geometry.Triangles.Containment.Decision
import Purelib.Data.Fin.Cases
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Link
import Purelib.Tactic.Ring

/-! # Compatible midpoint subdivision of chart seams -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar

open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_congr sumFin_bijection)
open Purelib.Data.Rat
open Purelib.Geometry.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Integration.Partition renaming Interval → AxisCell
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.Crossing (side)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

/-- The positive determinant is unchanged by a cyclic reading of the triangle. -/
private theorem Triangle.cyclicPositive (triangle : Triangle) (position : Fin 3) :
    0 < Determinant.positionDeterminant
      (Vector.displacement (triangle.vertex position) (triangle.vertex (Corner.nextPosition position)))
      (Vector.displacement (triangle.vertex position) (triangle.vertex (Corner.previousPosition position))) := by
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact triangle.positive
  · convert triangle.positive using 1
    change Determinant.positionDeterminant (Vector.displacement triangle.second triangle.third)
      (Vector.displacement triangle.second triangle.first) = _
    unfold Determinant.positionDeterminant Vector.displacement
    ring1
  · convert triangle.positive using 1
    change Determinant.positionDeterminant (Vector.displacement triangle.third triangle.first)
      (Vector.displacement triangle.third triangle.second) = _
    unfold Determinant.positionDeterminant Vector.displacement
    ring1

/-- Read the exact midpoint in the original oriented edge coordinates. -/
private def Triangle.edgeMidpoint (triangle : Triangle) (position : Fin 3) :
    SegmentPoint (triangle.vertex position) (triangle.vertex (Corner.nextPosition position)) :=
  .ofFraction _ _ (1 / 2) (by decide +kernel) (by decide +kernel)

/-- The two positive child triangles retain the original edge midpoint and opposite vertex. -/
private def Triangle.halfTriangle (triangle : Triangle) (position : Fin 3) (half : Fin 2) : Triangle :=
  let middle := triangle.edgeMidpoint position
  let opposite := triangle.vertex (Corner.previousPosition position)
  let positive := middle.oriented opposite (triangle.cyclicPositive position)
  if half.val = 0 then
    ⟨triangle.vertex position, middle.point, opposite, positive.1⟩
  else
    ⟨middle.point, triangle.vertex (Corner.nextPosition position), opposite, positive.2⟩

/-- The cyclic view of a closed member retains the original point. -/
private theorem Triangle.cyclicContains (triangle : Triangle) {point : Point Rational}
    (inside : triangle.Contains point) (position : Fin 3) :
    LiesOnTriangle point (triangle.vertex position) (triangle.vertex (Corner.nextPosition position))
      (triangle.vertex (Corner.previousPosition position)) := by
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact inside
  · exact inside.rotate
  · exact inside.rotate.rotate

/-- The actual midpoint children lie in the original closed parameter triangle. -/
private theorem Triangle.half_contains (triangle : Triangle) (position : Fin 3) (half : Fin 2)
    {point : Point Rational} (inside : (triangle.halfTriangle position half).Contains point) :
    triangle.Contains point := by
  have middle : triangle.Contains (triangle.edgeMidpoint position).point :=
    triangle.edge_contains position (1 / 2) (by decide +kernel) (by decide +kernel)
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · exact inside.trans (triangle.vertex_contains position) middle
      (triangle.vertex_contains (Corner.previousPosition position))
  · exact inside.trans middle (triangle.vertex_contains (Corner.nextPosition position))
      (triangle.vertex_contains (Corner.previousPosition position))

/-- A strict member of a midpoint child retains strict coordinates in the cyclic parent. -/
private def Triangle.halfInterior (triangle : Triangle) (position : Fin 3) (half : Fin 2)
    (child : InteriorPoint (triangle.halfTriangle position half).first (triangle.halfTriangle position half).second
      (triangle.halfTriangle position half).third) :
    { saved : (triangle.edgeMidpoint position).ChildInterior
        (triangle.vertex (Corner.previousPosition position)) half // saved.point = child.point } := by
  by_cases first : half = 0
  · subst half
    exact ⟨child, rfl⟩
  · have last : half = 1 := ((by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half).resolve_left first
    subst half
    exact ⟨child, rfl⟩

/-- Strict child membership gives strict parent membership in the original orientation. -/
private theorem Triangle.half_strict (triangle : Triangle) (position : Fin 3) (half : Fin 2)
    {point : Point Rational} (inside : (triangle.halfTriangle position half).StrictContains point) :
    triangle.StrictContains point := by
  obtain ⟨child, readback⟩ := inside
  let retained := triangle.halfInterior position half child
  obtain ⟨parent, same⟩ := (triangle.edgeMidpoint position).strict_child_contains _ half retained.val
  have parent_eq := same.trans (retained.property.trans readback)
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · exact ⟨parent, parent_eq⟩
  · exact ⟨parent.rotate.rotate, parent_eq⟩
  · exact ⟨parent.rotate, parent_eq⟩

/-- A point strictly inside two midpoint children identifies the same half. -/
private theorem Triangle.half_unique (triangle : Triangle) (position : Fin 3) (first last : Fin 2)
    {point : Point Rational} (left : (triangle.halfTriangle position first).StrictContains point)
    (right : (triangle.halfTriangle position last).StrictContains point) : first = last := by
  obtain ⟨left, left_eq⟩ := left
  obtain ⟨right, right_eq⟩ := right
  let firstSaved := triangle.halfInterior position first left
  let lastSaved := triangle.halfInterior position last right
  exact (triangle.edgeMidpoint position).strict_children_unique _ first last
    firstSaved.val lastSaved.val (triangle.cyclicPositive position).ne'
    ((firstSaved.property.trans left_eq).trans (lastSaved.property.trans right_eq).symm)

/-- Locate the original point using its actual cyclic coordinates and the segment selector. -/
private def Triangle.locateHalf (triangle : Triangle) (position : Fin 3)
    (point : Point Rational) (inside : triangle.Contains point) :
    { half : Fin 2 // (triangle.halfTriangle position half).Contains point } := by
  let first := triangle.vertex position
  let second := triangle.vertex (Corner.nextPosition position)
  let third := triangle.vertex (Corner.previousPosition position)
  have nonzero : side third first second ≠ 0 := (triangle.cyclicPositive position).ne'
  have valid := LiesOnTriangle.candidate_valid point first second third nonzero
    (triangle.cyclicContains inside position)
  dsimp only at valid
  let located := (triangle.edgeMidpoint position).locate third point
    (side point second third / side third first second)
    (side point third first / side third first second)
    (side point first second / side third first second)
    valid.1 valid.2.1 valid.2.2.1 valid.2.2.2.1 valid.2.2.2.2
  refine ⟨located.val, ?_⟩
  have childInside := located.property
  generalize located.val = half at childInside ⊢
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl <;> exact childInside

/-- Read the original time corresponding to a unit-time reading on either midpoint half. -/
private def halfTime (half : Fin 2) (time : Rational) : Rational :=
  (if half.val = 0 then time else 1 + time) * (1 / 2)

/-- The unit-time parameter of a midpoint half stays in its original edge. -/
private theorem halfTime_bounds (half : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ halfTime half time ∧ halfTime half time ≤ 1 := by
  let scale : Rational := 1 / 2
  have positive : 0 ≤ scale := by decide +kernel
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · change 0 ≤ time * scale ∧ time * scale ≤ 1
    exact ⟨Arithmetic.mul_nonneg_direct lower positive,
      (Arithmetic.mul_le_mul_of_nonneg_right_direct upper positive).trans (by decide +kernel)⟩
  · change 0 ≤ (1 + time) * scale ∧ (1 + time) * scale ≤ 1
    have sumLower : 0 ≤ (1 : Rational) + time := by
      calc
        0 = (0 : Rational) + 0 := by decide +kernel
        _ ≤ _ := Arithmetic.add_le_add_direct (by decide +kernel) lower
    exact ⟨Arithmetic.mul_nonneg_direct sumLower positive,
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (Arithmetic.add_le_add_direct
        (Basic.le_refl 1) upper) positive).trans (by decide +kernel)⟩

/-- The old seam reversal swaps its two midpoint halves and reverses the local time. -/
private theorem halfTime_reverse (half : Fin 2) (time : Rational) :
    1 - halfTime half time = halfTime (if half.val = 0 then 1 else 0) (1 - time) := by
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · change 1 - time * (1 / 2) = (1 + (1 - time)) * (1 / 2)
    calc
      _ = 2 * (1 / 2 : Rational) - time * (1 / 2) := by
        rw [show (2 : Rational) * (1 / 2) = 1 by decide +kernel]
      _ = _ := by ring1
  · change 1 - (1 + time) * (1 / 2) = (1 - time) * (1 / 2)
    calc
      _ = 2 * (1 / 2 : Rational) - (1 + time) * (1 / 2) := by
        rw [show (2 : Rational) * (1 / 2) = 1 by decide +kernel]
      _ = _ := by ring1

/-- The outgoing edge of each half reads the same original edge at its inherited time. -/
private theorem Triangle.half_edge (triangle : Triangle) (position : Fin 3) (half : Fin 2) (time : Rational) :
    (triangle.halfTriangle position half).edge 0 time = triangle.edge position (halfTime half time) := by
  let first := triangle.vertex position
  let last := triangle.vertex (Corner.nextPosition position)
  let middle := Affine.affineCombination (1 - (1 / 2 : Rational)) first (1 / 2) last
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · change Affine.affineCombination (1 - time) first time middle =
      Affine.affineCombination (1 - time * (1 / 2)) first (time * (1 / 2)) last
    apply Point.ext <;> dsimp only [middle, Affine.affineCombination] <;> ring1
  · change Affine.affineCombination (1 - time) middle time last =
      Affine.affineCombination (1 - (1 + time) * (1 / 2)) first ((1 + time) * (1 / 2)) last
    have scalar (a b : Rational) :
        (1 - time) * ((1 - (1 / 2 : Rational)) * a + (1 / 2) * b) + time * b =
          (1 - (1 + time) * (1 / 2)) * a + (1 + time) * (1 / 2) * b := by
      calc
        _ = (1 - (1 + time) * (1 / 2)) * a + (1 + time) * (1 / 2) * b +
            time * (2 * (1 / 2) - 1) * (a - b) := by ring1
        _ = _ := by
          rw [show (2 : Rational) * (1 / 2) = 1 by decide +kernel]
          ring1
    apply Point.ext
    · exact scalar first.x last.x
    · exact scalar first.y last.y

/-- The second child's next edge is the same original edge leaving the far endpoint. -/
private theorem Triangle.half_next (triangle : Triangle) (position : Fin 3) (time : Rational) :
    (triangle.halfTriangle position 1).edge 1 time = triangle.edge (Corner.nextPosition position) time := by
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> rfl

/-- The first child's last edge is the same original edge leaving the opposite vertex. -/
private theorem Triangle.half_previous (triangle : Triangle) (position : Fin 3) (time : Rational) :
    (triangle.halfTriangle position 0).edge 2 time = triangle.edge (Corner.previousPosition position) time := by
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> rfl

/-- The new radial edge lies in one original chart with exact opposite local clocks. -/
private theorem Triangle.half_radial (triangle : Triangle) (position : Fin 3) (time : Rational) :
    (triangle.halfTriangle position 0).edge 1 time = (triangle.halfTriangle position 1).edge 2 (1 - time) := by
  let middle := (triangle.edgeMidpoint position).point
  let opposite := triangle.vertex (Corner.previousPosition position)
  change Affine.affineCombination (1 - time) middle time opposite =
    Affine.affineCombination (1 - (1 - time)) opposite (1 - time) middle
  apply Point.ext <;> dsimp only [Affine.affineCombination] <;> ring1

/-- Each retained half scales the original oriented parameter velocity by one half. -/
private theorem Triangle.half_velocity (triangle : Triangle) (position : Fin 3) (half : Fin 2) :
    (triangle.halfTriangle position half).edgeVelocity 0 =
      ⟨(1 / 2) * (triangle.edgeVelocity position).x, (1 / 2) * (triangle.edgeVelocity position).y⟩ := by
  let first := triangle.vertex position
  let last := triangle.vertex (Corner.nextPosition position)
  let middle := triangle.edgeMidpoint position
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
  · exact middle.first_displacement
  · change Vector.displacement middle.point last =
      ⟨(1 / 2) * (Vector.displacement first last).x, (1 / 2) * (Vector.displacement first last).y⟩
    rw [middle.point_eq]
    have half_eq : (1 - middle.fraction : Rational) = 1 / 2 := by
      change (1 - 1 / 2 : Rational) = 1 / 2
      decide +kernel
    apply Point.ext
    · change last.x - ((1 - middle.fraction) * first.x + middle.fraction * last.x) =
        (1 / 2) * (last.x - first.x)
      rw [show middle.fraction = 1 / 2 from rfl, show (1 - 1 / 2 : Rational) = 1 / 2 from half_eq]
      have scalar : (1 : Rational) = 2 * (1 / 2) := by decide +kernel
      calc
        _ = (2 * (1 / 2)) * last.x - ((1 / 2) * first.x + (1 / 2) * last.x) := by
          rw [← scalar, Fraction.Field.one_mul]
        _ = _ := by ring1
    · change last.y - ((1 - middle.fraction) * first.y + middle.fraction * last.y) =
        (1 / 2) * (last.y - first.y)
      rw [show middle.fraction = 1 / 2 from rfl, show (1 - 1 / 2 : Rational) = 1 / 2 from half_eq]
      have scalar : (1 : Rational) = 2 * (1 / 2) := by decide +kernel
      calc
        _ = (2 * (1 / 2)) * last.y - ((1 / 2) * first.y + (1 / 2) * last.y) := by
          rw [← scalar, Fraction.Field.one_mul]
        _ = _ := by ring1

/-- The actual half retains the old form at its inherited coordinate and clock scale. -/
private theorem Triangle.half_edgeCoefficient (triangle : Triangle) (position : Fin 3) (half : Fin 2)
    (forms : VectorData (RationalFunction 2) 2) (time : Rational) :
    (triangle.halfTriangle position half).edgeCoefficient forms 0 time =
      (1 / 2) * triangle.edgeCoefficient forms position (halfTime half time) := by
  unfold Triangle.edgeCoefficient
  rw [triangle.half_edge, triangle.half_velocity]
  dsimp only [RationalForm.value]
  ring1

/-- The two new within-chart occurrences have opposite form coefficients at opposite times. -/
private theorem Triangle.half_radialCoefficient (triangle : Triangle) (position : Fin 3)
    (forms : VectorData (RationalFunction 2) 2) (time : Rational) :
    (triangle.halfTriangle position 0).edgeCoefficient forms 1 time =
      -(triangle.halfTriangle position 1).edgeCoefficient forms 2 (1 - time) := by
  unfold Triangle.edgeCoefficient
  rw [triangle.half_radial]
  dsimp only [RationalForm.value]
  let middle := (triangle.edgeMidpoint position).point
  let opposite := triangle.vertex (Corner.previousPosition position)
  change (opposite.x - middle.x) * _ + (opposite.y - middle.y) * _ =
    -((middle.x - opposite.x) * _ + (middle.y - opposite.y) * _)
  ring1

/-- A split of a vanishing edge preserves the signed finite boundary observation of its actual parent. -/
private theorem Triangle.half_boundaryReading (triangle : Triangle) (position : Fin 3)
    (forms : VectorData (RationalFunction 2) 2) (clock : List AxisCell)
    (vanishes : ∀ time, triangle.edgeCoefficient forms position time = 0) :
    (triangle.halfTriangle position 0).boundaryReading forms clock +
      (triangle.halfTriangle position 1).boundaryReading forms clock =
        triangle.boundaryReading forms clock := by
  have halfZero (half : Fin 2) :
      Triangle.edgeReading clock ((triangle.halfTriangle position half).edgeCoefficient forms 0) = 0 :=
    (Triangle.edgeReading_congr clock (last := fun _ => 0) (fun time => by
      rw [triangle.half_edgeCoefficient, vanishes, Fraction.Field.mul_zero_direct])).trans
      (Triangle.edgeReading_zero clock)
  have radial := Triangle.edgeReading_reverse clock (triangle.half_radialCoefficient position forms)
  have next : (triangle.halfTriangle position 1).edgeCoefficient forms 1 =
      triangle.edgeCoefficient forms (Corner.nextPosition position) := by
    rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> rfl
  have previous : (triangle.halfTriangle position 0).edgeCoefficient forms 2 =
      triangle.edgeCoefficient forms (Corner.previousPosition position) := by
    rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl <;> rfl
  have seamZero : Triangle.edgeReading clock (triangle.edgeCoefficient forms position) = 0 :=
    (Triangle.edgeReading_congr clock (last := fun _ => 0) vanishes).trans (Triangle.edgeReading_zero clock)
  rw [Triangle.boundaryReading_eq, Triangle.boundaryReading_eq, Triangle.boundaryReading_eq]
  rw [halfZero 0, halfZero 1, radial, next, previous]
  rcases Purelib.Data.Fin.Cases.three position with rfl | rfl | rfl
  · rw [seamZero, show Corner.nextPosition 0 = 1 by decide +kernel,
      show Corner.previousPosition 0 = 2 by decide +kernel]
    ring1
  · rw [seamZero, show Corner.nextPosition 1 = 2 by decide +kernel,
      show Corner.previousPosition 1 = 0 by decide +kernel]
    ring1
  · rw [seamZero, show Corner.nextPosition 2 = 0 by decide +kernel,
      show Corner.previousPosition 2 = 1 by decide +kernel]
    ring1

namespace Mesh

open EdgeSplit.Interior

variable {rootVertices rootFaces vertices oldFaces : Nat} {Ambient : Type u}
  {Observation : Fin rootFaces → Type v} {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient Observation}
  (mesh : Mesh original charts vertices (oldFaces + 1))
  (selected : Fin mesh.owner.internalEdges.length)

/-- Read either actual oriented occurrence of the selected original internal edge. -/
private abbrev seamCorner (parent : Bool) : Corner mesh.owner :=
  mesh.surface.incidence.corner (.interior selected parent)

/-- Read either parent with its unchanged coordinate frame and selected cyclic edge. -/
private def seamChild (parent : Bool) (half : Fin 2) : Triangle :=
  let corner := seamCorner mesh selected parent
  (mesh.triangles corner.face).halfTriangle corner.position half

/-- Route every new child by its checked topology index and keep each untouched triangle. -/
private def seamTriangles (cell : Fin (oldFaces + 3)) : Triangle :=
  if first : cell.val < 2 then seamChild mesh selected false ⟨cell.val, first⟩
  else if child : cell.val < 4 then
    seamChild mesh selected true ⟨cell.val - 2, by omega0⟩
  else mesh.triangles (originalFace mesh.surface.incidence selected cell)

/-- Each actual child reads the selected original parent, orientation and half. -/
private theorem seamTriangles_child (parent : Bool) (half : Fin 2) :
    seamTriangles mesh selected (childFace mesh.surface.incidence selected (childPosition parent half)) =
      seamChild mesh selected parent half := by
  cases parent <;>
    rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl <;> rfl

/-- Every untouched triangle is reused literally. -/
private theorem seamTriangles_original (cell : Fin (oldFaces + 3)) (unchanged : ¬ cell.val < 4) :
    seamTriangles mesh selected cell = mesh.triangles (originalFace mesh.surface.incidence selected cell) := by
  have notFirst : ¬ cell.val < 2 := by omega0
  rw [seamTriangles, dite_eq_right notFirst, dite_eq_right unchanged]

/-- Every output index is an actual child of one incident chart or an untouched face. -/
private theorem seamFace_cases (cell : Fin (oldFaces + 3)) :
    (∃ parent : Bool, ∃ half : Fin 2,
      cell = childFace mesh.surface.incidence selected (childPosition parent half)) ∨ ¬ cell.val < 4 := by
  by_cases first : cell.val < 2
  · exact .inl ⟨false, ⟨cell.val, first⟩, Fin.ext rfl⟩
  · by_cases child : cell.val < 4
    · refine .inl ⟨true, ⟨cell.val - 2, by omega0⟩, Fin.ext ?_⟩
      change cell.val = (cell.val - 2) + 2
      omega0
    · exact .inr child

/-- A closed output cell is contained in its actual original parent triangle. -/
private theorem seam_contained (cell : Fin (oldFaces + 3)) (point : Point Rational)
    (inside : (seamTriangles mesh selected cell).Contains point) :
    (mesh.triangles (parentFace mesh.surface.incidence selected cell)).Contains point := by
  rcases seamFace_cases mesh selected cell with ⟨parent, half, rfl⟩ | old
  · rw [seamTriangles_child] at inside
    rw [parentFace_child]
    exact Triangle.half_contains _ _ half inside
  · rw [seamTriangles_original mesh selected cell old] at inside
    rwa [parentFace_original _ _ _ old]

/-- A strict output member is strict in its actual original parent triangle. -/
private theorem seam_strict (cell : Fin (oldFaces + 3)) (point : Point Rational)
    (inside : (seamTriangles mesh selected cell).StrictContains point) :
    (mesh.triangles (parentFace mesh.surface.incidence selected cell)).StrictContains point := by
  rcases seamFace_cases mesh selected cell with ⟨parent, half, rfl⟩ | old
  · rw [seamTriangles_child] at inside
    rw [parentFace_child]
    exact Triangle.half_strict _ _ half inside
  · rw [seamTriangles_original mesh selected cell old] at inside
    rwa [parentFace_original _ _ _ old]

/-- The two incident source faces retain distinct actual parent indices. -/
private theorem seamCorner_parent_injective (first last : Bool)
    (same : (seamCorner mesh selected first).face = (seamCorner mesh selected last).face) : first = last := by
  cases first <;> cases last
  · rfl
  · exact False.elim (original_faces_ne mesh.surface.incidence selected same.symm)
  · exact False.elim (original_faces_ne mesh.surface.incidence selected same)
  · rfl

/-- An untouched target cell has neither of the two selected original parents. -/
private theorem seam_original_ne_parent (cell : Fin (oldFaces + 3)) (old : ¬ cell.val < 4) (parent : Bool) :
    parentFace mesh.surface.incidence selected cell ≠ (seamCorner mesh selected parent).face := by
  rw [parentFace_original _ _ _ old]
  cases parent
  · exact originalFace_ne_first mesh.surface.incidence selected cell old
  · exact originalFace_ne_second mesh.surface.incidence selected cell old

/-- Distinct output cells in one original chart have disjoint strict interiors. -/
private theorem seam_unique (first last : Fin (oldFaces + 3)) (point : Point Rational)
    (same : mesh.source (parentFace mesh.surface.incidence selected first) =
      mesh.source (parentFace mesh.surface.incidence selected last))
    (left : (seamTriangles mesh selected first).StrictContains point)
    (right : (seamTriangles mesh selected last).StrictContains point) : first = last := by
  have parentEq := mesh.strict_unique _ _ point same
    (seam_strict mesh selected first point left) (seam_strict mesh selected last point right)
  rcases seamFace_cases mesh selected first with ⟨p, i, rfl⟩ | oldFirst
  · rcases seamFace_cases mesh selected last with ⟨q, j, rfl⟩ | oldLast
    · rw [parentFace_child, parentFace_child] at parentEq
      have parent := seamCorner_parent_injective mesh selected p q parentEq
      subst q
      rw [seamTriangles_child] at left right
      have half := Triangle.half_unique _ _ i j left right
      subst j
      rfl
    · rw [parentFace_child] at parentEq
      exact False.elim (seam_original_ne_parent mesh selected last oldLast p parentEq.symm)
  · rcases seamFace_cases mesh selected last with ⟨q, j, rfl⟩ | oldLast
    · rw [parentFace_child] at parentEq
      exact False.elim (seam_original_ne_parent mesh selected first oldFirst q parentEq)
    · rw [parentFace_original _ _ _ oldFirst, parentFace_original _ _ _ oldLast] at parentEq
      exact (oldFace_originalFace mesh.surface.incidence selected first oldFirst).symm.trans
        ((congrArg (oldFace mesh.surface.incidence selected) parentEq).trans
          (oldFace_originalFace mesh.surface.incidence selected last oldLast))

/-- Locate the actual child of one selected parent using its original parameter. -/
private def seamLocateChild (face : Fin rootFaces) (point : Point Rational) (parent : Bool)
    (source : mesh.source (seamCorner mesh selected parent).face = face)
    (inside : (mesh.triangles (seamCorner mesh selected parent).face).Contains point) :
    { cell : Fin (oldFaces + 3) // mesh.source (parentFace mesh.surface.incidence selected cell) = face ∧
      (seamTriangles mesh selected cell).Contains point } := by
  let corner := seamCorner mesh selected parent
  let found := (mesh.triangles corner.face).locateHalf corner.position point inside
  refine ⟨childFace mesh.surface.incidence selected (childPosition parent found.val), ?_, ?_⟩
  · rw [parentFace_child]
    exact source
  · rw [seamTriangles_child]
    exact found.property

/-- Locate each original point in its actual selected child or its unchanged original face. -/
private def seamLocate (face : Fin rootFaces) (point : Point Rational)
    (inside : (charts.triangles face).Contains point) :
    { cell : Fin (oldFaces + 3) // mesh.source (parentFace mesh.surface.incidence selected cell) = face ∧
      (seamTriangles mesh selected cell).Contains point } := by
  let saved := mesh.locate face point inside
  if first : saved.val = (seamCorner mesh selected false).face then
    exact seamLocateChild mesh selected face point false (first ▸ saved.property.1) (first ▸ saved.property.2)
  else if second : saved.val = (seamCorner mesh selected true).face then
    exact seamLocateChild mesh selected face point true (second ▸ saved.property.1) (second ▸ saved.property.2)
  else
    let checked := mesh.surface.incidence
    refine ⟨oldFace checked selected saved.val, ?_, ?_⟩
    · rw [parentFace_oldFace checked selected saved.val first second]
      exact saved.property.1
    · rw [seamTriangles_original mesh selected _ (oldFace_not_child checked selected saved.val first second),
        originalFace_oldFace checked selected saved.val]
      exact saved.property.2

/-- The new half and radial occurrences reverse local unit time. Untouched occurrences keep their old clock. -/
private def seamClock (corner : Corner (ofEdge mesh.surface.incidence selected)) (time : Rational) : Rational :=
  let checked := mesh.surface.incidence
  match slotOfCorner checked selected corner with
  | .boundary index => mesh.clock (checked.corner (.boundary (originalBoundary checked selected index))) time
  | .interior index reversed =>
    if retained : 4 ≤ index.val then
      mesh.clock (checked.corner (.interior (originalInternal checked selected index retained) reversed)) time
    else 1 - time

/-- An untouched outgoing occurrence uses its original full clock. -/
private theorem seamClock_old (source : Corner mesh.owner)
    (different : ∀ parent, source ≠ seamCorner mesh selected parent) (time : Rational) :
    seamClock mesh selected (edgeCorner mesh.surface.incidence selected source) time = mesh.clock source time := by
  let checked := mesh.surface.incidence
  have original := checked.corner_slot source
  unfold seamClock
  dsimp only
  rw [slotOfCorner_edgeCorner]
  cases slot : checked.slot source with
  | boundary index =>
    rw [slot] at original
    dsimp only [oldSlot]
    rw [originalBoundary_oldBoundary, original]
  | interior index reversed =>
    rw [slot] at original
    have untouched : index ≠ selected := fun same => different reversed (by rw [← same]; exact original.symm)
    rw [oldSlot_internal checked selected index untouched reversed]
    have retained : 4 ≤ (oldInternalIndex checked selected index untouched).val := Nat.le_add_right _ _
    dsimp only
    rw [dite_eq_left retained, originalInternal_oldInternal, original]

/-- Both radial orientations use the exact opposite normalized time. -/
private theorem seamClock_radial (parent reversed : Bool) (time : Rational) :
    seamClock mesh selected (radialCorner mesh.surface.incidence selected parent reversed) time = 1 - time := by
  unfold seamClock
  dsimp only
  rw [slotOfCorner_radialCorner]
  cases parent <;> rfl

/-- Both selected midpoint halves use the exact opposite normalized time. -/
private theorem seamClock_half (half : Fin 2) (reversed : Bool) (time : Rational) :
    seamClock mesh selected (halfCorner mesh.surface.incidence selected half reversed) time = 1 - time := by
  unfold seamClock
  dsimp only
  rw [slotOfCorner_half]
  rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl <;> rfl

/-- Every corner retains an unchanged old edge or one of the actual new pairs. -/
private theorem seamCorner_cases (corner : Corner (ofEdge mesh.surface.incidence selected)) :
    (∃ source : Corner mesh.owner, (∀ parent, source ≠ seamCorner mesh selected parent) ∧
      corner = edgeCorner mesh.surface.incidence selected source) ∨
    (∃ parent reversed : Bool, corner = radialCorner mesh.surface.incidence selected parent reversed) ∨
    (∃ half : Fin 2, ∃ reversed : Bool, corner = halfCorner mesh.surface.incidence selected half reversed) := by
  rcases EdgeSplit.Interior.corner_cases mesh.surface.incidence selected corner with
    ⟨source, same⟩ | radial | half
  · by_cases first : source = seamCorner mesh selected false
    · rw [first, ← halfCorner_selected mesh.surface.incidence selected false] at same
      exact .inr (.inr ⟨0, false, same⟩)
    · by_cases last : source = seamCorner mesh selected true
      · rw [last, ← halfCorner_selected mesh.surface.incidence selected true] at same
        exact .inr (.inr ⟨1, true, same⟩)
      · refine .inl ⟨source, ?_, same⟩
        intro parent
        cases parent
        · exact first
        · exact last
  · exact .inr (.inl radial)
  · exact .inr (.inr half)

/-- Reversing unit time stays in the unit interval. -/
private theorem reversedTime_bounds (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
  ⟨Arithmetic.sub_nonneg_direct upper, Arithmetic.le_of_sub_nonneg_direct
    ((show (1 : Rational) - (1 - time) = time by ring1).symm ▸ lower)⟩

/-- Every output clock stays in the unit interval on its actual paired edge. -/
private theorem seamClock_bounds (first last : Corner (ofEdge mesh.surface.incidence selected))
    (paired : (incidence mesh.surface.incidence selected).mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 ≤ seamClock mesh selected first time ∧ seamClock mesh selected first time ≤ 1 := by
  rcases seamCorner_cases mesh selected first with ⟨source, different, rfl⟩ | ⟨p, r, rfl⟩ | ⟨h, r, rfl⟩
  · rw [seamClock_old mesh selected source different]
    rw [mate_edgeCorner_of_ne _ _ _ different] at paired
    cases mate : mesh.surface.incidence.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other => exact mesh.clock_bounds source other mate time lower upper
  · rw [seamClock_radial]
    exact reversedTime_bounds time lower upper
  · rw [seamClock_half]
    exact reversedTime_bounds time lower upper

/-- The inherited and newly normalized clocks exchange their actual paired endpoints. -/
private theorem seamClock_endpoints (first last : Corner (ofEdge mesh.surface.incidence selected))
    (paired : (incidence mesh.surface.incidence selected).mate first = some last) :
    seamClock mesh selected first 0 = 1 ∧ seamClock mesh selected first 1 = 0 := by
  rcases seamCorner_cases mesh selected first with ⟨source, different, rfl⟩ | ⟨p, r, rfl⟩ | ⟨h, r, rfl⟩
  · rw [seamClock_old mesh selected source different, seamClock_old mesh selected source different]
    rw [mate_edgeCorner_of_ne _ _ _ different] at paired
    cases mate : mesh.surface.incidence.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other => exact mesh.clock_endpoints source other mate
  · rw [seamClock_radial, seamClock_radial]
    decide +kernel
  · rw [seamClock_half, seamClock_half]
    decide +kernel

/-- An untouched side in one selected parent has its original chart and outgoing edge. -/
private theorem seamEdge_parent (parent : Bool) (source : Corner mesh.owner)
    (same : source.face = (seamCorner mesh selected parent).face)
    (different : source ≠ seamCorner mesh selected parent) (time : Rational) :
    let next := edgeCorner mesh.surface.incidence selected source
    parentFace mesh.surface.incidence selected next.face = source.face ∧
      (seamTriangles mesh selected next.face).edge next.position time =
        (mesh.triangles source.face).edge source.position time := by
  dsimp only
  let corner := seamCorner mesh selected parent
  have positions : ∀ i j : Fin 3, i = j ∨ i = Corner.nextPosition j ∨ i = Corner.previousPosition j := by decide +kernel
  rcases positions source.position corner.position with initial | last | opposite
  · exact False.elim (different (Corner.ext same initial))
  · have sourceEq : source = corner.next := Corner.ext same last
    rw [sourceEq, edgeCorner_next, parentFace_child, seamTriangles_child]
    exact ⟨rfl, Triangle.half_next _ _ time⟩
  · have sourceEq : source = corner.previous := Corner.ext same opposite
    rw [sourceEq, edgeCorner_previous, parentFace_child, seamTriangles_child]
    exact ⟨rfl, Triangle.half_previous _ _ time⟩

/-- The untouched edge keeps the exact original chart index and physical parametrization. -/
private theorem seamEdge_old (source : Corner mesh.owner)
    (different : ∀ parent, source ≠ seamCorner mesh selected parent) (time : Rational) :
    let next := edgeCorner mesh.surface.incidence selected source
    parentFace mesh.surface.incidence selected next.face = source.face ∧
      (seamTriangles mesh selected next.face).edge next.position time =
        (mesh.triangles source.face).edge source.position time := by
  by_cases first : source.face = (seamCorner mesh selected false).face
  · exact seamEdge_parent mesh selected false source first (different false) time
  · by_cases last : source.face = (seamCorner mesh selected true).face
    · exact seamEdge_parent mesh selected true source last (different true) time
    · dsimp only
      let checked := mesh.surface.incidence
      rw [edgeCorner_unchanged checked selected source first last]
      change parentFace checked selected (oldFace checked selected source.face) = source.face ∧
        (seamTriangles mesh selected (oldFace checked selected source.face)).edge source.position time =
          (mesh.triangles source.face).edge source.position time
      rw [parentFace_oldFace checked selected source.face first last,
        seamTriangles_original mesh selected _ (oldFace_not_child checked selected source.face first last),
        originalFace_oldFace checked selected source.face]
      exact ⟨rfl, rfl⟩

/-- Both new radial orientations stay on the same original parent and have the same point at opposite times. -/
private theorem seamEdge_radial (parent reversed : Bool) (time : Rational) :
    let first := radialCorner mesh.surface.incidence selected parent reversed
    let last := radialCorner mesh.surface.incidence selected parent (!reversed)
    parentFace mesh.surface.incidence selected first.face = parentFace mesh.surface.incidence selected last.face ∧
      (seamTriangles mesh selected first.face).edge first.position time =
        (seamTriangles mesh selected last.face).edge last.position (1 - time) := by
  cases reversed <;> dsimp only [radialCorner, Bool.not]
  · rw [ite_eq_right (by decide +kernel : (false : Bool) ≠ true), ite_eq_left (rfl : true = true)]
    rw [parentFace_child, parentFace_child, seamTriangles_child, seamTriangles_child]
    exact ⟨rfl, Triangle.half_radial _ _ time⟩
  · rw [ite_eq_right (by decide +kernel : (false : Bool) ≠ true), ite_eq_left (rfl : true = true)]
    rw [parentFace_child, parentFace_child, seamTriangles_child, seamTriangles_child]
    have same := (Triangle.half_radial (mesh.triangles (seamCorner mesh selected parent).face)
      (seamCorner mesh selected parent).position (1 - time)).symm
    rw [show (1 : Rational) - (1 - time) = time by ring1] at same
    exact ⟨rfl, same⟩

/-- A half's local index reverses on the opposite original orientation of the same edge. -/
private def localHalf (half : Fin 2) (reversed : Bool) : Fin 2 :=
  if reversed then (if half.val = 0 then 1 else 0) else half

/-- Both orientations of one actual new half inherit opposite times on the original edge. -/
private theorem localHalf_reverse (half : Fin 2) (reversed : Bool) (time : Rational) :
    1 - halfTime (localHalf half reversed) time = halfTime (localHalf half (!reversed)) (1 - time) := by
  cases reversed
  · exact halfTime_reverse half time
  · rcases (by decide +kernel : ∀ half : Fin 2, half = 0 ∨ half = 1) half with rfl | rfl
    · exact halfTime_reverse 1 time
    · exact halfTime_reverse 0 time

/-- Each actual half occurrence stays in its own original chart at the inherited subdivision time. -/
private theorem seamEdge_half (half : Fin 2) (reversed : Bool) (time : Rational) :
    let next := halfCorner mesh.surface.incidence selected half reversed
    let source := seamCorner mesh selected reversed
    parentFace mesh.surface.incidence selected next.face = source.face ∧
      (seamTriangles mesh selected next.face).edge next.position time =
        (mesh.triangles source.face).edge source.position (halfTime (localHalf half reversed) time) := by
  cases reversed <;> dsimp only [halfCorner]
  · rw [ite_eq_right (by decide +kernel : (false : Bool) ≠ true)]
    rw [parentFace_child, seamTriangles_child]
    exact ⟨rfl, Triangle.half_edge _ _ half time⟩
  · rw [ite_eq_left (rfl : true = true)]
    rw [parentFace_child, seamTriangles_child]
    exact ⟨rfl, Triangle.half_edge _ _ (localHalf half true) time⟩

/-- The new paired edges join the same physical points in the original retained charts. -/
private theorem seamClock_agrees
    (reversal : ∀ parent time, 0 ≤ time → time ≤ 1 →
      mesh.clock (seamCorner mesh selected parent) time = 1 - time)
    (first last : Corner (ofEdge mesh.surface.incidence selected))
    (paired : (incidence mesh.surface.incidence selected).mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    charts.position (mesh.source (parentFace mesh.surface.incidence selected first.face))
      ((seamTriangles mesh selected first.face).edge first.position time) =
    charts.position (mesh.source (parentFace mesh.surface.incidence selected last.face))
      ((seamTriangles mesh selected last.face).edge last.position (seamClock mesh selected first time)) := by
  let checked := mesh.surface.incidence
  rcases seamCorner_cases mesh selected first with ⟨source, different, rfl⟩ | ⟨p, r, rfl⟩ | ⟨h, r, rfl⟩
  · rw [mate_edgeCorner_of_ne _ _ _ different] at paired
    cases mate : checked.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other =>
      rw [mate] at paired
      have lastEq := (Option.some.inj paired).symm
      subst last
      have otherDifferent (parent : Bool) : other ≠ seamCorner mesh selected parent := by
        intro same
        have back := checked.mate_twice source other mate
        rw [same] at back
        exact different (!parent) (Option.some.inj
          (back.symm.trans (checked.mate_internal_corner selected parent)))
      rw [seamClock_old mesh selected source different]
      have firstEdge := seamEdge_old mesh selected source different time
      have lastEdge := seamEdge_old mesh selected other otherDifferent (mesh.clock source time)
      rw [firstEdge.1, firstEdge.2, lastEdge.1, lastEdge.2]
      exact mesh.clock_agrees source other mate time lower upper
  · rw [mate_radialCorner] at paired
    have lastEq := (Option.some.inj paired).symm
    subst last
    rw [seamClock_radial]
    have edge := seamEdge_radial mesh selected p r time
    rw [edge.1, edge.2]
  · rw [mate_halfCorner] at paired
    have lastEq := (Option.some.inj paired).symm
    subst last
    rw [seamClock_half]
    have firstEdge := seamEdge_half mesh selected h r time
    have lastEdge := seamEdge_half mesh selected h (!r) (1 - time)
    rw [firstEdge.1, firstEdge.2, lastEdge.1, lastEdge.2]
    let t := halfTime (localHalf h r) time
    have bounds := halfTime_bounds (localHalf h r) time lower upper
    have agrees := mesh.clock_agrees (seamCorner mesh selected r) (seamCorner mesh selected (!r))
      (checked.mate_internal_corner selected r) t bounds.1 bounds.2
    rw [reversal r t bounds.1 bounds.2, localHalf_reverse] at agrees
    exact agrees

/-- Split an actual paired internal edge at the common image of its two chart midpoints.

The supplied seam exchanges unit times by subtraction from one. The two
midpoint halves stay synchronized in their own original charts and both new
radial pairs lie in their respective parent charts. Untouched clocks are retained.
The existing interior edge subdivision constructs the checked manifold and
keeps the original topology, chart maps, observations and coverage.
-/
public def splitInteriorMidpoint
    (reversal : ∀ parent time, 0 ≤ time → time ≤ 1 →
      mesh.clock (mesh.surface.incidence.corner (.interior selected parent)) time = 1 - time) :
    Mesh original charts (vertices + 1) (oldFaces + 3) where
  owner := ofEdge mesh.surface.incidence selected
  gluing := EdgeSplit.Interior.gluing mesh.surface.incidence selected
  orders := EdgeSplit.Interior.orders mesh.surface.incidence mesh.orders selected
  surface := EdgeSplit.Interior.manifold mesh.surface selected
  subdivision := .splitInterior mesh.subdivision mesh.surface.incidence selected
  source := fun cell => mesh.source (parentFace mesh.surface.incidence selected cell)
  triangles := seamTriangles mesh selected
  clock := seamClock mesh selected
  clock_bounds := seamClock_bounds mesh selected
  clock_endpoints := seamClock_endpoints mesh selected
  clock_agrees := seamClock_agrees mesh selected reversal
  contained := fun cell point inside => mesh.contained _ point (seam_contained mesh selected cell point inside)
  strict_unique := seam_unique mesh selected
  locate := seamLocate mesh selected

variable (reversal : ∀ parent time, 0 ≤ time → time ≤ 1 →
  mesh.clock (mesh.surface.incidence.corner (.interior selected parent)) time = 1 - time)

/-- The chart split has the existing paired-edge subdivision as its triangulation. -/
public theorem splitInteriorMidpoint_owner :
    (mesh.splitInteriorMidpoint selected reversal).owner = ofEdge mesh.surface.incidence selected := by rfl

/-- Each of the two original parents contributes two cells retaining that parent's exact chart. -/
public theorem splitInteriorMidpoint_source (parent : Bool) (half : Fin 2) :
    (mesh.splitInteriorMidpoint selected reversal).source
      (childFace mesh.surface.incidence selected (childPosition parent half)) =
        mesh.source (mesh.surface.incidence.corner (.interior selected parent)).face :=
  congrArg mesh.source (parentFace_child mesh.surface.incidence selected parent half)

/-- Select the outgoing occurrence of a midpoint half in its chosen orientation. -/
public def midpointHalf (half : Fin 2) (reversed : Bool) :
    Corner (mesh.splitInteriorMidpoint selected reversal).owner :=
  halfCorner mesh.surface.incidence selected half reversed

/-- Select the actual internal edge belonging to a midpoint half of the split seam. -/
public def midpointHalfIndex (half : Fin 2) :
    Fin (mesh.splitInteriorMidpoint selected reversal).owner.internalEdges.length :=
  halfIndex mesh.surface.incidence selected half

/-- The retained half index selects its exact oriented chart occurrence. -/
public theorem midpointHalf_corner (half : Fin 2) (reversed : Bool) :
    (mesh.splitInteriorMidpoint selected reversal).surface.incidence.corner
      (.interior (mesh.midpointHalfIndex selected reversal half) reversed) =
      mesh.midpointHalf selected reversal half reversed :=
  incidence_half mesh.surface.incidence selected half reversed

/-- Each midpoint half pairs its two actual opposite chart occurrences. -/
public theorem midpointHalf_mate (half : Fin 2) (reversed : Bool) :
    (mesh.splitInteriorMidpoint selected reversal).surface.incidence.mate
      (mesh.midpointHalf selected reversal half reversed) =
        some (mesh.midpointHalf selected reversal half (!reversed)) :=
  mate_halfCorner mesh.surface.incidence selected half reversed

/-- Both oriented observations of a midpoint half use the exact reversed local parameter. -/
public theorem midpointHalf_clock (half : Fin 2) (reversed : Bool) (time : Rational) :
    (mesh.splitInteriorMidpoint selected reversal).clock
      (mesh.midpointHalf selected reversal half reversed) time = 1 - time :=
  seamClock_half mesh selected half reversed time

/-- A midpoint half retains the vanishing original chart form trace on its actual oriented edge. -/
public theorem midpointHalf_edgeCoefficient_zero
    (forms : Fin rootFaces → VectorData (RationalFunction 2) 2)
    (vanishes : ∀ parent time,
      let corner := mesh.surface.incidence.corner (.interior selected parent)
      (mesh.triangles corner.face).edgeCoefficient (forms (mesh.source corner.face)) corner.position time = 0)
    (half : Fin 2) (reversed : Bool) (time : Rational) :
    let after := mesh.splitInteriorMidpoint selected reversal
    let corner := mesh.midpointHalf selected reversal half reversed
    (after.triangles corner.face).edgeCoefficient (forms (after.source corner.face)) corner.position time = 0 := by
  let checked := mesh.surface.incidence
  let corner := halfCorner checked selected half reversed
  let child := childFace checked selected (childPosition reversed (localHalf half reversed))
  change (seamTriangles mesh selected corner.face).edgeCoefficient
    (forms (mesh.source (parentFace checked selected corner.face))) corner.position time = 0
  have faceEq : corner.face = child := by cases reversed <;> rfl
  have positionEq : corner.position = 0 := by cases reversed <;> rfl
  rw [faceEq, positionEq, seamTriangles_child, parentFace_child]
  dsimp only [seamChild]
  rw [Triangle.half_edgeCoefficient, vanishes, Fraction.Field.mul_zero_direct]

/-- A synchronized midpoint split preserves affine reversal when all original paired clocks reverse unit time.

The inherited pairs retain their original clocks. Both new halves and
both new radial pairs reverse their own normalized clocks, so any later
paired edge can use the same subdivision operation.
-/
public theorem splitInteriorMidpoint_clock_of_mate
    (affine : ∀ first last : Corner mesh.owner, mesh.surface.incidence.mate first = some last →
      ∀ time, 0 ≤ time → time ≤ 1 → mesh.clock first time = 1 - time)
    (first last : Corner (mesh.splitInteriorMidpoint selected reversal).owner)
    (paired : (mesh.splitInteriorMidpoint selected reversal).surface.incidence.mate first = some last)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (mesh.splitInteriorMidpoint selected reversal).clock first time = 1 - time := by
  change (incidence mesh.surface.incidence selected).mate first = some last at paired
  change seamClock mesh selected first time = 1 - time
  rcases seamCorner_cases mesh selected first with ⟨source, different, rfl⟩ | ⟨p, r, rfl⟩ | ⟨h, r, rfl⟩
  · rw [seamClock_old mesh selected source different]
    rw [mate_edgeCorner_of_ne _ _ _ different] at paired
    cases mate : mesh.surface.incidence.mate source with
    | none => rw [mate] at paired; nomatch paired
    | some other => exact affine source other mate time lower upper
  · exact seamClock_radial mesh selected p r time
  · exact seamClock_half mesh selected h r time

end Mesh

namespace Mesh

open EdgeSplit.Interior

/-- Splitting a selected seam with vanishing form traces retains the signed original boundary reading.

Each half reads its own original chart trace at the inherited clock. The two
new radial pairs cancel inside their respective parent charts. The remaining
edges preserve the original finite observations and their original chart indices.
-/
public theorem splitInteriorMidpoint_boundaryReading
    {rootVertices rootFaces vertices remaining : Nat} {Ambient : Type u}
    {Observation : Fin rootFaces → Type v} {original : Stokes.Triangulation rootVertices rootFaces}
    {charts : Charts rootFaces Ambient Observation}
    (mesh : Mesh original charts vertices (remaining + 2))
    (selected : Fin mesh.owner.internalEdges.length)
    (reversal : ∀ parent time, 0 ≤ time → time ≤ 1 →
      mesh.clock (mesh.surface.incidence.corner (.interior selected parent)) time = 1 - time)
    (forms : Fin rootFaces → VectorData (RationalFunction 2) 2) (clock : List AxisCell)
    (vanishes : ∀ parent time,
      let corner := mesh.surface.incidence.corner (.interior selected parent)
      (mesh.triangles corner.face).edgeCoefficient (forms (mesh.source corner.face)) corner.position time = 0) :
    (mesh.splitInteriorMidpoint selected reversal).boundaryReading forms clock =
      mesh.boundaryReading forms clock := by
  let checked := mesh.surface.incidence
  let order := faceOrder checked selected
  let before (cell : Fin (remaining + 2)) :=
    (mesh.triangles cell).boundaryReading (forms (mesh.source cell)) clock
  let afterMesh := mesh.splitInteriorMidpoint selected reversal
  let after (cell : Fin (remaining + 4)) :=
    (afterMesh.triangles cell).boundaryReading (forms (afterMesh.source cell)) clock
  let parent (reversed : Bool) := (seamCorner mesh selected reversed).face
  let child (reversed : Bool) (half : Fin 2) := childFace checked selected (childPosition reversed half)
  let tail (index : Fin remaining) := before (order.forward index.succ.succ)
  have first : order.forward 0 = parent false := faceOrder_first checked selected
  have last : order.forward ((0 : Fin (remaining + 1)).succ) = parent true :=
    (congrArg order.forward (show (0 : Fin (remaining + 1)).succ = secondIndex checked selected from Fin.ext rfl)).trans
      (faceOrder_second checked selected)
  have beforeFold : sumFin before = before (parent false) + (before (parent true) + sumFin tail) := by
    calc
      _ = sumFin (fun index => before (order.forward index)) := (sumFin_bijection order before).symm
      _ = _ := by
        rw [sumFin_succ, sumFin_succ, first, last]
  have retained (index : Fin remaining) : after index.succ.succ.succ.succ = tail index := by
    let cell := index.succ.succ.succ.succ
    have unchanged : ¬ cell.val < 4 := by
      change ¬ index.val + 1 + 1 + 1 + 1 < 4
      omega0
    have index_eq : originalFace checked selected cell = order.forward index.succ.succ := by
      apply congrArg order.forward
      exact Fin.ext rfl
    change (seamTriangles mesh selected cell).boundaryReading
        (forms (mesh.source (parentFace checked selected cell))) clock =
      before (order.forward index.succ.succ)
    rw [seamTriangles_original mesh selected cell unchanged, parentFace_original checked selected cell unchanged,
      index_eq]
  have afterFold : sumFin after = after (child false 0) + (after (child false 1) +
      (after (child true 0) + (after (child true 1) + sumFin tail))) := by
    rw [sumFin_succ, sumFin_succ, sumFin_succ, sumFin_succ]
    change after (child false 0) + (after (child false 1) + (after (child true 0) +
      (after (child true 1) + sumFin (fun index : Fin remaining => after index.succ.succ.succ.succ)))) = _
    rw [sumFin_congr retained]
  have halves (reversed : Bool) :
      after (child reversed 0) + after (child reversed 1) = before (parent reversed) := by
    unfold after
    change (seamTriangles mesh selected (child reversed 0)).boundaryReading
        (forms (mesh.source (parentFace checked selected (child reversed 0)))) clock +
      (seamTriangles mesh selected (child reversed 1)).boundaryReading
        (forms (mesh.source (parentFace checked selected (child reversed 1)))) clock = _
    dsimp only [child]
    rw [seamTriangles_child, seamTriangles_child, parentFace_child, parentFace_child]
    exact Triangle.half_boundaryReading _ _ _ clock (vanishes reversed)
  rw [afterMesh.boundaryReading_eq, mesh.boundaryReading_eq]
  change sumFin after = sumFin before
  rw [afterFold, beforeFold, ← halves false, ← halves true]
  ring1

end Mesh

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
