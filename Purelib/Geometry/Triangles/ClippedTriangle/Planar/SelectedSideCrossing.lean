module

public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedDisjoint
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ExposedOrientation
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.SideFlux
public import Purelib.Geometry.Triangles.BoxRefinement.CornerClosure
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.ZeroFaceBoundary
public import Purelib.Geometry.Triangles.ClippedTriangle.Planar.LocatedSide
import Purelib.Data.List.Filter
import Purelib.Data.List.Nodup
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Crossing of a selected original side

The scalar contribution uses the actual source endpoints and cyclic occurrence
in the four-cut line sequence. -/

public section

namespace Purelib.Geometry.Triangles.ClippedTriangle.Planar

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Triangles
open Purelib.Geometry.Triangles.BoxRefinement
open Purelib.Geometry.Triangles.Crossing
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Data.List

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
theorem cornerSidePoint_ne_originalEndpoints (box : Box) (proper : box.Proper)
    (original : CoordinateTriangle) (boundary : Fin 4)
    (side : IndexedSide (boxLineSequence box original).leaves) :
    let ends := sourceCoordinates (boxLineSequence box original).leaves side.val
    cornerSidePoint box boundary (boxLineSequence box original).leaves ≠ ends.1 ∧
      cornerSidePoint box boundary (boxLineSequence box original).leaves ≠ ends.2 := by
  let faces := (boxLineSequence box original).leaves
  let face := faces[side.val.source.val]'side.val.source.isLt
  let cycle := CyclicFace.coordinateSide face side.val.first
  have first : VertexAt face (sourceCoordinates faces side.val).1 := by
    rw [side.coordinates]
    exact cycle.vertex.mpr (.inl rfl)
  have last : VertexAt face (sourceCoordinates faces side.val).2 := by
    rw [side.coordinates]
    exact cycle.vertex.mpr (.inr (.inl rfl))
  exact ⟨cornerSidePoint_ne_indexedVertex box proper boundary faces side.val.source _ first,
    cornerSidePoint_ne_indexedVertex box proper boundary faces side.val.source _ last⟩

/-- The original corner-side point is supported on the named box side. -/
theorem cornerSidePoint_sideDistance (box : Box) (boundary : Fin 4)
    (original : CoordinateTriangle) :
    sideDistance box boundary (cornerSidePoint box boundary (boxLineSequence box original).leaves) = 0 := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  · have h := cornerSidePoint_onSide box 0 (boxLineSequence box original).leaves
    change (cornerSidePoint box 0 (boxLineSequence box original).leaves).im = box.yLower at h
    rw [sideDistance_bottom, h]
    ring1
  · have h := cornerSidePoint_onSide box 1 (boxLineSequence box original).leaves
    change (cornerSidePoint box 1 (boxLineSequence box original).leaves).re = box.xUpper at h
    change sideDistance box 1 (cornerSidePoint box 1 (boxLineSequence box original).leaves) = 0
    rw [sideDistance_right, h]
    ring1
  · have h := cornerSidePoint_onSide box 2 (boxLineSequence box original).leaves
    change (cornerSidePoint box 2 (boxLineSequence box original).leaves).im = box.yUpper at h
    change sideDistance box 2 (cornerSidePoint box 2 (boxLineSequence box original).leaves) = 0
    rw [sideDistance_top, h]
    ring1
  · have h := cornerSidePoint_onSide box 3 (boxLineSequence box original).leaves
    change (cornerSidePoint box 3 (boxLineSequence box original).leaves).re = box.xLower at h
    change sideDistance box 3 (cornerSidePoint box 3 (boxLineSequence box original).leaves) = 0
    rw [sideDistance_left, h]
    ring1

private theorem forward_crossing (a b q : Rational) (ordered : a < b)
    (between : min a b < q ∧ q < max a b) :
    (if a ≤ q then (1 : Rational) else 0) - (if b ≤ q then 1 else 0) = 1 := by
  rw [Basic.min_eq_left ordered.le, Basic.max_eq_right ordered.le] at between
  rw [ite_eq_left between.1.le, ite_eq_right between.2.not_ge]
  ring1

private theorem reverse_crossing (a b q : Rational) (ordered : b < a)
    (between : min a b < q ∧ q < max a b) :
    (if a ≤ q then (1 : Rational) else 0) - (if b ≤ q then 1 else 0) = -1 := by
  rw [Basic.min_eq_right ordered.le, Basic.max_eq_left ordered.le] at between
  rw [ite_eq_right between.2.not_ge, ite_eq_left between.1.le]
  ring1

/-- A selected nonzero original side contributes its parent orientation at a strict cut.

The scalar cut is strictly between the original indexed endpoints. The result
retains both orientations and the sign reversal on the top and left box sides.
-/
theorem FilteredIncidence.selectedSide_crossing {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (side : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val side = true)
    (boundary : Fin 4)
    (support : sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0)
    (nonzero : let face := (boxLineSequence box original).leaves.get side.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (q : Rational)
    (between : let ends := sourceCoordinates (boxLineSequence box original).leaves side.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2)) :
    let ends := sourceCoordinates (boxLineSequence box original).leaves side.val
    let value := (if sideScalar boundary ends.1 ≤ q then (1 : Rational) else 0) -
      (if sideScalar boundary ends.2 ≤ q then 1 else 0)
    (0 < coordinateTriangleArea original.first original.second original.third →
      value = if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      value = if boundary.val = 0 ∨ boundary.val = 1 then -1 else 1) := by
  have direction := work.selectedSide_direction side selected boundary support nonzero
  revert direction between
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun s => Fin.cases ?_
    (fun s => Fin.cases ?_ (fun empty => Fin.elim0 empty) s) s) s) boundary
  all_goals
    intro between direction
    constructor
    · intro positive
      have advance := direction.1 positive
      first
      | exact forward_crossing _ _ q (Arithmetic.lt_of_sub_pos_direct advance) between
      | exact reverse_crossing _ _ q (Arithmetic.lt_of_sub_pos_direct advance) between
    · intro negative
      have advance := direction.2 negative
      first
      | exact reverse_crossing _ _ q (Arithmetic.lt_of_sub_neg_direct advance) between
      | exact forward_crossing _ _ q (Arithmetic.lt_of_sub_neg_direct advance) between

/-- The selected original cyclic occurrences with nonzero incident face area. -/
@[expose] def FilteredIncidence.nonzeroFaceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) : List (IndexedSide (boxLineSequence box original).leaves) :=
  work.faceSides.filter fun side =>
    let face := (boxLineSequence box original).leaves.get side.val.source
    decide (coordinateTriangleArea face.first face.second face.third ≠ 0)

/-- The nonzero cut bank retains exactly selected original sides whose incident leaf has nonzero area. -/
theorem FilteredIncidence.mem_nonzeroFaceSides {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original) (side : IndexedSide (boxLineSequence box original).leaves) :
    side ∈ work.nonzeroFaceSides ↔ selectedSide work.selected.val side = true ∧
      let face := (boxLineSequence box original).leaves.get side.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0 := by
  constructor
  · intro member
    have fields := Filter.mem_filter.mp member
    exact ⟨(work.mem_faceSides side).mp fields.1, of_decide_eq_true fields.2⟩
  · intro facts
    exact Filter.mem_filter.mpr ⟨(work.mem_faceSides side).mpr facts.1, decide_eq_true facts.2⟩

/-- A supported cut at an endpoint-avoiding query is zero or crosses strictly between the actual side endpoints. -/
theorem scalar_cut_zero_or_between {faces : List CoordinateTriangle} (box : Box)
    (boundary : Fin 4) (q : Rational) (side : IndexedSide faces)
    (avoid : (sideDistance box boundary (sourceCoordinates faces side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates faces side.val).2 = 0) →
      sideAxis boundary (sourceCoordinates faces side.val).1 ≠ q ∧
      sideAxis boundary (sourceCoordinates faces side.val).2 ≠ q) :
    supportedScalarCut box boundary q side = 0 ∨
      (sideDistance box boundary (sourceCoordinates faces side.val).1 = 0 ∧
        sideDistance box boundary (sourceCoordinates faces side.val).2 = 0) ∧
      (min (sideAxis boundary (sourceCoordinates faces side.val).1)
          (sideAxis boundary (sourceCoordinates faces side.val).2) < q ∧
        q < max (sideAxis boundary (sourceCoordinates faces side.val).1)
          (sideAxis boundary (sourceCoordinates faces side.val).2)) := by
  let a := sideAxis boundary (sourceCoordinates faces side.val).1
  let b := sideAxis boundary (sourceCoordinates faces side.val).2
  by_cases support : sideDistance box boundary (sourceCoordinates faces side.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates faces side.val).2 = 0
  · have avoidFirst := (avoid support).1
    have avoidLast := (avoid support).2
    by_cases first : a ≤ q
    · by_cases last : b ≤ q
      · left
        unfold supportedScalarCut
        change (if _ then (if a ≤ q then (1 : Rational) else 0) -
          (if b ≤ q then 1 else 0) else 0) = 0
        rw [ite_eq_left support, ite_eq_left first, ite_eq_left last]
        ring1
      · right
        have aq : a < q := lt_of_le_of_ne first avoidFirst
        have qb : q < b := lt_of_not_ge last
        have ab : a < b := aq.trans qb
        refine ⟨support, ?_⟩
        rw [Basic.min_eq_left ab.le, Basic.max_eq_right ab.le]
        exact ⟨aq, qb⟩
    · by_cases last : b ≤ q
      · right
        have bq : b < q := lt_of_le_of_ne last avoidLast
        have qa : q < a := lt_of_not_ge first
        have ba : b < a := bq.trans qa
        refine ⟨support, ?_⟩
        rw [Basic.min_eq_right ba.le, Basic.max_eq_left ba.le]
        exact ⟨bq, qa⟩
      · left
        unfold supportedScalarCut
        change (if _ then (if a ≤ q then (1 : Rational) else 0) -
          (if b ≤ q then 1 else 0) else 0) = 0
        rw [ite_eq_left support, ite_eq_right first, ite_eq_right last]
        ring1
  · exact Or.inl (supportedScalarCut_of_unsupported box boundary q side support)

/-- An ordered supported-cut sum vanishes if each original occurrence contributes zero. -/
theorem scalar_sum_zero {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (q : Rational) (sides : List (IndexedSide faces))
    (zero : ∀ side ∈ sides, supportedScalarCut box boundary q side = 0) :
    supportedScalarCutSum box boundary q sides = 0 := by
  induction sides with
  | nil => rfl
  | cons side rest ih =>
    have first := zero side (List.Mem.head rest)
    have tail := ih (fun other member => zero other (List.Mem.tail side member))
    change supportedScalarCut box boundary q side + supportedScalarCutSum box boundary q rest = 0
    rw [first, tail]
    ring1

private theorem scalar_sum_single {faces : List CoordinateTriangle} (box : Box) (boundary : Fin 4)
    (q : Rational) (sides : List (IndexedSide faces)) (chosen : IndexedSide faces)
    (nodup : sides.Nodup) (member : chosen ∈ sides)
    (zero : ∀ side ∈ sides, side ≠ chosen → supportedScalarCut box boundary q side = 0) :
    supportedScalarCutSum box boundary q sides = supportedScalarCut box boundary q chosen := by
  induction sides with
  | nil => cases member
  | cons side rest ih =>
    have parts := List.pairwise_cons.mp nodup
    cases member with
    | head =>
      have tail := scalar_sum_zero box boundary q rest (fun other otherMember =>
        zero other (List.Mem.tail chosen otherMember) (fun equal => parts.1 other otherMember equal.symm))
      change supportedScalarCut box boundary q chosen + supportedScalarCutSum box boundary q rest = _
      rw [tail]
      ring1
    | tail _ member =>
      have different : side ≠ chosen := fun equal => parts.1 chosen member equal
      have first := zero side (List.Mem.head rest) different
      have tail := ih parts.2 member (fun other otherMember different =>
        zero other (List.Mem.tail side otherMember) different)
      change supportedScalarCut box boundary q side + supportedScalarCutSum box boundary q rest = _
      rw [first, tail]
      ring1

/-- At an endpoint-avoiding strict cut, the nonzero selected-side fold has one occurrence.

The supplied side is an original selected indexed occurrence. Every other
contributing nonzero side has the same original face and cyclic slot by the
indexed uniqueness theorem; no exposed-side or seam assumption is used.
-/
theorem FilteredIncidence.nonzeroFaceSides_cut_eq {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (chosen : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val chosen = true)
    (nonzero : let face := (boxLineSequence box original).leaves.get chosen.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4)
    (support : sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves chosen.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves chosen.val).2 = 0)
    (q : Rational)
    (between : let ends := sourceCoordinates (boxLineSequence box original).leaves chosen.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2))
    (avoid : ∀ side ∈ work.nonzeroFaceSides,
      (sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
        sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0) →
      sideAxis boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 ≠ q ∧
      sideAxis boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 ≠ q) :
    supportedScalarCutSum box boundary q work.nonzeroFaceSides = supportedScalarCut box boundary q chosen := by
  have member : chosen ∈ work.nonzeroFaceSides := by
    apply Filter.mem_filter.mpr
    exact ⟨(work.mem_faceSides chosen).mpr selected, decide_eq_true nonzero⟩
  have nodup : work.nonzeroFaceSides.Nodup := Nodup.filter _ work.faceSides_nodup
  apply scalar_sum_single box boundary q work.nonzeroFaceSides chosen nodup member
  intro side sideMember different
  have fields := Filter.mem_filter.mp sideMember
  have sideSelected := (work.mem_faceSides side).mp fields.1
  have sideNonzero := of_decide_eq_true fields.2
  rcases scalar_cut_zero_or_between box boundary q side (avoid side sideMember) with zero | strict
  · exact zero
  · have same := work.selectedSide_eq_of_between chosen side selected sideSelected nonzero sideNonzero
      boundary support strict.1 q between strict.2
    exact (different same.symm).elim

/-- The nonzero selected-side fold has the original parent orientation at a strict cut.

The cut avoids the endpoints of every supported selected nonzero original side, and
the selected witness retains its original face and cyclic occurrence indices.
Both possible orientations and all four directed box sides are covered.
-/
theorem FilteredIncidence.nonzeroFaceSides_signed_cut {box : Box} {original : CoordinateTriangle}
    (work : FilteredIncidence box original)
    (chosen : IndexedSide (boxLineSequence box original).leaves)
    (selected : selectedSide work.selected.val chosen = true)
    (nonzero : let face := (boxLineSequence box original).leaves.get chosen.val.source
      coordinateTriangleArea face.first face.second face.third ≠ 0)
    (boundary : Fin 4)
    (support : sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves chosen.val).1 = 0 ∧
      sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves chosen.val).2 = 0)
    (q : Rational)
    (between : let ends := sourceCoordinates (boxLineSequence box original).leaves chosen.val
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < q ∧
        q < max (sideAxis boundary ends.1) (sideAxis boundary ends.2))
    (avoid : ∀ side ∈ work.nonzeroFaceSides,
      (sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 = 0 ∧
        sideDistance box boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 = 0) →
      sideAxis boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).1 ≠ q ∧
      sideAxis boundary (sourceCoordinates (boxLineSequence box original).leaves side.val).2 ≠ q) :
    (0 < coordinateTriangleArea original.first original.second original.third →
      supportedScalarCutSum box boundary q work.nonzeroFaceSides =
        if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) ∧
    (coordinateTriangleArea original.first original.second original.third < 0 →
      supportedScalarCutSum box boundary q work.nonzeroFaceSides =
        if boundary.val = 0 ∨ boundary.val = 1 then -1 else 1) := by
  have one := work.selectedSide_crossing chosen selected boundary support nonzero q between
  have sum := work.nonzeroFaceSides_cut_eq chosen selected nonzero boundary support q between avoid
  unfold supportedScalarCut at sum
  rw [ite_eq_left support] at sum
  exact ⟨fun positive => sum.trans (one.1 positive), fun negative => sum.trans (one.2 negative)⟩

attribute [local irreducible] boxLineSequence LineSequence.build LineSequence.leaves in
/-- The original corner cut has the selected nonzero-face contribution.

The actual proper box and the four original face-corner containments determine
the same four-cut sequence, located leaf, cyclic slot and signed occurrence fold.
Both orientations of the original face are retained.
-/
theorem FilteredIncidence.original_signed_cut {box : Box} {face : CoordinateTriangle}
    (work : FilteredIncidence box face) (proper : box.Proper)
    (corners : ∀ side : Fin 4, FaceContains face (Chain.point (Corners.sideStart box side)))
    (boundary : Fin 4) (accuracy : Rational) (positive : 0 < accuracy) :
    let sequence := boxLineSequence box face
    let location := (sequence.locate_cornerSide box proper
      .original corners boundary accuracy positive).2.val
    let point := cornerSidePoint box boundary sequence.leaves
    let slot := scalarSideSlot box boundary point location.parent
    let chosen := indexedSideAt location.faceIndex slot
    let cut := sideScalar boundary point
    selectedSide work.selected.val chosen = true ∧
    (let leaf := sequence.leaves.get chosen.val.source;
      coordinateTriangleArea leaf.first leaf.second leaf.third ≠ 0) ∧
    (let ends := sourceCoordinates sequence.leaves chosen.val;
      sideDistance box boundary ends.1 = 0 ∧ sideDistance box boundary ends.2 = 0 ∧
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < cut ∧
        cut < max (sideAxis boundary ends.1) (sideAxis boundary ends.2)) ∧
    (0 < coordinateTriangleArea face.first face.second face.third →
      supportedScalarCutSum box boundary cut work.nonzeroFaceSides =
        if boundary.val = 0 ∨ boundary.val = 1 then 1 else -1) ∧
    (coordinateTriangleArea face.first face.second face.third < 0 →
      supportedScalarCutSum box boundary cut work.nonzeroFaceSides =
        if boundary.val = 0 ∨ boundary.val = 1 then -1 else 1) := by
  let sequence := boxLineSequence box face
  let location := (sequence.locate_cornerSide box proper
    .original corners boundary accuracy positive).2.val
  let point := cornerSidePoint box boundary sequence.leaves
  let slot := scalarSideSlot box boundary point location.parent
  let chosen := indexedSideAt location.faceIndex slot
  let cut := sideScalar boundary point
  have facts := work.locatedScalarSide proper
    corners boundary accuracy positive
  have coordinates : sourceCoordinates sequence.leaves chosen.val = coordinateSide location.parent slot := by
    have h := chosen.coordinates
    change sourceCoordinates sequence.leaves chosen.val =
      coordinateSide (sequence.leaves[location.faceIndex.val]'location.faceIndex.isLt) slot at h
    exact h.trans (congrArg (fun value => coordinateSide value slot) location.face_at)
  have nonzero : (let leaf := sequence.leaves.get chosen.val.source;
      coordinateTriangleArea leaf.first leaf.second leaf.third ≠ 0) := by
    change coordinateTriangleArea (sequence.leaves[location.faceIndex.val]'location.faceIndex.isLt).first
      (sequence.leaves[location.faceIndex.val]'location.faceIndex.isLt).second
      (sequence.leaves[location.faceIndex.val]'location.faceIndex.isLt).third ≠ 0
    rw [location.face_at]
    exact facts.1
  have strict : (let ends := sourceCoordinates sequence.leaves chosen.val;
      sideDistance box boundary ends.1 = 0 ∧ sideDistance box boundary ends.2 = 0 ∧
      min (sideAxis boundary ends.1) (sideAxis boundary ends.2) < cut ∧
        cut < max (sideAxis boundary ends.1) (sideAxis boundary ends.2)) := by
    rw [coordinates]
    exact facts.2.2
  have avoid : ∀ side ∈ work.nonzeroFaceSides,
      (sideDistance box boundary (sourceCoordinates sequence.leaves side.val).1 = 0 ∧
        sideDistance box boundary (sourceCoordinates sequence.leaves side.val).2 = 0) →
      sideAxis boundary (sourceCoordinates sequence.leaves side.val).1 ≠ cut ∧
      sideAxis boundary (sourceCoordinates sequence.leaves side.val).2 ≠ cut := by
    intro side _ support
    have distinct := cornerSidePoint_ne_originalEndpoints box proper
      face boundary side
    have onSide := cornerSidePoint_sideDistance box boundary face
    constructor
    · intro equal
      have same := (supported_scalar_eq boundary _ point support.1 onSide).mpr equal
      exact distinct.1 same.symm
    · intro equal
      have same := (supported_scalar_eq boundary _ point support.2 onSide).mpr equal
      exact distinct.2 same.symm
  have signed := work.nonzeroFaceSides_signed_cut chosen facts.2.1 nonzero boundary
    ⟨strict.1, strict.2.1⟩ cut strict.2.2 avoid
  exact ⟨facts.2.1, nonzero, strict, signed⟩

end Purelib.Geometry.Triangles.ClippedTriangle.Planar
