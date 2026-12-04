module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Classification
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Coordinates
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Orientation
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Routes
public import Purelib.Geometry.Space.Tetrahedron.Orientation.Reindex
import Purelib.Topology.Mesh.EdgeCancellation

/-!
# Exact face inventory of an original tetrahedral linear section

The selected faces keep their outward cyclic order and original ambient
edge keys. Their coordinate corners are in the retained order of the same
tetrahedron. Every zero has executable convex coordinates in one of those
faces, and every such convex combination is a zero of the original interpolant.
-/

namespace Purelib.Geometry.Surfaces.Implicit

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Bijection)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space.Tetrahedron
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open EdgeRoot

set_option genInjectivity false in
/-- The complete oriented linear section of the original indexed tetrahedron. -/
public structure SectionInventory {ambientCount : Nat} (tetrahedron : Fin 4 → Fin ambientCount)
    (values : Fin ambientCount → Rational) (positions : Fin ambientCount → Vector3 Rational) where
  /-- The original tetrahedral vertex permutation used to group its signs. -/
  order : Bijection 4 4
  /-- The exact size of the emitted face inventory. -/
  faceCount : Nat
  /-- The complete oriented original edge keys of every emitted triangle. -/
  keys : Fin faceCount → Fin 3 → EdgeRoot values
  /-- The same emitted corners as weights in the retained tetrahedral order. -/
  corners : Fin faceCount → Fin 3 → Barycentric
  /-- Every emitted corner is a zero of the original interpolant in that order. -/
  corner_zero : ∀ face slot,
    (corners face slot).affine (fun index => values (tetrahedron (order.forward index))) = 0
  /-- The emitted edge key and the original section corner give the same spatial point. -/
  corner_position : ∀ face slot,
    (corners face slot).position (fun index => positions (tetrahedron (order.forward index))) =
      (keys face slot).position positions
  /-- Locate every zero in the retained tetrahedral order in an emitted triangle. -/
  locate : ∀ point : Barycentric, point.affine (fun index => values (tetrahedron (order.forward index))) = 0 →
    (face : Fin faceCount) × SectionCoordinates point (corners face)
  /-- Every emitted triangle has the outward orientation at an original signed reference vertex. -/
  outward : ∀ face, ∃ index : Fin 4,
    let vertex := tetrahedron (order.forward index)
    let signed := faceOrientation positions (positions vertex) (keys face)
    (values vertex < 0 ∧ 0 < signed) ∨ (0 < values vertex ∧ signed < 0)

namespace SectionInventory

variable {ambientCount : Nat} {tetrahedron : Fin 4 → Fin ambientCount}
  {values : Fin ambientCount → Rational} {positions : Fin ambientCount → Vector3 Rational}

/-- Read an emitted corner in the original tetrahedral vertex order. -/
public def originalCorner (inventory : SectionInventory tetrahedron values positions)
    (face : Fin inventory.faceCount) (slot : Fin 3) : Barycentric :=
  (inventory.corners face slot).reindex inventory.order.reverse

/-- Each original corner weight reads the corresponding position in the retained reindexing. -/
public theorem originalCorner_weight (inventory : SectionInventory tetrahedron values positions)
    (face : Fin inventory.faceCount) (slot : Fin 3) (index : Fin 4) :
    (inventory.originalCorner face slot).weight index =
      (inventory.corners face slot).weight (inventory.order.backward index) :=
  ((inventory.corners face slot).reindex_weight inventory.order.reverse index).trans
    (congrArg (inventory.corners face slot).weight (inventory.order.reverse_forward index))

/-- Each emitted corner satisfies the original linear equation in its original coordinates. -/
public theorem originalCorner_zero (inventory : SectionInventory tetrahedron values positions)
    (face : Fin inventory.faceCount) (slot : Fin 3) :
    (inventory.originalCorner face slot).affine (fun index => values (tetrahedron index)) = 0 :=
  ((inventory.corners face slot).affine_restore inventory.order (fun index => values (tetrahedron index))).trans
    (inventory.corner_zero face slot)

/-- The original coordinates of each emitted corner give its exact original ambient key position. -/
public theorem originalCorner_position (inventory : SectionInventory tetrahedron values positions)
    (face : Fin inventory.faceCount) (slot : Fin 3) :
    (inventory.originalCorner face slot).position (fun index => positions (tetrahedron index)) =
      (inventory.keys face slot).position positions :=
  ((inventory.corners face slot).position_restore inventory.order (fun index => positions (tetrahedron index))).trans
    (inventory.corner_position face slot)

/-- Locate an exact linear zero supplied in the original tetrahedral coordinates. -/
public def locateOriginal (inventory : SectionInventory tetrahedron values positions)
    (point : Barycentric) (zero : point.affine (fun index => values (tetrahedron index)) = 0) :
    (face : Fin inventory.faceCount) × SectionCoordinates point (inventory.originalCorner face) := by
  let sorted := point.reindex inventory.order
  let located := inventory.locate sorted
    ((point.affine_reindex inventory.order (fun index => values (tetrahedron index))).trans zero)
  let coordinates := located.2
  refine ⟨located.1, ⟨coordinates.val, coordinates.property.1, coordinates.property.2.1, ?_⟩⟩
  intro index
  calc
    _ = sumFin (fun slot => coordinates.val slot *
        (inventory.corners located.1 slot).weight (inventory.order.backward index)) := by
      apply sumFin_congr
      intro slot
      exact congrArg (fun weight : Rational => coordinates.val slot * weight)
        (inventory.originalCorner_weight located.1 slot index)
    _ = sorted.weight (inventory.order.backward index) := coordinates.property.2.2 _
    _ = _ := (point.reindex_weight inventory.order _).trans
      (congrArg point.weight (inventory.order.forward_backward index))

/-- The emitted triangles cover precisely the original linear zero section. -/
public theorem covers (inventory : SectionInventory tetrahedron values positions) (point : Barycentric) :
    point.affine (fun index => values (tetrahedron index)) = 0 ↔
      Nonempty ((face : Fin inventory.faceCount) × SectionCoordinates point (inventory.originalCorner face)) := by
  constructor
  · exact fun zero => ⟨inventory.locateOriginal point zero⟩
  · rintro ⟨⟨face, coordinates⟩⟩
    exact coordinates.affine_zero _ (inventory.originalCorner_zero face)

/-- Read a convex combination on the selected face as a zero in the original tetrahedron. -/
public def pointOnFace (inventory : SectionInventory tetrahedron values positions)
    (face : Fin inventory.faceCount) (weights : Fin 3 → Rational)
    (nonnegative : ∀ slot, 0 ≤ weights slot) (total : sumFin weights = 1) :
    { point : Barycentric // point.affine (fun index => values (tetrahedron index)) = 0 } :=
  let corners := inventory.originalCorner face
  let point := SectionCoordinates.point corners weights nonnegative total
  let coordinates := SectionCoordinates.ofWeights corners weights nonnegative total
  ⟨point, coordinates.affine_zero _ (inventory.originalCorner_zero face)⟩

/-- The retained face coordinates recover the original spatial point from the emitted edge-key vertices. -/
public theorem position_of_coordinates (inventory : SectionInventory tetrahedron values positions)
    (point : Barycentric) (face : Fin inventory.faceCount)
    (coordinates : SectionCoordinates point (inventory.originalCorner face)) :
    point.position (fun index => positions (tetrahedron index)) =
      ⟨sumFin (fun slot => coordinates.val slot * ((inventory.keys face slot).position positions).t),
        sumFin (fun slot => coordinates.val slot * ((inventory.keys face slot).position positions).r),
        sumFin (fun slot => coordinates.val slot * ((inventory.keys face slot).position positions).s)⟩ := by
  let vertices := fun index => positions (tetrahedron index)
  have read (coordinate : Vector3 Rational → Rational)
      (project : ∀ slot, (inventory.originalCorner face slot).affine
          (fun index => coordinate (vertices index)) =
        coordinate ((inventory.originalCorner face slot).position vertices)) :
      point.affine (fun index => coordinate (vertices index)) =
        sumFin (fun slot => coordinates.val slot * coordinate ((inventory.keys face slot).position positions)) := by
    refine (coordinates.affine _).trans ?_
    apply sumFin_congr
    intro slot
    exact congrArg (fun value : Rational => coordinates.val slot * value)
      ((project slot).trans (congrArg coordinate (inventory.originalCorner_position face slot)))
  exact Vector3.ext (read Vector3.t (fun _ => rfl)) (read Vector3.r (fun _ => rfl))
    (read Vector3.s (fun _ => rfl))

/-- An interpolant with no zero has an empty triangle inventory. -/
@[expose] public def empty (excludes : ∀ point : Barycentric,
    point.affine (fun index => values (tetrahedron index)) ≠ 0) :
    SectionInventory tetrahedron values positions where
  order := Bijection.identity 4
  faceCount := 0
  keys face := Fin.elim0 face
  corners face := Fin.elim0 face
  corner_zero face := Fin.elim0 face
  corner_position face := Fin.elim0 face
  outward face := Fin.elim0 face
  locate point zero := False.elim (excludes point
    ((sumFin_congr (fun index => congrArg
      (fun vertex => point.weight index * values (tetrahedron vertex))
      (Bijection.identity_forward 4 index))).symm.trans zero))

/-- Retain one complete oriented source triangle and its exact location function. -/
@[expose] public def single (order : Bijection 4 4) (keys : Fin 3 → EdgeRoot values) (corners : Fin 3 → Barycentric)
    (cornerZero : ∀ slot, (corners slot).affine (fun index => values (tetrahedron (order.forward index))) = 0)
    (cornerPosition : ∀ slot, (corners slot).position (fun index => positions (tetrahedron (order.forward index))) =
      (keys slot).position positions)
    (locate : ∀ point : Barycentric, point.affine (fun index => values (tetrahedron (order.forward index))) = 0 →
      SectionCoordinates point corners)
    (orientation : let vertex := tetrahedron (order.forward 0)
      let signed := faceOrientation positions (positions vertex) keys
      (values vertex < 0 ∧ 0 < signed) ∨ (0 < values vertex ∧ signed < 0)) :
    SectionInventory tetrahedron values positions :=
  ⟨order, 1, fun _ => keys, fun _ => corners, fun _ => cornerZero, fun _ => cornerPosition,
    fun point zero => ⟨0, locate point zero⟩, fun _ => ⟨0, orientation⟩⟩

/-- Classify the exact negative-apex triangle in its retained outward cyclic order. -/
@[expose] public def negativeApex (order : Bijection 4 4)
    (cut : TriangleSection (fun index => values (tetrahedron (order.forward index))))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    SectionInventory tetrahedron values positions :=
  let source := fun index => tetrahedron (order.forward index)
  let forward := decide (0 < tetrahedronDeterminant source positions)
  let route := triangleOrder forward
  have oriented := outwardTriangle_away source positions cut
    (orientationDeterminant_reindex_ne_zero (fun index => positions (tetrahedron index)) order nonzero)
  single order (triangleFace source cut forward) (fun slot => cut.corner (route.forward slot))
    (fun slot => cut.corner_zero (route.forward slot))
    (fun slot => (triangle_position source positions cut (route.forward slot)).trans
      (congrArg (fun key => key.position positions) (triangleFace_key source cut forward slot).symm))
    (fun point zero => SectionCoordinates.reindex (cut.locate point zero) route)
    (Or.inl ⟨cut.negative, by
      rewrite [outwardTriangle_eq] at oriented
      exact oriented⟩)

/-- Classify the exact positive-apex triangle while retaining every original oriented ambient edge. -/
@[expose] public def positiveApex (order : Bijection 4 4)
    (cut : TriangleSection (fun index => -values (tetrahedron (order.forward index))))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    SectionInventory tetrahedron values positions :=
  let source := fun index => tetrahedron (order.forward index)
  let forward := !(decide (0 < tetrahedronDeterminant source positions))
  let route := triangleOrder forward
  have oriented := outwardPositiveTriangle_towards source positions cut
    (orientationDeterminant_reindex_ne_zero (fun index => positions (tetrahedron index)) order nonzero)
  single order (positiveTriangleFace source cut forward) (fun slot => cut.corner (route.forward slot))
    (fun slot => by
      let vertex := cut.corner (route.forward slot)
      have negated := (vertex.affine_neg_value _).symm.trans (cut.corner_zero (route.forward slot))
      exact ((neg_neg _).symm.trans (congrArg Neg.neg negated)).trans neg_zero)
    (fun slot => (positiveTriangle_position source positions cut (route.forward slot)).trans
      (congrArg (fun key => key.position positions) (positiveTriangleFace_key source cut forward slot).symm))
    (fun point zero => SectionCoordinates.reindex (cut.locatePositiveApex point zero) route)
    (Or.inr ⟨cut.apex_positive, by
      rewrite [outwardPositiveTriangle_eq] at oriented
      exact oriented⟩)

/-- Classify both triangles of an exact quadrilateral section. -/
@[expose] public def diagonal (order : Bijection 4 4)
    (cut : Quadrilateral (fun index => values (tetrahedron (order.forward index))))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    SectionInventory tetrahedron values positions :=
  let source := fun index => tetrahedron (order.forward index)
  let forward := decide (0 < tetrahedronDeterminant source positions)
  let route := quadrilateralOrder forward
  let corners := fun face slot => cut.corner ((route face).forward slot.castSucc)
  have oriented (face : Fin 2) := outwardQuadrilateral_away source positions cut
    (orientationDeterminant_reindex_ne_zero (fun index => positions (tetrahedron index)) order nonzero) face
  have omitted := quadrilateralOrder_omitted forward
  ⟨order, 2, quadrilateralFaces source cut forward, corners,
    fun face slot => cut.corner_zero ((route face).forward slot.castSucc),
    fun face slot => (quadrilateral_position source positions cut ((route face).forward slot.castSucc)).trans
      (congrArg (fun key => key.position positions) (quadrilateralFaces_key source cut forward face slot).symm),
    fun point zero =>
      let saved := cut.locate point zero
      if first : saved.val.weight ((route 0).forward 3) = 0 then
        ⟨0, SectionCoordinates.ofQuadrilateral saved (route 0) first⟩
      else
        have second : saved.val.weight ((route 1).forward 3) = 0 := by
          have covered := saved.property.1
          change saved.val.weight ((quadrilateralOrder forward 1).forward 3) = 0
          rewrite [omitted.2]
          have excluded : ¬ saved.val.weight (if forward then 2 else 1) = 0 := by
            rewrite [← omitted.1]
            exact first
          by_cases picked : forward = true
          · rewrite [ite_eq_left picked] at excluded ⊢
            exact covered.resolve_right excluded
          · rewrite [ite_eq_right picked] at excluded ⊢
            exact covered.resolve_left excluded
        ⟨1, SectionCoordinates.ofQuadrilateral saved (route 1) second⟩,
    fun face => ⟨0, Or.inl ⟨cut.negativeZero, by
      have side := oriented face
      rewrite [outwardQuadrilateral_eq] at side
      exact side⟩⟩⟩

/-- Generate the exact local section from the four cached labels of the original tetrahedron. -/
@[expose] public def prepare (tetrahedron : Fin 4 → Fin ambientCount) (values : Fin ambientCount → Rational)
    (positions : Fin ambientCount → Vector3 Rational) (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    SectionInventory tetrahedron values positions :=
  let readings := fun index => values (tetrahedron index)
  match SectionCase.classify readings labels negative positive with
  | .negative signs => empty (fun point => (point.affine_negative_of_all readings signs).ne)
  | .positive signs => empty (fun point => (point.affine_positive_of_all readings signs).ne')
  | .negativeApex order cut => negativeApex order cut nonzero
  | .positiveApex order cut => positiveApex order cut nonzero
  | .quadrilateral order cut => diagonal order cut nonzero

/-- The exact shared diagonal of two original faces, with the omitted weights and reversed original keys. -/
public abbrev DiagonalContact (inventory : SectionInventory tetrahedron values positions)
    (first last : Fin inventory.faceCount) (a b : Fin 3 → Rational) : Prop :=
  ∃ front back : Fin 3,
    a (Corner.previousPosition front) = 0 ∧ b (Corner.previousPosition back) = 0 ∧
    inventory.keys first front = inventory.keys last (Corner.nextPosition back) ∧
    inventory.keys first (Corner.nextPosition front) = inventory.keys last back

/-- Read the original convex weights of a diagonal face in the sorted ambient vertex order. -/
private def diagonalCoordinates (order : Bijection 4 4)
    (cut : Quadrilateral (fun index => values (tetrahedron (order.forward index))))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) (face : Fin 2) (point : Barycentric)
    (row : SectionCoordinates point ((diagonal order cut nonzero).originalCorner face)) :
    let source := fun index => tetrahedron (order.forward index)
    let route := quadrilateralOrder (decide (0 < tetrahedronDeterminant source positions)) face
    SectionCoordinates (point.reindex order) (fun slot => cut.corner (route.forward slot.castSucc)) := by
  let source := fun index => tetrahedron (order.forward index)
  let route := quadrilateralOrder (decide (0 < tetrahedronDeterminant source positions)) face
  refine ⟨row.val, row.property.1, row.property.2.1, fun index => ?_⟩
  have original (slot : Fin 3) :
      ((diagonal order cut nonzero).originalCorner face slot).weight (order.forward index) =
        (cut.corner (route.forward slot.castSucc)).weight index := by
    have read := (diagonal order cut nonzero).originalCorner_weight face slot (order.forward index)
    change _ = (cut.corner (route.forward slot.castSucc)).weight (order.backward (order.forward index)) at read
    exact read.trans (congrArg (cut.corner (route.forward slot.castSucc)).weight (order.backward_forward index))
  exact (sumFin_congr (fun slot => congrArg (fun weight => row.val slot * weight) (original slot).symm)).trans
    ((row.property.2.2 (order.forward index)).trans (point.reindex_weight order index).symm)

/-- Two distinct generated faces of one original tetrahedron meet only at their true diagonal.

Each row restores an exact quadrilateral coordinate row with its
off-diagonal slot set to zero. Equal original tetrahedral weights
give identical restored quadrilateral weights. The two routes omit
complementary slots, and thus both rows have only diagonal support.
-/
public theorem prepare_diagonalContact (tetrahedron : Fin 4 → Fin ambientCount)
    (values : Fin ambientCount → Rational) (positions : Fin ambientCount → Vector3 Rational)
    (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    let inventory := prepare tetrahedron values positions labels negative positive nonzero
    ∀ (first last : Fin inventory.faceCount), first ≠ last →
      ∀ (a b : Barycentric) (left : SectionCoordinates a (inventory.originalCorner first))
        (right : SectionCoordinates b (inventory.originalCorner last)),
        (∀ slot, a.weight slot = b.weight slot) → inventory.DiagonalContact first last left.val right.val := by
  dsimp only
  unfold prepare
  dsimp only
  cases SectionCase.classify (fun index => values (tetrahedron index)) labels negative positive with
  | negative _ => intro face; exact Fin.elim0 face
  | positive _ => intro face; exact Fin.elim0 face
  | negativeApex _ _ =>
    intro first last different
    exact (different ((by decide +kernel : ∀ a b : Fin 1, a = b) first last)).elim
  | positiveApex _ _ =>
    intro first last different
    exact (different ((by decide +kernel : ∀ a b : Fin 1, a = b) first last)).elim
  | quadrilateral order cut =>
    let original := diagonal order cut nonzero
    change ∀ (first last : Fin 2), first ≠ last →
      ∀ (a b : Barycentric) (left : SectionCoordinates a (original.originalCorner first))
        (right : SectionCoordinates b (original.originalCorner last)),
        (∀ slot, a.weight slot = b.weight slot) → original.DiagonalContact first last left.val right.val
    intro first last distinct a b left right same
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    let leftRow := diagonalCoordinates order cut nonzero first a left
    let rightRow := diagonalCoordinates order cut nonzero last b right
    let restoredFirst := SectionCoordinates.toQuadrilateral (quadrilateralOrder forward first)
      (quadrilateralOrder_omitted_side forward first) leftRow
    let restoredLast := SectionCoordinates.toQuadrilateral (quadrilateralOrder forward last)
      (quadrilateralOrder_omitted_side forward last) rightRow
    have equals (slot : Fin 4) : restoredFirst.val.val.weight slot = restoredLast.val.val.weight slot :=
      cut.coordinates_weight_eq restoredFirst.val restoredLast.val
        (fun index => (a.reindex_weight order index).trans ((same (order.forward index)).trans
          (b.reindex_weight order index).symm)) slot
    let front := quadrilateralDiagonal first
    let back := quadrilateralDiagonal last
    have route := quadrilateralOrder_diagonal forward first last distinct
    have reversed := quadrilateralOrder_diagonal forward last first (fun eq => distinct eq.symm)
    have firstZero : left.val (Corner.previousPosition front) = 0 :=
      (restoredFirst.property.1 _).symm.trans ((equals _).trans
        ((congrArg restoredLast.val.val.weight route.2.2).trans restoredLast.property.2))
    have lastZero : right.val (Corner.previousPosition back) = 0 :=
      (restoredLast.property.1 _).symm.trans ((equals _).symm.trans
        ((congrArg restoredFirst.val.val.weight reversed.2.2).trans restoredFirst.property.2))
    have key (i j : Fin 3)
        (read : (quadrilateralOrder forward first).forward i.castSucc =
          (quadrilateralOrder forward last).forward j.castSucc) : original.keys first i = original.keys last j := by
      change quadrilateralFaces source cut forward first i = quadrilateralFaces source cut forward last j
      rw [quadrilateralFaces_key, quadrilateralFaces_key, read]
    exact ⟨front, back, firstZero, lastZero, key _ _ route.1, key _ _ route.2.1⟩

/-- Reading the same two endpoint labels identifies the original quadrilateral crossing index. -/
private theorem quadrilateral_key_injective (tetrahedron : Fin 4 → Fin ambientCount)
    (injective : Function.Injective tetrahedron) (values : Fin ambientCount → Rational)
    (cut : Quadrilateral (fun index => values (tetrahedron index))) {a b : Fin 4}
    (same : quadrilateral tetrahedron cut a = quadrilateral tetrahedron cut b) : a = b := by
  have first := quadrilateral_endpoints tetrahedron cut a
  have last := quadrilateral_endpoints tetrahedron cut b
  have start := injective (first.1.symm.trans ((congrArg (fun key => key.val.start) same).trans last.1))
  have finish := injective (first.2.symm.trans ((congrArg (fun key => key.val.finish) same).trans last.2))
  exact Quadrilateral.endpoints_injective start finish

/-- A triangular route identifies a slot by its selected nonapex ambient endpoint. -/
private theorem triangle_slot_eq {values : Fin ambientCount → Rational}
    {source : Fin 4 → Fin ambientCount} (injective : Function.Injective source)
    (route : Bijection 3 3) (face : Fin 3 → EdgeRoot values)
    (endpoint : EdgeRoot values → Fin ambientCount)
    (read : ∀ slot, endpoint (face slot) = source (route.forward slot).succ)
    {a b : Fin 3} (same : face a = face b) : a = b := by
  have successor := injective ((read a).symm.trans ((congrArg endpoint same).trans (read b)))
  exact route.forward_injective (Fin.ext (Nat.succ.inj (congrArg Fin.val successor)))

/-- Equal negative-apex keys in the oriented triangle identify the same original slot. -/
private theorem negativeTriangle_slot_eq {values : Fin ambientCount → Rational}
    {source : Fin 4 → Fin ambientCount} (injective : Function.Injective source)
    (cut : TriangleSection (fun index => values (source index))) (forward : Bool)
    {a b : Fin 3} (same : triangleFace source cut forward a = triangleFace source cut forward b) : a = b := by
  apply triangle_slot_eq injective (triangleOrder forward) (triangleFace source cut forward) (fun key => key.val.finish)
    (fun slot => ?_) same
  rw [triangleFace_key]
  exact (triangle_endpoints source cut ((triangleOrder forward).forward slot)).2

/-- Equal positive-apex keys in the oriented triangle identify the same original slot. -/
private theorem positiveTriangle_slot_eq {values : Fin ambientCount → Rational}
    {source : Fin 4 → Fin ambientCount} (injective : Function.Injective source)
    (cut : TriangleSection (fun index => -values (source index))) (forward : Bool)
    {a b : Fin 3}
    (same : positiveTriangleFace source cut forward a = positiveTriangleFace source cut forward b) : a = b := by
  apply triangle_slot_eq injective (triangleOrder forward) (positiveTriangleFace source cut forward)
    (fun key => key.val.start) (fun slot => ?_) same
  rw [positiveTriangleFace_key]
  exact (positiveTriangle_endpoints source cut ((triangleOrder forward).forward slot)).1

/-- Equal quadrilateral keys identify the route's original corner even across its two faces. -/
private theorem quadrilateral_route_eq {values : Fin ambientCount → Rational}
    {source : Fin 4 → Fin ambientCount} (injective : Function.Injective source)
    (cut : Quadrilateral (fun index => values (source index))) (forward : Bool)
    {first last : Fin 2} {p q : Fin 3}
    (equal : quadrilateralFaces source cut forward first p = quadrilateralFaces source cut forward last q) :
    (quadrilateralOrder forward first).forward p.castSucc =
      (quadrilateralOrder forward last).forward q.castSucc := by
  rw [quadrilateralFaces_key, quadrilateralFaces_key] at equal
  exact quadrilateral_key_injective source injective values cut equal

/-- A generated section inventory uses each directed pair of consecutive original keys at one occurrence.

A single triangular section retains one of its three cyclic slots.
In the quadrilateral case the original cyclic route of each emitted
triangle places the common diagonal in opposite directions.
-/
public theorem prepare_directedKeys_injective (tetrahedron : Fin 4 → Fin ambientCount)
    (values : Fin ambientCount → Rational) (positions : Fin ambientCount → Vector3 Rational)
    (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) (injective : Function.Injective tetrahedron) :
    let inventory := prepare tetrahedron values positions labels negative positive nonzero
    ∀ (first last : Fin inventory.faceCount) (a b : Fin 3),
      inventory.keys first a = inventory.keys last b →
      inventory.keys first (Corner.nextPosition a) = inventory.keys last (Corner.nextPosition b) →
      first = last ∧ a = b := by
  dsimp only
  unfold prepare
  dsimp only
  cases SectionCase.classify (fun index => values (tetrahedron index)) labels negative positive with
  | negative _ => intro face; exact Fin.elim0 face
  | positive _ => intro face; exact Fin.elim0 face
  | negativeApex order cut =>
    intro first last a b same _
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    change triangleFace source cut forward a = triangleFace source cut forward b at same
    exact ⟨(by decide +kernel : ∀ first last : Fin 1, first = last) first last,
      negativeTriangle_slot_eq (fun _ _ read => order.forward_injective (injective read)) cut forward same⟩
  | positiveApex order cut =>
    intro first last a b same _
    let source := fun index => tetrahedron (order.forward index)
    let forward := !(decide (0 < tetrahedronDeterminant source positions))
    change positiveTriangleFace source cut forward a = positiveTriangleFace source cut forward b at same
    exact ⟨(by decide +kernel : ∀ first last : Fin 1, first = last) first last,
      positiveTriangle_slot_eq (fun _ _ read => order.forward_injective (injective read)) cut forward same⟩
  | quadrilateral order cut =>
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    change ∀ (first last : Fin 2) (a b : Fin 3),
      quadrilateralFaces source cut forward first a = quadrilateralFaces source cut forward last b →
      quadrilateralFaces source cut forward first (Corner.nextPosition a) =
        quadrilateralFaces source cut forward last (Corner.nextPosition b) →
      first = last ∧ a = b
    intro first last a b starts ends
    have source_injective : Function.Injective source := fun _ _ same => order.forward_injective (injective same)
    exact quadrilateralOrder_edge_injective forward first last a b
      (quadrilateral_route_eq source_injective cut forward starts)
      (quadrilateral_route_eq source_injective cut forward ends)

/-- One cyclic triangle cannot contain both directions of a nonloop original edge. -/
private theorem no_reversed_triangle_edge {values : Fin ambientCount → Rational} {keys : Fin 3 → EdgeRoot values}
    (injective : Function.Injective keys) (a b : Fin 3)
    (first : keys a = keys (Corner.nextPosition b))
    (last : keys (Corner.nextPosition a) = keys b) : False := by
  have reverse := (congrArg Corner.nextPosition (injective first)).symm.trans (injective last)
  rw [Corner.next_next_position] at reverse
  exact (Corner.previous_position_ne b).1 reverse

/-- A reversed pair within one generated inventory can only be the four-vertex diagonal.

The two exact quadrilateral route corners on the diagonal have distinct
negative endpoints and distinct positive endpoints. A triangular local
section contains only its three single-orientation perimeter edges.
-/
public theorem prepare_reversedKeys_four (tetrahedron : Fin 4 → Fin ambientCount)
    (values : Fin ambientCount → Rational) (positions : Fin ambientCount → Vector3 Rational)
    (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) (injective : Function.Injective tetrahedron) :
    let inventory := prepare tetrahedron values positions labels negative positive nonzero
    ∀ (first last : Fin inventory.faceCount) (a b : Fin 3),
      inventory.keys first a = inventory.keys last (Corner.nextPosition b) →
      inventory.keys first (Corner.nextPosition a) = inventory.keys last b →
      (inventory.keys first a).val.start ≠ (inventory.keys first (Corner.nextPosition a)).val.start ∧
      (inventory.keys first a).val.finish ≠ (inventory.keys first (Corner.nextPosition a)).val.finish := by
  dsimp only
  unfold prepare
  dsimp only
  cases SectionCase.classify (fun index => values (tetrahedron index)) labels negative positive with
  | negative _ => intro face; exact Fin.elim0 face
  | positive _ => intro face; exact Fin.elim0 face
  | negativeApex order cut =>
    intro first last a b starts ends
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    have source_injective : Function.Injective source := fun _ _ same => order.forward_injective (injective same)
    exact (no_reversed_triangle_edge (fun _ _ same => negativeTriangle_slot_eq source_injective cut forward same)
      a b starts ends).elim
  | positiveApex order cut =>
    intro first last a b starts ends
    let source := fun index => tetrahedron (order.forward index)
    let forward := !(decide (0 < tetrahedronDeterminant source positions))
    have source_injective : Function.Injective source := fun _ _ same => order.forward_injective (injective same)
    exact (no_reversed_triangle_edge (fun _ _ same => positiveTriangle_slot_eq source_injective cut forward same)
      a b starts ends).elim
  | quadrilateral order cut =>
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    change ∀ (first last : Fin 2) (a b : Fin 3),
      quadrilateralFaces source cut forward first a =
        quadrilateralFaces source cut forward last (Corner.nextPosition b) →
      quadrilateralFaces source cut forward first (Corner.nextPosition a) =
        quadrilateralFaces source cut forward last b →
      (quadrilateralFaces source cut forward first a).val.start ≠
        (quadrilateralFaces source cut forward first (Corner.nextPosition a)).val.start ∧
      (quadrilateralFaces source cut forward first a).val.finish ≠
        (quadrilateralFaces source cut forward first (Corner.nextPosition a)).val.finish
    intro first last a b starts ends
    have source_injective : Function.Injective source := fun _ _ same => order.forward_injective (injective same)
    have route := quadrilateralOrder_reversed_edge forward first last a b
      (quadrilateral_route_eq source_injective cut forward starts)
      (quadrilateral_route_eq source_injective cut forward ends)
    have find (slot : Fin 3) :
        let corner := (quadrilateralOrder forward first).forward slot.castSucc
        (quadrilateralFaces source cut forward first slot).val.start = source (Quadrilateral.endpoints corner).1 ∧
        (quadrilateralFaces source cut forward first slot).val.finish = source (Quadrilateral.endpoints corner).2 := by
      rw [quadrilateralFaces_key]
      exact quadrilateral_endpoints source cut _
    have firstRead := find a
    have lastRead := find (Corner.nextPosition a)
    rw [firstRead.1, lastRead.1, firstRead.2, lastRead.2]
    rcases route with ⟨firstSlot, lastSlot⟩ | ⟨firstSlot, lastSlot⟩
    · rw [firstSlot, lastSlot, Quadrilateral.endpoints_eq.1, Quadrilateral.endpoints_eq.2.2.2]
      exact ⟨fun same => (by decide : (0 : Fin 4) ≠ 1) (source_injective same),
        fun same => (by decide : (2 : Fin 4) ≠ 3) (source_injective same)⟩
    · rw [firstSlot, lastSlot, Quadrilateral.endpoints_eq.1, Quadrilateral.endpoints_eq.2.2.2]
      exact ⟨fun same => (by decide : (1 : Fin 4) ≠ 0) (source_injective same),
        fun same => (by decide : (3 : Fin 4) ≠ 2) (source_injective same)⟩

/-- Each produced corner key comes from two endpoints in the same original tetrahedron. -/
public theorem prepare_key_endpoints (tetrahedron : Fin 4 → Fin ambientCount) (values : Fin ambientCount → Rational)
    (positions : Fin ambientCount → Vector3 Rational) (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    let inventory := prepare tetrahedron values positions labels negative positive nonzero
    ∀ (face : Fin inventory.faceCount) (slot : Fin 3), ∃ first last : Fin 4,
      (inventory.keys face slot).val.start = tetrahedron first ∧
        (inventory.keys face slot).val.finish = tetrahedron last := by
  dsimp only
  unfold prepare
  dsimp only
  cases SectionCase.classify (fun index => values (tetrahedron index)) labels negative positive with
  | negative _ => intro face; exact Fin.elim0 face
  | positive _ => intro face; exact Fin.elim0 face
  | negativeApex order cut =>
    intro face slot
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    let corner := (triangleOrder forward).forward slot
    have ends := triangle_endpoints source cut corner
    rw [← triangleFace_key source cut forward slot] at ends
    exact ⟨order.forward 0, order.forward corner.succ, ends⟩
  | positiveApex order cut =>
    intro face slot
    let source := fun index => tetrahedron (order.forward index)
    let forward := !(decide (0 < tetrahedronDeterminant source positions))
    let corner := (triangleOrder forward).forward slot
    have ends := positiveTriangle_endpoints source cut corner
    rw [← positiveTriangleFace_key source cut forward slot] at ends
    exact ⟨order.forward corner.succ, order.forward 0, ends⟩
  | quadrilateral order cut =>
    intro face slot
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    let corner := (quadrilateralOrder forward face).forward slot.castSucc
    have ends := quadrilateral_endpoints source cut corner
    rw [← quadrilateralFaces_key source cut forward face slot] at ends
    exact ⟨order.forward (Quadrilateral.endpoints corner).1,
      order.forward (Quadrilateral.endpoints corner).2, ends⟩

/-- The slot-zero key joins all triangles emitted by one original tetrahedron. -/
public theorem prepare_first_key (tetrahedron : Fin 4 → Fin ambientCount) (values : Fin ambientCount → Rational)
    (positions : Fin ambientCount → Vector3 Rational) (labels : Fin 4 → Bool)
    (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    let inventory := prepare tetrahedron values positions labels negative positive nonzero
    ∀ first last : Fin inventory.faceCount, inventory.keys first 0 = inventory.keys last 0 := by
  dsimp only
  unfold prepare
  dsimp only
  cases SectionCase.classify (fun index => values (tetrahedron index)) labels negative positive with
  | negative _ => intro first; exact Fin.elim0 first
  | positive _ => intro first; exact Fin.elim0 first
  | negativeApex _ _ => intro first last; rfl
  | positiveApex _ _ => intro first last; rfl
  | quadrilateral order cut =>
    intro first last
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    change quadrilateralFaces source cut forward first 0 = quadrilateralFaces source cut forward last 0
    have read (face : Fin 2) :
        quadrilateralFaces source cut forward face 0 = quadrilateral source cut 0 := by
      rw [quadrilateralFaces_key]
      change quadrilateral source cut ((quadrilateralOrder forward face).forward 0) = _
      rw [quadrilateralOrder_zero]
    exact (read first).trans (read last).symm

/-- In a section with a negative apex, a negative vertex is the original apex. -/
private theorem negative_apex_index {sourceValues : Fin 4 → Rational} (cut : TriangleSection sourceValues) :
    ∀ index, sourceValues index < 0 → index = 0 :=
  Fin.cases (fun _ => rfl) (fun index sign => (sign.2 (cut.positive index).le).elim)

/-- In a section with a positive apex, a positive vertex is the original apex. -/
private theorem positive_apex_index {sourceValues : Fin 4 → Rational}
    (cut : TriangleSection (fun index => -sourceValues index)) :
    ∀ index, 0 < sourceValues index → index = 0 :=
  Fin.cases (fun _ => rfl) (fun index sign => (sign.2 (cut.tail_negative index).le).elim)

/-- A different original vertex in an apex section is one of its three tail positions. -/
private theorem tail_index :
    ∀ index : Fin 4, index ≠ 0 → ∃ tail : Fin 3, tail.succ = index :=
  Fin.cases (fun distinct => (distinct rfl).elim) (fun index _ => ⟨index, rfl⟩)

/-- Each pair of opposite signs in the ordered quadrilateral selects one of its four retained edge keys. -/
private theorem quadrilateral_edge_index {sourceValues : Fin 4 → Rational} (cut : Quadrilateral sourceValues)
    (first last : Fin 4) (negative : sourceValues first < 0) (positive : 0 < sourceValues last) :
    ∃ corner : Fin 4, Quadrilateral.endpoints corner = (first, last) := by
  have choice : ∀ index : Fin 4, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  have start : first = 0 ∨ first = 1 := by
    rcases choice first with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (negative.2 cut.positiveTwo.le).elim
    · exact (negative.2 cut.positiveThree.le).elim
  have stop : last = 2 ∨ last = 3 := by
    rcases choice last with rfl | rfl | rfl | rfl
    · exact (positive.2 cut.negativeZero.le).elim
    · exact (positive.2 cut.negativeOne.le).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases start with rfl | rfl <;> rcases stop with rfl | rfl
  · exact ⟨0, Quadrilateral.endpoints_eq.1⟩
  · exact ⟨1, Quadrilateral.endpoints_eq.2.1⟩
  · exact ⟨2, Quadrilateral.endpoints_eq.2.2.1⟩
  · exact ⟨3, Quadrilateral.endpoints_eq.2.2.2⟩

/-- An original crossing edge can be read in some emitted triangle of its original tetrahedron.

The key keeps the exact original start and finish, including under the
outward cyclic order and either diagonal triangle of a mixed section.
-/
public theorem prepare_contains_key (tetrahedron : Fin 4 → Fin ambientCount)
    (values : Fin ambientCount → Rational) (positions : Fin ambientCount → Vector3 Rational)
    (labels : Fin 4 → Bool) (negative : ∀ index, labels index = false → values (tetrahedron index) < 0)
    (positive : ∀ index, labels index = true → 0 < values (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0)
    (key : EdgeRoot values) (first last : Fin 4)
    (start : key.val.start = tetrahedron first) (finish : key.val.finish = tetrahedron last) :
    let inventory := prepare tetrahedron values positions labels negative positive nonzero
    ∃ (face : Fin inventory.faceCount) (slot : Fin 3), inventory.keys face slot = key := by
  have firstSign : values (tetrahedron first) < 0 := start ▸ key.property.1
  have lastSign : 0 < values (tetrahedron last) := finish ▸ key.property.2
  have original (order : Bijection 4 4) (index : Fin 4) :
      tetrahedron (order.forward (order.backward index)) = tetrahedron index :=
    congrArg tetrahedron (order.forward_backward index)
  have equal (other : EdgeRoot values) (starts : other.val.start = tetrahedron first)
      (ends : other.val.finish = tetrahedron last) : other = key :=
    Subtype.ext (Purelib.Topology.Mesh.EdgeCancellation.edge_eq_of_endpoints
      (starts.trans start.symm) (ends.trans finish.symm))
  dsimp only
  unfold prepare
  dsimp only
  cases SectionCase.classify (fun index => values (tetrahedron index)) labels negative positive with
  | negative signed => exact (lastSign.2 (signed last).le).elim
  | positive signed => exact (firstSign.2 (signed first).le).elim
  | negativeApex order cut =>
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    have apex := negative_apex_index cut (order.backward first) ((original order first).symm ▸ firstSign)
    have endSign : 0 < values (source (order.backward last)) := by
      change 0 < values (tetrahedron (order.forward (order.backward last)))
      rw [original order last]
      exact lastSign
    have endDistinct : order.backward last ≠ 0 := by
      intro same
      rw [same] at endSign
      exact endSign.2 cut.negative.le
    obtain ⟨tail, tail_eq⟩ := tail_index (order.backward last) endDistinct
    let slot := (triangleOrder forward).backward tail
    refine ⟨(0 : Fin 1), slot, ?_⟩
    change triangleFace source cut forward slot = key
    rw [triangleFace_key, (triangleOrder forward).forward_backward]
    have edges := triangle_endpoints source cut tail
    exact equal _ (edges.1.trans ((congrArg source apex.symm).trans (original order first)))
      (edges.2.trans ((congrArg source tail_eq).trans (original order last)))
  | positiveApex order cut =>
    let source := fun index => tetrahedron (order.forward index)
    let forward := !(decide (0 < tetrahedronDeterminant source positions))
    have apex := positive_apex_index cut (order.backward last) ((original order last).symm ▸ lastSign)
    have startSign : values (source (order.backward first)) < 0 := by
      change values (tetrahedron (order.forward (order.backward first))) < 0
      rw [original order first]
      exact firstSign
    have startDistinct : order.backward first ≠ 0 := by
      intro same
      rw [same] at startSign
      exact startSign.2 cut.apex_positive.le
    obtain ⟨tail, tail_eq⟩ := tail_index (order.backward first) startDistinct
    let slot := (triangleOrder forward).backward tail
    refine ⟨(0 : Fin 1), slot, ?_⟩
    change positiveTriangleFace source cut forward slot = key
    rw [positiveTriangleFace_key, (triangleOrder forward).forward_backward]
    have edges := positiveTriangle_endpoints source cut tail
    exact equal _ (edges.1.trans ((congrArg source tail_eq).trans (original order first)))
      (edges.2.trans ((congrArg source apex.symm).trans (original order last)))
  | quadrilateral order cut =>
    let source := fun index => tetrahedron (order.forward index)
    let forward := decide (0 < tetrahedronDeterminant source positions)
    obtain ⟨corner, endpoints⟩ := quadrilateral_edge_index cut (order.backward first) (order.backward last)
      ((original order first).symm ▸ firstSign) ((original order last).symm ▸ lastSign)
    obtain ⟨face, slot, read⟩ := quadrilateralOrder_covers forward corner
    refine ⟨face, slot, ?_⟩
    change quadrilateralFaces source cut forward face slot = key
    rw [quadrilateralFaces_key, read]
    have edges := quadrilateral_endpoints source cut corner
    exact equal _ (edges.1.trans ((congrArg (fun pair => source pair.1) endpoints).trans (original order first)))
      (edges.2.trans ((congrArg (fun pair => source pair.2) endpoints).trans (original order last)))

end SectionInventory

end Purelib.Geometry.Surfaces.Implicit
