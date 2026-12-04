module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy.Cell
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.LeafPlane
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin
import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Tactic.Ring

/-! # Read both original sampled fields across common tetrahedral diagonals when the parent leaves are affine -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index Location vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {leaf : Fin shared.partition.leaves.length}

/-- The actual common weighted point lies in its exact common box leaf. -/
public theorem pointAt_inside (saved : Samples source target shared) (cell : Index shared.partition)
    (weights : Barycentric) :
    (shared.partition.leaves.get (divNat cell)).Contains (Parent.pointAt (saved.cellCorners cell) weights) := by
  let child := shared.partition.leaves.get (divNat cell)
  have indexed := (congrArg (vertices shared.partition) (mkDivMod_divNat_modNat cell)).symm.trans
    (vertices_mkDivMod shared.partition (divNat cell) (modNat cell))
  intro axis
  let coordinate := fun slot => child.tetrahedronCoordinate (modNat cell) axis slot
  have corner (slot : Fin 4) : spatialCoordinate (saved.cellCorners cell slot) axis = coordinate slot := by
    have read := (saved.cellCorners_eq cell slot).trans (congrFun indexed slot)
    rw [read, child.tetrahedronVertices_eq]
    exact spatialCoordinate_assembled (fun a => child.tetrahedronCoordinate (modNat cell) a slot) axis
  have read : Parent.pointAt (saved.cellCorners cell) weights axis = weights.affine coordinate :=
    sumFin_congr fun slot => congrArg (fun scalar => weights.weight slot * scalar) (corner slot)
  exact read.symm ▸ child.tetrahedron_contains (modNat cell) weights axis

set_option genInjectivity false in
/-- Both actual original enclosing leaves have one checked affine extension throughout. -/
public structure LeafParents (saved : Samples source target shared) (leaf : Fin shared.partition.leaves.length) where
  /-- The first sampled field is affine throughout its original enclosing leaf. -/
  firstPlane : LeafPlane source (shared.firstParents leaf).val
  /-- The last sampled field is affine throughout its original enclosing leaf. -/
  lastPlane : LeafPlane target (shared.lastParents leaf).val

set_option genInjectivity false in
/-- Exact common-leaf plane agreement or an actual different original parent plane. -/
public inductive LeafOutcome (saved : Samples source target shared) (leaf : Fin shared.partition.leaves.length) where
  /-- Both actual original enclosing leaves have one common affine plane each. -/
  | affine (ready : LeafParents saved leaf)
  /-- An original first tetrahedron differs from the first original representative. -/
  | firstDifferent (index : Fin 6) (failed : source.affineExtensionPlane (shared.firstParents leaf).val index ≠
      source.affineExtensionPlane (shared.firstParents leaf).val 0)
  /-- The first leaf is affine but the named original last tetrahedron differs from its representative. -/
  | lastDifferent (firstPlane : LeafPlane source (shared.firstParents leaf).val) (index : Fin 6)
      (failed : target.affineExtensionPlane (shared.lastParents leaf).val index ≠
        target.affineExtensionPlane (shared.lastParents leaf).val 0)

/-- Reuse each original box parent and check exact redundancy of its tetrahedral diagonals. -/
public def inspectLeaf (saved : Samples source target shared) (leaf : Fin shared.partition.leaves.length) :
    LeafOutcome saved leaf :=
  match LeafPlane.inspect source (shared.firstParents leaf).val with
  | .different plane index failed => .firstDifferent index (plane.property ▸ failed)
  | .affine initial =>
    match LeafPlane.inspect target (shared.lastParents leaf).val with
    | .different plane index failed => .lastDifferent initial index (plane.property ▸ failed)
    | .affine final => .affine ⟨initial, final⟩

namespace LeafParents

/-- Place a common point in the actual original first leaf, retaining its selected tetrahedron. -/
public def firstAt (_ready : LeafParents saved leaf) (proper : box.Proper) (point : Fin 3 → Rational)
    (inside : (shared.partition.leaves.get leaf).Contains point) : Location first point :=
  let original := shared.firstParents leaf
  ⟨original.val, (first.leaves.get original.val).locateTetrahedron
    (first.leaf_proper proper (List.getElem_mem original.val.isLt)) point (original.property.contains inside)⟩

/-- Place a common point in the actual original last leaf, retaining its selected tetrahedron. -/
public def lastAt (_ready : LeafParents saved leaf) (proper : box.Proper) (point : Fin 3 → Rational)
    (inside : (shared.partition.leaves.get leaf).Contains point) : Location last point :=
  let original := shared.lastParents leaf
  ⟨original.val, (last.leaves.get original.val).locateTetrahedron
    (last.leaf_proper proper (List.getElem_mem original.val.isLt)) point (original.property.contains inside)⟩

/-- The located first sample uses its exact original whole-leaf affine extension. -/
public theorem firstValue_eq (ready : LeafParents saved leaf) (proper : box.Proper) (point : Fin 3 → Rational)
    (inside : (shared.partition.leaves.get leaf).Contains point) :
    source.affineValue (ready.firstAt proper point inside) =
      source.affineExtension (shared.firstParents leaf).val 0 point :=
  ready.firstPlane.value_eq proper (ready.firstAt proper point inside).2

/-- The located last sample uses its exact original whole-leaf affine extension. -/
public theorem lastValue_eq (ready : LeafParents saved leaf) (proper : box.Proper) (point : Fin 3 → Rational)
    (inside : (shared.partition.leaves.get leaf).Contains point) :
    target.affineValue (ready.lastAt proper point inside) =
      target.affineExtension (shared.lastParents leaf).val 0 point :=
  ready.lastPlane.value_eq proper (ready.lastAt proper point inside).2

/-- Exact shared-leaf affinity recovers the same physical blend even when the two original diagonals cross.

Every common vertex is read using its original ambient index and its
actual original samples. At the common weighted point each original
tetrahedral location is constructed independently in its own leaf.
-/
public theorem value_at (cell : Index shared.partition) (ready : LeafParents saved (divNat cell))
    (proper : box.Proper) (firstFaces : CheckedFaces first) (lastFaces : CheckedFaces last)
    (weights : Barycentric) (time : Rational) :
    let point := Parent.pointAt (saved.cellCorners cell) weights
    let inside := saved.pointAt_inside cell weights
    value (source.affineValue (ready.firstAt proper point inside))
      (target.affineValue (ready.lastAt proper point inside))
      time = weights.affine (fun slot =>
        let row := saved.readings.get (saved.ambient.proposal.corner cell slot)
        value row.firstValue row.lastValue time) := by
  let point := Parent.pointAt (saved.cellCorners cell) weights
  let inside := saved.pointAt_inside cell weights
  let originalFirst := (shared.firstParents (divNat cell)).val
  let originalLast := (shared.lastParents (divNat cell)).val
  let reading := fun slot => saved.readings.get (saved.ambient.proposal.corner cell slot)
  change value (source.affineValue (ready.firstAt proper point inside))
    (target.affineValue (ready.lastAt proper point inside)) time = _
  rw [ready.firstValue_eq proper point inside, ready.lastValue_eq proper point inside]
  unfold point
  rw [affineExtension_atWeights, affineExtension_atWeights]
  unfold Barycentric.affine value
  rw [← sumFin_sub, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro slot
  let weightsAtVertex := Barycentric.vertex slot
  have vertexEq (axis : Fin 3) : Parent.pointAt (saved.cellCorners cell) weightsAtVertex axis =
      spatialCoordinate (saved.cellCorners cell slot) axis :=
    Barycentric.vertex_affine slot _
  let firstCorner := (ready.firstAt proper _ (saved.pointAt_inside cell weightsAtVertex)).ofEqualCoordinates vertexEq
  let lastCorner := (ready.lastAt proper _ (saved.pointAt_inside cell weightsAtVertex)).ofEqualCoordinates vertexEq
  have firstRead := ((reading slot).firstValue_eq_at proper firstFaces firstCorner).trans
    (ready.firstPlane.value_eq proper firstCorner.2)
  have lastRead := ((reading slot).lastValue_eq_at proper lastFaces lastCorner).trans
    (ready.lastPlane.value_eq proper lastCorner.2)
  change _ = weights.weight slot * ((reading slot).firstValue +
    time * ((reading slot).lastValue - (reading slot).firstValue))
  rw [firstRead, lastRead]
  let firstValue := source.affineExtension originalFirst 0 (spatialCoordinate (saved.cellCorners cell slot))
  let lastValue := target.affineExtension originalLast 0 (spatialCoordinate (saved.cellCorners cell slot))
  let weight := weights.weight slot
  change weight * firstValue + time * (weight * lastValue - weight * firstValue) =
    weight * (firstValue + time * (lastValue - firstValue))
  ring1

end LeafParents
end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
