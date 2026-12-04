module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Inventory
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Flatten.Occurrence
import Purelib.Data.List.OfFn.Basic

/-!
# Ordered faces of a bank of tetrahedral sections

The original tetrahedral row and the original local face determine one
global face occurrence. The stored source keeps each face's oriented keys
in that order and supports recovering the two original indices.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInventory

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {ambientCount cellCount : Nat} {tetrahedra : Fin cellCount → Fin 4 → Fin ambientCount}
  {values : Fin ambientCount → Rational} {positions : Fin ambientCount → Vector3 Rational}
  (bank : DependentVector fun cell => SectionInventory (tetrahedra cell) values positions)

set_option genInjectivity false in
/-- Store the exact ordered face table of the original sectional bank.

Each block keeps one original tetrahedron's cyclic edge-key triples.
The whole table stores their ordered concatenation for repeated mesh reads.
-/
public structure Flattened where
  /-- The cached triangle blocks, including empty original rows. -/
  blocks : List (List (Fin 3 → EdgeRoot values))
  /-- Each block enumerates the exact original local faces in order. -/
  blocks_eq : blocks = List.ofFn (fun cell => List.ofFn (bank.get cell).keys)
  /-- The cached whole table of triangle occurrences. -/
  faces : List (Fin 3 → EdgeRoot values)
  /-- The whole table follows the exact original block order. -/
  faces_eq : faces = blocks.flatten

/-- Materialize the original sectional bank's complete ordered face source. -/
public def flatten : Flattened bank :=
  let blocks := List.ofFn (fun cell => List.ofFn (bank.get cell).keys)
  ⟨blocks, rfl, blocks.flatten, rfl⟩

namespace Flattened

variable {bank}
  (flat : Flattened bank)

/-- The number of retained global face occurrences. -/
@[expose] public def faceCount : Nat := flat.faces.length

/-- Read the whole source in the order required by an indexed mesh proposal. -/
@[expose] public def source (index : Fin flat.faceCount) : Fin 3 → EdgeRoot values :=
  flat.faces[index.val]'index.isLt

/-- The block table has one row for every original tetrahedron. -/
private theorem blocks_length : flat.blocks.length = cellCount :=
  (congrArg List.length flat.blocks_eq).trans OfFn.Basic.length_ofFn

/-- A block index with the same natural value as its original tetrahedral index. -/
private def blockIndex (cell : Fin cellCount) : Fin flat.blocks.length :=
  Fin.cast flat.blocks_length.symm cell

/-- The indexed stored row is the exact original local triangle table. -/
private theorem block_eq (cell : Fin cellCount) :
    flat.blocks[(flat.blockIndex cell).val]'(flat.blockIndex cell).isLt = List.ofFn (bank.get cell).keys :=
  (getElem_congr flat.blocks_eq rfl _).trans (OfFn.Basic.getElem_ofFn _ cell _)

/-- The row bound transports the original local index without changing its value. -/
private theorem block_length (cell : Fin cellCount) :
    (flat.blocks[(flat.blockIndex cell).val]'(flat.blockIndex cell).isLt).length = (bank.get cell).faceCount :=
  (congrArg List.length (flat.block_eq cell)).trans OfFn.Basic.length_ofFn

/-- The cached global table has the size of the original ordered concatenation. -/
private theorem faces_length : flat.faceCount = flat.blocks.flatten.length :=
  congrArg List.length flat.faces_eq

/-- A read of the cached face is a read at the same exact flattened occurrence. -/
private theorem source_eq (index : Fin flat.faceCount) :
    flat.source index = flat.blocks.flatten[index.val]'(Fin.cast flat.faces_length index).isLt :=
  getElem_congr flat.faces_eq rfl index.isLt

/-- Read an original tetrahedral face at its global occurrence.

The result contains the exact source triple and the original row's
prefix offset, including any intervening empty rows.
-/
public def position (cell : Fin cellCount) (face : Fin (bank.get cell).faceCount) :
    { index : Fin flat.faceCount // flat.source index = (bank.get cell).keys face ∧
      index.val = (flat.blocks.take cell.val).flatten.length + face.val } := by
  let localFace := Fin.cast (flat.block_length cell).symm face
  let placed := Flatten.position flat.blocks (flat.blockIndex cell) localFace
  let index := Fin.cast flat.faces_length.symm placed.val
  refine ⟨index, ?_, placed.property.2⟩
  exact (flat.source_eq index).trans (placed.property.1.trans
    ((getElem_congr (flat.block_eq cell) rfl localFace.isLt).trans
      (OfFn.Basic.getElem_ofFn (bank.get cell).keys face _)))

/-- Recover the original tetrahedron and local face of a global occurrence.

The selected indices keep the same key triple and exact offset as the
global table entry. Their computation uses the original ordered blocks.
-/
public def locate (index : Fin flat.faceCount) :
    (cell : Fin cellCount) ×
      { face : Fin (bank.get cell).faceCount // flat.source index = (bank.get cell).keys face ∧
        index.val = (flat.blocks.take cell.val).flatten.length + face.val } := by
  let found := Flatten.locate flat.blocks (Fin.cast flat.faces_length index)
  let cell := Fin.cast flat.blocks_length found.1
  let face : Fin (bank.get cell).faceCount := Fin.cast (flat.block_length cell) found.2.val
  refine ⟨cell, ⟨face, ?_, found.2.property.2⟩⟩
  exact (flat.source_eq index).trans (found.2.property.1.trans
    ((getElem_congr (flat.block_eq cell) rfl found.2.val.isLt).trans
      (OfFn.Basic.getElem_ofFn (bank.get cell).keys face _)))

/-- Re-embedding an original face recovered from a global index gives that index. -/
public theorem position_locate (index : Fin flat.faceCount) :
    (flat.position (flat.locate index).1 (flat.locate index).2.val).val = index :=
  Fin.ext (((flat.position (flat.locate index).1 (flat.locate index).2.val).property.2).trans
    (flat.locate index).2.property.2.symm)

end Flattened

end Purelib.Geometry.Surfaces.Implicit.SectionInventory
