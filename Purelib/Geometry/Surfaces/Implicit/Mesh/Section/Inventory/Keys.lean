module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Flatten
-- Read the original section cases and their endpoint constructors without changing either implementation.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Inventory
-- Read the original flattened indexed source at the same cached face index.
import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.Classification
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section -- shake: keep
import Purelib.Geometry.Surfaces.Implicit.Mesh.Edge
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic

/-! # Original cyclic endpoint names under stable tetrahedral signs -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInventory

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Tetrahedron (SectionCase)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Polygon
open EdgeRoot (tetrahedronDeterminant)

variable {ambientCount : Nat} {tetrahedron : Fin 4 → Fin ambientCount}
  {values : Fin ambientCount → Rational} {positions : Fin ambientCount → Vector3 Rational}

/-- Erase the crossing values and keep every original oriented endpoint key in local face order. -/
public def keyWord (inventory : SectionInventory tetrahedron values positions) :
    List (Fin 3 → Stokes.OrientedEdge ambientCount) :=
  List.ofFn fun face slot => (inventory.keys face slot).val

/-- With the same original four labels, the local generator preserves its entire oriented endpoint word.

Values may vary independently. The comparison uses the original
sorting network and the original determinant orientation, so it keeps
the diagonal and every repeated key occurrence of a mixed section.
-/
public theorem prepare_keyWord_eq (tetrahedron : Fin 4 → Fin ambientCount)
    (left right : Fin ambientCount → Rational) (positions : Fin ambientCount → Vector3 Rational)
    (leftLabels rightLabels : Fin 4 → Bool) (stable : ∀ index, leftLabels index = rightLabels index)
    (leftNegative : ∀ index, leftLabels index = false → left (tetrahedron index) < 0)
    (leftPositive : ∀ index, leftLabels index = true → 0 < left (tetrahedron index))
    (rightNegative : ∀ index, rightLabels index = false → right (tetrahedron index) < 0)
    (rightPositive : ∀ index, rightLabels index = true → 0 < right (tetrahedron index))
    (nonzero : tetrahedronDeterminant tetrahedron positions ≠ 0) :
    (prepare tetrahedron left positions leftLabels leftNegative leftPositive nonzero).keyWord =
      (prepare tetrahedron right positions rightLabels rightNegative rightPositive nonzero).keyWord := by
  have reclassified := SectionCase.classify_eq_of_labels (fun index => right (tetrahedron index))
    leftLabels rightLabels stable
    (fun index label => rightNegative index ((stable index).symm.trans label))
    (fun index label => rightPositive index ((stable index).symm.trans label))
    rightNegative rightPositive
  unfold prepare
  dsimp only
  rw [← reclassified]
  rcases SectionCase.classify_same_branch _ _ leftLabels leftNegative leftPositive
      (fun index label => rightNegative index ((stable index).symm.trans label))
      (fun index label => rightPositive index ((stable index).symm.trans label)) with
    ⟨_, _, hl, hr⟩ | ⟨_, _, hl, hr⟩ | ⟨_, _, _, hl, hr⟩ | ⟨_, _, _, hl, hr⟩ | ⟨_, _, _, hl, hr⟩ <;>
    rw [hl, hr] <;> rfl

namespace Flattened

variable {cellCount : Nat} {tetrahedra : Fin cellCount → Fin 4 → Fin ambientCount}
  {bank : DependentVector fun cell => SectionInventory (tetrahedra cell) values positions}

/-- Erase crossing values along the actual flattened source while keeping each cyclic key triple. -/
public def keyWord (flat : Flattened bank) : List (Fin 3 → Stokes.OrientedEdge ambientCount) :=
  flat.faces.map fun row slot => (row slot).val

/-- The exact key word concatenates the original local cyclic words in their original row order. -/
public theorem keyWord_eq (flat : Flattened bank) :
    flat.keyWord = (List.ofFn fun cell => (bank.get cell).keyWord).flatten := by
  unfold keyWord
  rw [flat.faces_eq, Flatten.map_flatten, flat.blocks_eq, OfFn.Basic.map_ofFn]
  apply congrArg List.flatten
  apply OfFn.Basic.ofFn_congr
  intro cell
  exact OfFn.Basic.map_ofFn

/-- The original key word has one row per exact flattened face position. -/
public theorem keyWord_length (flat : Flattened bank) : flat.keyWord.length = flat.faceCount :=
  Map.length_map _ _

/-- Each slot of the flattened key word reads that original source occurrence's ordered ambient edge. -/
public theorem keyWord_source (flat : Flattened bank) (face : Fin flat.faceCount) (slot : Fin 3) :
    (flat.keyWord[face.val]'(flat.keyWord_length.symm ▸ face.isLt)) slot = (flat.source face slot).val := by
  unfold keyWord
  exact congrArg (fun row : Fin 3 → Stokes.OrientedEdge ambientCount => row slot)
    (Map.getElem_map (fun (row : Fin 3 → EdgeRoot values) index => (row index).val) flat.faces face.val face.isLt _)

end Flattened

end Purelib.Geometry.Surfaces.Implicit.SectionInventory
