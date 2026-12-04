module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Ambient
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Inventory
public import Purelib.Data.Vector.Dependent
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge

/-!
# Linear sections of a resolved implicit partition

The local face generator consumes the same original ambient samples
used by the section inspections. Every leaf tetrahedron receives its
complete oriented triangle inventory at those original values.
-/

namespace Purelib.Geometry.Surfaces.Implicit.AmbientVertices.Samples

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron
  (Barycentric SectionCoordinates orientationDeterminant orientationDeterminant_congr)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation (Corner)
open EdgeRoot (tetrahedronDeterminant)

variable {box : Box} {partition : box.Partition} {ambient : AmbientVertices partition}
  {equation : Sparse Rational 3}

/-- The oriented linear sections of all original tetrahedra at the same ambient readings. -/
public abbrev InventoryBank (samples : Samples ambient equation) :=
  DependentVector (fun cell : Index partition =>
    SectionInventory (ambient.proposal.corner cell) samples.values.get ambient.proposal.positions)

/-- Generate the whole original section inventory from the retained resolved inspections. -/
public def sectionInventories (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) : samples.InventoryBank :=
  DependentVector.ofFn fun cell => by
    let leaf := divNat cell
    let index := modNat cell
    let readings := samples.readings leaf index
    have pack : Fin.mkDivMod leaf index = cell := mkDivMod_divNat_modNat cell
    have value (vertex : Fin 4) :
        readings.value vertex = samples.values.get (ambient.proposal.corner cell vertex) := by
      rw [samples.readings_value, pack]
    have properLeaf := partition.leaf_proper proper (List.getElem_mem leaf.isLt)
    have nonzero := (partition.leaves.get leaf).tetrahedron_orientationDeterminant_ne_zero properLeaf index
    rw [← vertices_mkDivMod partition leaf index, pack] at nonzero
    have determinant :
        tetrahedronDeterminant (ambient.proposal.corner cell) ambient.proposal.positions =
          orientationDeterminant (vertices partition cell) :=
      orientationDeterminant_congr (ambient.vertex_eq cell)
    apply SectionInventory.prepare _ _ _ readings.label ?_ ?_ (determinant.symm ▸ nonzero)
    · intro vertex label
      rw [← value vertex]
      exact readings.negative vertex label (samples.readings_nonzero volume original ready leaf index vertex)
    · intro vertex label
      rw [← value vertex]
      exact readings.positive vertex label

/-- The selected bank's emitted keys retain endpoints from the same original tetrahedral row. -/
public theorem sectionInventories_key_endpoints (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) (cell : Index partition) :
    let inventory := (samples.sectionInventories proper volume original ready).get cell
    ∀ (face : Fin inventory.faceCount) (slot : Fin 3), ∃ first last : Fin 4,
      (inventory.keys face slot).val.start = ambient.proposal.corner cell first ∧
        (inventory.keys face slot).val.finish = ambient.proposal.corner cell last := by
  unfold sectionInventories
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_key_endpoints _ _ _ _ _ _ _

/-- Two triangles in the same original indexed cell retain the same slot-zero key. -/
public theorem sectionInventories_first_key (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) (cell : Index partition) :
    let inventory := (samples.sectionInventories proper volume original ready).get cell
    ∀ first last : Fin inventory.faceCount, inventory.keys first 0 = inventory.keys last 0 := by
  unfold sectionInventories
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_first_key _ _ _ _ _ _ _

/-- A proper original tetrahedron has distinct ambient vertex indices. -/
private theorem ambientCorner_injective (proper : box.Proper) (cell : Index partition) :
    Function.Injective (ambient.proposal.corner cell) := by
  intro first last same
  let leaf := partition.leaves.get (divNat cell)
  let index := modNat cell
  have read : vertices partition cell = leaf.tetrahedronVertices index :=
    (congrArg (vertices partition) (mkDivMod_divNat_modNat cell)).symm.trans
      (vertices_mkDivMod partition (divNat cell) index)
  have spatial := (ambient.vertex_eq cell first).symm.trans
    ((congrArg ambient.proposal.positions same).trans (ambient.vertex_eq cell last))
  have point : (Barycentric.vertex first).position (leaf.tetrahedronVertices index) =
      (Barycentric.vertex last).position (leaf.tetrahedronVertices index) :=
    (Barycentric.vertex_position first _).trans (((congrFun read first).symm.trans spatial).trans
      ((congrFun read last).trans (Barycentric.vertex_position last _).symm))
  have properLeaf := partition.leaf_proper proper (List.getElem_mem (divNat cell).isLt)
  have weight := leaf.tetrahedron_weight_unique_of_position_eq properLeaf index point first
  rw [Barycentric.vertex_weight, Barycentric.vertex_weight, ite_eq_left rfl] at weight
  by_cases equal : first = last
  · exact equal
  · rw [ite_eq_right equal] at weight
    exact ((by decide : (1 : Rational) ≠ 0) weight).elim

/-- The original cached inventory uses each directed key pair at a unique local face slot. -/
public theorem sectionInventories_directedKeys_injective (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) (cell : Index partition) :
    let inventory := (samples.sectionInventories proper volume original ready).get cell
    ∀ (first last : Fin inventory.faceCount) (a b : Fin 3),
      inventory.keys first a = inventory.keys last b →
      inventory.keys first (Corner.nextPosition a) = inventory.keys last (Corner.nextPosition b) →
      first = last ∧ a = b := by
  unfold sectionInventories
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_directedKeys_injective _ _ _ _ _ _ _ (ambientCorner_injective proper cell)

/-- Local reversed cached section edges use four distinct original ambient vertices. -/
public theorem sectionInventories_reversedKeys_four (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) (cell : Index partition) :
    let inventory := (samples.sectionInventories proper volume original ready).get cell
    ∀ (first last : Fin inventory.faceCount) (a b : Fin 3),
      inventory.keys first a = inventory.keys last (Corner.nextPosition b) →
      inventory.keys first (Corner.nextPosition a) = inventory.keys last b →
      (inventory.keys first a).val.start ≠ (inventory.keys first (Corner.nextPosition a)).val.start ∧
      (inventory.keys first a).val.finish ≠ (inventory.keys first (Corner.nextPosition a)).val.finish := by
  unfold sectionInventories
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_reversedKeys_four _ _ _ _ _ _ _ (ambientCorner_injective proper cell)

/-- A coincidence in distinct faces of one cached tetrahedron lies on its original diagonal. -/
public theorem sectionInventories_diagonalContact (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) (cell : Index partition) :
    let inventory := (samples.sectionInventories proper volume original ready).get cell
    ∀ (first last : Fin inventory.faceCount), first ≠ last →
      ∀ (a b : Barycentric) (left : SectionCoordinates a (inventory.originalCorner first))
        (right : SectionCoordinates b (inventory.originalCorner last)),
        (∀ slot, a.weight slot = b.weight slot) → inventory.DiagonalContact first last left.val right.val := by
  unfold sectionInventories
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_diagonalContact _ _ _ _ _ _ _

/-- A signed key whose endpoints occur in a cell appears in its original section inventory. -/
public theorem sectionInventories_contains_key (samples : Samples ambient equation) (proper : box.Proper)
    (volume : SectionVolume equation partition)
    (original : ∀ leaf index, ((volume.get leaf).get index).readings = samples.readings leaf index)
    (ready : ∀ leaf, volume.LeafResolved leaf) (cell : Index partition)
    (key : EdgeRoot samples.values.get) (first last : Fin 4)
    (start : key.val.start = ambient.proposal.corner cell first)
    (finish : key.val.finish = ambient.proposal.corner cell last) :
    let inventory := (samples.sectionInventories proper volume original ready).get cell
    ∃ (face : Fin inventory.faceCount) (slot : Fin 3), inventory.keys face slot = key := by
  unfold sectionInventories
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_contains_key _ _ _ _ _ _ _ key first last start finish

/-- Locate the projected point in its original emitted section triangle. -/
public def locateImage (samples : Samples ambient equation) (bank : samples.InventoryBank)
    {volume : SectionVolume equation partition}
    {point : Fin 3 → Rational} (located : SectionVolume.FiberLocation volume point) :
    let cell := Fin.mkDivMod located.leaf located.tetrahedron.index
    let inventory := bank.get cell
    (face : Fin inventory.faceCount) × SectionCoordinates located.linearPoint.val (inventory.originalCorner face) := by
  let cell := Fin.mkDivMod located.leaf located.tetrahedron.index
  let localReadings := samples.readings located.leaf located.tetrahedron.index
  let image := located.linearPoint
  have reads (vertex : Fin 4) :
      samples.values.get (ambient.proposal.corner cell vertex) = located.readings.value vertex :=
    (samples.readings_value located.leaf located.tetrahedron.index vertex).symm.trans
      ((localReadings.value_eq vertex).trans (located.readings.value_eq vertex).symm)
  have zero : image.val.affine (fun vertex => samples.values.get (ambient.proposal.corner cell vertex)) = 0 :=
    (sumFin_congr (fun vertex => congrArg (fun value => image.val.weight vertex * value) (reads vertex))).trans
      image.property.2
  exact (bank.get cell).locateOriginal image.val zero

end Purelib.Geometry.Surfaces.Implicit.AmbientVertices.Samples
