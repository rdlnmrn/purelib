module

public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Geometry.Space.Box.Tetrahedra
public import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin

/-!
# Pairwise intersections of a box partition's tetrahedra

Every pair uses the original leaf and tetrahedron indices. The finite
table checks all submitted planes and vertex matches, then reads the
verified face for any original pair.
-/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin (Check casesDependent divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space.Tetrahedron (CommonFace)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {box : Box}

/-- The original leaf and its tetrahedron, in leaf-major order. -/
public abbrev Index (partition : Partition box) := Fin (partition.leaves.length * 6)

/-- A spatial point located in one of the original partition tetrahedra. -/
public abbrev Location (partition : Partition box) (point : Fin 3 → Rational) :=
  (leaf : Fin partition.leaves.length) × (partition.leaves.get leaf).TetrahedronLocation point

/-- Use another exact spatial presentation of the same original location and weights. -/
@[expose] public def Location.ofEqualCoordinates {partition : Partition box} {first last : Fin 3 → Rational}
    (located : Location partition first) (same : ∀ axis, first axis = last axis) : Location partition last :=
  ⟨located.1, ⟨located.2.index, located.2.barycentric,
    located.2.readback.trans (Vector3.ext (same 0) (same 1) (same 2))⟩⟩

/-- Locate a spatial point in its original leaf and one original tetrahedron of that leaf. -/
public def locate (partition : Partition box) (proper : box.Proper) (point : Fin 3 → Rational)
    (inside : box.Contains point) : Location partition point :=
  let leaf := partition.locate point inside
  let child := partition.leaves.get leaf.val
  ⟨leaf.val, child.locateTetrahedron (partition.leaf_proper proper (List.getElem_mem leaf.val.isLt))
    point leaf.property⟩

/-- Read the original vertex family of the selected leaf tetrahedron. -/
public def vertices (partition : Partition box) (index : Index partition) : Fin 4 → Vector3 Rational :=
  (partition.leaves.get (divNat index)).tetrahedronVertices (modNat index)

/-- Packing a leaf index and a tetrahedron index retains exactly their original vertex family. -/
public theorem vertices_mkDivMod (partition : Partition box) (leaf : Fin partition.leaves.length)
    (index : Fin 6) :
    vertices partition (Fin.mkDivMod leaf index) = (partition.leaves.get leaf).tetrahedronVertices index := by
  unfold vertices
  rw [divNat_mkDivMod, modNat_mkDivMod]

/-- A checked input may supply one intersection proposal for every original pair. -/
public abbrev Proposals (partition : Partition box) :=
  (first last : Index partition) → CommonFace.Proposal (vertices partition first) (vertices partition last)

set_option genInjectivity false in
/-- The complete retained check of one pair in the original partition. -/
public structure Entry (partition : Partition box) (first last : Index partition) where
  /-- The submitted conditions for this original pair. -/
  proposal : CommonFace.Proposal (vertices partition first) (vertices partition last)
  /-- The retained checks of its submitted planes. -/
  attempt : proposal.Attempt
  /-- The result computed from those plane checks and this vertex match. -/
  outcome : proposal.Outcome attempt

/-- The original flattened row-major index of a tetrahedron pair. -/
private abbrev PairIndex (partition : Partition box) :=
  Fin ((partition.leaves.length * 6) * (partition.leaves.length * 6))

/-- The pair table keeps the original tetrahedra in both dimensions. -/
public abbrev Inspection (partition : Partition box) :=
  DependentVector (fun pair : Fin ((partition.leaves.length * 6) * (partition.leaves.length * 6)) =>
    Entry partition (divNat pair) (modNat pair))

/-- Materialize the original suffix using its natural offset rather than nested lookup callbacks. -/
private def inspectFrom (partition : Partition box)
    (evaluate : (pair : PairIndex partition) → Entry partition (divNat pair) (modNat pair)) :
    {length : Nat} → (indices : Fin length → PairIndex partition) → (offset : Nat) →
    (∀ index, (indices index).val = offset + index.val) →
    DependentVector (fun index => Entry partition (divNat (indices index)) (modNat (indices index)))
  | 0, _, _, _ => .nil
  | length + 1, indices, offset, indexed => by
    have start : (indices 0).val = offset := indexed 0
    let pair : PairIndex partition := ⟨offset, start ▸ (indices 0).isLt⟩
    have same : pair = indices 0 := Fin.ext start.symm
    have next (index : Fin length) : (indices index.succ).val = offset + 1 + index.val := by
      rw [indexed]
      change offset + (index.val + 1) = offset + 1 + index.val
      rw [Nat.add_succ, Nat.succ_add]
    exact .cons (same ▸ evaluate pair)
      (inspectFrom partition evaluate (fun index => indices index.succ) (offset + 1) next)

/-- Check each original pair and retain its submitted data and outcome. -/
public def inspect (partition : Partition box) (proposals : Proposals partition) : Inspection partition :=
  let leaves := partition.leaves
  let evaluate (pair : PairIndex partition) : Entry partition (divNat pair) (modNat pair) :=
    let first := divNat pair
    let last := modNat pair
    let firstBox := leaves.get (divNat first)
    let lastBox := leaves.get (divNat last)
    let left := firstBox.tetrahedronVertices (modNat first)
    let right := lastBox.tetrahedronVertices (modNat last)
    let proposal := proposals first last
    let attempt := @CommonFace.Proposal.inspect left right proposal
    ⟨proposal, attempt, @CommonFace.Proposal.verify left right proposal attempt⟩
  inspectFrom partition evaluate id 0 (fun index => (Nat.zero_add index.val).symm)

variable {partition : Partition box}

/-- Traverse the original stored pair entries in order and stop at the first unresolved one. -/
private def verifyEntries : {count : Nat} → {first last : Fin count → Index partition} →
    (entries : DependentVector (fun index => Entry partition (first index) (last index))) →
    Check (fun index => (entries.get index).outcome.Accepted)
  | _, _, _, .nil => .valid (fun index => Fin.elim0 index)
  | _, _, _, .cons entry tail =>
    if valid : entry.outcome.Accepted then
      match verifyEntries tail with
      | .valid rest => .valid (casesDependent valid rest)
      | .invalid index unresolved => .invalid index.succ unresolved
    else .invalid 0 valid

/-- Check all retained outcomes in pair order. A failure identifies the original unresolved pair. -/
public def verify (inspection : Inspection partition) :
    Check (fun pair => (inspection.get pair).outcome.Accepted) :=
  verifyEntries inspection

/-- Supply a checked common face at every pair of original tetrahedron indices. -/
public abbrev CheckedFaces (partition : Partition box) :=
  (first last : Index partition) → CommonFace (vertices partition first) (vertices partition last)

/-- Read the certified intersection for an arbitrary original pair. -/
public def checkedFace (inspection : Inspection partition)
    (ready : ∀ pair, (inspection.get pair).outcome.Accepted) (first last : Index partition) :
    CommonFace (vertices partition first) (vertices partition last) := by
  let pair := Fin.mkDivMod first last
  have face := ((inspection.get pair).outcome.checkedFace (ready pair)).val
  change CommonFace (vertices partition (divNat (Fin.mkDivMod first last)))
    (vertices partition (modNat (Fin.mkDivMod first last))) at face
  rw [divNat_mkDivMod, modNat_mkDivMod] at face
  exact face

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
