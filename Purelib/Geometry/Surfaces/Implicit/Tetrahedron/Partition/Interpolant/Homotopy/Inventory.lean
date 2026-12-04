module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Inventory.Keys
import Purelib.Data.Fin.Check
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Sign.Basic

/-! # Original tetrahedral section inventories at nonzero homotopy samples -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples

open Purelib.Data.Fin (Check divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Basic (sign sign_eq_neg_one_iff sign_eq_one_iff)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index vertices vertices_mkDivMod)
open Purelib.Geometry.Space.Tetrahedron (orientationDeterminant orientationDeterminant_congr)
open Purelib.Polynomial.Multivariate (Sparse)
open EdgeRoot (tetrahedronDeterminant)

variable {box : Box} {initial terminal : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation initial} {target : SectionVolume equation terminal}
  {shared : CommonRefinement initial terminal}

set_option genInjectivity false in
/-- The same original common vertex readings, evaluated once at the displayed time. -/
public structure AtTime (saved : Samples source target shared) (time : Rational) where
  /-- The retained original ambient sampled values. -/
  values : DependentVector (fun _ : Fin saved.ambient.proposal.count => Rational)
  /-- The values read back to the same original sample bank at the displayed time. -/
  value_eq : ∀ vertex, values.get vertex = saved.valueAt time vertex

/-- Compute the sampled value once at each original common ambient position. -/
public def atTime (saved : Samples source target shared) (time : Rational) : AtTime saved time :=
  ⟨DependentVector.ofFn (saved.valueAt time), DependentVector.ofFn_get _⟩

/-- The checked original ambient position bank has the exact nonzero orientation of each common tetrahedron. -/
private theorem orientation_ne_zero (saved : Samples source target shared) (proper : box.Proper)
    (cell : Index shared.partition) :
    tetrahedronDeterminant (saved.ambient.proposal.corner cell) saved.ambient.proposal.positions ≠ 0 := by
  rw [tetrahedronDeterminant, orientationDeterminant_congr (saved.ambient.vertex_eq cell)]
  let leaf := divNat cell
  let index := modNat cell
  have packed : Fin.mkDivMod leaf index = cell := mkDivMod_divNat_modNat cell
  let properLeaf := shared.partition.leaf_proper proper (List.getElem_mem leaf.isLt)
  have nonzero := (shared.partition.leaves.get leaf).tetrahedron_orientationDeterminant_ne_zero properLeaf index
  rw [← vertices_mkDivMod shared.partition leaf index, packed] at nonzero
  exact nonzero

namespace AtTime

variable {saved : Samples source target shared} {time : Rational}

/-- The finite bank of original triangular cuts at this time. -/
public abbrev Inventory (sample : AtTime saved time) :=
  DependentVector fun cell : Index shared.partition =>
    SectionInventory (saved.ambient.proposal.corner cell) sample.values.get saved.ambient.proposal.positions

/-- Read the actual positive label used by the original section inventory. -/
private def positiveLabel (sample : AtTime saved time) (vertex : Fin saved.ambient.proposal.count) : Bool :=
  decide (0 < sample.values.get vertex)

/-- Each positive original label reads a strict positive sample. -/
private theorem positive (sample : AtTime saved time) (vertex : Fin saved.ambient.proposal.count)
    (label : sample.positiveLabel vertex = true) : 0 < sample.values.get vertex :=
  of_decide_eq_true label

/-- With no original zero sample, each negative label reads a strict negative sample. -/
private theorem negative (sample : AtTime saved time) (nonzero : ∀ vertex, sample.values.get vertex ≠ 0)
    (vertex : Fin saved.ambient.proposal.count) (label : sample.positiveLabel vertex = false) :
    sample.values.get vertex < 0 := by
  have weak : sample.values.get vertex ≤ 0 := Arithmetic.le_of_not_gt_direct (of_decide_eq_false label)
  exact ⟨weak, fun backwards => nonzero vertex (Basic.le_antisymm _ _ weak backwards)⟩

/-- Use the same local section generator on every original common tetrahedron. -/
public def inventory (sample : AtTime saved time) (proper : box.Proper)
    (nonzero : ∀ vertex, sample.values.get vertex ≠ 0) : sample.Inventory :=
  DependentVector.ofFn fun cell =>
    let corners := saved.ambient.proposal.corner cell
    SectionInventory.prepare corners sample.values.get saved.ambient.proposal.positions
      (fun slot => sample.positiveLabel (corners slot))
      (fun slot => sample.negative nonzero (corners slot)) (fun slot => sample.positive (corners slot))
      (saved.orientation_ne_zero proper cell)

/-- The prepared local inventory contains every actual one of its original crossing edge keys. -/
public theorem inventory_contains (sample : AtTime saved time) (proper : box.Proper)
    (nonzero : ∀ vertex, sample.values.get vertex ≠ 0) (cell : Index shared.partition)
    (key : EdgeRoot sample.values.get) (start finish : Fin 4)
    (first : key.val.start = saved.ambient.proposal.corner cell start)
    (last : key.val.finish = saved.ambient.proposal.corner cell finish) :
    let inventory := (sample.inventory proper nonzero).get cell
    ∃ (face : Fin inventory.faceCount) (slot : Fin 3), inventory.keys face slot = key := by
  unfold inventory
  rw [DependentVector.ofFn_get]
  exact SectionInventory.prepare_contains_key _ _ _ _ _ _ _ _ _ _ first last

/-- A directed original edge crosses when its two actual samples carry opposite strict signs. -/
@[expose] public def Crosses (sample : AtTime saved time) (start finish : Fin saved.ambient.proposal.count) : Prop :=
  sample.values.get start < 0 ∧ 0 < sample.values.get finish

/-- Every original directed crossing is preserved on the same open phase. -/
public theorem crosses_of_same_signs (sample : AtTime saved time) {nextTime : Rational}
    (next : AtTime saved nextTime) (stable : ∀ vertex, saved.signAt time vertex = saved.signAt nextTime vertex)
    (start finish : Fin saved.ambient.proposal.count) :
    sample.Crosses start finish ↔ next.Crosses start finish := by
  have same (vertex : Fin saved.ambient.proposal.count) :
      sign (sample.values.get vertex) = sign (next.values.get vertex) := by
    rw [sample.value_eq, next.value_eq, ← saved.signAt_eq, ← saved.signAt_eq]
    exact stable vertex
  constructor
  · intro crossed
    exact ⟨sign_eq_neg_one_iff.mp ((same start).symm.trans (sign_eq_neg_one_iff.mpr crossed.1)),
      sign_eq_one_iff.mp ((same finish).symm.trans (sign_eq_one_iff.mpr crossed.2))⟩
  · intro crossed
    exact ⟨sign_eq_neg_one_iff.mp ((same start).trans (sign_eq_neg_one_iff.mpr crossed.1)),
      sign_eq_one_iff.mp ((same finish).trans (sign_eq_one_iff.mpr crossed.2))⟩

/-- Each original local endpoint word stays fixed when no original vertex changes its strict sign.

The actual crossing positions are still evaluated from their separate
cached sample banks. The cyclic triangle keys and the retained diagonal
of each quadrilateral depend only on the four original labels.
-/
public theorem keyWord_eq_of_same_signs (sample : AtTime saved time) {nextTime : Rational}
    (next : AtTime saved nextTime) (proper : box.Proper)
    (firstNonzero : ∀ vertex, sample.values.get vertex ≠ 0)
    (lastNonzero : ∀ vertex, next.values.get vertex ≠ 0)
    (stable : ∀ vertex, saved.signAt time vertex = saved.signAt nextTime vertex)
    (cell : Index shared.partition) :
    ((sample.inventory proper firstNonzero).get cell).keyWord =
      ((next.inventory proper lastNonzero).get cell).keyWord := by
  let corners := saved.ambient.proposal.corner cell
  have labels (vertex : Fin saved.ambient.proposal.count) :
      sample.positiveLabel vertex = next.positiveLabel vertex := by
    have same : sign (sample.values.get vertex) = sign (next.values.get vertex) := by
      rw [sample.value_eq, next.value_eq, ← saved.signAt_eq, ← saved.signAt_eq]
      exact stable vertex
    unfold positiveLabel
    by_cases positive : 0 < sample.values.get vertex
    · have right := sign_eq_one_iff.mp (same.symm.trans (sign_eq_one_iff.mpr positive))
      exact (decide_eq_true positive).trans (decide_eq_true right).symm
    · have right : ¬ 0 < next.values.get vertex :=
        fun rises => positive (sign_eq_one_iff.mp (same.trans (sign_eq_one_iff.mpr rises)))
      exact (decide_eq_false positive).trans (decide_eq_false right).symm
  unfold inventory
  rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact SectionInventory.prepare_keyWord_eq corners sample.values.get next.values.get
    saved.ambient.proposal.positions (fun slot => sample.positiveLabel (corners slot))
    (fun slot => next.positiveLabel (corners slot)) (fun slot => labels (corners slot))
    (fun slot => sample.negative firstNonzero (corners slot)) (fun slot => sample.positive (corners slot))
    (fun slot => next.negative lastNonzero (corners slot)) (fun slot => next.positive (corners slot))
    (saved.orientation_ne_zero proper cell)

set_option genInjectivity false in
/-- Preparation either retains every original cut or identifies the original zero sample which needs event geometry. -/
public inductive InventoryCheck (sample : AtTime saved time) (proper : box.Proper)
  | ready (nonzero : ∀ vertex, sample.values.get vertex ≠ 0)
      (bank : sample.Inventory) (built : bank = sample.inventory proper nonzero)
  | zero (vertex : Fin saved.ambient.proposal.count) (exactZero : sample.values.get vertex = 0)

/-- Check actual nonzero samples before using the strict-sign section generator. -/
public def inspect (sample : AtTime saved time) (proper : box.Proper) : InventoryCheck sample proper :=
  match Check.check (fun vertex => sample.values.get vertex ≠ 0) with
  | .valid nonzero => .ready nonzero (sample.inventory proper nonzero) rfl
  | .invalid vertex failed =>
    .zero vertex (by
      by_cases zero : sample.values.get vertex = 0
      · exact zero
      · exact (failed zero).elim)

end AtTime

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples
