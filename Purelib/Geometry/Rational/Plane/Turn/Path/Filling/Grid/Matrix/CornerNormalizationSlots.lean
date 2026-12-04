module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.CornerNormalizationBanks
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Preparation

/-!
# Retained side-slot words of normalized corner grids

The exact cache equation identifies each saved or constructed side-slot
word. The original filling incidence then certifies every selected code
and its boundary slot. Each law introduces its full dependent telescope
before its proof.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Corner

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)

universe u v

/-- Reading a dependent vector formed by optional cache selection gives its exact two branches. -/
private theorem branches_of_optional_entries {size : Nat} {Cache : Fin size → Type u}
    {Value : Fin size → Type v} (saved : DependentVector fun index => Option (Cache index))
    (project : ∀ index, Cache index → Value index) (missing : ∀ index, Value index)
    {bank : DependentVector Value} (original : bank = DependentVector.ofFn (fun index =>
      Option.elim (saved.get index) (fun _ : Unit => missing index)
        (fun value _ => project index value) ())) (index : Fin size) :
    (∀ value, saved.get index = some value → bank.get index = project index value) ∧
    (saved.get index = none → bank.get index = missing index) := by
  let select (cached : Option (Cache index)) : Value index :=
    Option.elim cached (fun _ : Unit => missing index) (fun value _ => project index value) ()
  have entry : bank.get index = select (saved.get index) :=
    (congrArg (fun entries : DependentVector Value => entries.get index) original).trans
      (DependentVector.ofFn_get _ index)
  exact ⟨fun _ retained => entry.trans (congrArg select retained),
    fun absent => entry.trans (congrArg select absent)⟩

/-- A selected optional cache entry with the expected value gives the same value in either branch. -/
private theorem value_of_optional_entry {Value : Type u} {actual expected : Value}
    (saved : Option {item : Value // item = expected})
    (branches : (∀ item, saved = some item → actual = item.val) ∧
      (saved = none → actual = expected)) : actual = expected := by
  cases saved with
  | none => exact branches.2 rfl
  | some item => exact (branches.1 item rfl).trans item.property

/-- Both stage branches retain whole values and defer every absent-entry producer. -/
theorem normalizationSideSlots_branches : ∀
    {size : Nat} {boxes : Fin size → Box}
    {coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2}
    {horizontal vertical : DependentVector fun _ : Fin size => Horner}
    {floors : Fin size → Rational}
    (preparations : DependentVector fun index =>
      {prepared : Prepared (boxes index) ((coordinates.get index) 0) ((coordinates.get index) 1)
        (horizontal.get index) (vertical.get index) (floors index) // CanonicalVertices prepared})
    (fillings : DependentVector fun index => Filled (preparations.get index).val)
    (proper : ∀ index, (boxes index).Proper)
    (codes : DependentVector fun index =>
      VectorData (List (Fin (preparations.get index).val.leaves.length)) 4)
    (codesOriginal : ∀ index side, (codes.get index) side = boundaryIndices (preparations.get index).val side)
    (saved : DependentVector fun index => Option
      {slots : NormalizationSideSlotBank preparations fillings index //
        slots = boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
          (fillings.get index).realization.incidence (proper index) (preparations.get index).property
          (codes.get index) (codesOriginal index)}) (index : Fin size),
    (∀ original, saved.get index = some original →
      (normalizationSideSlots preparations fillings proper codes codesOriginal saved).get index = original.val) ∧
    (saved.get index = none → (normalizationSideSlots preparations fillings proper codes codesOriginal saved).get
        index = boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
        (fillings.get index).realization.incidence (proper index) (preparations.get index).property
        (codes.get index) (codesOriginal index)) := by
  intro size boxes coordinates horizontal vertical floors preparations fillings proper codes codesOriginal saved index
  let missing (index : Fin size) : NormalizationSideSlotBank preparations fillings index :=
    boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
      (fillings.get index).realization.incidence (proper index) (preparations.get index).property
      (codes.get index) (codesOriginal index)
  exact branches_of_optional_entries (Value := NormalizationSideSlotBank preparations fillings)
    saved (fun _ original => original.val) missing
    (normalizationSideSlots_original preparations fillings proper codes codesOriginal saved) index

/-- Every selected slot word is the complete original checked boundary lookup. -/
theorem normalizationSideSlots_values : ∀
    {size : Nat} {boxes : Fin size → Box}
    {coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2}
    {horizontal vertical : DependentVector fun _ : Fin size => Horner}
    {floors : Fin size → Rational}
    (preparations : DependentVector fun index =>
      {prepared : Prepared (boxes index) ((coordinates.get index) 0) ((coordinates.get index) 1)
        (horizontal.get index) (vertical.get index) (floors index) // CanonicalVertices prepared})
    (fillings : DependentVector fun index => Filled (preparations.get index).val)
    (proper : ∀ index, (boxes index).Proper)
    (codes : DependentVector fun index =>
      VectorData (List (Fin (preparations.get index).val.leaves.length)) 4)
    (codesOriginal : ∀ index side, (codes.get index) side = boundaryIndices (preparations.get index).val side)
    (saved : DependentVector fun index => Option
      {slots : NormalizationSideSlotBank preparations fillings index //
        slots = boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
          (fillings.get index).realization.incidence (proper index) (preparations.get index).property
          (codes.get index) (codesOriginal index)}) (index : Fin size),
    (normalizationSideSlots preparations fillings proper codes codesOriginal saved).get index =
      boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
        (fillings.get index).realization.incidence (proper index) (preparations.get index).property
        (codes.get index) (codesOriginal index) := by
  intro size boxes coordinates horizontal vertical floors preparations fillings proper codes codesOriginal saved index
  let actual : NormalizationSideSlotBank preparations fillings index :=
    (normalizationSideSlots preparations fillings proper codes codesOriginal saved).get index
  let expected : NormalizationSideSlotBank preparations fillings index :=
    boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
      (fillings.get index).realization.incidence (proper index) (preparations.get index).property
      (codes.get index) (codesOriginal index)
  exact value_of_optional_entry (actual := actual) (expected := expected) (saved.get index)
    (normalizationSideSlots_branches preparations fillings proper codes codesOriginal saved index)

/-- Original filling incidence certifies all selected side-code and boundary-slot occurrences. -/
theorem normalizationSideSlots_selected : ∀
    {size : Nat} {boxes : Fin size → Box}
    {coordinates : DependentVector fun _ : Fin size => VectorData (Sparse Rational 2) 2}
    {horizontal vertical : DependentVector fun _ : Fin size => Horner}
    {floors : Fin size → Rational}
    (preparations : DependentVector fun index =>
      {prepared : Prepared (boxes index) ((coordinates.get index) 0) ((coordinates.get index) 1)
        (horizontal.get index) (vertical.get index) (floors index) // CanonicalVertices prepared})
    (fillings : DependentVector fun index => Filled (preparations.get index).val)
    (proper : ∀ index, (boxes index).Proper)
    (codes : DependentVector fun index =>
      VectorData (List (Fin (preparations.get index).val.leaves.length)) 4)
    (codesOriginal : ∀ index side, (codes.get index) side = boundaryIndices (preparations.get index).val side)
    (saved : DependentVector fun index => Option
      {slots : NormalizationSideSlotBank preparations fillings index //
        slots = boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
          (fillings.get index).realization.incidence (proper index) (preparations.get index).property
          (codes.get index) (codesOriginal index)}) (index : Fin size) (side : Fin 4),
    List.Forall₂ (fun code boundary => (fillings.get index).realization.incidence.slot
      (boundaryCorner (preparations.get index).val (fillings.get index).realization.mesh code side) =
        .boundary boundary)
      ((codes.get index) side)
      (((normalizationSideSlots preparations fillings proper codes codesOriginal saved).get index) side) := by
  intro size boxes coordinates horizontal vertical floors preparations fillings proper codes codesOriginal saved
    index side
  let relates (code : Fin (preparations.get index).val.leaves.length)
      (boundary : Fin (fillings.get index).realization.mesh.triangulation.boundary.length) : Prop :=
    (fillings.get index).realization.incidence.slot
      (boundaryCorner (preparations.get index).val (fillings.get index).realization.mesh code side) = .boundary boundary
  have retained : List.Forall₂ relates ((codes.get index) side)
      (boundarySlots (preparations.get index).val (fillings.get index).realization.mesh
        (fillings.get index).realization.incidence (proper index) (preparations.get index).property
        (codes.get index) (codesOriginal index) side) :=
    boundarySlots_retained (preparations.get index).val (fillings.get index).realization.mesh
      (fillings.get index).realization.incidence (proper index) (preparations.get index).property
      (codes.get index) (codesOriginal index) side
  have words := congrArg (fun bank : NormalizationSideSlotBank preparations fillings index => bank side)
    (normalizationSideSlots_values preparations fillings proper codes codesOriginal saved index)
  exact Eq.ndrec (motive := List.Forall₂ relates ((codes.get index) side)) retained words.symm

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Corner

end
