module

public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
public import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Topology.Surface.Triangulation.Incidence.Sum
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.List.OfFn.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.List.Append
import Purelib.Data.List.Flatten
import Purelib.Tactic.Ring

/-!
# Local primitive source programs on original triangulations

Every original bounded slot reads a separately retained Gaussian program.
Actual finite primitive sample readbacks imply face and reversed-pair
cancellation, and the original incidence bijection then derives the outer
source comparison. The hypotheses concern original finite model samples,
not a boundary integral or a prescribed operational balance. Physical
curve admissions remain with the supplied original program realizations.

The face-specific constructor permits genuinely different finite primitive
families. Synchronized singleton admissions identify opposite internal
sources through actual parameter reversal, and the original ordered
incidence permutation sews their retained outputs. The construction
consumes a supplied finite filling and its local source certificates.
-/

public section

namespace Purelib.Integration.Program.Gaussian.Triangulation

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Norm.Sum
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner}

/-- The supplied original program bank retains one occurrence at every original bounded slot. -/
abbrev Programs (owner : Stokes.Triangulation vertexCount faceCount) :=
  VectorData RefinementProgram (slotCount owner)

/-- Read the same supplied original program at its bounded edge-cell occurrence. -/
@[expose] def program (programs : Programs owner) (slot : Slot owner) : RefinementProgram := programs slot.code

/-- Materialize only the ordered original outer occurrences, without rebuilding any program. -/
@[expose] def boundaryPrograms (programs : Programs owner) : List RefinementProgram :=
  List.ofFn (fun index => program programs (.boundary index))

/-- Actual retained model samples are increments of one supplied finite scalar primitive at the original vertices.

The primitive can vary with the original source depth. This is an exact
finite FTC readback for every actual slot, including both separately
retained orientations of an internal edge.
-/
abbrev PrimitiveSamples (programs : Programs owner) (values : Nat → Fin vertexCount → Canonical) : Prop :=
  ∀ slot depth, ((program programs slot).model depth).integralSample =
    values depth slot.edge.finish - values depth slot.edge.start

/-- Three original face-source samples cancel by their actual common primitive endpoint readbacks. -/
theorem face_samples_zero (checked : Incidence gluing) (programs : Programs owner)
    (values : Nat → Fin vertexCount → Canonical) (samples : PrimitiveSamples programs values)
    (face : Fin faceCount) (depth : Nat) :
    ((program programs (checked.slot ⟨face, 0⟩)).model depth).integralSample +
      ((program programs (checked.slot ⟨face, 1⟩)).model depth).integralSample +
      ((program programs (checked.slot ⟨face, 2⟩)).model depth).integralSample = 0 := by
  rewrite [samples, samples, samples, checked.slot_edge, checked.slot_edge, checked.slot_edge]
  change (values depth (owner.faces face).second - values depth (owner.faces face).first) +
    (values depth (owner.faces face).third - values depth (owner.faces face).second) +
    (values depth (owner.faces face).first - values depth (owner.faces face).third) = 0
  ring1

/-- Independently retained opposite source programs cancel from their actual swapped primitive endpoints. -/
theorem opposite_samples_zero (programs : Programs owner)
    (values : Nat → Fin vertexCount → Canonical) (samples : PrimitiveSamples programs values)
    (index : Fin owner.internalEdges.length) (depth : Nat) :
    ((program programs (.interior index false)).model depth).integralSample +
      ((program programs (.interior index true)).model depth).integralSample = 0 := by
  rewrite [samples, samples]
  let edge := owner.internalEdges[index.val]'index.isLt
  change (values depth edge.finish - values depth edge.start) +
    (values depth edge.start - values depth edge.finish) = 0
  ring1

/-- The actual retained outer samples vanish by original face incidence and opposite-source cancellation. -/
theorem boundary_samples_zero (checked : Incidence gluing) (programs : Programs owner)
    (values : Nat → Fin vertexCount → Canonical) (samples : PrimitiveSamples programs values) (depth : Nat) :
    sumFin (fun index => ((program programs (.boundary index)).model depth).integralSample) = 0 := by
  have faces := (sumFin_congr (fun face => face_samples_zero checked programs values samples face depth)).trans
    sumFin_zero
  have pairs := (sumFin_congr (fun index => opposite_samples_zero programs values samples index depth)).trans
    sumFin_zero
  have incidence := checked.sum_slots (fun slot => ((program programs slot).model depth).integralSample)
  rewrite [faces, pairs] at incidence
  exact (show _ = _ + (0 : Canonical) by ring1).trans incidence.symm

/-- Genuine common-primitive finite samples give operational zero for the same retained original outer bank.

The original source-program comparison transports exact stage equality.
It neither assigns an integral from winding nor replaces the supplied
program bank, its original cells or its individual source allowances.
-/
def boundary_output_zero (checked : Incidence gluing) (programs : Programs owner)
    (values : Nat → Fin vertexCount → Canonical) (samples : PrimitiveSamples programs values) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum (boundaryPrograms programs)).name
      (CoherentNamed.Coherence.exact 0).name := by
  apply RefinementProgram.outputSum_equivalent_of_samples_eq (boundaryPrograms programs) []
  intro depth
  rewrite [boundaryPrograms, OfFn.Basic.map_ofFn]
  exact (Indexed.sumFin_eq_gaussianSum _).symm.trans
    (boundary_samples_zero checked programs values samples depth)

/-- Each actual face-source sample is a finite primitive increment in that same original face.

The primitive family can differ between original faces and source depths.
No agreement across an internal cell is part of this local FTC readback;
that agreement requires the separate actual coefficient admissions.
-/
abbrev FacePrimitiveSamples (checked : Incidence gluing) (programs : Programs owner)
    (values : Fin faceCount → Nat → Fin vertexCount → Canonical) : Prop :=
  ∀ corner depth, ((program programs (checked.slot corner)).model depth).integralSample =
    values corner.face depth corner.edge.finish - values corner.face depth corner.edge.start

/-- Every original face's three actual source samples cancel using only its own retained finite primitive. -/
theorem face_primitive_samples_zero (checked : Incidence gluing) (programs : Programs owner)
    (values : Fin faceCount → Nat → Fin vertexCount → Canonical)
    (samples : FacePrimitiveSamples checked programs values) (face : Fin faceCount) (depth : Nat) :
    ((program programs (checked.slot ⟨face, 0⟩)).model depth).integralSample +
      ((program programs (checked.slot ⟨face, 1⟩)).model depth).integralSample +
      ((program programs (checked.slot ⟨face, 2⟩)).model depth).integralSample = 0 := by
  rewrite [samples, samples, samples]
  change (values face depth (owner.faces face).second - values face depth (owner.faces face).first) +
    (values face depth (owner.faces face).third - values face depth (owner.faces face).second) +
    (values face depth (owner.faces face).first - values face depth (owner.faces face).third) = 0
  ring1

/-- The complete original face-occurrence source bank has operational zero from its face-specific finite FTC laws. -/
def face_output_zero (checked : Incidence gluing) (programs : Programs owner)
    (values : Fin faceCount → Nat → Fin vertexCount → Canonical)
    (samples : FacePrimitiveSamples checked programs values) :
    Equivalence.NamedEquivalent
      (RefinementProgram.outputSum (checked.faceOccurrences.map (program programs))).name
      (CoherentNamed.Coherence.exact 0).name := by
  apply RefinementProgram.outputSum_equivalent_of_samples_eq _ []
  intro depth
  rewrite [Incidence.faceOccurrences, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn]
  apply (Indexed.sumFin_eq_gaussianSum _).symm.trans
  exact (Corner.sum_codes (fun corner =>
    ((program programs (checked.slot corner)).model depth).integralSample)).trans
    ((sumFin_congr (fun face => face_primitive_samples_zero checked programs values samples face depth)).trans
      sumFin_zero)

/-- Per-face primitives and genuine opposite physical admissions derive operational zero of the actual outer bank.

Both independently retained programs at every original internal cell admit
the supplied opposite unit-parameter coefficients. Original polynomial FTC
proves their output cancellation. The retained incidence bijection then
sews all face occurrences to the same original boundary occurrences.
-/
def boundary_output_zero_of_face_primitives (checked : Incidence gluing) (programs : Programs owner)
    (values : Fin faceCount → Nat → Fin vertexCount → Canonical)
    (samples : FacePrimitiveSamples checked programs values) (coefficients : Slot owner → Rational → Canonical)
    (admitted : ∀ slot, (program programs slot).Admits (coefficients slot))
    (opposite : ∀ index parameter, 0 ≤ parameter → parameter ≤ 1 →
      coefficients (.interior index true) parameter = -coefficients (.interior index false) (1 - parameter)) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum (boundaryPrograms programs)).name
      (CoherentNamed.Coherence.exact 0).name := by
  have pairs : ∀ pair ∈ Slot.internalPairs owner, Equivalence.NamedEquivalent
      (CoherentNamed.add (program programs pair.1).output (program programs pair.2).output).name
      (CoherentNamed.Coherence.exact 0).name := by
    intro pair member
    rcases pair with ⟨first, second⟩
    have shape := Slot.internalPairs_shape first second member
    cases first with
    | boundary index => exact shape.elim
    | interior index reversed =>
        cases reversed with
        | false =>
            cases shape
            exact (admitted (.interior index false)).reverse_output_zero
              (admitted (.interior index true)) (opposite index)
        | true => exact shape.elim
  have sewn := RefinementProgram.outputSum_sewn_zero (program programs) checked.faceOccurrences
    (Slot.boundaryOccurrences owner) (Slot.internalPairs owner) checked.occurrence_permutation pairs
  have outer : (Slot.boundaryOccurrences owner).map (program programs) = boundaryPrograms programs :=
    OfFn.Basic.map_ofFn
  rewrite [outer] at sewn
  exact sewn.symm.trans (face_output_zero checked programs values samples)

/-- Reading an actual paired occurrence preserves its original slot and independent reference index.

The supplied pair list retains both original indices as data. The shape
proof certifies membership after the original sum injections, without
selecting an index from a propositional existence witness in execution.
-/
private theorem paired_membership {Item : Type} (pairs : List (Slot owner × Item))
    (first second : Sum (Slot owner) Item)
    (member : (first, second) ∈ pairs.map (fun pair => (Sum.inl pair.1, Sum.inr pair.2))) :
    match first, second with
    | .inl slot, .inr item => (slot, item) ∈ pairs
    | _, _ => False := by
  obtain ⟨pair, retained, same⟩ := Map.mem_map.mp member
  rcases pair with ⟨slot, item⟩
  cases same
  exact retained

/-- Genuine finite primitive filling identifies two independently retained outer source-program words.

The original boundary occurrence permutation displays the left word and
separately retained opposite occurrences of the reference word. Their
whole-cell coefficient admissions prove actual parameter-reversal
cancellation. Face-local finite FTC and original incidence then derive the
source comparison; no outer output balance or period reading is supplied.
-/
def word_output_equivalent {Item : Type} (checked : Incidence gluing) (programs : Programs owner)
    (values : Fin faceCount → Nat → Fin vertexCount → Canonical)
    (samples : FacePrimitiveSamples checked programs values) (coefficients : Slot owner → Rational → Canonical)
    (admitted : ∀ slot, (program programs slot).Admits (coefficients slot))
    (internalOpposite : ∀ index parameter, 0 ≤ parameter → parameter ≤ 1 →
      coefficients (.interior index true) parameter = -coefficients (.interior index false) (1 - parameter))
    (left : List (Slot owner)) (referenceProgram : Item → RefinementProgram)
    (referenceCoefficient : Item → Rational → Canonical)
    (referenceAdmitted : ∀ item, (referenceProgram item).Admits (referenceCoefficient item))
    (pairs : List (Slot owner × Item)) (referenceWord : List Item)
    (reference_eq : referenceWord = pairs.map Prod.snd)
    (partition : List.Perm (Slot.boundaryOccurrences owner) (left ++ pairs.map Prod.fst))
    (opposite : ∀ pair ∈ pairs, ∀ parameter, 0 ≤ parameter → parameter ≤ 1 →
      referenceCoefficient pair.2 parameter = -coefficients pair.1 (1 - parameter)) :
    Equivalence.NamedEquivalent (RefinementProgram.outputSum (left.map (program programs))).name
      (RefinementProgram.outputSum (referenceWord.map referenceProgram)).name := by
  let select : Sum (Slot owner) Item → RefinementProgram := Sum.elim (program programs) referenceProgram
  let paired : List (Sum (Slot owner) Item × Sum (Slot owner) Item) :=
    pairs.map (fun pair => (.inl pair.1, .inr pair.2))
  let inventory := (Slot.boundaryOccurrences owner).map (Sum.inl : Slot owner → Sum (Slot owner) Item) ++
    pairs.map (fun pair => (Sum.inr pair.2 : Sum (Slot owner) Item))
  let outer := left.map (Sum.inl : Slot owner → Sum (Slot owner) Item)
  have order : List.Perm inventory (outer ++ paired.flatMap (fun pair => [pair.1, pair.2])) := by
    have before := Permutation.append_right (pairs.map (fun pair => (Sum.inr pair.2 : Sum (Slot owner) Item)))
      (Permutation.map (Sum.inl : Slot owner → Sum (Slot owner) Item) partition)
    rewrite [Map.map_append, Map.map_map, Append.append_assoc] at before
    have after := Permutation.append_left outer
      (Permutation.interleave_maps (fun pair : Slot owner × Item => (Sum.inl pair.1 : Sum (Slot owner) Item))
        (fun pair => (Sum.inr pair.2 : Sum (Slot owner) Item)) pairs)
    dsimp only [paired]
    rewrite [Flatten.flatMap_map]
    exact before.trans after
  have comparisons : ∀ pair ∈ paired, Equivalence.NamedEquivalent
      (CoherentNamed.add (select pair.1).output (select pair.2).output).name
      (CoherentNamed.Coherence.exact 0).name := by
    intro pair member
    rcases pair with ⟨first, second⟩
    have shape := paired_membership pairs first second member
    cases first with
    | inr item => exact shape.elim
    | inl slot =>
        cases second with
        | inl other => exact shape.elim
        | inr item =>
            exact (admitted slot).reverse_output_zero (referenceAdmitted item)
              (opposite (slot, item) shape)
  have sewn := RefinementProgram.outputSum_sewn_zero select inventory outer paired order comparisons
  have inventory_eq : inventory.map select = boundaryPrograms programs ++ referenceWord.map referenceProgram := by
    dsimp only [inventory]
    rewrite [Map.map_append, Map.map_map, Map.map_map, reference_eq, Map.map_map]
    rewrite [Slot.boundaryOccurrences, OfFn.Basic.map_ofFn]
    rfl
  have outer_eq : outer.map select = left.map (program programs) := by
    dsimp only [outer]
    rewrite [Map.map_map]
    rfl
  rewrite [inventory_eq, outer_eq] at sewn
  have boundary := boundary_output_zero_of_face_primitives checked programs values samples coefficients
    admitted internalOpposite
  have retained := (RefinementProgram.outputSum_append (boundaryPrograms programs)
    (referenceWord.map referenceProgram)).trans
    ((Congruence.coherentAdd_respects
      _ _ _ _ boundary (Equivalence.NamedEquivalent.refl _)).trans
      (Arithmetic.Add.coherentAdd_zero_left _))
  exact sewn.symm.trans retained

end Purelib.Integration.Program.Gaussian.Triangulation
