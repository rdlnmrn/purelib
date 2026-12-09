module

public import Purelib.Geometry.Surfaces.Atlas.Refinement.CutTree
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Fin
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
public import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Gaussian.Corners
public import Purelib.Polynomial.Multivariate.Sparse

/-! # Original area and exterior programs in the prepared period of a cut tree -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic.Add (coherentAdd_zero_right)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin (addCases addCases_left addCases_right)
open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Affine (sourceParameter)
open Purelib.Geometry.Rational.Box.Gaussian.Corners
  (sideParameter_unit sideParameter_strict_of_proper sideStart sideStart_inside sideFinish sideFinish_inside)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)

variable {source : Canonical → Rational}

/-- Read the original area heads in the exact bounded order used by the physical leaf locator. -/
@[expose] public def leafOutputs {box : Box} {parent : CachedProgram} (tree : CutTree source box parent) :
    List CoherentNamed :=
  List.ofFn fun index => (tree.leafAt index).2.output

/-- The exact original integral agrees with the ordered fold of its bounded terminal area heads.

Each position reads the actual terminal program. The original coordinate
cut compares its own parent to its two saved restrictions, and the finite
sum identity gives their ordered first-child and last-child leaf fold.
-/
public def compareLeafFold : {box : Box} → {parent : CachedProgram} → (tree : CutTree source box parent) →
    NamedEquivalent parent.output.name (Sum.sumList tree.leafOutputs).name
  | _, _, .leaf program => by
    change NamedEquivalent program.output.name (program.output.add (CoherentNamed.Coherence.exact 0)).name
    exact (coherentAdd_zero_right program.output).symm
  | _, _, .split detail firstTree lastTree => by
    let first := compareLeafFold firstTree
    let last := compareLeafFold lastTree
    have ordered : (List.ofFn fun index : Fin (firstTree.leafCount + lastTree.leafCount) =>
        (addCases firstTree.leafAt lastTree.leafAt index).2.output) =
          firstTree.leafOutputs ++ lastTree.leafOutputs := by
      refine OfFn.Basic.ofFn_add.trans (congrArg₂ List.append ?_ ?_)
      · exact OfFn.Basic.ofFn_congr (fun index =>
          congrArg (fun entry : Box × CachedProgram => entry.2.output) (addCases_left _ _ index))
      · exact OfFn.Basic.ofFn_congr (fun index =>
          congrArg (fun entry : Box × CachedProgram => entry.2.output) (addCases_right _ _ index))
    change NamedEquivalent _ (Sum.sumList (List.ofFn fun index =>
      (addCases firstTree.leafAt lastTree.leafAt index).2.output)).name
    rw [ordered]
    exact (detail.parentMeaning.integrates.cut_output_equivalent detail.cut
      detail.firstMeaning.integrates detail.lastMeaning.integrates).trans
      ((coherentAdd_respects _ _ _ _ first last).trans
        (Sum.sumList_append firstTree.leafOutputs lastTree.leafOutputs).symm)

/-- The indexed terminal area fold and the original signed curvature use the same prepared period.

The original area and negative quotient remain operands. The ordered sum
consumes the same bounded terminal programs as the physical locator, then
normalizes with the supplied original denominator and pays the resulting
comparison.
-/
public def compareLeafFoldInPeriod {box : Box} {parent : CachedProgram} (tree : CutTree source box parent)
    {period : CoherentNamed} (area negative : CoherentNamed) (areaOriginal : area = parent.output)
    (negativeOriginal : negative = area.neg) (native : Quotient negative period) :
    (refinedArea : CoherentNamed) × (refined : Quotient refinedArea.neg period) ×
    { _comparison : NamedEquivalent native.output.name refined.output.name //
      refinedArea = Sum.sumList tree.leafOutputs ∧ refined.prepared = native.prepared } := by
  let leaves := Sum.sumList tree.leafOutputs
  let signed := leaves.neg
  let refined := Quotient.quotient signed native.prepared
  have original : NamedEquivalent area.name leaves.name := areaOriginal.symm ▸ tree.compareLeafFold
  let compared := coherentNeg_respects_ofCaches area leaves negative signed negativeOriginal rfl original
  exact ⟨leaves, refined, Quotient.respects native refined (NamedEquivalent.refl _) compared, rfl, rfl⟩

/-- The original four directed exterior side programs agree with their actual ordered terminal word.

The retained owner is the same tree used for the physical locator. Each
side expands in traversal order, and the four original sides keep their
own order. The native numerator and its prepared period are reused.
-/
public def compareExteriorInPeriod {box : Box} {parent : CachedProgram} (tree : CutTree source box parent)
    {horizontal vertical : Sparse Rational 2}
    (boundaries : (nativeBox : Box) → PolynomialBoundary nativeBox horizontal vertical)
    {period nativeOutput : CoherentNamed} (native : Quotient nativeOutput period)
    (nativeOriginal : nativeOutput = RefinementProgram.outputSum ([0, 1, 2, 3].map (boundaries box).sideProgram)) :
    (word : List RefinementProgram) × (output : CoherentNamed) × (refined : Quotient output period) ×
      {_comparison : NamedEquivalent native.output.name refined.output.name //
        output = RefinementProgram.outputSum word ∧ refined.prepared = native.prepared ∧
        word = [0, 1, 2, 3].flatMap (fun side =>
          (tree.exteriorLeafSlots side).map (fun leaf => (boundaries (tree.leafAt leaf.1).1).sideProgram leaf.2))} := by
  let sides : List (Fin 4) := [0, 1, 2, 3]
  let sourceProgram := (boundaries box).sideProgram
  let bank := DependentVector.ofFn (tree.sidePrograms boundaries)
  let row := fun side => (bank.get side).1
  let output := fun side => RefinementProgram.outputSum (row side)
  have rowOriginal (side : Fin 4) : row side = (tree.sidePrograms boundaries side).1 :=
    congrArg (fun entry => entry.1) (DependentVector.ofFn_get (tree.sidePrograms boundaries) side)
  let expand := sides.flatMap row
  let complete := RefinementProgram.outputSum expand
  let compare := RefinementProgram.outputSum_flatMap_compare_ofObservations sourceProgram row id
    (fun side => (sourceProgram side).output) (fun program => program.output) (fun _ => rfl) (fun _ => rfl)
    output (fun side => congrArg RefinementProgram.outputSum (Map.map_id (row side)).symm)
    (fun side => (bank.get side).2) sides nativeOutput complete nativeOriginal
    (congrArg RefinementProgram.outputSum (Map.map_id expand).symm)
  have first : compare.first = nativeOutput := compare.source_eq.trans nativeOriginal.symm
  have last : compare.last = complete := compare.target_eq.trans (congrArg RefinementProgram.outputSum (Map.map_id _))
  have compared : NamedEquivalent nativeOutput.name complete.name := by
    rw [← first, ← last]
    exact compare.equivalent
  let refined := Quotient.quotient complete native.prepared
  refine ⟨expand, complete, refined, Quotient.respects native refined (NamedEquivalent.refl _) compared, rfl, rfl, ?_⟩
  exact Flatten.flatMap_congr_direct _ _ _ (fun side _ =>
    (rowOriginal side).trans (tree.sidePrograms_exteriorLeafSlots boundaries side))

section ExteriorPrograms

variable {source : Canonical → Rational}
variable {box : Box} {parent : CachedProgram}
variable (tree : CutTree source box parent)

/-- Build the admitted restriction on a terminal side using the original directed clock.

The terminal box and side are the original bounded slot. The parent and
terminal regularity proofs certify the clock interval, and the original
program supplies each restricted polynomial stage.
-/
public def restrictLeafSideProgram (proper : box.Proper)
    (leaf : Fin tree.leafCount × Fin 4) (leafProper : (tree.leafAt leaf.1).1.Proper)
    {program : RefinementProgram} {coefficient : Rational → Canonical}
    (admitted : program.Admits coefficient) :
    {restricted : RefinementProgram // restricted.Admits (fun time =>
      let clock := tree.exteriorLeafInterval leaf.2 leaf
      coefficient (sourceParameter clock time) * (⟨clock.finish - clock.start, 0⟩ : Canonical))} :=
  let before := (tree.leafAt leaf.1).1
  let clock := tree.exteriorLeafInterval leaf.2 leaf
  let inside := tree.leaf_refines leaf.1
  let first := sideParameter_unit box proper (sideStart before leaf.2)
    (inside.contains (sideStart_inside before leaf.2)) leaf.2
  let last := sideParameter_unit box proper (sideFinish before leaf.2)
    (inside.contains (sideFinish_inside before leaf.2)) leaf.2
  RefinementProgram.Admits.restrictParameter admitted clock
    ⟨first.1, sideParameter_strict_of_proper box before proper leafProper leaf.2, last.2⟩

/-- Compare a terminal side word to the original program by its exact clock chain. -/
private def compareSidePrograms (proper : box.Proper)
    (leafProper : ∀ slot : Fin tree.leafCount, (tree.leafAt slot).1.Proper)
    (side : Fin 4) (original : RefinementProgram) {coefficient : Rational → Canonical}
    (originalAdmitted : original.Admits coefficient)
    (program : Fin tree.leafCount × Fin 4 → RefinementProgram)
    (admitted : ∀ leaf ∈ tree.exteriorLeafSlots side, (program leaf).Admits (fun time =>
      let clock := tree.exteriorLeafInterval side leaf
      coefficient (sourceParameter clock time) * (⟨clock.finish - clock.start, 0⟩ : Canonical)))
    (output : CoherentNamed)
    (output_eq : output = RefinementProgram.outputSum ((tree.exteriorLeafSlots side).map program)) :
    NamedEquivalent original.output.name output.name := by
  let slots := tree.exteriorLeafSlots side
  let clock := tree.exteriorLeafInterval side
  let intervals := slots.map clock
  let partition := tree.exteriorLeafPartition proper side (fun leaf _ => leafProper leaf.1)
  have count : intervals.length = slots.length := Map.length_map _ _
  let occurrence := fun index : Fin intervals.length => slots[index.val]'(Fin.cast count index).isLt
  have inventory : slots = List.ofFn occurrence := by
    exact ((OfFn.Basic.ofFn_cast count (fun index => slots[index.val]'index.isLt)).trans
      (OfFn.Basic.ofFn_getElem slots)).symm
  have chain : Interval.Chain 0 1 intervals := tree.exteriorLeafIntervals_chain proper side
  have bounds (interval : Interval) (member : interval ∈ intervals) : interval.Within 0 1 := by
    have retained : interval ∈ partition.val.intervals := partition.property.symm ▸ member
    obtain ⟨first, ordered, last⟩ := partition.val.valid interval retained
    exact ⟨first, ordered.le, last⟩
  have sourceAdmission (index : Fin intervals.length) :
      (program (occurrence index)).Admits (fun time =>
        let interval := intervals[index.val]'index.isLt
        coefficient (interval.start + (interval.finish - interval.start) * time) *
          (⟨interval.finish - interval.start, 0⟩ : Canonical)) := by
    have readback : intervals[index.val]'index.isLt = clock (occurrence index) :=
      Map.getElem_map _ _ index.val (Fin.cast count index).isLt index.isLt
    rewrite [readback]
    exact admitted (occurrence index) (List.getElem_mem (h := (Fin.cast count index).isLt))
  let word := slots.map program
  exact RefinementProgram.Admits.chain_output_equivalent_ofObservations chain bounds originalAdmitted program
    occurrence sourceAdmission slots inventory word rfl (fun leaf => (program leaf).output)
    (fun _ => rfl) original.output output rfl output_eq original.geometric
    (RefinementProgram.geometricSum word) rfl rfl

/-- Compare original exterior coefficients to their directed terminal subintervals in the same prepared period.

Each independently admitted terminal program uses the original side's
coefficient under its retained affine clock and signed width. The exact
chain supplies the physical subdivision. The result retains the ordered
terminal occurrence fold and the original prepared period.
-/
public def compareExteriorProgramsInPeriod (proper : box.Proper)
    (leafProper : ∀ slot : Fin tree.leafCount, (tree.leafAt slot).1.Proper)
    (original : Fin 4 → RefinementProgram) (coefficient : Fin 4 → Rational → Canonical)
    (originalAdmitted : ∀ side, (original side).Admits (coefficient side))
    (program : Fin tree.leafCount × Fin 4 → RefinementProgram)
    (admitted : ∀ side, ∀ leaf ∈ tree.exteriorLeafSlots side, (program leaf).Admits (fun time =>
      let clock := tree.exteriorLeafInterval side leaf
      coefficient side (sourceParameter clock time) * (⟨clock.finish - clock.start, 0⟩ : Canonical)))
    {period numerator : CoherentNamed} (native : Quotient numerator period)
    (originalNumerator : numerator = RefinementProgram.outputSum ([0, 1, 2, 3].map original)) :
    (output : CoherentNamed) × (refined : Quotient output period) ×
      {_comparison : NamedEquivalent native.output.name refined.output.name //
        output = RefinementProgram.outputSum (([0, 1, 2, 3].flatMap tree.exteriorLeafSlots).map program) ∧
        refined.prepared = native.prepared} := by
  let sides : List (Fin 4) := [0, 1, 2, 3]
  let row := fun side => RefinementProgram.outputSum ((tree.exteriorLeafSlots side).map program)
  let output := RefinementProgram.outputSum ((sides.flatMap tree.exteriorLeafSlots).map program)
  let compare := RefinementProgram.outputSum_flatMap_compare_ofObservations original tree.exteriorLeafSlots program
    (fun side => (original side).output) (fun leaf => (program leaf).output) (fun _ => rfl) (fun _ => rfl)
    row (fun _ => rfl)
    (fun side => tree.compareSidePrograms proper leafProper side (original side) (originalAdmitted side)
      program (admitted side) (row side) rfl)
    sides numerator output originalNumerator rfl
  have compared : NamedEquivalent numerator.name output.name := by
    have first : compare.first = numerator := compare.source_eq.trans originalNumerator.symm
    have last : compare.last = output := compare.target_eq
    rw [← first, ← last]
    exact compare.equivalent
  let refined := Quotient.quotient output native.prepared
  exact ⟨output, refined, Quotient.respects native refined (NamedEquivalent.refl _) compared, rfl, rfl⟩

end ExteriorPrograms

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Family.Integrates.CutTree
