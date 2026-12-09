module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Enclosure
import Purelib.Topology.Chain.PathBoundary.Cycle
import Purelib.Data.List.OfFn.Basic

/-! # Period comparison along an actual closed source list -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Riemann.Periods
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- The same original labelled path gives its actual first, last and consecutive occurrence directions. -/
private theorem path_readback {Label Vertex : Type} {first last : Label → Vertex}
    {word : List Label} {start finish : Vertex} (path : PathEndpoints first last word start finish) :
    (∀ i : Fin word.length, i.val = 0 → first (word.get i) = start) ∧
      (∀ i : Fin word.length, i.val + 1 = word.length → last (word.get i) = finish) ∧
      (∀ i j : Fin word.length, i.val + 1 = j.val → last (word.get i) = first (word.get j)) := by
  induction path with
  | nil =>
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;> exact False.elim (Nat.not_lt_zero _ i.isLt)
  | @cons head tail finish rest retained =>
    refine ⟨?_, ?_, ?_⟩
    · intro i firstIndex
      have equal : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext firstIndex
      rw [equal]
      rfl
    · rintro ⟨i, bound⟩ finalIndex
      cases i with
      | zero =>
        cases tail with
        | nil => exact rest.nil_eq
        | cons next remaining =>
          have impossible : 1 = remaining.length + 2 := finalIndex
          have smaller : 1 < remaining.length + 2 :=
            Nat.succ_lt_succ (Nat.zero_lt_succ remaining.length)
          exact False.elim (Nat.lt_irrefl 1 (impossible.symm ▸ smaller))
      | succ index =>
        have inside : index < tail.length := Nat.lt_of_succ_lt_succ bound
        exact retained.2.1 ⟨index, inside⟩ (Nat.succ.inj finalIndex)
    · rintro ⟨i, firstBound⟩ ⟨j, lastBound⟩ nextIndex
      change i + 1 = j at nextIndex
      subst j
      cases i with
      | zero => exact (retained.1 ⟨0, Nat.lt_of_succ_lt_succ lastBound⟩ rfl).symm
      | succ index =>
        exact retained.2.2 ⟨index, Nat.lt_of_succ_lt_succ firstBound⟩
          ⟨index + 1, Nat.lt_of_succ_lt_succ lastBound⟩ rfl

/-- An actual closed source word with the given signed lift reads the corresponding period multiple. -/
public def period_multiple_of_list {Label : Type} (word : List Label) (positive : 0 < word.length)
    {curves : Label → RationalCurve} (roots : ∀ item : Label, Prepared (curves item) 0 1)
    (scans : ∀ item, Comparison (roots item).edge 1)
    {anchor : Direction 1}
    (path : PathEndpoints (fun item => (scans item).traversal.initial.direction)
      (fun item => (scans item).traversal.terminal.direction) word anchor anchor)
    {programs : Fin word.length → RefinementProgram} {observations : ∀ index, (programs index).Observation}
    {canonical : Source 1} {periodProgram : CertifiedProgram.Program periodOperations}
    {periodView : CoherentNamed × GeometricApproximation}
    {whole : Additive.Sum.ObservedFold (fun index => (observations index).output)
      (fun index => (observations index).geometric) (List.ofFn fun index : Fin word.length => index)}
    (input : WordInputs (fun index => roots (word.get index)) (fun index => scans (word.get index))
      programs observations canonical periodProgram periodView whole)
    (winding : Int)
    (charge : Lifted.sum input.positive (fun item => (scans item).traversal.turn) word =
      Lifted.integerTurns input.positive winding) :
    NamedEquivalent whole.value.name (Additive.Multiple.intMultiple winding periodView.1).name := by
  let indices := List.ofFn fun index : Fin word.length => index
  let first : Fin word.length := ⟨0, positive⟩
  let last : Fin word.length := ⟨word.length - 1, Nat.sub_lt positive (Nat.zero_lt_succ 0)⟩
  have lastOriginal : last.val + 1 = word.length := Nat.sub_add_cancel positive
  have original := path_readback path
  have initial := original.1 first rfl
  have terminal := original.2.1 last lastOriginal
  have closure := terminal.trans initial.symm
  have anchored := (path.indexed.castStart initial.symm).castFinish initial.symm
  have listed : indices.map word.get = word :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin word.length => index) (transform := word.get)).trans
      (OfFn.Basic.ofFn_getElem word)
  let turn := fun item => (scans item).traversal.turn
  have indexed :
      Lifted.sum input.positive (fun index => turn (word.get index)) indices =
        Lifted.integerTurns input.positive winding :=
    (Lifted.sum_map input.positive turn word.get indices).symm.trans
      ((congrArg (Lifted.sum input.positive turn) listed).trans charge)
  exact input.period_multiple first last rfl lastOriginal original.2.2 closure anchored winding indexed

/-- Interpret an actual closed list of original source observations against one shared canonical period. -/
@[noinline] public def ofClosedUnitScansEnclosed {Label : Type} (word : List Label) (positive : 0 < word.length)
    {curves : Label → RationalCurve} (roots : ∀ item : Label, Prepared (curves item) 0 1)
    (scans : ∀ item, Comparison (roots item).edge 1)
    (defined : ∀ item time, (scans item).interval.Contains time → (curves item).denominatorAt time ≠ 0)
    {anchor : Direction 1}
    (path : PathEndpoints (fun item => (scans item).traversal.initial.direction)
      (fun item => (scans item).traversal.terminal.direction) word anchor anchor)
    (canonical : Source 1) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    (actual : Preparation (fun index => roots (word.get index)) (fun index => scans (word.get index))
      canonical period) ×
    NamedEquivalent actual.whole.value.name (Additive.Multiple.intMultiple
      ((word.map fun item => (scans item).traversal.crossings).foldl Int.add 0) period.1).name := by
  let actual := ofUnitScansEnclosed (fun index => roots (word.get index)) (fun index => scans (word.get index))
    (fun index => defined (word.get index)) canonical heads headsOriginal period periodOutput periodGeometric
  let winding := (word.map fun item => (scans item).traversal.crossings).foldl Int.add 0
  have charge := Comparison.sum_turns_of_endpoints scans (by decide +kernel) word path.closed_endpointPerm
  exact ⟨actual, period_multiple_of_list word positive roots scans path actual.input winding charge⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs
