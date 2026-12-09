module

public import Purelib.Topology.Surface.Cut.ClosedCycles.Primitive
import Purelib.Topology.Surface.Cut.ChordJumps
import Purelib.Topology.Surface.Sewing.ChordCycleBank
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Word.PairedWord
import Purelib.Topology.Surface.Word.Pairing
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.Gaussian.Basic
import Purelib.Topology.Polygon.Stokes

/-! # Weighted primitive increments of the original normalized cut-cycle rows -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

open Purelib.Algebra.FiniteSum.Fin (sumFin_congr sumFin_zero)
open Purelib.Algebra.Ring.IntCast (cast_zero)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (zero_mul)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Sewing (ChordCycleBank)
open Purelib.Topology.Surface.Sewing.CutCycleChains (CutCycleChain)
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.PairedWord

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}
  {retained : ClosedCutWord labels edges} {normal : retained.Normalization} {anchor : Fin source}
  {primitive : Fin source → PrimitivePoint}

/-- The fixed original chord sample has no physical contribution on a fully paired word. -/
private theorem physical_zero {values : Fin retained.word.alphabet.count → PrimitivePoint}
    (coordinate : ChordCycleBank.ChordCoordinateSample normal.1 primitive values) :
    coordinate.physical = PrimitivePoint.zero := by
  cases coordinate with
  | boundary => rfl
  | paired index paired chord route sample =>
    change sample.physicalValue = PrimitivePoint.zero
    have zero (column : Fin retained.word.alphabet.count) : sample.physicalCoefficients column = 0 := by
      rw [sample.physicalCoefficients_eq, ChordJumps.physicalLetters, SignedGenerator.total_retain,
        retained.oneSided_false column]
      rfl
    rw [sample.physicalValue_eq]
    unfold Pairing.linear
    change PrimitivePoint.mk _ _ = PrimitivePoint.mk 0 0
    congr 1 <;> apply (sumFin_congr ?_).trans sumFin_zero <;> intro column <;>
      rw [zero column, cast_zero, zero_mul]

/-- Read exactly the weighted compatibility error of the retained chord jumps along a normalized row. -/
def rowError (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (row : Fin retained.word.alphabet.count) : PrimitivePoint :=
  Pairing.linear (cycles.2.val row) sample.chords.errors

/-- The compatibility error uses the original row weights and the retained chord-error vector. -/
theorem rowError_eq (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (row : Fin retained.word.alphabet.count) :
    cycles.rowError sample row = Pairing.linear (cycles.2.val row) sample.chords.errors :=
  (rfl)

/-- The original cycle chain increments against the same cached weighted chord jumps. -/
theorem row_increment_eq (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (row : Fin retained.word.alphabet.count) :
    (cycles.row row).increment primitive = Pairing.linear (cycles.2.val row) sample.chords.jumps := by
  rw [cycles.row_eq]
  exact CutCycleChain.increment_cached
    _ primitive _ sample.chords.cycle_jump

/-- Read the same fixed normalized row against the word's integral pairing and retained generator values. -/
def pairedRowValue (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (row : Fin retained.word.alphabet.count) : PrimitivePoint :=
  Pairing.linear (cycles.2.val row)
    (fun index => Pairing.linear (normal.1.paired index) sample.wordArea.values)

/-- The paired row is the original integral pairing evaluated against the same retained word increments. -/
theorem pairedRowValue_eq (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (row : Fin retained.word.alphabet.count) :
    cycles.pairedRowValue sample row =
      Pairing.linear (cycles.2.val row)
        (fun index => Pairing.linear (normal.1.paired index) sample.wordArea.values) :=
  (rfl)

/-- An actual normalized chain reads its exact paired word row plus the weighted local compatibility error. -/
theorem row_increment_decomposition (cycles : normal.Cycles anchor) (sample : cycles.PrimitiveSample primitive)
    (row : Fin retained.word.alphabet.count) :
    (cycles.row row).increment primitive = (cycles.pairedRowValue sample row).add (cycles.rowError sample row) := by
  have exactJump (index : Fin retained.word.alphabet.count) :
      sample.chords.jumps index =
        (Pairing.linear (normal.1.paired index) sample.wordArea.values).add (sample.chords.errors index) := by
    have physical : sample.chords.physical index = PrimitivePoint.zero :=
      (sample.chords.physical_eq index).trans (physical_zero (sample.chords.coordinates index))
    have reading := sample.chords.row_eq index
    rw [physical] at reading
    have collapse (value : PrimitivePoint) : value.add PrimitivePoint.zero = value := by
      cases value with
      | mk left right =>
        exact congrArg₂ PrimitivePoint.mk (Gaussian.Basic.add_zero left) (Gaussian.Basic.add_zero right)
    exact reading.trans (congrArg (fun value => value.add (sample.chords.errors index)) (collapse _))
  refine (cycles.row_increment_eq sample row).trans ?_
  exact (Pairing.linear_values_congr (cycles.2.val row) exactJump).trans
    (Pairing.linear_values_add (cycles.2.val row) _ _)

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord.Normalization.Cycles

end
