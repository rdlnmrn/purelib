module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Winding
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Ring.IntCast
import Purelib.Tactic.Ring

/-!
# Source residuals on original finite affine words

The original exact endpoint path retains the ordered edge occurrences and
nominal vertex parents. Actual physical points, rational preparations,
independent scans and axis partitions stay in their supplied banks. One
period preparation and its cached primitive rows supply the whole word.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Int
open Purelib.Algebra.Ring
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration
open Purelib.Integration.Polynomial.Gaussian
open Purelib.Topology.Chain

/-- Materialize each original affine occurrence's exact canonical primitive sum once.

The original endpoint maps and physical point map retain their nominal
parents. Every actual partition and primitive is read from the supplied
stored banks; repeated word occurrences can reuse this same row value.
-/
def rowValues {Vertex : Type} {count : Nat} (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    {cells : Cells} (bank : Bank cells) : VectorData Canonical count :=
  vectorOfFn fun entry => Norm.Sum.Basic.gaussianSum
    ((partitions.get entry).intervals.map (cellValue bank (point (starts entry)) (point (finishes entry))))

/-- Every stored row is the same original affine occurrence's ordered partition sum. -/
theorem rowValues_get {Vertex : Type} {count : Nat} (point : Vertex → Canonical) (starts finishes : Fin count → Vertex)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    {cells : Cells} (bank : Bank cells) (entry : Fin count) :
    rowValues point starts finishes partitions bank entry = Norm.Sum.Basic.gaussianSum
      ((partitions.get entry).intervals.map (cellValue bank (point (starts entry)) (point (finishes entry)))) :=
  vectorOfFn_apply _ entry

/-- Fold the independently retained original scanner counts in the same physical word order. -/
def wordCrossings {parameter : Rational} {count : Nat} {curves : VectorData RationalCurve count}
    {whole : DependentVector fun entry : Fin count => RationalCurve.Turning.Prepared (curves entry) 0 1}
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (word : List (Fin count)) : Int :=
  word.foldr (fun entry total => (comparisons.get entry).traversal.crossings + total) 0

/-- The opaque original crossing fold has its literal ordered finite reading. -/
private theorem wordCrossings_readback {parameter : Rational} {count : Nat}
    {curves : VectorData RationalCurve count}
    {whole : DependentVector fun entry : Fin count => RationalCurve.Turning.Prepared (curves entry) 0 1}
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (word : List (Fin count)) : wordCrossings comparisons word =
      word.foldr (fun entry total => (comparisons.get entry).traversal.crossings + total) 0 := rfl

/-- Read exactly the original independent crossing cache at every retained ordered occurrence. -/
theorem wordCrossings_eq {parameter : Rational} {count : Nat} {curves : VectorData RationalCurve count}
    {whole : DependentVector fun entry : Fin count => RationalCurve.Turning.Prepared (curves entry) 0 1}
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (word : List (Fin count)) : wordCrossings comparisons word =
      word.foldr (fun entry total => (comparisons.get entry).traversal.crossings + total) 0 :=
  wordCrossings_readback comparisons word

/-- Actual concatenated occurrence words add their same stored independent crossing counts. -/
theorem wordCrossings_append {parameter : Rational} {count : Nat} {curves : VectorData RationalCurve count}
    {whole : DependentVector fun entry : Fin count => RationalCurve.Turning.Prepared (curves entry) 0 1}
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (first second : List (Fin count)) :
    wordCrossings comparisons (first ++ second) =
      wordCrossings comparisons first + wordCrossings comparisons second := by
  induction first with
  | nil =>
      change wordCrossings comparisons second = 0 + wordCrossings comparisons second
      exact (Arithmetic.zero_add _).symm
  | cons entry remaining retained =>
      change (comparisons.get entry).traversal.crossings + wordCrossings comparisons (remaining ++ second) =
        ((comparisons.get entry).traversal.crossings + wordCrossings comparisons remaining) +
          wordCrossings comparisons second
      rewrite [retained]
      exact (Arithmetic.add_assoc _ _ _).symm

/-- The original exact endpoint incidences telescope stored row values and actual integer period multiplicities. -/
private theorem values_path {Vertex : Type} {count : Nat} (starts finishes : Fin count → Vertex)
    (reading : Vertex → Canonical) (rows : Fin count → Canonical) (crossings : Fin count → Int) (period : Canonical) :
    {word : List (Fin count)} → {first last : Vertex} →
    (path : PathBoundary.PathEndpoints starts finishes word first last) →
    (∀ entry ∈ word, rows entry = reading (finishes entry) - reading (starts entry) +
      (crossings entry : Canonical) * period) →
    Norm.Sum.Basic.gaussianSum (word.map rows) = reading last - reading first +
      ((word.foldr (fun entry (total : Int) => crossings entry + total) 0 : Int) : Canonical) * period
  | _, _, _, .nil _, _ => by
      change (0 : Canonical) = _ - _ + ((0 : Int) : Canonical) * period
      rewrite [IntCast.cast_zero]
      ring1
  | _, _, _, @PathBoundary.PathEndpoints.cons _ _ _ _ entry remaining last tail, localValues => by
      change rows entry + Norm.Sum.Basic.gaussianSum (remaining.map rows) = _
      rewrite [localValues entry (List.Mem.head remaining),
        values_path starts finishes reading rows crossings period tail
          (fun next member => localValues next (List.Mem.tail entry member))]
      change reading (finishes entry) - reading (starts entry) + (crossings entry : Canonical) * period +
          (reading last - reading (finishes entry) +
            ((remaining.foldr (fun entry (total : Int) => crossings entry + total) 0 : Int) : Canonical) * period) =
        reading last - reading (starts entry) +
          ((crossings entry + remaining.foldr (fun entry (total : Int) => crossings entry + total) 0 : Int) :
            Canonical) * period
      rewrite [IntCast.add]
      ring1

section Word

variable {parameter : Rational} (canonical : Source parameter)
  (program : CertifiedProgram.Program periodOperations) (original : program = canonical.periodProgram)
  {request : CertifiedProgram.Request} (prepared : CertifiedProgram.Program.Prepared program request)
  (cells : Cells) (cells_original : ∀ entry, cells entry = canonical.preparedCell program original prepared entry)
  (bank : Bank cells) (bank_original : ∀ entry, bank.get entry =
    Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive.ofPolynomial
      (Cell.Primitive.displacedPolynomial (cells entry)) Cell.Primitive.unitBox)

include canonical original cells_original bank_original

/-- An original finite affine word has its true endpoint residual and independently computed same-period correction.

The original nominal endpoint path derives every geometric meeting.
Materialized original preparations, comparisons, partitions and primitive
rows remain supplied caches. No desired source equation, count, winding
or integral comparison is a premise, including the empty word.
-/
theorem word_increment {Vertex : Type} {count : Nat} (point : Vertex → Canonical)
    (starts finishes : Fin count → Vertex) (curves : VectorData RationalCurve count)
    (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => RationalCurve.Turning.Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (rows : VectorData Canonical count)
    (rows_original : ∀ entry, rows entry = Norm.Sum.Basic.gaussianSum
      ((partitions.get entry).intervals.map (cellValue bank (point (starts entry)) (point (finishes entry)))))
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) :
    Norm.Sum.Basic.gaussianSum (word.map rows) =
      pointValue bank prepared ⟨(point last).re, (point last).im⟩ -
        pointValue bank prepared ⟨(point first).re, (point first).im⟩ +
          (wordCrossings comparisons word : Canonical) * prepared.cache.sample := by
  apply values_path starts finishes (fun vertex => pointValue bank prepared ⟨(point vertex).re, (point vertex).im⟩)
    rows (fun entry => (comparisons.get entry).traversal.crossings) prepared.cache.sample path
  intro entry _
  have actual := partition_increment canonical program original prepared cells cells_original bank bank_original
    (point (starts entry)) (point (finishes entry)) (curves entry) (curves_original entry)
    (whole.get entry) (comparisons.get entry) (partitions.get entry)
  rewrite [coordinates_one, coordinates_zero] at actual
  exact (rows_original entry).trans actual

/-- Actual closure leaves the original signed scanner count in the same period units. -/
theorem closed_word_increment {Vertex : Type} {count : Nat} (point : Vertex → Canonical)
    (starts finishes : Fin count → Vertex) (curves : VectorData RationalCurve count)
    (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
    (whole : DependentVector fun entry : Fin count => RationalCurve.Turning.Prepared (curves entry) 0 1)
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (partitions : DependentVector fun entry : Fin count =>
      AxisPartition 0 1 (cuts (point (starts entry)) (point (finishes entry))))
    (rows : VectorData Canonical count)
    (rows_original : ∀ entry, rows entry = Norm.Sum.Basic.gaussianSum
      ((partitions.get entry).intervals.map (cellValue bank (point (starts entry)) (point (finishes entry)))))
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base) :
    Norm.Sum.Basic.gaussianSum (word.map rows) =
      (wordCrossings comparisons word : Canonical) * prepared.cache.sample := by
  have actual := word_increment canonical program original prepared cells cells_original bank bank_original
    point starts finishes curves curves_original whole comparisons partitions rows rows_original path
  exact actual.trans (by ring1)

end Word

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
