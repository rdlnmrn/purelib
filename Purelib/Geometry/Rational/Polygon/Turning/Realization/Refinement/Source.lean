module

public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
-- Source and observation transports reduce the owning refinement cast at reflexive endpoints.
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation.Reversed
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.Map
import Purelib.Data.Int.Arithmetic
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Coherent.Additive
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained sources on signed original coordinate refinements

The exact source family follows the original refinement tree and its actual
orientation. Each leaf keeps its genuine source observations; negative
leaves additionally keep their actual parameter-reversed observations.
Joins share one retained middle anchor, and reversal changes only the
orientation and endpoint indices. No source reading or cut balance is a
field of this family.
-/

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive (CellOccurrence)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Sources → OriginalSources
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Algebra.Ring
open Purelib.Data.List
open Purelib.Data.Int
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

variable {parameter : Rational} {positive : 0 < parameter}

namespace Sources

/-- The exact signed source reading swaps its retained anchors and negates its actual integer count under reversal. -/
@[expose] def Reading (negative : Bool) (output first last period : CoherentNamed) (cuts : Int) :=
  match negative with
  | false => Endpoint.Reading output first last period cuts
  | true => Endpoint.Reading output last first period (-cuts)

set_option genInjectivity false in
/-- An original leaf retains its genuine observed source, and only a negative leaf needs the backward source cache.

The original realization, source parent, retained finite count and complete
forward observation remain unchanged. The negative branch additionally
retains the genuine reversed programs, swapped physical preparations,
heads, ordered occurrences and both whole folds of that same observation.
-/
structure Original (negative : Bool) {Item : Type} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) where
  /-- The same original finite source parent of the retained leaf. -/
  sources : OriginalSources original
  /-- The same certified finite count already retained by the original source observation. -/
  count : {value : Nat // value = entries.length}
  /-- The same complete original forward source observation without constructing a table or fold. -/
  observation : OriginalSources.Observation original sources count.val count.property
  /-- The genuine backward observation retained by a negative leaf, or trivial unit when positive. -/
  reversed : match negative with
    | false => ULift.{2, 0} Unit
    | true => OriginalSources.Observation.Reversed observation

namespace Original

variable {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
  {original : Realization positive turns base entries} {negative : Bool}

/-- Read the same genuine backward observation retained by an actually negative leaf. -/
@[expose] def backwards (actual : Original true original) :
    OriginalSources.Observation.Reversed actual.observation := actual.reversed

/-- Adopt a genuine original forward observation without constructing an unused backward bank. -/
def forward (sources : OriginalSources original) (count : {value : Nat // value = entries.length})
    (actual : OriginalSources.Observation original sources count.val count.property) : Original false original :=
  ⟨sources, count, actual, ⟨()⟩⟩

/-- Adopt both actual observed orientations of the same original source parent and finite count. -/
def backward (sources : OriginalSources original) (count : {value : Nat // value = entries.length})
    (actual : OriginalSources.Observation original sources count.val count.property)
    (backwards : OriginalSources.Observation.Reversed actual) : Original true original :=
  ⟨sources, count, actual, backwards⟩

/-- A signed leaf uses the same bounded original physical cell-occurrence indices in either orientation. -/
@[expose] def Index (actual : Original negative original) :=
  CellOccurrence (point := point)
    (starts := OriginalSources.initial original actual.sources)
    (finishes := OriginalSources.terminal original actual.sources) actual.observation.chords.partitions

/-- Read the same retained source producer at its original bounded occurrence and actual orientation. -/
@[expose] def program : {negative : Bool} → (actual : Original negative original) → actual.Index → RefinementProgram
  | false, actual, index => (actual.observation.programRows.programs.get index.1) index.2
  | true, actual, index => (actual.backwards.programs.get index.1) index.2

/-- Read the same completed producer head at the same original bounded occurrence and orientation. -/
@[expose] def head : {negative : Bool} → (actual : Original negative original) → actual.Index → CoherentNamed
  | false, actual, index => (actual.observation.programRows.heads.get index.1) index.2
  | true, actual, index => (actual.backwards.heads.get index.1) index.2

/-- Every selected saved head belongs to the same selected original program pointer. -/
theorem head_original (actual : Original negative original) (index : actual.Index) :
    actual.head index = (actual.program index).output := by
  cases negative with
  | false => exact OriginalSources.Observation.heads_original actual.observation index.1 index.2
  | true => exact actual.backwards.heads_eq index.1 index.2

/-- Read the already retained complete occurrence word, including its actual backward order. -/
@[expose] def word : {negative : Bool} → (actual : Original negative original) → List actual.Index
  | false, actual => actual.observation.summary.occurrences
  | true, actual => actual.backwards.occurrences

/-- Read both already retained complete source observations for the same selected oriented word. -/
@[expose] def folds : {negative : Bool} → Original negative original → CoherentNamed × GeometricApproximation
  | false, actual => actual.observation.summary.folds
  | true, actual => actual.backwards.folds

/-- The selected saved output is the exact original output fold of its same ordered program occurrences. -/
theorem folds_output (actual : Original negative original) :
    actual.folds.1 = RefinementProgram.outputSum (actual.word.map actual.program) := by
  cases negative with
  | false => exact actual.observation.summary.folds_output
  | true => exact actual.backwards.folds_output

/-- The selected saved geometric observation is the original fold of those same ordered program occurrences. -/
theorem folds_geometric (actual : Original negative original) :
    actual.folds.2 = RefinementProgram.geometricSum (actual.word.map actual.program) := by
  cases negative with
  | false => exact actual.observation.summary.folds_geometric
  | true => exact actual.backwards.folds_geometric

/-- Genuine signed leaf sources derive their complete anchored reading from the same independent original scans.

The positive case uses the retained physical, radial and canonical source
comparisons. The negative case uses its actual parameter-reversed programs
and complete source observations; integer negation retains the original
cut convention and every complete circuit.
-/
def reading (actual : Original negative original) (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal) :
    Reading negative actual.folds.1 first.fold.1 last.fold.1 period.1 original.chain.crossings := by
  cases negative with
  | false =>
      exact OriginalSources.Observation.reading_ofFolds actual.observation canonical period
        periodOutput periodGeometric quarterHeads quartersOriginal first last
        actual.folds.1 first.fold.1 last.fold.1 original.chain.crossings rfl rfl rfl
        (OriginalSources.Observation.crossings_eq actual.observation)
  | true =>
      change Endpoint.Reading actual.backwards.folds.1 last.fold.1 first.fold.1 period.1
        (-original.chain.crossings)
      dsimp only [Endpoint.Reading]
      have negated : ((-original.chain.crossings : Int) : Canonical) =
          -(original.chain.crossings : Canonical) :=
        Purelib.Algebra.Ring.IntCast.neg (R := Canonical) original.chain.crossings
      rewrite [negated, ← OriginalSources.Observation.crossings_eq actual.observation]
      exact OriginalSources.Observation.Reversed.reading actual.backwards canonical period
        periodOutput periodGeometric quarterHeads quartersOriginal first last

/-- Read the complete signed cut fold of the same retained original comparison bank. -/
@[expose] def crossings (actual : Original negative original) : Int :=
  Primitive.wordCrossings actual.observation.chords.comparisons original.positions

/-- The retained source-table scanner fold belongs to that same original geometric realization. -/
theorem crossings_original (actual : Original negative original) :
    actual.crossings = original.chain.crossings :=
  OriginalSources.Observation.crossings_eq actual.observation

end Original

end Sources

namespace Sources

/-- Retained signed source data follows the same original refinement and actual shared endpoint anchors.

Each join stores its one actual middle anchor beside the two child banks.
Whole reversal flips the orientation and swaps those same endpoint owners.
An empty word retains its genuine empty source and both anchors. No local or total
source, turn, count or Euler comparison is supplied as data.
-/
@[expose] def Data (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation) (negative : Bool) :
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    Endpoint.Observation canonical period first → Endpoint.Observation canonical period last → Type 3
  | first, _, _, .empty _, _, _ =>
      (original : {value : Realization positive (fun _ : Unit => Lifted.zero positive) first [] //
        value = Realization.nil first}) × Original negative original.val
  | _, _, _, .forward original _ _, _, _ => Original negative original
  | _, _, _, .backward original _ _, _, _ => Original (!negative) original
  | _, _, _, @Refinement.joined _ _ _ middle _ _ _ left right _ _, first, last =>
      (anchor : Endpoint.Observation canonical period middle) ×
      Data canonical period negative left first anchor × Data canonical period negative right anchor last
  | _, _, _, .reversed original _ _, first, last => Data canonical period (!negative) original last first

end Sources

set_option genInjectivity false in
/-- Retained signed source data belongs to the exact original refinement and complete endpoint observations.

The one-field envelope keeps the original source cache tree. Joins retain
the same supplied middle observation and child payload pointers; the path,
its original leaf realizations and all endpoint owners remain type indices.
No source reading, winding or Euler equation is supplied as data.
-/
structure Sources (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation) (negative : Bool)
    {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    (firstAnchor : Endpoint.Observation canonical period first)
    (lastAnchor : Endpoint.Observation canonical period last) where
  /-- The same signed source payload follows the original path and retained anchors. -/
  data : Sources.Data canonical period negative path firstAnchor lastAnchor

constructive_injectivity Sources

namespace Sources

variable {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}
  {negative : Bool}

/-- Adopt the genuine empty source beside both independently retained complete endpoint observations. -/
def ofEmpty {base : Direction parameter} (first last : Endpoint.Observation canonical period base)
    (original : {value : Realization positive (fun _ : Unit => Lifted.zero positive) base [] //
      value = Realization.nil base})
    (actual : Original negative original.val) :
    Sources canonical period negative (Refinement.empty (positive := positive) base) first last := ⟨⟨original, actual⟩⟩

/-- Adopt the genuine source cache of the same complete original forward realization and displayed word. -/
def ofForward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (vertices : List Canonical)
    (verticesOriginal : vertices = original.points)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal)
    (actual : Original negative original) :
    Sources canonical period negative (.forward original vertices verticesOriginal) first last := ⟨actual⟩

/-- Adopt the genuine complementary source of the same supplied original geometric reversal. -/
def ofBackward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (backwards : Realization.Reversed original)
    (same : backwards.original = original.chain)
    (first : Endpoint.Observation canonical period original.terminal)
    (last : Endpoint.Observation canonical period base)
    (actual : Original (!negative) original) :
    Sources canonical period negative (.backward original backwards same) first last := ⟨actual⟩

/-- Join the actual child source banks while retaining their one same middle endpoint observation. -/
def ofJoined {first middle last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices)
    (vertices : List Canonical) (same : vertices = leftVertices ++ rightVertices)
    (firstAnchor : Endpoint.Observation canonical period first)
    (middleAnchor : Endpoint.Observation canonical period middle)
    (lastAnchor : Endpoint.Observation canonical period last)
    (leftSources : Sources canonical period negative left firstAnchor middleAnchor)
    (rightSources : Sources canonical period negative right middleAnchor lastAnchor) :
    Sources canonical period negative (.joined left right vertices same) firstAnchor lastAnchor :=
  ⟨⟨middleAnchor, leftSources.data, rightSources.data⟩⟩

/-- Read the exact complete shared endpoint from the supplied joined source tree. -/
abbrev middleAnchor {firstRay middleRay lastRay : Direction parameter}
    {leftVertices rightVertices vertices : List Canonical}
    {leftPath : Refinement positive firstRay middleRay leftVertices}
    {rightPath : Refinement positive middleRay lastRay rightVertices} {same : vertices = leftVertices ++ rightVertices}
    {first : Endpoint.Observation canonical period firstRay} {last : Endpoint.Observation canonical period lastRay}
    (actual : Sources canonical period negative (.joined leftPath rightPath vertices same) first last) :
    Endpoint.Observation canonical period middleRay := actual.data.1

/-- Read the same complete left source payload at its actual retained shared endpoint. -/
abbrev left {firstRay middleRay lastRay : Direction parameter}
    {leftVertices rightVertices vertices : List Canonical}
    {leftPath : Refinement positive firstRay middleRay leftVertices}
    {rightPath : Refinement positive middleRay lastRay rightVertices} {same : vertices = leftVertices ++ rightVertices}
    {first : Endpoint.Observation canonical period firstRay} {last : Endpoint.Observation canonical period lastRay}
    (actual : Sources canonical period negative (.joined leftPath rightPath vertices same) first last) :
    Sources canonical period negative leftPath first actual.middleAnchor := ⟨actual.data.2.1⟩

/-- Read the same complete right source payload at that original retained shared endpoint. -/
abbrev right {firstRay middleRay lastRay : Direction parameter}
    {leftVertices rightVertices vertices : List Canonical}
    {leftPath : Refinement positive firstRay middleRay leftVertices}
    {rightPath : Refinement positive middleRay lastRay rightVertices} {same : vertices = leftVertices ++ rightVertices}
    {first : Endpoint.Observation canonical period firstRay} {last : Endpoint.Observation canonical period lastRay}
    (actual : Sources canonical period negative (.joined leftPath rightPath vertices same) first last) :
    Sources canonical period negative rightPath actual.middleAnchor last := ⟨actual.data.2.2⟩

/-- Whole-word reversal adopts the same retained source tree with complementary orientation and swapped anchors. -/
def ofReversed {first last : Direction parameter} {originalVertices : List Canonical}
    (original : Refinement positive first last originalVertices) (vertices : List Canonical)
    (same : vertices = Purelib.Geometry.Rational.Polygon.Chain.reversedTargets (point first) originalVertices)
    (firstAnchor : Endpoint.Observation canonical period last)
    (lastAnchor : Endpoint.Observation canonical period first)
    (actual : Sources canonical period (!negative) original lastAnchor firstAnchor) :
    Sources canonical period negative (.reversed original vertices same) firstAnchor lastAnchor := ⟨actual.data⟩

/-- Transport only the endpoint indices of the same original refinement, source tree and complete anchor caches. -/
def cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor) :
    Sources canonical period negative (path.cast firstSame lastSame)
      (firstAnchor.cast firstSame) (lastAnchor.cast lastSame) := by
  cases firstSame
  cases lastSame
  rewrite [Refinement.cast_rfl path, Endpoint.Observation.cast_rfl firstAnchor,
    Endpoint.Observation.cast_rfl lastAnchor]
  exact actual

/-- Join the same original source banks through a genuine endpoint meeting and retained whole path.

The left path and its endpoint observations follow their exact original
index transport. The supplied whole path is the same original joined
constructor, and the two child banks share one actual middle anchor view.
No source, scanner or winding balance is supplied.
-/
def ofJoinedCast {first middle otherMiddle last : Direction parameter}
    {leftVertices rightVertices : List Canonical}
    (left : Refinement positive first middle leftVertices)
    (right : Refinement positive otherMiddle last rightVertices)
    (meeting : middle = otherMiddle)
    (firstAnchor : Endpoint.Observation canonical period first)
    (middleAnchor : Endpoint.Observation canonical period middle)
    (lastAnchor : Endpoint.Observation canonical period last)
    (firstView : Endpoint.Observation canonical period first)
    (middleView : Endpoint.Observation canonical period otherMiddle)
    (firstOriginal : Endpoint.Observation.Cast rfl firstAnchor firstView)
    (middleOriginal : Endpoint.Observation.Cast meeting middleAnchor middleView)
    (leftSources : Sources canonical period negative left firstAnchor middleAnchor)
    (rightSources : Sources canonical period negative right middleView lastAnchor)
    (whole : Refinement positive first last (leftVertices ++ rightVertices))
    (wholeOriginal : whole = (left.cast rfl meeting).append right) :
    Sources canonical period negative whole firstView lastAnchor := by
  change firstView = firstAnchor.cast rfl at firstOriginal
  change middleView = middleAnchor.cast meeting at middleOriginal
  let leftAtViews : Sources canonical period negative (left.cast rfl meeting) firstView middleView := by
    cases firstOriginal
    cases middleOriginal
    exact cast (canonical := canonical) (period := period) (negative := negative) rfl meeting left
      (firstAnchor := firstAnchor) (lastAnchor := middleAnchor) leftSources
  cases wholeOriginal
  exact ofJoined (canonical := canonical) (period := period) (negative := negative)
    (left.cast rfl meeting) right _ rfl firstView middleView lastAnchor leftAtViews rightSources

/-- Bounded signed occurrences follow the same original refinement tree and retain every leaf cell index. -/
@[expose] def Index : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    Sources canonical period negative path firstAnchor lastAnchor → Type
  | _, _, _, _, .empty _, _, _, actual => Original.Index actual.data.2
  | _, _, _, _, .forward _ _ _, _, _, actual => Original.Index actual.data
  | _, _, _, _, .backward _ _ _, _, _, actual => Original.Index actual.data
  | negative, _, _, _, .joined left right _ _, _, _, actual =>
      _root_.Sum (Index (negative := negative) left ⟨actual.data.2.1⟩)
        (Index (negative := negative) right ⟨actual.data.2.2⟩)
  | negative, _, _, _, .reversed original _ _, _, _, actual => Index
    (negative := !negative) original ⟨actual.data⟩

/-- Read an original producer through its same bounded signed occurrence, without rebuilding any leaf table. -/
@[expose] def program : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
      Index (canonical := canonical) (period := period) (negative := negative) path actual → RefinementProgram
  | _, _, _, _, .empty _, _, _, actual, index => Original.program actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => Original.program actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => Original.program actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl index => program (negative := negative) left ⟨actual.data.2.1⟩ index
      | .inr index => program (negative := negative) right ⟨actual.data.2.2⟩ index
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      program (negative := !negative) original ⟨actual.data⟩ index

/-- Read the actual completed source head at the same retained signed occurrence. -/
@[expose] def head : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
      Index (canonical := canonical) (period := period) (negative := negative) path actual → CoherentNamed
  | _, _, _, _, .empty _, _, _, actual, index => Original.head actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => Original.head actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => Original.head actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl index => head (negative := negative) left ⟨actual.data.2.1⟩ index
      | .inr index => head (negative := negative) right ⟨actual.data.2.2⟩ index
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      head (negative := !negative) original ⟨actual.data⟩ index

/-- Every recursive source reader returns the already completed head of its selected original producer. -/
theorem head_original : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
    (index : Index (canonical := canonical) (period := period) (negative := negative) path actual) →
      head (canonical := canonical) (period := period) (negative := negative) path actual index =
        (program (canonical := canonical) (period := period) (negative := negative) path actual index).output
  | _, _, _, _, .empty _, _, _, actual, index => Original.head_original actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => Original.head_original actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => Original.head_original actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl index => head_original
        (negative := negative) left ⟨actual.data.2.1⟩ index
      | .inr index => head_original
        (negative := negative) right ⟨actual.data.2.2⟩ index
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      head_original (negative := !negative) original ⟨actual.data⟩ index

/-- Construct the ordered signed occurrence word once from the same cached leaf words and original join order.

Negative joins traverse the right child before the left child. Whole
reversal delegates to its actual complementary source tree; no leaf
word is reversed or scanned again by this operation.
-/
@[expose] def word : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
      List (Index (canonical := canonical) (period := period) (negative := negative) path actual)
  | _, _, _, _, .empty _, _, _, actual => Original.word actual.data.2
  | _, _, _, _, .forward _ _ _, _, _, actual => Original.word actual.data
  | _, _, _, _, .backward _ _ _, _, _, actual => Original.word actual.data
  | false, _, _, _, .joined left right _ _, _, _, actual =>
      (word (negative := false) left ⟨actual.data.2.1⟩).map _root_.Sum.inl ++
        (word (negative := false) right ⟨actual.data.2.2⟩).map _root_.Sum.inr
  | true, _, _, _, .joined left right _ _, _, _, actual =>
      (word (negative := true) right ⟨actual.data.2.2⟩).map _root_.Sum.inr ++
        (word (negative := true) left ⟨actual.data.2.1⟩).map _root_.Sum.inl
  | negative, _, _, _, .reversed original _ _, _, _, actual => word
    (negative := !negative) original ⟨actual.data⟩

/-- A retained integer reads the same original coordinate scanner and its complete raw-four normalization. -/
@[expose] def Cuts {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) :=
  {value : Int // value = path.crossings ∧
    Basic.chainRaw coordinatePolynomial (point first) path.points =
      vertexQuarterPhase coordinatePolynomial (point last) -
        vertexQuarterPhase coordinatePolynomial (point first) + 4 * value}

/-- Retain a supplied derived integer with the same original scanner and raw-four normalization. -/
private def ofCrossings {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) (cuts : Int) (same : cuts = path.crossings) : Cuts path :=
  ⟨cuts, same, path.raw_eq.trans (congrArg (fun value : Int =>
    vertexQuarterPhase coordinatePolynomial (point last) -
      vertexQuarterPhase coordinatePolynomial (point first) + 4 * value) same.symm)⟩

namespace Observation

set_option genInjectivity false in
/-- Complete source observations retain the actual signed word, output fold and derived anchored reading.

The occurrence word is constructed once from the original source tree.
The output uses only its retained leaf heads and whole folds. Its reading
keeps both original endpoint anchors and the independently scanned
integer of the actual geometric refinement.
-/
structure Data {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor) where
  /-- The retained assembled signed occurrence word and its exact original word equation. -/
  occurrences : {value : List (Index (canonical := canonical) (period := period) (negative := negative) path actual) //
    value = word (canonical := canonical) (period := period) (negative := negative) path actual}
  /-- The retained completed output fold and its exact ordered program-sum equation. -/
  output : {value : CoherentNamed //
    value = RefinementProgram.outputSum (occurrences.val.map (program (canonical := canonical) (period := period)
      (negative := negative) path actual))}
  /-- The retained independently scanned integer count with its raw-four normalization. -/
  cuts : Cuts path
  /-- The derived anchored source reading at both original endpoints and the retained count. -/
  reading : Reading negative output.val firstAnchor.fold.1 lastAnchor.fold.1 period.1 cuts.val

end Observation

set_option genInjectivity false in
/-- The completed source interpretation retains its exact word, output, original cuts and derived anchored reading.

Its one-field envelope preserves the assembled observations while keeping
the original path, source tree and endpoint owners in a named result type.
The scanner correspondence and source reading are derived by preparation.
-/
structure Observation {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor) where
  /-- Retain the same assembled signed word, output fold, original count and genuine source reading. -/
  data : Observation.Data (canonical := canonical) (period := period) (negative := negative) path actual

constructive_injectivity Observation

/-- Complementary source orientation swaps the same anchors and negates the actual original integer. -/
private def reverseReading (negative : Bool) (output first last period : CoherentNamed) (cuts : Int)
    (original : Reading (!negative) output last first period cuts) :
    Reading negative output first last period (-cuts) := by
  cases negative with
  | false => exact original
  | true =>
      change Endpoint.Reading output last first period (-(-cuts))
      have twice : -(-cuts) = cuts := Int.neg_neg cuts
      rewrite [twice]
      exact original

namespace Observation

variable {first last : Direction parameter} {vertices : List Canonical}
  {path : Refinement positive first last vertices}
  {firstAnchor : Endpoint.Observation canonical period first}
  {lastAnchor : Endpoint.Observation canonical period last}
  {actual : Sources canonical period negative path firstAnchor lastAnchor}

/-- Read the same already assembled complete signed occurrence word. -/
@[expose] def occurrences (observed : Observation (canonical := canonical) (period := period) (negative := negative)
  path actual) :
    List (Index (canonical := canonical) (period := period) (negative := negative) path actual) :=
  observed.data.occurrences.val

/-- Read the same completed original output fold without calling any producer. -/
@[expose] def output (observed : Observation (canonical := canonical) (period := period) (negative := negative)
  path actual) : CoherentNamed := observed.data.output.val

/-- The retained complete output belongs to exactly its original ordered signed program word. -/
theorem output_original (observed : Observation (canonical := canonical) (period := period) (negative := negative)
  path actual) :
    observed.output = RefinementProgram.outputSum
      (observed.occurrences.map (program (canonical := canonical) (period := period) (negative := negative)
        path actual)) := observed.data.output.property

/-- Read the same once-derived complete scanner integer without folding any child path again. -/
@[expose] def crossings (observed : Observation (canonical := canonical) (period := period)
    (negative := negative) path actual) : Int := observed.data.cuts.val

/-- The cached integer is the complete independently scanned integer of that same original geometric refinement. -/
theorem crossings_original (observed : Observation (canonical := canonical) (period := period)
    (negative := negative) path actual) : observed.crossings = path.crossings := observed.data.cuts.property.1

/-- The cached integer keeps the actual original raw-four program and both endpoint quarter phases. -/
theorem raw {first last : Direction parameter} {vertices : List Canonical}
    {path : Refinement positive first last vertices}
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    Basic.chainRaw coordinatePolynomial (point first) path.points =
      vertexQuarterPhase coordinatePolynomial (point last) -
        vertexQuarterPhase coordinatePolynomial (point first) + 4 * observed.crossings :=
  observed.data.cuts.property.2

/-- The assembled output has the derived anchored reading of the same complete geometric refinement. -/
def reading (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    Reading negative observed.output firstAnchor.fold.1 lastAnchor.fold.1 period.1 path.crossings :=
  Eq.ndrec (motive := fun cuts : Int =>
    Reading negative observed.output firstAnchor.fold.1 lastAnchor.fold.1 period.1 cuts)
    observed.data.reading observed.data.cuts.property.1

/-- Read the derived complete source comparison at supplied exact output, anchor and original-scanner values.

Only genuine scalar readbacks transport the already constructed result.
The original tree, occurrence word, program and head banks, independently
scanned path and complete endpoint observations remain retained unchanged.
-/
def reading_ofFolds (observed : Observation (canonical := canonical) (period := period)
    (negative := negative) path actual) (output firstValue lastValue : CoherentNamed) (cuts : Int)
    (outputOriginal : observed.output = output) (firstOriginal : firstAnchor.fold.1 = firstValue)
    (lastOriginal : lastAnchor.fold.1 = lastValue) (cutsOriginal : path.crossings = cuts) :
    Reading negative output firstValue lastValue period.1 cuts := by
  cases outputOriginal
  cases firstOriginal
  cases lastOriginal
  cases cutsOriginal
  exact reading observed

/-- Adopt completed child observations on the same original joined source tree.

Both original source banks, complete endpoint observations, signed words,
heads, whole folds and derived readers remain the supplied objects. Only
new proper prefix arithmetic and the joined count/controller are built;
no child observation, source, scanner or original programme is prepared.
-/
def ofJoined {firstRay middleRay lastRay : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive firstRay middleRay leftVertices)
    (right : Refinement positive middleRay lastRay rightVertices)
    (vertices : List Canonical) (same : vertices = leftVertices ++ rightVertices) :
    {negative : Bool} →
    (first : Endpoint.Observation canonical period firstRay) →
    (last : Endpoint.Observation canonical period lastRay) →
    (actual : Sources canonical period negative (.joined left right vertices same) first last) →
    Observation (canonical := canonical) (period := period) (negative := negative)
      (firstAnchor := first) (lastAnchor := actual.middleAnchor) left actual.left →
    Observation (canonical := canonical) (period := period) (negative := negative)
      (firstAnchor := actual.middleAnchor) (lastAnchor := last) right actual.right →
    Observation (canonical := canonical) (period := period) (negative := negative)
      (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual
  | false, first, last, actual, leftObserved, rightObserved =>
      let WholeIndex := _root_.Sum
        (Index (canonical := canonical) (period := period) (negative := false)
          (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩)
        (Index (canonical := canonical) (period := period) (negative := false)
          (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩)
      let leftWord : List WholeIndex := leftObserved.data.occurrences.val.map _root_.Sum.inl
      let rightWord : List WholeIndex := rightObserved.data.occurrences.val.map _root_.Sum.inr
      let source : WholeIndex → RefinementProgram := _root_.Sum.elim
        (program (canonical := canonical) (period := period) (negative := false)
          (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩)
        (program (canonical := canonical) (period := period) (negative := false)
          (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩)
      let sourceHeads : WholeIndex → CoherentNamed := _root_.Sum.elim
        (head (canonical := canonical) (period := period) (negative := false)
          (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩)
        (head (canonical := canonical) (period := period) (negative := false)
          (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩)
      have headsOriginal (index : WholeIndex) : sourceHeads index = (source index).output := by
        cases index with
        | inl index =>
            exact head_original (canonical := canonical) (period := period) (negative := false)
              (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩ index
        | inr index =>
            exact head_original (canonical := canonical) (period := period) (negative := false)
              (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩ index
      have leftPrograms : leftWord.map source =
          leftObserved.data.occurrences.val.map (program (canonical := canonical) (period := period)
            (negative := false) (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩) := by
        dsimp only [leftWord, source]
        rewrite [Map.map_map]
        rfl
      have rightPrograms : rightWord.map source =
          rightObserved.data.occurrences.val.map (program (canonical := canonical) (period := period)
            (negative := false) (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩) := by
        dsimp only [rightWord, source]
        rewrite [Map.map_map]
        rfl
      have leftOutput := leftObserved.data.output.property.trans
        (congrArg RefinementProgram.outputSum leftPrograms.symm)
      have rightOutput := rightObserved.data.output.property.trans
        (congrArg RefinementProgram.outputSum rightPrograms.symm)
      let joined := RefinementProgram.appendObservations (Item := WholeIndex) source sourceHeads headsOriginal
        leftWord rightWord leftObserved.data.output.val rightObserved.data.output.val leftOutput rightOutput
      let occurrences := leftWord ++ rightWord
      have occurrencesOriginal : occurrences =
          word (canonical := canonical) (period := period) (negative := false)
            (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual := by
        change leftObserved.data.occurrences.val.map _root_.Sum.inl ++
            rightObserved.data.occurrences.val.map _root_.Sum.inr =
          (word (canonical := canonical) (period := period) (negative := false)
            (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩).map _root_.Sum.inl ++
            (word (canonical := canonical) (period := period) (negative := false)
              (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩).map _root_.Sum.inr
        rewrite [leftObserved.data.occurrences.property, rightObserved.data.occurrences.property]
        rfl
      have outputOriginal : joined.1 = RefinementProgram.outputSum
          (occurrences.map (program (canonical := canonical) (period := period) (negative := false)
            (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual)) := by
        have programsOriginal : occurrences.map source = occurrences.map
            (program (canonical := canonical) (period := period) (negative := false)
              (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual) := by
          apply Map.map_congr_left
          intro index _
          cases index with
          | inl index => rfl
          | inr index => rfl
        exact joined.2.property.trans (congrArg RefinementProgram.outputSum programsOriginal)
      let joinedReading := Endpoint.Reading.joined first.fold.1 actual.data.1.fold.1 last.fold.1 period.1
        leftObserved.data.output.val rightObserved.data.output.val joined.1
        leftObserved.data.cuts.val rightObserved.data.cuts.val
        joined.2.val leftObserved.data.reading rightObserved.data.reading
      let cuts := leftObserved.data.cuts.val + rightObserved.data.cuts.val
      have cutsOriginal : cuts = left.crossings + right.crossings :=
        congrArg₂ (fun left right : Int => left + right) leftObserved.data.cuts.property.1
          rightObserved.data.cuts.property.1
      ⟨⟨⟨occurrences, occurrencesOriginal⟩, ⟨joined.1, outputOriginal⟩,
        ofCrossings (.joined left right vertices same) cuts cutsOriginal, joinedReading⟩⟩
  | true, first, last, actual, leftObserved, rightObserved =>
      let WholeIndex := _root_.Sum
        (Index (canonical := canonical) (period := period) (negative := true)
          (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩)
        (Index (canonical := canonical) (period := period) (negative := true)
          (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩)
      let leftWord : List WholeIndex := leftObserved.data.occurrences.val.map _root_.Sum.inl
      let rightWord : List WholeIndex := rightObserved.data.occurrences.val.map _root_.Sum.inr
      let source : WholeIndex → RefinementProgram := _root_.Sum.elim
        (program (canonical := canonical) (period := period) (negative := true)
          (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩)
        (program (canonical := canonical) (period := period) (negative := true)
          (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩)
      let sourceHeads : WholeIndex → CoherentNamed := _root_.Sum.elim
        (head (canonical := canonical) (period := period) (negative := true)
          (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩)
        (head (canonical := canonical) (period := period) (negative := true)
          (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩)
      have headsOriginal (index : WholeIndex) : sourceHeads index = (source index).output := by
        cases index with
        | inl index =>
            exact head_original (canonical := canonical) (period := period) (negative := true)
              (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩ index
        | inr index =>
            exact head_original (canonical := canonical) (period := period) (negative := true)
              (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩ index
      have leftPrograms : leftWord.map source =
          leftObserved.data.occurrences.val.map (program (canonical := canonical) (period := period)
            (negative := true) (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩) := by
        dsimp only [leftWord, source]
        rewrite [Map.map_map]
        rfl
      have rightPrograms : rightWord.map source =
          rightObserved.data.occurrences.val.map (program (canonical := canonical) (period := period)
            (negative := true) (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩) := by
        dsimp only [rightWord, source]
        rewrite [Map.map_map]
        rfl
      have leftOutput := leftObserved.data.output.property.trans
        (congrArg RefinementProgram.outputSum leftPrograms.symm)
      have rightOutput := rightObserved.data.output.property.trans
        (congrArg RefinementProgram.outputSum rightPrograms.symm)
      let joined := RefinementProgram.appendObservations (Item := WholeIndex) source sourceHeads headsOriginal
        rightWord leftWord rightObserved.data.output.val leftObserved.data.output.val rightOutput leftOutput
      let occurrences := rightWord ++ leftWord
      have occurrencesOriginal : occurrences =
          word (canonical := canonical) (period := period) (negative := true)
            (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual := by
        change rightObserved.data.occurrences.val.map _root_.Sum.inr ++
            leftObserved.data.occurrences.val.map _root_.Sum.inl =
          (word (canonical := canonical) (period := period) (negative := true)
            (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩).map _root_.Sum.inr ++
            (word (canonical := canonical) (period := period) (negative := true)
              (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩).map _root_.Sum.inl
        rewrite [leftObserved.data.occurrences.property, rightObserved.data.occurrences.property]
        rfl
      have outputOriginal : joined.1 = RefinementProgram.outputSum
          (occurrences.map (program (canonical := canonical) (period := period) (negative := true)
            (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual)) := by
        have programsOriginal : occurrences.map source = occurrences.map
            (program (canonical := canonical) (period := period) (negative := true)
              (firstAnchor := first) (lastAnchor := last) (.joined left right vertices same) actual) := by
          apply Map.map_congr_left
          intro index _
          cases index with
          | inl index => rfl
          | inr index => rfl
        exact joined.2.property.trans (congrArg RefinementProgram.outputSum programsOriginal)
      let joinedReading := Endpoint.Reading.joined last.fold.1 actual.data.1.fold.1 first.fold.1 period.1
        rightObserved.data.output.val leftObserved.data.output.val joined.1
        (-rightObserved.data.cuts.val) (-leftObserved.data.cuts.val)
        joined.2.val rightObserved.data.reading leftObserved.data.reading
      have cuts : -rightObserved.data.cuts.val + -leftObserved.data.cuts.val =
          -(leftObserved.data.cuts.val + rightObserved.data.cuts.val) :=
        (Arithmetic.add_comm _ _).trans (Arithmetic.neg_add _ _).symm
      let reading := Eq.ndrec (motive := fun cuts : Int =>
        Endpoint.Reading joined.1 last.fold.1 first.fold.1 period.1 cuts) joinedReading cuts
      let totalCuts := leftObserved.data.cuts.val + rightObserved.data.cuts.val
      have cutsOriginal : totalCuts = left.crossings + right.crossings :=
        congrArg₂ (fun left right : Int => left + right) leftObserved.data.cuts.property.1
          rightObserved.data.cuts.property.1
      ⟨⟨⟨occurrences, occurrencesOriginal⟩, ⟨joined.1, outputOriginal⟩,
        ofCrossings (.joined left right vertices same) totalCuts cutsOriginal, reading⟩⟩
end Observation

/-- Assemble actual signed source observations structurally from the same original refinement and retained leaf caches.

Each leaf adopts its completed word and whole output. Joins build the new
signed occurrence word once and use the original saved-head append
operation. Its comparison cancels the same retained middle anchor.
Whole reversals reuse their complementary source subtree. The resulting
integer is the original geometric scanner count, with every full circuit.
-/
def prepare (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
      Observation (canonical := canonical) (period := period) (negative := negative)
        (firstAnchor := firstAnchor) (lastAnchor := lastAnchor) path actual
  | negative, _, _, _, .empty base, first, last, actual =>
      let output := (Original.folds actual.data.2).1
      have terminalOriginal : actual.data.1.val.terminal = base := by
        rewrite [actual.data.1.property]
        rfl
      let lastOriginal := last.cast terminalOriginal.symm
      let originalReading := Original.reading actual.data.2 canonical period periodOutput periodGeometric
        quarterHeads quartersOriginal first lastOriginal
      let sameLast := congrArg Prod.fst (Endpoint.Observation.cast_fold terminalOriginal.symm last)
      let atLast := Eq.ndrec (motive := fun finish : CoherentNamed =>
        Reading negative output first.fold.1 finish period.1 actual.data.1.val.chain.crossings)
        originalReading sameLast
      have zero : actual.data.1.val.chain.crossings = 0 := by
        rewrite [actual.data.1.property]
        rfl
      let reading := Eq.ndrec (motive := fun cuts : Int =>
        Reading negative output first.fold.1 last.fold.1 period.1 cuts) atLast zero
      ⟨⟨⟨Original.word actual.data.2, rfl⟩, ⟨output, Original.folds_output actual.data.2⟩,
        ofCrossings (.empty base) 0 rfl, reading⟩⟩
  | negative, _, _, _, .forward original vertices same, first, last, actual =>
      let output := (Original.folds actual.data).1
      let cuts := Original.crossings actual.data
      let originalReading := Original.reading actual.data canonical period periodOutput periodGeometric
        quarterHeads quartersOriginal first last
      let reading := Eq.ndrec (motive := fun cuts : Int =>
        Reading negative output first.fold.1 last.fold.1 period.1 cuts)
        originalReading (Original.crossings_original actual.data).symm
      ⟨⟨⟨Original.word actual.data, rfl⟩, ⟨output, Original.folds_output actual.data⟩,
        ofCrossings (.forward original vertices same) cuts (Original.crossings_original actual.data), reading⟩⟩
  | negative, _, _, _, .backward original cachedReverse same, first, last, actual =>
      let output := (Original.folds actual.data).1
      let cuts := Original.crossings actual.data
      let originalReading := Original.reading actual.data canonical period periodOutput periodGeometric
        quarterHeads quartersOriginal last first
      let atCount := Eq.ndrec (motive := fun cuts : Int =>
        Reading (!negative) output last.fold.1 first.fold.1 period.1 cuts)
        originalReading (Original.crossings_original actual.data).symm
      let reversed := reverseReading negative output first.fold.1 last.fold.1 period.1 cuts atCount
      have reversedCuts : cachedReverse.crossings = -original.chain.crossings :=
        cachedReverse.crossings_eq.trans (congrArg (fun value => -value.crossings) same)
      have cutsOriginal : -cuts = cachedReverse.crossings :=
        (congrArg (fun value : Int => -value) (Original.crossings_original actual.data)).trans reversedCuts.symm
      ⟨⟨⟨Original.word actual.data, rfl⟩, ⟨output, Original.folds_output actual.data⟩,
        ofCrossings (.backward original cachedReverse same) (-cuts) cutsOriginal, reversed⟩⟩
  | false, _, _, _, .joined left right vertices same, first, last, actual =>
      let leftObserved := prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := false) (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩
      let rightObserved := prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := false) (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩
      Observation.ofJoined left right vertices same first last actual leftObserved rightObserved
  | true, _, _, _, .joined left right vertices same, first, last, actual =>
      let leftObserved := prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := true) (firstAnchor := first) (lastAnchor := actual.data.1) left ⟨actual.data.2.1⟩
      let rightObserved := prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := true) (firstAnchor := actual.data.1) (lastAnchor := last) right ⟨actual.data.2.2⟩
      Observation.ofJoined left right vertices same first last actual leftObserved rightObserved
  | negative, _, _, _, .reversed original vertices same, first, last, actual =>
      let observed := prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := !negative) (firstAnchor := last) (lastAnchor := first) original ⟨actual.data⟩
      let cuts := -observed.data.cuts.val
      have cutsOriginal : cuts = -original.crossings :=
        congrArg (fun value : Int => -value) observed.data.cuts.property.1
      ⟨⟨observed.data.occurrences, observed.data.output, ofCrossings (.reversed original vertices same) cuts
        cutsOriginal, reverseReading negative observed.data.output.val first.fold.1 last.fold.1 period.1
          observed.data.cuts.val observed.data.reading⟩⟩

namespace Original

/-- Construct the missing genuine source observations of the supplied original leaf at its actual signed orientation.

The original segment-source spine and finite count are computed once.
All fourteen forward views share that same source bank. Only a negative
leaf additionally materializes its genuine reversed programs, preparations,
heads, occurrence word and whole observations.
-/
def prepare (negative : Bool) {Item : Type} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) : Original negative original :=
  let sources := Realization.sources original
  let count := original.length
  let actual := OriginalSources.Observation.prepare original sources count original.length_eq
  match negative with
  | false => forward sources ⟨count, original.length_eq⟩ actual
  | true => backward sources ⟨count, original.length_eq⟩ actual
      (OriginalSources.Observation.Reversed.prepare actual)

end Original

/-- Construct missing signed source banks on the same retained original refinement and complete endpoint anchors.

Structural recursion preserves every supplied realization, reversed scan,
join and whole reversal. Each leaf materializes only its missing genuine
source observations. A join constructs one complete middle endpoint cache
and shares it between both original child banks. No target reading or
scanner count is supplied, and no original geometric path is rebuilt.
-/
def materialize (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation) (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    {negative : Bool} → {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    (firstAnchor : Endpoint.Observation canonical period first) →
    (lastAnchor : Endpoint.Observation canonical period last) →
    Sources canonical period negative path firstAnchor lastAnchor
  | negative, _, _, _, .empty base, first, last =>
      let original := Realization.nil (positive := positive) base
      ofEmpty first last ⟨original, rfl⟩ (Original.prepare negative original)
  | negative, _, _, _, .forward original vertices same, first, last =>
      ofForward original vertices same first last (Original.prepare negative original)
  | negative, _, _, _, .backward original backwards same, first, last =>
      ofBackward original backwards same first last (Original.prepare (!negative) original)
  | negative, _, _, _, @Refinement.joined _ _ _ middle _ _ _ left right vertices same, first, last =>
      let middleAnchor := Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal middle
      let leftSources := materialize canonical period quarterHeads quartersOriginal
        (negative := negative) left first middleAnchor
      let rightSources := materialize canonical period quarterHeads quartersOriginal
        (negative := negative) right middleAnchor last
      ofJoined left right vertices same first middleAnchor last leftSources rightSources
  | negative, _, _, _, .reversed original vertices same, first, last =>
      let retained := materialize canonical period quarterHeads quartersOriginal
        (negative := !negative) original last first
      ofReversed original vertices same first last retained

namespace Observation

open Purelib.Approximation.Gaussian.Coherent.Additive

/-- Two complete source observations with the same retained anchors differ by their actual signed period counts.

Both source readings are derived by preparation on their independently
scanned original paths. Their actual shared endpoint residual cancels;
the coefficient uses only the two already cached original scan integers.
-/
def difference {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
    {left : Refinement positive first last leftVertices}
    {right : Refinement positive first last rightVertices}
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    {leftSources : Sources canonical period false left firstAnchor lastAnchor}
    {rightSources : Sources canonical period false right firstAnchor lastAnchor}
    (leftObserved : Observation (canonical := canonical) (period := period) (negative := false) left leftSources)
    (rightObserved : Observation (canonical := canonical) (period := period) (negative := false) right rightSources) :
    NamedEquivalent (subtractName leftObserved.output rightObserved.output).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact
        ((leftObserved.crossings - rightObserved.crossings : Int) : Canonical)) period.1).name := by
  let first := firstAnchor.fold.1
  let last := lastAnchor.fold.1
  let leftReading := CoherentNamed.add (subtractName last first)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (leftObserved.crossings : Canonical)) period.1)
  let rightReading := CoherentNamed.add (subtractName last first)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (rightObserved.crossings : Canonical)) period.1)
  have source := Congruence.coherentAdd_respects leftObserved.output leftReading
    (CoherentNamed.neg rightObserved.output) (CoherentNamed.neg rightReading)
    leftObserved.data.reading
    (coherentNeg_respects rightObserved.output rightReading rightObserved.data.reading)
  have paired := source.trans (Endpoint.differenceAnchored first last period.1
    (leftObserved.crossings : Canonical) (rightObserved.crossings : Canonical))
  have counted : ((leftObserved.crossings - rightObserved.crossings : Int) : Canonical) =
      (leftObserved.crossings : Canonical) + -(rightObserved.crossings : Canonical) :=
    (IntCast.add leftObserved.crossings (-rightObserved.crossings)).trans
      (congrArg (fun value : Canonical => (leftObserved.crossings : Canonical) + value)
        (IntCast.neg rightObserved.crossings))
  exact Eq.ndrec (motive := fun coefficient : Canonical =>
    NamedEquivalent (subtractName leftObserved.output rightObserved.output).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact coefficient) period.1).name) paired counted.symm

/-- Read the derived source difference at the same supplied output caches and exact cached integer difference.

The scalar equalities are readbacks of the completed observations. They do
not supply a source comparison or a target winding, and the operation never
recounts either original path or executes a source producer.
-/
def difference_ofFolds {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
    {left : Refinement positive first last leftVertices}
    {right : Refinement positive first last rightVertices}
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    {leftSources : Sources canonical period false left firstAnchor lastAnchor}
    {rightSources : Sources canonical period false right firstAnchor lastAnchor}
    (leftObserved : Observation (canonical := canonical) (period := period) (negative := false) left leftSources)
    (rightObserved : Observation (canonical := canonical) (period := period) (negative := false) right rightSources)
    (leftOutput rightOutput : CoherentNamed) (count : Int)
    (leftOriginal : leftObserved.output = leftOutput) (rightOriginal : rightObserved.output = rightOutput)
    (countOriginal : leftObserved.crossings - rightObserved.crossings = count) :
    NamedEquivalent (subtractName leftOutput rightOutput).name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).name := by
  cases leftOriginal
  cases rightOriginal
  cases countOriginal
  exact difference leftObserved rightObserved

end Observation

set_option genInjectivity false in
/-- Two original refinements retain their genuine source trees and completed observations at the same endpoint anchors.

This exact dependent structure shares one first and one last complete endpoint
observation. The original paths remain indices, and each source tree and
completed reading retains its own original programs, scans and whole folds.
-/
structure Pair (canonical : Diamond.Source parameter)
    (period : CoherentNamed × GeometricApproximation)
    {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
    (leftPath : Refinement positive first last leftVertices)
    (rightPath : Refinement positive first last rightVertices) where
  /-- The same complete first endpoint cache shared by both original source trees. -/
  firstAnchor : Endpoint.Observation canonical period first
  /-- The same complete last endpoint cache shared by both original source trees. -/
  lastAnchor : Endpoint.Observation canonical period last
  /-- The same source tree on the original left path and shared complete anchors. -/
  leftSources : Sources canonical period false leftPath firstAnchor lastAnchor
  /-- The same source tree on the independent original right path and shared anchors. -/
  rightSources : Sources canonical period false rightPath firstAnchor lastAnchor
  /-- The same completed left source observation without producing a word or output again. -/
  left : Observation (canonical := canonical) (period := period) (negative := false) leftPath leftSources
  /-- The same completed independent right source observation without replaying its interpretation. -/
  right : Observation (canonical := canonical) (period := period) (negative := false) rightPath rightSources

namespace Pair

variable {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
  {leftPath : Refinement positive first last leftVertices} {rightPath : Refinement positive first last rightVertices}

/-- Materialize both missing source interpretations once on their same supplied independent paths and shared anchors. -/
def prepare (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (leftPath : Refinement positive first last leftVertices)
    (rightPath : Refinement positive first last rightVertices) :
    Pair canonical period leftPath rightPath :=
  let firstAnchor := Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal first
  let lastAnchor := Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal last
  let leftSources := materialize canonical period quarterHeads quartersOriginal
    (negative := false) leftPath firstAnchor lastAnchor
  let rightSources := materialize canonical period quarterHeads quartersOriginal
    (negative := false) rightPath firstAnchor lastAnchor
  let left := Sources.prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
    (negative := false) (firstAnchor := firstAnchor) (lastAnchor := lastAnchor) leftPath leftSources
  let right := Sources.prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
    (negative := false) (firstAnchor := firstAnchor) (lastAnchor := lastAnchor) rightPath rightSources
  ⟨firstAnchor, lastAnchor, leftSources, rightSources, left, right⟩

/-- Read the difference of the same completed original source output names. -/
def output (actual : Pair canonical period leftPath rightPath) : CoherentNamed :=
  Purelib.Approximation.Gaussian.Coherent.Additive.subtractName actual.left.output actual.right.output

/-- Read the difference of the two already derived original scanner integer caches. -/
def crossings (actual : Pair canonical period leftPath rightPath) : Int :=
  actual.left.crossings - actual.right.crossings

/-- The paired cached integer is the exact difference of both independent original path scanners. -/
theorem crossings_original (actual : Pair canonical period leftPath rightPath) :
    actual.crossings = leftPath.crossings - rightPath.crossings :=
  congrArg₂ (fun left right : Int => left - right) actual.left.crossings_original actual.right.crossings_original

/-- Actual common-anchor source interpretations derive their complete signed period difference. -/
def reading (actual : Pair canonical period leftPath rightPath) :
    NamedEquivalent actual.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (actual.crossings : Canonical)) period.1).name :=
  Observation.difference actual.left actual.right

/-- Read the derived period difference at the supplied original correction integer through its exact cache equation. -/
def reading_ofCount (actual : Pair canonical period leftPath rightPath) (count : Int)
    (countOriginal : actual.crossings = count) :
    NamedEquivalent actual.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).name := by
  cases countOriginal
  exact actual.reading

end Pair

namespace Observation

open Purelib.Approximation.Gaussian.Arithmetic

/-- A genuine closed path with one shared complete anchor has only its actual cached signed period reading.

The same endpoint observation supplies both residual terms. Their operational
cancellation uses the retained source controller, while the integer remains
the independently derived count of this same original path.
-/
def closed {base : Direction parameter} {vertices : List Canonical}
    {path : Refinement positive base base vertices}
    {anchor : Endpoint.Observation canonical period base}
    {sources : Sources canonical period false path anchor anchor}
    (observed : Observation (canonical := canonical) (period := period) (negative := false) path sources) :
    NamedEquivalent observed.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (observed.crossings : Canonical)) period.1).name := by
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact (observed.crossings : Canonical)) period.1
  have residual := Congruence.coherentAdd_respects
    (CoherentNamed.add anchor.fold.1 (CoherentNamed.neg anchor.fold.1)) (CoherentNamed.Coherence.exact 0)
    multiple multiple (Neg.coherentAdd_neg_right anchor.fold.1) (NamedEquivalent.refl multiple.name)
  exact observed.data.reading.trans (residual.trans (Add.coherentAdd_zero_left multiple))

end Observation

namespace Original

variable {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter} {entries : List Item}
  {original : Realization positive turns base entries}

/-- Read the genuine coefficient of the same bounded leaf occurrence and its retained physical orientation. -/
@[expose] def coefficient : {negative : Bool} → (actual : Original negative original) →
    actual.Index → Rational → Canonical
  | false, actual, index => OriginalSources.Observation.coefficient actual.observation index.1 index.2
  | true, actual, index => OriginalSources.Observation.Reversed.coefficient actual.backwards index.1 index.2

/-- The selected original leaf program admits its actual forward or swapped-interval physical coefficient. -/
theorem admitted (actual : Original negative original) (index : actual.Index) :
    (actual.program index).Admits (actual.coefficient index) := by
  cases negative with
  | false => exact OriginalSources.Observation.admitted actual.observation index.1 index.2
  | true => exact OriginalSources.Observation.Reversed.admitted actual.backwards index.1 index.2

end Original

/-- Read the actual physical coefficient through the same original signed source tree and bounded occurrence.

A join selects its original child payload. Reversal delegates to that same
child at complementary orientation, whose genuine swapped-interval
preparation already retains the coefficient sign and parameter reversal.
-/
@[expose] def coefficient : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
      Index (canonical := canonical) (period := period) (negative := negative) path actual → Rational → Canonical
  | _, _, _, _, .empty _, _, _, actual, index => Original.coefficient actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => Original.coefficient actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => Original.coefficient actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl index => coefficient (negative := negative) left ⟨actual.data.2.1⟩ index
      | .inr index => coefficient (negative := negative) right ⟨actual.data.2.2⟩ index
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      coefficient (negative := !negative) original ⟨actual.data⟩ index

/-- Every recursively selected source admits the genuine coefficient of its same retained oriented preparation.

The proof follows only original source-tree branches and delegates each
leaf to its existing admission. It introduces no program, physical
preparation, endpoint observation, scanner or source reading.
-/
theorem admitted : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
    (index : Index (canonical := canonical) (period := period) (negative := negative) path actual) →
      (program (canonical := canonical) (period := period) (negative := negative) path actual index).Admits
        (coefficient (canonical := canonical) (period := period) (negative := negative) path actual index)
  | _, _, _, _, .empty _, _, _, actual, index => Original.admitted actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => Original.admitted actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => Original.admitted actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl index => admitted (negative := negative) left ⟨actual.data.2.1⟩ index
      | .inr index => admitted (negative := negative) right ⟨actual.data.2.2⟩ index
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      admitted (negative := !negative) original ⟨actual.data⟩ index

namespace Observation

variable {first last : Direction parameter} {vertices : List Canonical}
  {path : Refinement positive first last vertices}
  {firstAnchor : Endpoint.Observation canonical period first}
  {lastAnchor : Endpoint.Observation canonical period last}
  {actual : Sources canonical period negative path firstAnchor lastAnchor}

/-- Compare the retained complete signed source output with a genuinely admitted bank on the same occurrence word.

Both head banks and every geometric view are supplied original caches.
Each target program admits the actual recursively selected physical
coefficient; finite primitive comparison derives the head relations.
The original observed whole fold and supplied target fold are retained,
while the shared finite comparison constructs only proper tails.
-/
def output_equivalent_ofObservations
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual)
    (target : Index (canonical := canonical) (period := period) (negative := negative) path actual →
      RefinementProgram)
    (targetHeads : Index (canonical := canonical) (period := period) (negative := negative) path actual →
      CoherentNamed)
    (targetOriginal : ∀ index, targetHeads index = (target index).output)
    (sourceGeometric targetGeometric :
      Index (canonical := canonical) (period := period) (negative := negative) path actual →
        GeometricApproximation)
    (sourceGeometricOriginal : ∀ index, sourceGeometric index =
      (program (canonical := canonical) (period := period) (negative := negative) path actual index).geometric)
    (targetGeometricOriginal : ∀ index, targetGeometric index = (target index).geometric)
    (targetAdmitted : ∀ index, (target index).Admits
      (coefficient (canonical := canonical) (period := period) (negative := negative) path actual index))
    (targetOutput : CoherentNamed)
    (targetOutputOriginal : targetOutput = RefinementProgram.outputSum (observed.occurrences.map target)) :
    NamedEquivalent observed.output.name targetOutput.name := by
  let source := program (canonical := canonical) (period := period) (negative := negative) path actual
  let sourceHeads := head (canonical := canonical) (period := period) (negative := negative) path actual
  have sourceOriginal := head_original (canonical := canonical) (period := period) (negative := negative) path actual
  let compare := fun index => RefinementProgram.Admits.output_equivalent_ofObservations
    (admitted (canonical := canonical) (period := period) (negative := negative) path actual index)
    (targetAdmitted index) (sourceHeads index) (targetHeads index)
    (sourceOriginal index) (targetOriginal index) (sourceGeometric index) (targetGeometric index)
    (sourceGeometricOriginal index) (targetGeometricOriginal index)
  let result := RefinementProgram.outputSum_map_compare_ofObservations
    source target sourceHeads targetHeads sourceOriginal targetOriginal compare
    observed.occurrences observed.output targetOutput observed.output_original targetOutputOriginal
  have retained := RefinementProgram.outputSum_map_compare_ofObservations_original
    source target sourceHeads targetHeads sourceOriginal targetOriginal compare
    observed.occurrences observed.output targetOutput observed.output_original targetOutputOriginal
  exact result.onOutputs observed.output targetOutput retained.1 retained.2

end Observation

/-- Every original signed occurrence admits its genuine retained physical coefficient.

The exact predicate keeps the original source tree, bounded occurrence
family and coefficient reader together. Naming its complete dependent
statement avoids expanding a closed path while adopting its proof.
-/
def Admitted {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor) : Prop :=
  ∀ index : Index (canonical := canonical) (period := period) (negative := negative) path actual,
    (program (canonical := canonical) (period := period) (negative := negative) path actual index).Admits
      (coefficient (canonical := canonical) (period := period) (negative := negative) path actual index)

/-- The same recursive admission proof adopts the exact named all-occurrence statement. -/
theorem admitted_all {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor) :
    Admitted (canonical := canonical) (period := period) (negative := negative) path actual :=
  admitted (canonical := canonical) (period := period) (negative := negative) path actual

end Sources

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement

public section

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Sources.Pair

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)

variable {parameter : Rational} {positive : 0 < parameter}
  {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}
  {first last : Direction parameter} {leftVertices rightVertices : List Canonical}
  {leftPath : Refinement positive first last leftVertices} {rightPath : Refinement positive first last rightVertices}

/-- The original opaque output has its exact retained two-source arithmetic body. -/
private theorem output_original_proof (actual : Pair canonical period leftPath rightPath) :
    actual.output = CoherentNamed.add actual.left.output (CoherentNamed.neg actual.right.output) := rfl

/-- The retained paired output subtracts the same complete independently observed left and right sources. -/
theorem output_original (actual : Pair canonical period leftPath rightPath) :
    actual.output = CoherentNamed.add actual.left.output (CoherentNamed.neg actual.right.output) :=
  output_original_proof actual

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Sources.Pair

namespace Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive (CellOccurrence)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Sources → OriginalSources
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Algebra.Ring
open Purelib.Data.List
open Purelib.Data.Int
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

variable {parameter : Rational} {positive : 0 < parameter}

namespace Sources

variable {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}
  {negative : Bool}

namespace Original

/-- The forward constructor retains its complete supplied source, count and observation tuple exactly. -/
private theorem forward_original_proof {Item : Type} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    {original : Realization positive turns base entries}
    (sources : OriginalSources original) (count : {value : Nat // value = entries.length})
    (actual : OriginalSources.Observation original sources count.val count.property) :
    forward sources count actual = ⟨sources, count, actual, ⟨()⟩⟩ := rfl

/-- Read the complete retained forward tuple without reconstructing a source table, head or whole fold. -/
theorem forward_original {Item : Type} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    {original : Realization positive turns base entries}
    (sources : OriginalSources original) (count : {value : Nat // value = entries.length})
    (actual : OriginalSources.Observation original sources count.val count.property) :
    forward sources count actual = ⟨sources, count, actual, ⟨()⟩⟩ :=
  forward_original_proof sources count actual

end Original

/-- Adopt complete supplied endpoint views while transporting only the same retained source tree's indices.

Both view certificates identify the entire original endpoint observations.
The original path, source data and leaf caches remain supplied; equality
transport changes no program, scan, head or output construction.
-/
def castOfAnchors {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (firstView : Endpoint.Observation canonical period otherFirst)
    (lastView : Endpoint.Observation canonical period otherLast)
    (firstOriginal : Endpoint.Observation.Cast firstSame firstAnchor firstView)
    (lastOriginal : Endpoint.Observation.Cast lastSame lastAnchor lastView)
    (actual : Sources canonical period negative path firstAnchor lastAnchor) :
    Sources canonical period negative (path.cast firstSame lastSame) firstView lastView := by
  cases firstSame
  cases lastSame
  have firstEq := firstOriginal.trans (Endpoint.Observation.cast_rfl firstAnchor)
  have lastEq := lastOriginal.trans (Endpoint.Observation.cast_rfl lastAnchor)
  cases firstEq
  cases lastEq
  rewrite [Refinement.cast_rfl path]
  exact actual

/-- Close one actual source refinement through its genuine geometric endpoint equality and same complete anchor.

Only the original last endpoint index is transported. The supplied source
tree and complete first observation remain retained, with the second view
being the actual reverse cast of that same original endpoint cache.
-/
def close {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) (same : last = first)
    (anchor : Endpoint.Observation canonical period first)
    (actual : Sources canonical period negative path anchor (anchor.cast same.symm)) :
    Sources canonical period negative (path.cast rfl same) anchor anchor :=
  castOfAnchors rfl same path anchor anchor (Endpoint.Observation.cast_rfl anchor).symm
    (by
      cases same
      exact ((congrArg (fun value => value.cast rfl) (Endpoint.Observation.cast_rfl anchor)).trans
        (Endpoint.Observation.cast_rfl anchor)).symm) actual

namespace Observation

/-- The original forward branch reads the same complete supplied leaf output without another fold. -/
private theorem prepare_forward_output_proof {Item : Type} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (vertices : List Canonical)
    (verticesOriginal : vertices = original.points)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal)
    (actual : Original negative original)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (.forward original vertices verticesOriginal)
      (ofForward original vertices verticesOriginal first last actual)).output = actual.folds.1 := rfl

/-- Forward source adoption retains the same complete supplied leaf output and all original dependent owners. -/
theorem prepare_forward_output {Item : Type} {turns : Item → Lifted parameter}
    {base : Direction parameter} {entries : List Item}
    (original : Realization positive turns base entries) (vertices : List Canonical)
    (verticesOriginal : vertices = original.points)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period original.terminal)
    (actual : Original negative original)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (.forward original vertices verticesOriginal)
      (ofForward original vertices verticesOriginal first last actual)).output = actual.folds.1 :=
  prepare_forward_output_proof original vertices verticesOriginal first last actual
    periodOutput periodGeometric quarterHeads quartersOriginal

/-- Complete endpoint-index transport preserves the same original prepared output. -/
private theorem prepare_castOfAnchors_output_proof
    {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (firstView : Endpoint.Observation canonical period otherFirst)
    (lastView : Endpoint.Observation canonical period otherLast)
    (firstOriginal : Endpoint.Observation.Cast firstSame firstAnchor firstView)
    (lastOriginal : Endpoint.Observation.Cast lastSame lastAnchor lastView)
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (path.cast firstSame lastSame)
      (castOfAnchors firstSame lastSame path firstView lastView firstOriginal lastOriginal actual)).output =
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal path actual).output := by
  cases firstSame
  cases lastSame
  have firstEq := firstOriginal.trans (Endpoint.Observation.cast_rfl firstAnchor)
  have lastEq := lastOriginal.trans (Endpoint.Observation.cast_rfl lastAnchor)
  cases firstEq
  cases lastEq
  have helper : ∀ (p : Refinement positive first last vertices) (_ : p = path)
      (s : Sources canonical period negative p firstAnchor lastAnchor) (_ : HEq s actual),
      (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal p s).output =
      (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal path actual).output := by
    intro p hp s hs
    cases hp
    cases eq_of_heq hs
    rfl
  exact helper _ (Refinement.cast_rfl path) _ (by dsimp only [castOfAnchors]; exact cast_heq _ _)

/-- Supplied complete endpoint views preserve the whole output of the same original source observation. -/
theorem prepare_castOfAnchors_output
    {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (firstView : Endpoint.Observation canonical period otherFirst)
    (lastView : Endpoint.Observation canonical period otherLast)
    (firstOriginal : Endpoint.Observation.Cast firstSame firstAnchor firstView)
    (lastOriginal : Endpoint.Observation.Cast lastSame lastAnchor lastView)
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (path.cast firstSame lastSame)
      (castOfAnchors firstSame lastSame path firstView lastView firstOriginal lastOriginal actual)).output =
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal path actual).output :=
  prepare_castOfAnchors_output_proof firstSame lastSame path firstView lastView firstOriginal lastOriginal actual
    periodOutput periodGeometric quarterHeads quartersOriginal

/-- Genuine source closure preserves the same original complete prepared output. -/
private theorem prepare_close_output_proof {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) (same : last = first)
    (anchor : Endpoint.Observation canonical period first)
    (actual : Sources canonical period negative path anchor (anchor.cast same.symm))
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (path.cast rfl same) (close path same anchor actual)).output =
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal path actual).output := by
  dsimp only [close]
  exact prepare_castOfAnchors_output rfl same path anchor anchor _ _ actual
    periodOutput periodGeometric quarterHeads quartersOriginal

/-- Closing the same actual endpoint retains its supplied whole output rather than reconstructing a source fold. -/
theorem prepare_close_output {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) (same : last = first)
    (anchor : Endpoint.Observation canonical period first)
    (actual : Sources canonical period negative path anchor (anchor.cast same.symm))
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (path.cast rfl same) (close path same anchor actual)).output =
    (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal path actual).output :=
  prepare_close_output_proof path same anchor actual periodOutput periodGeometric quarterHeads quartersOriginal

/-- Transport one completed observation through exact complete-anchor and retained-source identities. -/
private def castOfSources {first last : Direction parameter} {vertices : List Canonical}
    {path : Refinement positive first last vertices}
    {firstAnchor firstView : Endpoint.Observation canonical period first}
    {lastAnchor lastView : Endpoint.Observation canonical period last}
    (firstSame : firstView = firstAnchor) (lastSame : lastView = lastAnchor)
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    (actualView : Sources canonical period negative path firstView lastView)
    (sourceSame : HEq actualView actual)
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    Observation (canonical := canonical) (period := period) (negative := negative) path actualView := by
  cases firstSame
  cases lastSame
  cases sourceSame
  exact observed

/-- Exact anchor and source identity transports retain the supplied whole output. -/
private theorem castOfSources_output {first last : Direction parameter} {vertices : List Canonical}
    {path : Refinement positive first last vertices}
    {firstAnchor firstView : Endpoint.Observation canonical period first}
    {lastAnchor lastView : Endpoint.Observation canonical period last}
    (firstSame : firstView = firstAnchor) (lastSame : lastView = lastAnchor)
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    (actualView : Sources canonical period negative path firstView lastView)
    (sourceSame : HEq actualView actual)
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    (castOfSources firstSame lastSame actualView sourceSame observed).output = observed.output := by
  cases firstSame
  cases lastSame
  cases sourceSame
  rfl

/-- Transport an observation along proved equalities of path, endpoints, and source tree. -/
private def castHelper {first last : Direction parameter} {vertices : List Canonical}
    {path p : Refinement positive first last vertices} (hp : p = path)
    {firstAnchor fa : Endpoint.Observation canonical period first} (hfa : fa = firstAnchor)
    {lastAnchor la : Endpoint.Observation canonical period last} (hla : la = lastAnchor)
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    {s : Sources canonical period negative p fa la} (hs : HEq s actual)
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    Observation (canonical := canonical) (period := period) (negative := negative) p s := by
  cases hp
  cases hfa
  cases hla
  cases eq_of_heq hs
  exact observed

/-- Proved-equality observation transport retains the exact same supplied output. -/
private theorem castHelper_output {first last : Direction parameter} {vertices : List Canonical}
    {path p : Refinement positive first last vertices} (hp : p = path)
    {firstAnchor fa : Endpoint.Observation canonical period first} (hfa : fa = firstAnchor)
    {lastAnchor la : Endpoint.Observation canonical period last} (hla : la = lastAnchor)
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    {s : Sources canonical period negative p fa la} (hs : HEq s actual)
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    (castHelper hp hfa hla hs observed).output = observed.output := by
  cases hp
  cases hfa
  cases hla
  cases eq_of_heq hs
  rfl

/-- Transport the complete supplied observation with the same source tree and both endpoint cache indices.

The signed word, whole output, independent cut count and reading remain
retained. Only the original endpoint equalities and complete anchor views
are transported; no preparation, head or fold producer runs again.
-/
def cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    Observation (canonical := canonical) (period := period) (negative := negative)
      (path.cast firstSame lastSame) (Sources.cast firstSame lastSame path actual) := by
  cases firstSame
  cases lastSame
  exact castHelper (Refinement.cast_rfl path) (Endpoint.Observation.cast_rfl firstAnchor)
    (Endpoint.Observation.cast_rfl lastAnchor)
    (by
      dsimp only [Sources.cast]
      exact ((cast_heq _ _).trans (cast_heq _ _)).trans (cast_heq _ _))
    observed

/-- Endpoint-index transport reads the same complete supplied output without calling its producer. -/
theorem cast_output {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    {actual : Sources canonical period negative path firstAnchor lastAnchor}
    (observed : Observation (canonical := canonical) (period := period) (negative := negative) path actual) :
    (observed.cast firstSame lastSame path).output = observed.output := by
  cases firstSame
  cases lastSame
  exact castHelper_output _ _ _ _ observed

/-- Joined adoption retains the same sum of the two already independently scanned child counts. -/
theorem ofJoined_crossings
    {firstRay middleRay lastRay : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive firstRay middleRay leftVertices)
    (right : Refinement positive middleRay lastRay rightVertices)
    (vertices : List Canonical) (same : vertices = leftVertices ++ rightVertices)
    {negative : Bool} (first : Endpoint.Observation canonical period firstRay)
    (last : Endpoint.Observation canonical period lastRay)
    (actual : Sources canonical period negative (.joined left right vertices same) first last)
    (leftObserved : Observation (canonical := canonical) (period := period) (negative := negative)
      (firstAnchor := first) (lastAnchor := actual.middleAnchor) left actual.left)
    (rightObserved : Observation (canonical := canonical) (period := period) (negative := negative)
      (firstAnchor := actual.middleAnchor) (lastAnchor := last) right actual.right) :
    (ofJoined left right vertices same first last actual leftObserved rightObserved).crossings =
      leftObserved.crossings + rightObserved.crossings := by
  cases negative <;> rfl

/-- Recursive preparation delegates the joined branch to the same complete supplied-child constructor.

This all-input equation retains the complete observation value, including
its signed occurrence order, whole fold, independent cuts and operational
controller. Both child preparations are precisely the original recursive
calls; all other original refinement branches remain unchanged.
-/
theorem prepare_joined
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    {firstRay middleRay lastRay : Direction parameter} {leftVertices rightVertices : List Canonical}
    (left : Refinement positive firstRay middleRay leftVertices)
    (right : Refinement positive middleRay lastRay rightVertices)
    (vertices : List Canonical) (same : vertices = leftVertices ++ rightVertices)
    {negative : Bool} (first : Endpoint.Observation canonical period firstRay)
    (last : Endpoint.Observation canonical period lastRay)
    (actual : Sources canonical period negative (.joined left right vertices same) first last)
 :
    prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
      (.joined left right vertices same) actual =
    ofJoined left right vertices same first last actual
      (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := negative) (firstAnchor := first) (lastAnchor := actual.middleAnchor) left actual.left)
      (prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
        (negative := negative) (firstAnchor := actual.middleAnchor) (lastAnchor := last) right actual.right) := by
  cases negative <;> rfl

end Observation

namespace Original

/-- Read the same bounded original segment and complete source at its retained scanner turn.

The base and full turn are read from the already retained segment scan.
Only proof-index transports are applied to the supplied source tuple;
no coordinate, comparison, radial cell, programme or observation is built.
-/
private def segment {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} {original : Realization positive turns base entries} {negative : Bool}
    (actual : Original negative original) (index : actual.Index) :
    (first : Direction parameter) × (turn : Lifted parameter) ×
      (retained : Segment first turn) × Segment.Sources retained :=
  let selected := Realization.segment original index.1
  let supplied := OriginalSources.segment original actual.sources index.1
  let atScan : (retained : Segment selected.1 selected.2.comparison.traversal.turn) ×
      Segment.Sources retained :=
    @Eq.ndrec (Lifted parameter) (turns (entries[index.1.val]'index.1.isLt))
      (fun turn => (retained : Segment selected.1 turn) × Segment.Sources retained)
      ⟨selected.2, supplied⟩ selected.2.comparison.traversal.turn selected.2.turn_eq.symm
  ⟨selected.1, selected.2.comparison.traversal.turn, atScan⟩

/-- The original row's displayed turn is exactly the same segment's retained independent scan. -/
private theorem segment_turn {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} {original : Realization positive turns base entries} {negative : Bool}
    (actual : Original negative original) (index : actual.Index) :
    (segment (original := original) (negative := negative) actual index).2.1 =
      (Realization.segment original index.1).2.comparison.traversal.turn :=
  Eq.refl ((Realization.segment original index.1).2.comparison.traversal.turn)

end Original

/-- Read the same original segment/source payload at a signed refinement occurrence.

The recursion follows the supplied saved refinement and its original sum
index. Reversal keeps the same positive segment source and its true scan;
the original signed programme and head readers retain its orientation.
No factory-indexed path, leaf source or observation is reconstructed.
-/
private def segmentFrom : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
    Index (canonical := canonical) (period := period) (negative := negative) path actual →
      (first : Direction parameter) × (turn : Lifted parameter) ×
        (retained : Segment first turn) × Segment.Sources retained
  | _, _, _, _, .empty _, _, _, actual, index => Original.segment actual.data.2 index
  | _, _, _, _, .forward _ _ _, _, _, actual, index => Original.segment actual.data index
  | _, _, _, _, .backward _ _ _, _, _, actual, index => Original.segment actual.data index
  | negative, _, _, _, .joined left right _ _, _, _, actual, index =>
      match index with
      | .inl selected => segmentFrom (negative := negative) left ⟨actual.data.2.1⟩ selected
      | .inr selected => segmentFrom (negative := negative) right ⟨actual.data.2.2⟩ selected
  | negative, _, _, _, .reversed original _ _, _, _, actual, index =>
      segmentFrom (negative := !negative) original ⟨actual.data⟩ index

/-- Read the same supplied signed source-spine row through the original retained recursive branch. -/
def segment : {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
    Index (canonical := canonical) (period := period) (negative := negative) path actual →
      (first : Direction parameter) × (turn : Lifted parameter) ×
        (retained : Segment first turn) × Segment.Sources retained :=
  segmentFrom

/-- A boundary leaf retains its same original realization, source observation and signed orientation.

The boolean chooses the first or last original leaf in the actual signed
source order of the saved refinement tree. Each branch preserves its complete original realization
under an exact parent equation and its complete signed source observation.
Joins and reversal select original children; no source or geometry is built.
-/
@[expose] def BoundaryLeaf : (atEnd : Bool) → {_negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) → Type 3
  | _, negative, first, _, _, .empty _ =>
      (original : {value : Realization positive (fun _ : Unit => Lifted.zero positive) first [] //
        value = Realization.nil first}) × Original negative original.val
  | _, negative, _, _, _, @Refinement.forward _ _ Item turns base entries original _ _ =>
      (retained : {value : Realization positive turns base entries // value = original}) ×
        Original negative retained.val
  | _, negative, _, _, _, @Refinement.backward _ _ Item turns base entries original _ _ =>
      (retained : {value : Realization positive turns base entries // value = original}) ×
        Original (!negative) retained.val
  | false, false, _, _, _, .joined left _ _ _ => BoundaryLeaf false (_negative := false) left
  | true, false, _, _, _, .joined _ right _ _ => BoundaryLeaf true (_negative := false) right
  | false, true, _, _, _, .joined _ right _ _ => BoundaryLeaf false (_negative := true) right
  | true, true, _, _, _, .joined left _ _ _ => BoundaryLeaf true (_negative := true) left
  | atEnd, negative, _, _, _, .reversed original _ _ =>
      BoundaryLeaf atEnd (_negative := !negative) original

/-- Project a boundary original realization and its complete source from the same saved two trees. -/
private def boundaryLeafFrom : (atEnd : Bool) → {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
    BoundaryLeaf atEnd (_negative := negative) path
  | _, _, _, _, _, .empty _, _, _, actual => ⟨actual.data.1, actual.data.2⟩
  | _, _, _, _, _, .forward original _ _, _, _, actual => ⟨⟨original, rfl⟩, actual.data⟩
  | _, _, _, _, _, .backward original _ _, _, _, actual => ⟨⟨original, rfl⟩, actual.data⟩
  | false, false, _, _, _, .joined left _ _ _, _, _, actual =>
      boundaryLeafFrom false (negative := false) left ⟨actual.data.2.1⟩
  | true, false, _, _, _, .joined _ right _ _, _, _, actual =>
      boundaryLeafFrom true (negative := false) right ⟨actual.data.2.2⟩
  | false, true, _, _, _, .joined _ right _ _, _, _, actual =>
      boundaryLeafFrom false (negative := true) right ⟨actual.data.2.2⟩
  | true, true, _, _, _, .joined left _ _ _, _, _, actual =>
      boundaryLeafFrom true (negative := true) left ⟨actual.data.2.1⟩
  | atEnd, negative, _, _, _, .reversed original _ _, _, _, actual =>
      boundaryLeafFrom atEnd (negative := !negative) original ⟨actual.data⟩

/-- Read a boundary leaf through the same original cache projection branch.

The returned parent certificate identifies the complete original
realization. Its source, finite count, fourteen-table observation and any
actual reversed observation remain the saved values, without preparation.
-/
def boundaryLeaf : (atEnd : Bool) → {negative : Bool} →
    {first last : Direction parameter} → {vertices : List Canonical} →
    (path : Refinement positive first last vertices) →
    {firstAnchor : Endpoint.Observation canonical period first} →
    {lastAnchor : Endpoint.Observation canonical period last} →
    (actual : Sources canonical period negative path firstAnchor lastAnchor) →
    BoundaryLeaf atEnd (_negative := negative) path := boundaryLeafFrom

/-- A forward boundary projection retains the entire supplied original realization and signed source tuple. -/
private theorem boundaryLeaf_forward_proof {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    (vertices : List Canonical) (verticesOriginal : vertices = original.points) (atEnd : Bool)
    {first : Endpoint.Observation canonical period base}
    {last : Endpoint.Observation canonical period original.terminal}
    (actual : Sources canonical period negative (.forward original vertices verticesOriginal) first last) :
    boundaryLeaf atEnd (.forward original vertices verticesOriginal) actual = ⟨⟨original, rfl⟩, actual.data⟩ := rfl

/-- Read the complete supplied boundary-leaf value through its opaque constructor equation. -/
theorem boundaryLeaf_forward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    (vertices : List Canonical) (verticesOriginal : vertices = original.points) (atEnd : Bool)
    {first : Endpoint.Observation canonical period base}
    {last : Endpoint.Observation canonical period original.terminal}
    (actual : Sources canonical period negative (.forward original vertices verticesOriginal) first last) :
    boundaryLeaf atEnd (.forward original vertices verticesOriginal) actual = ⟨⟨original, rfl⟩, actual.data⟩ :=
  boundaryLeaf_forward_proof original vertices verticesOriginal atEnd actual

/-- Extract original forward data along a proved equality to `Refinement.ofOriginal`. -/
private def forwardAtEq {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    {p : Refinement positive base original.terminal original.points}
    (hp : p = Refinement.ofOriginal original)
    {first : Endpoint.Observation canonical period base}
    {last : Endpoint.Observation canonical period original.terminal}
    (actual : Sources canonical period negative p first last) :
    Original negative original := by
  cases hp
  exact actual.data

/-- Proved-equality forward extraction retains the exact same programme word. -/
private theorem forwardAtEq_word {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    {p : Refinement positive base original.terminal original.points}
    (hp : p = Refinement.ofOriginal original)
    {first : Endpoint.Observation canonical period base}
    {last : Endpoint.Observation canonical period original.terminal}
    (actual : Sources canonical period negative p first last) :
    ((word p actual).map (program p actual)) =
      (forwardAtEq original hp actual).word.map (forwardAtEq original hp actual).program := by
  cases hp
  rfl

/-- Proved-equality forward extraction retains the same full boundary leaf. -/
private theorem boundaryLeaf_forwardAtEq (atEnd : Bool)
    {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    {p : Refinement positive base original.terminal original.points}
    (hp : p = Refinement.ofOriginal original)
    {first : Endpoint.Observation canonical period base}
    {last : Endpoint.Observation canonical period original.terminal}
    (actual : Sources canonical period negative p first last) :
    HEq (boundaryLeaf atEnd p actual)
      (⟨⟨original, rfl⟩, forwardAtEq original hp actual⟩ :
        (retained : {value : Realization positive turns base entries // value = original}) ×
          Original negative retained.val) := by
  cases hp
  exact heq_of_eq (boundaryLeaf_forward original _ rfl atEnd actual)

/-- Recover the original forward source bank after transporting its terminal ray. -/
def forwardAtCast {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    {terminal : Direction parameter} (same : original.terminal = terminal)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period terminal)
    (actual : Sources canonical period negative
      ((Refinement.ofOriginal original).cast rfl same) first last) :
    Original negative original := by
  cases same
  exact forwardAtEq original (Refinement.cast_rfl (Refinement.ofOriginal original)) actual

/-- Endpoint transport preserves the exact same retained forward programme word. -/
theorem forwardAtCast_word {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    {terminal : Direction parameter} (same : original.terminal = terminal)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period terminal)
    (actual : Sources canonical period negative
      ((Refinement.ofOriginal original).cast rfl same) first last) :
    ((word ((Refinement.ofOriginal original).cast rfl same) actual).map
      (program ((Refinement.ofOriginal original).cast rfl same) actual)) =
      (forwardAtCast original same first last actual).word.map
        (forwardAtCast original same first last actual).program := by
  cases same
  exact forwardAtEq_word original (Refinement.cast_rfl (Refinement.ofOriginal original)) actual

/-- Endpoint-index adoption retains the same full forward original source value. -/
theorem boundaryLeaf_forwardAtCast (atEnd : Bool)
    {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    {terminal : Direction parameter} (same : original.terminal = terminal)
    (first : Endpoint.Observation canonical period base)
    (last : Endpoint.Observation canonical period terminal)
    (actual : Sources canonical period negative
      ((Refinement.ofOriginal original).cast rfl same) first last) :
    HEq (boundaryLeaf atEnd ((Refinement.ofOriginal original).cast rfl same) actual)
      (⟨⟨original, rfl⟩, forwardAtCast original same first last actual⟩ :
        (retained : {value : Realization positive turns base entries // value = original}) ×
          Original negative retained.val) := by
  cases same
  exact boundaryLeaf_forwardAtEq atEnd original (Refinement.cast_rfl (Refinement.ofOriginal original)) actual

/-- A backward boundary projection retains the same original realization and actual complementary source tuple. -/
private theorem boundaryLeaf_backward_proof {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    (backward : Realization.Reversed original) (same : backward.original = original.chain) (atEnd : Bool)
    {first : Endpoint.Observation canonical period original.terminal}
    {last : Endpoint.Observation canonical period base}
    (actual : Sources canonical period negative (.backward original backward same) first last) :
    boundaryLeaf atEnd (.backward original backward same) actual = ⟨⟨original, rfl⟩, actual.data⟩ := rfl

/-- Read the complete supplied boundary-leaf value through its opaque constructor equation. -/
theorem boundaryLeaf_backward {Item : Type} {turns : Item → Lifted parameter} {base : Direction parameter}
    {entries : List Item} (original : Realization positive turns base entries)
    (backward : Realization.Reversed original) (same : backward.original = original.chain) (atEnd : Bool)
    {first : Endpoint.Observation canonical period original.terminal}
    {last : Endpoint.Observation canonical period base}
    (actual : Sources canonical period negative (.backward original backward same) first last) :
    boundaryLeaf atEnd (.backward original backward same) actual = ⟨⟨original, rfl⟩, actual.data⟩ :=
  boundaryLeaf_backward_proof original backward same atEnd actual

/-- Endpoint-index transport leaves the exact same boundary-leaf cache family. -/
private theorem boundaryLeaf_cast_type_proof
    {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices) (atEnd : Bool) :
    BoundaryLeaf atEnd (_negative := negative) (path.cast firstSame lastSame) =
      BoundaryLeaf atEnd (_negative := negative) path := by
  cases firstSame
  cases lastSame
  rewrite [Refinement.cast_rfl path]
  rfl

/-- Retain a boundary original cache under only the original path's endpoint equalities. -/
theorem boundaryLeaf_cast_type
    {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices) (atEnd : Bool) :
    BoundaryLeaf atEnd (_negative := negative) (path.cast firstSame lastSame) =
      BoundaryLeaf atEnd (_negative := negative) path :=
  boundaryLeaf_cast_type_proof firstSame lastSame path atEnd

/-- The left joined boundary cache is the same actual child leaf in the original signed source order. -/
theorem boundaryLeaf_joined_left {first middle last : Direction parameter}
    {leftVertices rightVertices vertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices)
    (same : vertices = leftVertices ++ rightVertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative (.joined left right vertices same) firstAnchor lastAnchor) :
    HEq (boundaryLeaf negative (negative := negative) (.joined left right vertices same) actual)
      (boundaryLeaf negative (negative := negative) left actual.left) := by
  cases negative <;> rfl

/-- The right joined boundary cache retains that same actual child leaf with its genuine signed end choice. -/
theorem boundaryLeaf_joined_right {first middle last : Direction parameter}
    {leftVertices rightVertices vertices : List Canonical}
    (left : Refinement positive first middle leftVertices) (right : Refinement positive middle last rightVertices)
    (same : vertices = leftVertices ++ rightVertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative (.joined left right vertices same) firstAnchor lastAnchor) :
    HEq (boundaryLeaf (!negative) (negative := negative) (.joined left right vertices same) actual)
      (boundaryLeaf (!negative) (negative := negative) right actual.right) := by
  cases negative <;> rfl

/-- Whole-path reversal preserves the exact original boundary source value at complementary orientation. -/
private theorem boundaryLeaf_reversed_proof {first last : Direction parameter}
    {originalVertices vertices : List Canonical}
    (original : Refinement positive first last originalVertices)
    (same : vertices = Purelib.Geometry.Rational.Polygon.Chain.reversedTargets (point first) originalVertices)
    {firstAnchor : Endpoint.Observation canonical period last}
    {lastAnchor : Endpoint.Observation canonical period first}
    (actual : Sources canonical period negative (.reversed original vertices same) firstAnchor lastAnchor)
    (atEnd : Bool) :
    boundaryLeaf atEnd (negative := negative) (.reversed original vertices same) actual =
      boundaryLeaf atEnd (negative := !negative) original ⟨actual.data⟩ := rfl

/-- Whole-path reversal preserves the exact original boundary source value at complementary orientation. -/
theorem boundaryLeaf_reversed {first last : Direction parameter}
    {originalVertices vertices : List Canonical}
    (original : Refinement positive first last originalVertices)
    (same : vertices = Purelib.Geometry.Rational.Polygon.Chain.reversedTargets (point first) originalVertices)
    {firstAnchor : Endpoint.Observation canonical period last}
    {lastAnchor : Endpoint.Observation canonical period first}
    (actual : Sources canonical period negative (.reversed original vertices same) firstAnchor lastAnchor)
    (atEnd : Bool) :
    boundaryLeaf atEnd (negative := negative) (.reversed original vertices same) actual =
      boundaryLeaf atEnd (negative := !negative) original ⟨actual.data⟩ :=
  boundaryLeaf_reversed_proof original same actual atEnd

namespace Observation

set_option genInjectivity false in
/-- The supplied whole output, both complete anchors, source tree and observation retain their exact cached equation. -/
structure WithSources {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) where
  /-- The retained whole source output. -/
  output : CoherentNamed
  /-- The retained complete first endpoint observation. -/
  firstAnchor : Endpoint.Observation canonical period first
  /-- The retained complete last endpoint observation. -/
  lastAnchor : Endpoint.Observation canonical period last
  /-- The retained signed source tree on the original refinement and shared anchors. -/
  sources : Sources canonical period negative path firstAnchor lastAnchor
  /-- The retained complete source observation on that same refinement and source tree. -/
  observed : Observation path sources
  /-- The retained observation reads the same saved whole output. -/
  output_eq : observed.output = output

namespace WithSources

/-- Adopt the same supplied complete observation, endpoint caches and source tree beside its saved whole output. -/
def ofObservation {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (observed : Observation path actual) :
    WithSources (canonical := canonical) (period := period) (negative := negative) path :=
  ⟨observed.output, firstAnchor, lastAnchor, actual, observed, rfl⟩

/-- The observation adopter retains its full supplied structure and exact saved-output equation. -/
private theorem ofObservation_original_proof {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (observed : Observation path actual) :
    ofObservation path actual observed = ⟨observed.output, firstAnchor, lastAnchor, actual, observed, rfl⟩ := rfl

/-- Read the complete original source, anchors and whole observation from the opaque supplied-cache adopter. -/
theorem ofObservation_original {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (observed : Observation path actual) :
    ofObservation path actual observed = ⟨observed.output, firstAnchor, lastAnchor, actual, observed, rfl⟩ :=
  ofObservation_original_proof path actual observed

/-- The cache adopter reads exactly the old whole observation's saved output field. -/
private theorem ofObservation_output_proof {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (observed : Observation path actual) : (ofObservation path actual observed).output = observed.output := rfl

/-- Read the same saved whole output through the original opaque cache adopter. -/
theorem ofObservation_output {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    {firstAnchor : Endpoint.Observation canonical period first}
    {lastAnchor : Endpoint.Observation canonical period last}
    (actual : Sources canonical period negative path firstAnchor lastAnchor)
    (observed : Observation path actual) : (ofObservation path actual observed).output = observed.output :=
  ofObservation_output_proof path actual observed

/-- Adopt a complete endpoint-cast observation at its original supplied path without rebuilding any field.

The two original direction equalities transport only dependent indices.
The result certifies the complete retained structure and its same saved output.
-/
def ofEndpointCast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    (actual : WithSources (canonical := canonical) (period := period) (negative := negative)
      (path.cast firstSame lastSame)) :
    {value : WithSources (canonical := canonical) (period := period) (negative := negative) path //
      @HEq _ value _ actual ∧ value.output = actual.output} := by
  cases firstSame
  cases lastSame
  have pathEq := Refinement.cast_rfl path
  revert actual
  rewrite [pathEq]
  intro actual
  exact ⟨actual, HEq.rfl, rfl⟩

/-- The whole original observation structure survives its endpoint-index adoption unchanged. -/
theorem ofEndpointCast_original {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    (actual : WithSources (canonical := canonical) (period := period) (negative := negative)
      (path.cast firstSame lastSame)) :
    @HEq _ (ofEndpointCast firstSame lastSame path actual).val _ actual :=
  (ofEndpointCast firstSame lastSame path actual).property.1

/-- Endpoint-index adoption retains the same supplied whole output pointer. -/
theorem ofEndpointCast_output {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    (actual : WithSources (canonical := canonical) (period := period) (negative := negative)
      (path.cast firstSame lastSame)) :
    (ofEndpointCast firstSame lastSame path actual).val.output = actual.output :=
  (ofEndpointCast firstSame lastSame path actual).property.2

/-- The first and last complete source leaves retain the same original signed refinement indices. -/
@[expose] def BoundaryPair {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices) : Type 3 :=
  BoundaryLeaf false (_negative := negative) path × BoundaryLeaf true (_negative := negative) path

/-- Project both complete boundary sources from the same supplied whole observation without rebuilding a field. -/
def boundaryPair {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    (actual : WithSources (canonical := canonical) (period := period) (negative := negative) path) :
    BoundaryPair (negative := negative) path :=
  (boundaryLeaf false path actual.sources, boundaryLeaf true path actual.sources)

/-- The same-owner proof unfolds only the original full-pair projection. -/
private theorem boundaryPair_original_proof {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    (actual : WithSources (canonical := canonical) (period := period) (negative := negative) path) :
    boundaryPair path actual =
      (boundaryLeaf false path actual.sources, boundaryLeaf true path actual.sources) := rfl

/-- The named full-pair projection is exactly the two original supplied boundary leaf values. -/
theorem boundaryPair_original {first last : Direction parameter} {vertices : List Canonical}
    (path : Refinement positive first last vertices)
    (actual : WithSources (canonical := canonical) (period := period) (negative := negative) path) :
    boundaryPair path actual =
      (boundaryLeaf false path actual.sources, boundaryLeaf true path actual.sources) :=
  boundaryPair_original_proof path actual

/-- An endpoint-index cast preserves the complete projected boundary pair of the same retained whole observation. -/
theorem boundaryPair_cast {first last otherFirst otherLast : Direction parameter} {vertices : List Canonical}
    (firstSame : first = otherFirst) (lastSame : last = otherLast)
    (path : Refinement positive first last vertices)
    (before : WithSources (canonical := canonical) (period := period) (negative := negative)
      (path.cast firstSame lastSame))
    (after : WithSources (canonical := canonical) (period := period) (negative := negative) path)
    (same : HEq after before) :
    HEq (boundaryPair path after) (boundaryPair (path.cast firstSame lastSame) before) := by
  cases firstSame
  cases lastSame
  have pathEq := Refinement.cast_rfl path
  revert before same
  rewrite [pathEq]
  intro before same
  have equal : after = before := eq_of_heq same
  cases equal
  rfl

end WithSources

end Observation

end Sources

end Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
