module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Correction
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Sign.Typed
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Raw and lifted readings of original affine words

The actual original polynomial edges, endpoint normalization caches and
independent scanner counts remain unchanged. Original nominal incidence
identifies each physical meeting, so raw endpoint phases and signed lifted
displacements telescope without rescanning or normalizing another path.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Topology.Chain

/-- Materialize every original polynomial edge's actual raw reading once, preserving its original preparation owner. -/
def rawValues {count : Nat} {curves : VectorData RationalCurve count}
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1) : VectorData Int count :=
  vectorOfFn fun entry => (whole.get entry).edge.doubledWinding

/-- Each stored raw reading comes from that same original polynomial edge. -/
theorem rawValues_get {count : Nat} {curves : VectorData RationalCurve count}
    (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1) (entry : Fin count) :
    rawValues whole entry = (whole.get entry).edge.doubledWinding := vectorOfFn_apply _ entry

/-- Materialize the actual signed displacement of every retained original scanner traversal once. -/
def turnValues {parameter : Rational} {count : Nat} {curves : VectorData RationalCurve count}
    {whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1}
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter) :
    VectorData (Lifted parameter) count := vectorOfFn fun entry => (comparisons.get entry).traversal.turn

/-- Each stored displacement reads the same original traversal's endpoint samples and signed crossing cache. -/
theorem turnValues_get {parameter : Rational} {count : Nat} {curves : VectorData RationalCurve count}
    {whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1}
    (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
    (entry : Fin count) : turnValues comparisons entry = (comparisons.get entry).traversal.turn :=
  vectorOfFn_apply _ entry

/-- The actual original affine preparation reads its original coordinate pair without changing its cache owner. -/
private theorem affine_pair (start finish : Canonical) (curve : RationalCurve)
    (original : curve = segment start finish) (prepared : Prepared curve 0 1) (parameter time : Rational) :
    Path.value prepared.edge parameter time =
      (⟨start.re + time * (finish.re - start.re), start.im + time * (finish.im - start.im)⟩ :
        Pair Rational parameter) := by
  cases original
  apply Pair.ext
  · exact segment_edge_real start finish prepared time
  · exact segment_edge_imaginary start finish prepared time

section EndpointWords

variable {Vertex : Type} {count : Nat} {parameter : Rational}
  (point : Vertex → Canonical) (starts finishes : Fin count → Vertex) (curves : VectorData RationalCurve count)
  (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
  (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)
  (initialValues : ∀ entry, (comparisons.get entry).traversal.initial.direction.value =
    Direction.normalizedPair (⟨(point (starts entry)).re, (point (starts entry)).im⟩ : Pair Rational parameter))
  (terminalValues : ∀ entry, (comparisons.get entry).traversal.terminal.direction.value =
    Direction.normalizedPair (⟨(point (finishes entry)).re, (point (finishes entry)).im⟩ : Pair Rational parameter))

include initialValues terminalValues

/-- The same actual cached endpoint directions telescope the original ordered lifted displacements. -/
private theorem turns_path_ofEndpoints (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn) :
    {word : List (Fin count)} → {first last : Vertex} →
    PathBoundary.PathEndpoints starts finishes word first last →
    (initial terminal : Direction parameter) →
    initial.value = Direction.normalizedPair (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) →
    terminal.value = Direction.normalizedPair (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) →
    Lifted.sum positive turns word = Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive initial).inverse (Lifted.positiveTurn positive terminal))
      (Lifted.integerTurns positive (word.foldr (fun entry total =>
        (comparisons.get entry).traversal.crossings + total) 0))
  | _, _, _, .nil _, initial, terminal, firstOriginal, lastOriginal => by
      have same : initial = terminal := Direction.ext (firstOriginal.trans lastOriginal.symm)
      rewrite [same, Lifted.inverse_compose, Lifted.zero_compose]
      rfl
  | _, _, _, @PathBoundary.PathEndpoints.cons _ _ _ _ entry remaining last tail,
      initial, terminal, firstOriginal, lastOriginal => by
      have first : (comparisons.get entry).traversal.initial.direction = initial :=
        Direction.ext
          ((initialValues entry).trans
            firstOriginal.symm)
      have retained := turns_path_ofEndpoints positive turns turns_original tail
        (comparisons.get entry).traversal.terminal.direction terminal
        (terminalValues entry)
        lastOriginal
      change Lifted.compose (turns entry) (Lifted.sum positive turns remaining) = _
      rewrite [turns_original entry, retained]
      dsimp only [Path.Traversal.turn]
      rewrite [first, Lifted.compose_interchange, Lifted.integerTurns_compose, Lifted.displacement_compose]
      rfl

/-- Actual endpoint readings telescope retained arbitrary prepared scanner rows without an affine-curve restriction.

Every original row, preparation, comparison and cached turn remains its
own owner. True normalized physical endpoint readbacks identify meetings;
the original ordered incidence then retains the complete open endpoint
displacement and the independently computed signed crossing sum. No
source output or proposed whole count is a premise.
-/
theorem word_turn_ofEndpoints (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turnsOriginal : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) (initial terminal : Direction parameter)
    (initialOriginal : initial.value = Direction.normalizedPair
      (⟨(point first).re, (point first).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal.value = Direction.normalizedPair
      (⟨(point last).re, (point last).im⟩ : Pair Rational parameter)) :
    Lifted.sum positive turns word = Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive initial).inverse (Lifted.positiveTurn positive terminal))
      (Lifted.integerTurns positive (wordCrossings comparisons word)) := by
  rewrite [wordCrossings_eq]
  exact turns_path_ofEndpoints point starts finishes curves whole comparisons initialValues terminalValues
    positive turns turnsOriginal path initial terminal initialOriginal terminalOriginal

/-- The saved terminal lift retains its genuine initial carry and every independent scan in the open word. -/
private theorem endpoint_finish (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turnsOriginal : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) (initial terminal : Direction parameter)
    (initialOriginal : initial.value = Direction.normalizedPair
      (⟨(point first).re, (point first).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal.value = Direction.normalizedPair
      (⟨(point last).re, (point last).im⟩ : Pair Rational parameter))
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (before after : Lifted parameter)
    (initialCorrection : Lifted.Correction (Lifted.positiveTurn positive initial) before)
    (afterOriginal : after = Lifted.compose before displacement) :
    after = Lifted.compose (Lifted.positiveTurn positive terminal)
      (Lifted.integerTurns positive (initialCorrection.value + wordCrossings comparisons word)) := by
  have whole := displacementOriginal.trans (word_turn_ofEndpoints point starts finishes curves whole comparisons
    initialValues terminalValues positive turns turnsOriginal path initial terminal initialOriginal terminalOriginal)
  have retained := afterOriginal.trans (congrArg₂ Lifted.compose initialCorrection.sound.symm whole)
  have cancel : Lifted.compose (Lifted.positiveTurn positive initial)
      (Lifted.compose (Lifted.positiveTurn positive initial).inverse (Lifted.positiveTurn positive terminal)) =
        Lifted.positiveTurn positive terminal := by
    rewrite [← Lifted.compose_assoc, Lifted.compose_inverse, Lifted.zero_compose]
    rfl
  rewrite [Lifted.compose_interchange, cancel, Lifted.integerTurns_compose] at retained
  exact retained

/-- Compute the terminal correction from the actual initial lift and a retained arbitrary prepared scanner word.

The supplied displacement and final lift retain their original construction
equations. The initial correction keeps its genuine earlier joining-path
carry. Only the original correction certificate is constructed; no path,
scanner, endpoint normalization or proposed integer is recomputed.
-/
def word_correction_ofEndpoints (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turnsOriginal : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) (initial terminal : Direction parameter)
    (initialOriginal : initial.value = Direction.normalizedPair
      (⟨(point first).re, (point first).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal.value = Direction.normalizedPair
      (⟨(point last).re, (point last).im⟩ : Pair Rational parameter))
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (before after : Lifted parameter)
    (initialCorrection : Lifted.Correction (Lifted.positiveTurn positive initial) before)
    (afterOriginal : after = Lifted.compose before displacement) :
    Lifted.Correction (Lifted.positiveTurn positive terminal) after := by
  have actual := endpoint_finish point starts finishes curves whole comparisons initialValues terminalValues
    positive turns turnsOriginal path initial terminal initialOriginal terminalOriginal
    displacement displacementOriginal
    before after initialCorrection afterOriginal
  have directions := congrArg Lifted.direction actual
  rewrite [Lifted.compose_integerTurns] at directions
  exact Lifted.Correction.ofDirections _ _ directions.symm

/-- The open-word correction is its genuine initial carry plus the ordered independent scanner count. -/
theorem word_correction_ofEndpoints_value (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turnsOriginal : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) (initial terminal : Direction parameter)
    (initialOriginal : initial.value = Direction.normalizedPair
      (⟨(point first).re, (point first).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal.value = Direction.normalizedPair
      (⟨(point last).re, (point last).im⟩ : Pair Rational parameter))
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (before after : Lifted parameter)
    (initialCorrection : Lifted.Correction (Lifted.positiveTurn positive initial) before)
    (afterOriginal : after = Lifted.compose before displacement) :
    (word_correction_ofEndpoints point starts finishes curves whole comparisons initialValues terminalValues
      positive turns turnsOriginal path initial terminal initialOriginal terminalOriginal
    displacement displacementOriginal
      before after initialCorrection afterOriginal).value =
        initialCorrection.value + wordCrossings comparisons word := by
  exact ((word_correction_ofEndpoints point starts finishes curves whole comparisons initialValues terminalValues
    positive turns turnsOriginal path initial terminal initialOriginal terminalOriginal
    displacement displacementOriginal
    before after initialCorrection afterOriginal).unique _
      (endpoint_finish point starts finishes curves whole comparisons initialValues terminalValues positive turns
        turnsOriginal path initial terminal initialOriginal terminalOriginal
    displacement displacementOriginal
        before after initialCorrection afterOriginal).symm).symm

end EndpointWords

section Geometry

variable {Vertex : Type} {count : Nat} {parameter : Rational}
  (point : Vertex → Canonical) (starts finishes : Fin count → Vertex) (curves : VectorData RationalCurve count)
  (curves_original : ∀ entry, curves entry = segment (point (starts entry)) (point (finishes entry)))
  (whole : DependentVector fun entry : Fin count => Prepared (curves entry) 0 1)
  (comparisons : DependentVector fun entry : Fin count => Path.Winding.Comparison (whole.get entry).edge parameter)

include curves_original

/-- The original supplied affine polynomial edge reads its actual physical point in the same parameter. -/
private theorem affine_value (entry : Fin count) (time : Rational) :
    Path.value (whole.get entry).edge parameter time =
      (⟨(point (starts entry)).re + time * ((point (finishes entry)).re - (point (starts entry)).re),
        (point (starts entry)).im + time * ((point (finishes entry)).im - (point (starts entry)).im)⟩ :
          Pair Rational parameter) := by
  exact affine_pair (point (starts entry)) (point (finishes entry)) (curves entry)
    (curves_original entry) (whole.get entry) parameter time

/-- The actual original initial sample retains the same physical source pair. -/
private theorem initial_pair (entry : Fin count) :
    Path.value (whole.get entry).edge parameter (comparisons.get entry).interval.lower =
      (⟨(point (starts entry)).re, (point (starts entry)).im⟩ : Pair Rational parameter) := by
  rewrite [(comparisons.get entry).start_eq, (whole.get entry).edge_start, affine_value point starts finishes
    curves curves_original whole entry]
  apply Pair.ext <;> ring1

/-- The actual original terminal sample retains the same physical target pair. -/
private theorem terminal_pair (entry : Fin count) :
    Path.value (whole.get entry).edge parameter (comparisons.get entry).interval.upper =
      (⟨(point (finishes entry)).re, (point (finishes entry)).im⟩ : Pair Rational parameter) := by
  rewrite [(comparisons.get entry).stop_eq, (whole.get entry).edge_stop, affine_value point starts finishes
    curves curves_original whole entry]
  apply Pair.ext <;> ring1

/-- The original cached initial normalization is the normalization of the actual original source point. -/
theorem initial_direction_value (entry : Fin count) : (comparisons.get entry).traversal.initial.direction.value =
    Direction.normalizedPair (⟨(point (starts entry)).re, (point (starts entry)).im⟩ : Pair Rational parameter) := by
  have original := congrArg Direction.value (comparisons.get entry).traversal.initial.direction_eq
  change Direction.normalizedPair (Path.value (whole.get entry).edge parameter
    (comparisons.get entry).interval.lower) = _ at original
  rewrite [initial_pair point starts finishes curves curves_original whole comparisons entry] at original
  exact original.symm

/-- The original cached terminal normalization is the normalization of the actual original target point. -/
theorem terminal_direction_value (entry : Fin count) :
    (comparisons.get entry).traversal.terminal.direction.value =
    Direction.normalizedPair
      (⟨(point (finishes entry)).re, (point (finishes entry)).im⟩ : Pair Rational parameter) := by
  have original := congrArg Direction.value (comparisons.get entry).traversal.terminal.direction_eq
  change Direction.normalizedPair (Path.value (whole.get entry).edge parameter
    (comparisons.get entry).interval.upper) = _ at original
  rewrite [terminal_pair point starts finishes curves curves_original whole comparisons entry] at original
  exact original.symm

include comparisons in
/-- The same actual scanner excludes zero at its original physical source vertex. -/
theorem initial_nonzero (entry : Fin count) : point (starts entry) ≠ 0 := by
  intro zero
  apply (comparisons.get entry).traversal.initial.nonzero
  have pair := initial_pair point starts finishes curves curves_original whole comparisons entry
  exact pair.trans (Pair.ext (congrArg Purelib.Data.Gaussian.Basic.re zero)
    (congrArg Purelib.Data.Gaussian.Basic.im zero))

include comparisons in
/-- The same actual scanner excludes zero at its original physical target vertex. -/
theorem terminal_nonzero (entry : Fin count) : point (finishes entry) ≠ 0 := by
  intro zero
  apply (comparisons.get entry).traversal.terminal.nonzero
  have pair := terminal_pair point starts finishes curves curves_original whole comparisons entry
  exact pair.trans (Pair.ext (congrArg Purelib.Data.Gaussian.Basic.re zero)
    (congrArg Purelib.Data.Gaussian.Basic.im zero))

include comparisons in
/-- The original initial polynomial phase retains the actual source coordinate signs, including the positive cut. -/
private theorem initial_phase (entry : Fin count) :
    Path.Winding.quarterPhase (whole.get entry).edge (whole.get entry).edge.start =
      Cut.quarterPhase (Sign.ofCoordinate (point (starts entry)).re) (Sign.ofCoordinate (point (starts entry)).im) := by
  have pair := initial_pair point starts finishes curves curves_original whole comparisons entry
  rewrite [(comparisons.get entry).start_eq] at pair
  exact congrArg₂ Cut.quarterPhase (congrArg (fun value => Sign.ofCoordinate value.re) pair)
    (congrArg (fun value => Sign.ofCoordinate value.im) pair)

include comparisons in
/-- The original terminal polynomial phase retains the actual target coordinate signs, including both real axes. -/
private theorem terminal_phase (entry : Fin count) :
    Path.Winding.quarterPhase (whole.get entry).edge (whole.get entry).edge.stop =
      Cut.quarterPhase (Sign.ofCoordinate (point (finishes entry)).re)
        (Sign.ofCoordinate (point (finishes entry)).im) := by
  have pair := terminal_pair point starts finishes curves curves_original whole comparisons entry
  rewrite [(comparisons.get entry).stop_eq] at pair
  exact congrArg₂ Cut.quarterPhase (congrArg (fun value => Sign.ofCoordinate value.re) pair)
    (congrArg (fun value => Sign.ofCoordinate value.im) pair)

omit curves_original in
/-- Original endpoint incidence telescopes actual integer readings and four times the independently retained counts. -/
private theorem raw_path (reading : Vertex → Int) (raws : Fin count → Int) (crossings : Fin count → Int) :
    {word : List (Fin count)} → {first last : Vertex} →
    PathBoundary.PathEndpoints starts finishes word first last →
    (∀ entry ∈ word, raws entry = reading (finishes entry) - reading (starts entry) + 4 * crossings entry) →
    word.foldr (fun entry total => raws entry + total) 0 = reading last - reading first +
      4 * word.foldr (fun entry total => crossings entry + total) 0
  | _, _, _, .nil _, _ => by change (0 : Int) = _ - _ + 4 * 0; omega0
  | _, _, _, @PathBoundary.PathEndpoints.cons _ _ _ _ entry remaining last tail, localValues => by
      change raws entry + remaining.foldr (fun entry total => raws entry + total) 0 = _
      rewrite [localValues entry (List.Mem.head remaining),
        raw_path reading raws crossings tail (fun next member => localValues next (List.Mem.tail entry member))]
      change reading (finishes entry) - reading (starts entry) + 4 * crossings entry +
        (reading last - reading (finishes entry) + 4 * remaining.foldr (fun entry total => crossings entry + total) 0) =
        reading last - reading (starts entry) +
          4 * (crossings entry + remaining.foldr (fun entry total => crossings entry + total) 0)
      omega0

/-- The actual affine word retains its open endpoint phases and four times its original scanner count. -/
theorem word_raw_eq (raws : VectorData Int count)
    (raws_original : ∀ entry, raws entry = (whole.get entry).edge.doubledWinding)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) :
    word.foldr (fun entry total => raws entry + total) 0 =
      Cut.quarterPhase (Sign.ofCoordinate (point last).re) (Sign.ofCoordinate (point last).im) -
        Cut.quarterPhase (Sign.ofCoordinate (point first).re) (Sign.ofCoordinate (point first).im) +
          4 * wordCrossings comparisons word := by
  rewrite [wordCrossings_eq]
  apply raw_path starts finishes
    (fun vertex => Cut.quarterPhase (Sign.ofCoordinate (point vertex).re) (Sign.ofCoordinate (point vertex).im))
    raws (fun entry => (comparisons.get entry).traversal.crossings) path
  intro entry _
  have raw := (comparisons.get entry).raw_eq
  rewrite [initial_phase point starts finishes curves curves_original whole comparisons entry,
    terminal_phase point starts finishes curves curves_original whole comparisons entry] at raw
  exact (raws_original entry).trans raw

/-- Actual closure cancels the same endpoint phase, retaining factor four and the independently scanned signed count. -/
theorem closed_word_raw_eq (raws : VectorData Int count)
    (raws_original : ∀ entry, raws entry = (whole.get entry).edge.doubledWinding)
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base) :
    word.foldr (fun entry total => raws entry + total) 0 = 4 * wordCrossings comparisons word := by
  have raw := word_raw_eq point starts finishes curves curves_original whole comparisons raws raws_original path
  omega0

/-- The same actual cached endpoint directions telescope the original ordered lifted displacements. -/
private theorem turns_path (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn) :
    {word : List (Fin count)} → {first last : Vertex} →
    PathBoundary.PathEndpoints starts finishes word first last →
    (initial terminal : Direction parameter) →
    initial.value = Direction.normalizedPair (⟨(point first).re, (point first).im⟩ : Pair Rational parameter) →
    terminal.value = Direction.normalizedPair (⟨(point last).re, (point last).im⟩ : Pair Rational parameter) →
    Lifted.sum positive turns word = Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive initial).inverse (Lifted.positiveTurn positive terminal))
      (Lifted.integerTurns positive (word.foldr (fun entry total =>
        (comparisons.get entry).traversal.crossings + total) 0)) := by
  exact turns_path_ofEndpoints point starts finishes curves whole comparisons
    (initial_direction_value point starts finishes curves curves_original whole comparisons)
    (terminal_direction_value point starts finishes curves curves_original whole comparisons)
    positive turns turns_original

/-- The actual original lifted word has its endpoint displacement and independently computed signed complete turns.

The two supplied endpoint directions are actual retained caches with genuine
physical endpoint readbacks. Each intermediate direction is taken directly
from the same original scanner traversal, never from a new normalization.
-/
theorem word_turn (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {first last : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word first last) (initial terminal : Direction parameter)
    (initial_original : initial.value = Direction.normalizedPair
      (⟨(point first).re, (point first).im⟩ : Pair Rational parameter))
    (terminal_original : terminal.value = Direction.normalizedPair
      (⟨(point last).re, (point last).im⟩ : Pair Rational parameter)) :
    Lifted.sum positive turns word = Lifted.compose
      (Lifted.compose (Lifted.positiveTurn positive initial).inverse (Lifted.positiveTurn positive terminal))
      (Lifted.integerTurns positive (wordCrossings comparisons word)) := by
  rewrite [wordCrossings_eq]
  exact turns_path point starts finishes curves curves_original whole comparisons positive turns turns_original
    path initial terminal initial_original terminal_original

/-- Original actual closure leaves exactly the scanner's signed complete turns, including the empty word. -/
theorem closed_word_turn (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base) :
    Lifted.sum positive turns word = Lifted.integerTurns positive (wordCrossings comparisons word) := by
  cases word with
  | nil => rewrite [wordCrossings_eq]; rfl
  | cons entry remaining =>
      have start := path.cons_start
      have direction := initial_direction_value point starts finishes curves curves_original whole comparisons entry
      rewrite [← start] at direction
      have actual := word_turn point starts finishes curves curves_original whole comparisons positive turns
        turns_original path (comparisons.get entry).traversal.initial.direction
          (comparisons.get entry).traversal.initial.direction direction direction
      rewrite [Lifted.inverse_compose, Lifted.zero_compose] at actual
      exact actual

/-- The actual closed lifted winding is the same independent scanner count used by its source residual. -/
theorem closed_word_winding (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base) :
    (Lifted.sum positive turns word).winding = wordCrossings comparisons word :=
  congrArg Lifted.winding
    (closed_word_turn point starts finishes curves curves_original whole comparisons positive turns turns_original path)

/-- Original closed raw readings are four times the actual signed winding of the same retained lifted word. -/
theorem closed_word_raw_eq_four_mul (positive : 0 < parameter) (raws : VectorData Int count)
    (raws_original : ∀ entry, raws entry = (whole.get entry).edge.doubledWinding)
    (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base) :
    word.foldr (fun entry total => raws entry + total) 0 = 4 * (Lifted.sum positive turns word).winding := by
  rewrite [closed_word_winding point starts finishes curves curves_original whole comparisons positive turns
    turns_original path]
  exact closed_word_raw_eq point starts finishes curves curves_original whole comparisons raws raws_original path

/-- Read the initial complete-turn correction from a genuine retained closed source word.

The original independent scans and nominal closed incidence identify the
saved whole displacement. The supplied terminal lift is its actual
composition with the original initial lift at the genuine base direction;
only the original correction certificate is constructed. Neither the
signed count nor an output or exponential relation is supplied.
-/
def closed_word_correction (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (initial terminal : Lifted parameter)
    (_initialOriginal : initial.direction.value =
      Direction.normalizedPair (⟨(point base).re, (point base).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal = Lifted.compose initial displacement) : Lifted.Correction initial terminal := by
  have wholeOriginal : displacement = Lifted.integerTurns positive (wordCrossings comparisons word) :=
    displacementOriginal.trans (closed_word_turn point starts finishes curves curves_original whole comparisons
      positive turns turns_original path)
  have actual := terminalOriginal.trans (congrArg (Lifted.compose initial) wholeOriginal)
  have same := congrArg Lifted.direction actual
  rewrite [Lifted.compose_integerTurns] at same
  exact Lifted.Correction.ofDirections initial terminal same.symm

/-- The retained initial correction is exactly the same closed source word's independently computed signed count.

The actual terminal winding comes from the saved whole-displacement and
composition equations. Its target-minus-source difference preserves every
complete circuit, including reverse, repeated, stationary and empty words.
-/
theorem closed_word_correction_value (positive : 0 < parameter) (turns : VectorData (Lifted parameter) count)
    (turns_original : ∀ entry, turns entry = (comparisons.get entry).traversal.turn)
    {word : List (Fin count)} {base : Vertex}
    (path : PathBoundary.PathEndpoints starts finishes word base base)
    (displacement : Lifted parameter) (displacementOriginal : displacement = Lifted.sum positive turns word)
    (initial terminal : Lifted parameter)
    (initialOriginal : initial.direction.value =
      Direction.normalizedPair (⟨(point base).re, (point base).im⟩ : Pair Rational parameter))
    (terminalOriginal : terminal = Lifted.compose initial displacement) :
    (closed_word_correction point starts finishes curves curves_original whole comparisons positive turns
      turns_original path displacement displacementOriginal initial terminal initialOriginal terminalOriginal).value =
        wordCrossings comparisons word := by
  have wholeOriginal : displacement = Lifted.integerTurns positive (wordCrossings comparisons word) :=
    displacementOriginal.trans (closed_word_turn point starts finishes curves curves_original whole comparisons
      positive turns turns_original path)
  have actual := terminalOriginal.trans (congrArg (Lifted.compose initial) wholeOriginal)
  have winding := congrArg Lifted.winding actual
  rewrite [Lifted.compose_integerTurns] at winding
  change terminal.winding = initial.winding + wordCrossings comparisons word at winding
  have value := (closed_word_correction point starts finishes curves curves_original whole comparisons positive turns
    turns_original path displacement displacementOriginal initial terminal initialOriginal terminalOriginal).value_eq
  omega0

end Geometry

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive
