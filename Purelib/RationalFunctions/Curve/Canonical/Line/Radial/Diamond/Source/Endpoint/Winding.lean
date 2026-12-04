module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Path
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Winding
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Sector
import Purelib.Data.Sign.Pair.Cut
import Purelib.Data.Rat.Sign.Typed
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.Quadratic.Pair.Basic

/-!
# Original canonical phase words and their retained scans

The same actual source vertices, quarter/prefix curve parents and supplied
preparation/comparison banks determine the original ordered word. Closed
quadrant geometry reads each original cover, including the selected lower
prefix's strict endpoint sign. No desired crossing count or lift is input.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Winding

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {parameter : Rational}

/-- Selection of the original lower-right quadrant requires a genuinely negative original imaginary coordinate. -/
private theorem negative_of_last (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
    (last : arc.quadrant = 3) : phase.value.im < 0 := by
  by_cases nonnegative : 0 ≤ phase.value.im
  · by_cases first : 0 ≤ phase.value.re
    · have selected : (Quadrant.select ⟨phase.value.re, phase.value.im⟩).val = 0 := by
        dsimp only [Quadrant.select]
        rewrite [dite_eq_left first, dite_eq_left nonnegative]
        rfl
      have conflict : (0 : Quadrant) = 3 := selected.symm.trans (arc.quadrant_eq.symm.trans last)
      exact False.elim ((by decide : (0 : Quadrant) ≠ 3) conflict)
    · have selected : (Quadrant.select ⟨phase.value.re, phase.value.im⟩).val = 1 := by
        dsimp only [Quadrant.select]
        rewrite [dite_eq_right first, dite_eq_left nonnegative]
        rfl
      have conflict : (1 : Quadrant) = 3 := selected.symm.trans (arc.quadrant_eq.symm.trans last)
      exact False.elim ((by decide : (1 : Quadrant) ≠ 3) conflict)
  · exact Arithmetic.lt_of_not_ge_direct nonnegative

/-- Adopt four actual original quarter comparisons and one supplied prefix comparison without scanning again.

The same actual target preparation bank remains the family index. Exact
edge readbacks transport each already retained original comparison; the
prefix is supplied at its actual target slot. No curve, preparation,
clearance or comparison factory runs in this original cache adopter.
-/
def ofQuarters (source : Source parameter) (curveData : VectorData RationalCurve 5)
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (original : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (quarters_original : ∀ entry, (whole.get (edgeIndex (some entry))).edge = (source.preparations.get entry).edge)
    (initial : Path.Winding.Comparison (whole.get 4).edge parameter) :
    DependentVector fun edge => Path.Winding.Comparison (whole.get edge).edge parameter :=
  .cons ((original.get 0).cast (quarters_original 0).symm)
    (.cons ((original.get 1).cast (quarters_original 1).symm)
      (.cons ((original.get 2).cast (quarters_original 2).symm)
        (.cons ((original.get 3).cast (quarters_original 3).symm) (.cons initial .nil))))

/-- Projection proof for the same original complete quarter and prefix comparison caches. -/
private theorem ofQuarters_readback_proof (source : Source parameter) (curveData : VectorData RationalCurve 5)
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (original : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (quarters_original : ∀ entry, (whole.get (edgeIndex (some entry))).edge = (source.preparations.get entry).edge)
    (initial : Path.Winding.Comparison (whole.get 4).edge parameter) :
    (∀ entry : Quadrant, HEq ((ofQuarters source curveData whole original quarters_original initial).get
      (edgeIndex (some entry))) (original.get entry)) ∧
      (ofQuarters source curveData whole original quarters_original initial).get 4 = initial := by
  constructor
  · intro entry
    have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
    rcases positions entry with rfl | rfl | rfl | rfl
    · exact Path.Winding.Comparison.cast_original (original.get 0) (quarters_original 0).symm
    · exact Path.Winding.Comparison.cast_original (original.get 1) (quarters_original 1).symm
    · exact Path.Winding.Comparison.cast_original (original.get 2) (quarters_original 2).symm
    · exact Path.Winding.Comparison.cast_original (original.get 3) (quarters_original 3).symm
  · rfl

/-- Every adopted quarter retains its same complete supplied original comparison and all scanner caches. -/
theorem ofQuarters_quarter (source : Source parameter) (curveData : VectorData RationalCurve 5)
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (original : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (quarters_original : ∀ entry, (whole.get (edgeIndex (some entry))).edge = (source.preparations.get entry).edge)
    (initial : Path.Winding.Comparison (whole.get 4).edge parameter) (entry : Quadrant) :
    HEq ((ofQuarters source curveData whole original quarters_original initial).get (edgeIndex (some entry)))
      (original.get entry) :=
  (ofQuarters_readback_proof source curveData whole original quarters_original initial).1 entry

/-- The adopted prefix retains its same complete supplied actual comparison. -/
theorem ofQuarters_prefix (source : Source parameter) (curveData : VectorData RationalCurve 5)
    (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
    (original : DependentVector fun entry : Quadrant =>
      Path.Winding.Comparison (source.preparations.get entry).edge parameter)
    (quarters_original : ∀ entry, (whole.get (edgeIndex (some entry))).edge = (source.preparations.get entry).edge)
    (initial : Path.Winding.Comparison (whole.get 4).edge parameter) :
    (ofQuarters source curveData whole original quarters_original initial).get 4 = initial :=
  (ofQuarters_readback_proof source curveData whole original quarters_original initial).2

variable (source : Source parameter) (phase : Direction parameter) (arc : Prefix source phase)
  (pointData : VectorData Canonical 5)
  (points_original : ∀ vertex, pointData vertex = Endpoint.points source phase arc vertex)
  (curveData : VectorData RationalCurve 5)
  (quarters_original : ∀ entry, curveData (edgeIndex (some entry)) = source.curves entry)
  (prefix_original : curveData 4 = segment (pointData (edgeIndex (some arc.quadrant))) (pointData 4))
  (whole : DependentVector fun edge => Prepared (curveData edge) 0 1)
  (comparisons : DependentVector fun edge => Path.Winding.Comparison (whole.get edge).edge parameter)

include points_original

/-- The same original source quarter remains in its true closed quadrant on the whole unit interval. -/
private theorem quarter_contains (entry : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    entry.Contains (coordinates (pointData (start arc.quadrant (edgeIndex (some entry))))
      (pointData (finish (edgeIndex (some entry)))) time) := by
  have initial := (points_original (edgeIndex (some entry))).trans (points_axis source phase arc entry)
  have terminal := (points_original (edgeIndex (some (Quadrant.next entry)))).trans
    (points_axis source phase arc (Quadrant.next entry))
  rewrite [start_quarter, finish_quarter]
  have first : entry.Contains ⟨(pointData (edgeIndex (some entry))).re, (pointData (edgeIndex (some entry))).im⟩ := by
    rewrite [initial]
    exact Quadrant.contains_axis entry
  have last : entry.Contains ⟨(pointData (edgeIndex (some (Quadrant.next entry)))).re,
      (pointData (edgeIndex (some (Quadrant.next entry)))).im⟩ := by
    rewrite [terminal]
    exact Quadrant.contains_next_axis entry
  exact entry.contains_affine _ _ first last time ⟨lower, upper⟩

/-- The same actual original prefix remains in the closed quadrant selected from its genuine final phase. -/
private theorem prefix_contains (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    arc.quadrant.Contains (coordinates (pointData (start arc.quadrant 4)) (pointData (finish 4)) time) := by
  have initial := (points_original (edgeIndex (some arc.quadrant))).trans (points_axis source phase arc arc.quadrant)
  have terminal := (points_original 4).trans (points_direction source phase arc)
  rewrite [start_prefix, finish_prefix]
  have first : arc.quadrant.Contains ⟨(pointData (edgeIndex (some arc.quadrant))).re,
      (pointData (edgeIndex (some arc.quadrant))).im⟩ := by
    rewrite [initial]
    exact Quadrant.contains_axis arc.quadrant
  have last : arc.quadrant.Contains ⟨(pointData 4).re, (pointData 4).im⟩ := by
    rewrite [terminal]
    exact arc.contains
  exact arc.quadrant.contains_affine _ _ first last time ⟨lower, upper⟩

include quarters_original prefix_original

/-- Every actual original quarter scan reads its own terminal positive-cut event, only for quarter three. -/
theorem quarter_crossings (entry : Quadrant) :
    (comparisons.get (edgeIndex (some entry))).traversal.crossings = if entry.val = 3 then 1 else 0 := by
  have actual := Radial.Winding.quadrant_crossings
    (pointData (start arc.quadrant (edgeIndex (some entry)))) (pointData (finish (edgeIndex (some entry))))
    (curveData (edgeIndex (some entry)))
    (Endpoint.curves_endpoints source phase arc pointData points_original curveData quarters_original prefix_original _)
    (whole.get (edgeIndex (some entry))) parameter (comparisons.get (edgeIndex (some entry))) entry
    (quarter_contains source phase arc pointData points_original entry)
  rewrite [start_quarter, finish_quarter] at actual
  have initial := (points_original (edgeIndex (some entry))).trans (points_axis source phase arc entry)
  have terminal := (points_original (edgeIndex (some (Quadrant.next entry)))).trans
    (points_axis source phase arc (Quadrant.next entry))
  rewrite [initial, terminal] at actual
  have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
  rcases positions entry with rfl | rfl | rfl | rfl <;> exact actual

/-- The actual selected canonical prefix has zero crossings on its same original independently retained cover.

In the lower-right quadrant, original selection gives a strictly negative
terminal imaginary coordinate. The actual included initial lower axis and
that genuine terminal therefore have the same lower indicator. Other
quadrants exclude a positive-cut crossing by their whole original signs.
-/
theorem prefix_crossings : (comparisons.get 4).traversal.crossings = 0 := by
  have actual := Radial.Winding.quadrant_crossings (pointData (start arc.quadrant 4)) (pointData (finish 4))
    (curveData 4)
    (Endpoint.curves_endpoints source phase arc pointData points_original curveData quarters_original prefix_original 4)
    (whole.get 4) parameter (comparisons.get 4) arc.quadrant
    (prefix_contains source phase arc pointData points_original)
  rewrite [start_prefix, finish_prefix] at actual
  by_cases last : arc.quadrant = 3
  · have initial := (points_original (edgeIndex (some arc.quadrant))).trans
      (points_axis source phase arc arc.quadrant)
    have terminal := (points_original 4).trans (points_direction source phase arc)
    rewrite [last] at initial
    have first : (pointData (edgeIndex (some arc.quadrant))).im < 0 := by
      rewrite [last, initial]
      decide
    have finish : (pointData 4).im < 0 := by
      rewrite [terminal]
      exact negative_of_last source phase arc last
    have selected : arc.quadrant.val = 3 := congrArg Fin.val last
    rewrite [ite_eq_left selected, Path.indicator_of_negative first, Path.indicator_of_negative finish] at actual
    exact actual
  · have different : arc.quadrant.val ≠ 3 := fun same => last (Fin.ext same)
    rewrite [ite_eq_right different] at actual
    exact actual

/-- The same original canonical phase word has zero independently scanned cut count.

The preceding-quarter occurrence list contains only quarters zero through
two. Its actual final prefix has the selected endpoint sign just proved;
the unused full third quarter is never silently dropped from another word.
-/
theorem crossings_eq_zero : Primitive.wordCrossings comparisons (Endpoint.word arc.quadrant) = 0 := by
  have first := quarter_crossings source phase arc pointData points_original curveData quarters_original
    prefix_original whole comparisons 0
  have second := quarter_crossings source phase arc pointData points_original curveData quarters_original
    prefix_original whole comparisons 1
  have third := quarter_crossings source phase arc pointData points_original curveData quarters_original
    prefix_original whole comparisons 2
  have final := prefix_crossings source phase arc pointData points_original curveData quarters_original
    prefix_original whole comparisons
  change (comparisons.get 0).traversal.crossings = 0 at first
  change (comparisons.get 1).traversal.crossings = 0 at second
  change (comparisons.get 2).traversal.crossings = 0 at third
  rewrite [Primitive.wordCrossings_eq]
  have positions : ∀ entry : Quadrant, entry = 0 ∨ entry = 1 ∨ entry = 2 ∨ entry = 3 := by decide
  rcases positions arc.quadrant with selected | selected | selected | selected
  · rewrite [selected]
    change (comparisons.get 4).traversal.crossings + 0 = 0
    rewrite [final]
    rfl
  · rewrite [selected]
    change (comparisons.get 0).traversal.crossings + ((comparisons.get 4).traversal.crossings + 0) = 0
    rewrite [first, final]
    rfl
  · rewrite [selected]
    change (comparisons.get 0).traversal.crossings + ((comparisons.get 1).traversal.crossings +
      ((comparisons.get 4).traversal.crossings + 0)) = 0
    rewrite [first, second, final]
    rfl
  · rewrite [selected]
    change (comparisons.get 0).traversal.crossings + ((comparisons.get 1).traversal.crossings +
      ((comparisons.get 2).traversal.crossings + ((comparisons.get 4).traversal.crossings + 0))) = 0
    rewrite [first, second, third, final]
    rfl

/-- The same independently scanned canonical source word realizes its original phase with zero extra complete turns.

Exact original endpoint incidence telescopes every supplied actual traversal.
The genuine cover count just derived is zero, and the two retained physical
endpoints are the original initial axis and normalized final phase. No
source-output equality, chosen winding or desired displacement is assumed.
-/
theorem turn_eq (turns : VectorData (Lifted parameter) 5)
    (turns_original : ∀ edge, turns edge = (comparisons.get edge).traversal.turn) :
    Lifted.sum source.positive turns (Endpoint.word arc.quadrant) = Lifted.positiveTurn source.positive phase := by
  have first : pointData 0 = ⟨1, 0⟩ :=
    (points_original 0).trans (points_axis source phase arc 0)
  have last := (points_original 4).trans (points_direction source phase arc)
  have initial : (Direction.one : Direction parameter).value =
      Direction.normalizedPair (⟨(pointData 0).re, (pointData 0).im⟩ : Pair Rational parameter) := by
    rewrite [first]
    exact (congrArg Direction.value (Direction.ofPair_value (Direction.one : Direction parameter))).symm
  have terminal : phase.value =
      Direction.normalizedPair (⟨(pointData 4).re, (pointData 4).im⟩ : Pair Rational parameter) := by
    rewrite [last]
    exact (congrArg Direction.value (Direction.ofPair_value phase)).symm
  have actual := Primitive.word_turn pointData (start arc.quadrant) finish curveData
    (Endpoint.curves_endpoints source phase arc pointData points_original curveData quarters_original prefix_original)
    whole comparisons source.positive turns turns_original (Endpoint.path arc.quadrant) Direction.one phase
    initial terminal
  rewrite [crossings_eq_zero source phase arc pointData points_original curveData quarters_original prefix_original
    whole comparisons] at actual
  change Lifted.sum source.positive turns (Endpoint.word arc.quadrant) =
    Lifted.compose (Lifted.compose (Lifted.zero source.positive).inverse
      (Lifted.positiveTurn source.positive phase)) (Lifted.zero source.positive) at actual
  rewrite [Lifted.inverse_zero, Lifted.zero_compose, Lifted.compose_zero] at actual
  exact actual

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Winding
