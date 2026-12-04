module

public import Purelib.RationalFunctions.Curve.Turning.Join
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Path
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Subdivision of an original rational-curve reduction

The original parent reduction remains an index. Its actual retained split
resolution supplies both original child words. One new middle sample is
computed, both original outer samples are adopted, and the child reductions
and their join are cached once.

A join alone relates two reductions through their curve meeting. This
certificate additionally binds both children to the actual original parent
resolution and its normalization caches. No scanner or endpoint normalization
is repeated, and the claim remains a differential/geometric reduction.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Reduction

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane

variable {curve : RationalCurve} {start stop parameter : Rational}
variable {prepared : Prepared curve start stop}
variable {expression : Ascending.Rational.Basic.RationalPolynomial}

/-- Adopt an original left child resolution, the original initial sample and the shared cut sample. -/
@[expose] def leftAt (parent : Reduction prepared expression parameter) (cut : Rational)
    (afterStart : parent.1.interval.lower < cut) (beforeStop : cut < parent.1.interval.upper)
    (resolution : Turn.Path.Winding.Resolution prepared.edge
      ⟨parent.1.interval.lower, cut, afterStart.le⟩)
    (middle : Turn.Path.Sample prepared.edge parameter cut) :
    Reduction (prepared.restrict parent.1.interval.lower cut) expression parameter :=
  let childResolution := resolution.withEndpoints parent.1.interval.lower cut
  let initial := parent.1.traversal.initial.withEndpoints parent.1.interval.lower cut
  let terminal := middle.withEndpoints parent.1.interval.lower cut
  let comparison := Turn.Path.Winding.Comparison.ofResolutionAndSamples parent.2.positive rfl rfl
    childResolution initial terminal
  ofComparison comparison (parent.2.restrictEndpoints parent.1.interval.lower cut
    ⟨parent.1.interval.lower, cut, afterStart.le⟩
    ⟨Purelib.Data.Rat.Fraction.Order.Basic.le_refl _, beforeStop.le⟩)

/-- Adopt an original right child resolution, the shared cut sample and the original terminal sample. -/
@[expose] def rightAt (parent : Reduction prepared expression parameter) (cut : Rational)
    (afterStart : parent.1.interval.lower < cut) (beforeStop : cut < parent.1.interval.upper)
    (resolution : Turn.Path.Winding.Resolution prepared.edge
      ⟨cut, parent.1.interval.upper, beforeStop.le⟩)
    (middle : Turn.Path.Sample prepared.edge parameter cut) :
    Reduction (prepared.restrict cut parent.1.interval.upper) expression parameter :=
  let childResolution := resolution.withEndpoints cut parent.1.interval.upper
  let initial := middle.withEndpoints cut parent.1.interval.upper
  let terminal := parent.1.traversal.terminal.withEndpoints cut parent.1.interval.upper
  let comparison := Turn.Path.Winding.Comparison.ofResolutionAndSamples parent.2.positive rfl rfl
    childResolution initial terminal
  ofComparison comparison (parent.2.restrictEndpoints cut parent.1.interval.upper
    ⟨cut, parent.1.interval.upper, beforeStop.le⟩
    ⟨afterStart.le, Purelib.Data.Rat.Fraction.Order.Basic.le_refl _⟩)

set_option genInjectivity false in
/-- Cached children of one actual original split resolution, adopting its original endpoint samples.

The original parent and both actual child resolution words remain indices.
The retained equality identifies the actual parent split. The one middle
sample and the two child reductions are cached, and their join consumes those
same children rather than re-running either construction.
-/
structure Subdivision (parent : Reduction prepared expression parameter) (cut : Rational)
    (afterStart : parent.1.interval.lower < cut) (beforeStop : cut < parent.1.interval.upper)
    (leftResolution : Turn.Path.Winding.Resolution prepared.edge
      ⟨parent.1.interval.lower, cut, afterStart.le⟩)
    (rightResolution : Turn.Path.Winding.Resolution prepared.edge
      ⟨cut, parent.1.interval.upper, beforeStop.le⟩) where
  /-- The two original words are the actual retained children of this original parent. -/
  resolution_eq : parent.1.resolution = .split cut afterStart beforeStop leftResolution rightResolution
  /-- The new original middle normalization cache is materialized once. -/
  middle : Turn.Path.Sample prepared.edge parameter cut
  /-- The retained left child adopts the original source and shared middle caches. -/
  first : Reduction (prepared.restrict parent.1.interval.lower cut) expression parameter
  /-- This is the actual adoption of the original left word and the retained middle sample. -/
  first_eq : first = leftAt parent cut afterStart beforeStop leftResolution middle
  /-- The retained right child adopts the shared middle and original target caches. -/
  second : Reduction (prepared.restrict cut parent.1.interval.upper) expression parameter
  /-- This is the actual adoption of the original right word and the same retained middle sample. -/
  second_eq : second = rightAt parent cut afterStart beforeStop rightResolution middle
  /-- The cached joined reading consumes those exact two retained child reductions. -/
  joined : Join first second

constructive_injectivity Subdivision

namespace Subdivision

variable {parent : Reduction prepared expression parameter} {cut : Rational}
variable {afterStart : parent.1.interval.lower < cut} {beforeStop : cut < parent.1.interval.upper}
variable {leftResolution : Turn.Path.Winding.Resolution prepared.edge
  ⟨parent.1.interval.lower, cut, afterStart.le⟩}
variable {rightResolution : Turn.Path.Winding.Resolution prepared.edge
  ⟨cut, parent.1.interval.upper, beforeStop.le⟩}

/-- Adopt an actual original split, compute its middle sample once and cache both child reductions and their join. -/
@[expose] def ofSplit (parent : Reduction prepared expression parameter) (cut : Rational)
    (afterStart : parent.1.interval.lower < cut) (beforeStop : cut < parent.1.interval.upper)
    (leftResolution : Turn.Path.Winding.Resolution prepared.edge
      ⟨parent.1.interval.lower, cut, afterStart.le⟩)
    (rightResolution : Turn.Path.Winding.Resolution prepared.edge
      ⟨cut, parent.1.interval.upper, beforeStop.le⟩)
    (original : parent.1.resolution = .split cut afterStart beforeStop leftResolution rightResolution) :
    Subdivision parent cut afterStart beforeStop leftResolution rightResolution :=
  let middle := Turn.Path.Sample.ofCover parent.1.traversal.cover parameter cut ⟨afterStart.le, beforeStop.le⟩
  let first := leftAt parent cut afterStart beforeStop leftResolution middle
  let second := rightAt parent cut afterStart beforeStop rightResolution middle
  let joined := Join.ofMeeting first second rfl
  ⟨original, middle, first, rfl, second, rfl, joined⟩

/-- The left child retains the exact original left scanner word under its endpoint view. -/
theorem first_resolution (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    HEq subdivision.first.1.resolution (leftResolution.withEndpoints parent.1.interval.lower cut) := by
  rewrite [subdivision.first_eq]
  rfl

/-- The right child retains the exact original right scanner word under its endpoint view. -/
theorem second_resolution (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    HEq subdivision.second.1.resolution (rightResolution.withEndpoints cut parent.1.interval.upper) := by
  rewrite [subdivision.second_eq]
  rfl

/-- The left child adopts the original initial direction cache exactly. -/
theorem initial_direction (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.first.1.traversal.initial.direction = parent.1.traversal.initial.direction := by
  rewrite [subdivision.first_eq]
  rfl

/-- The right child adopts the original terminal direction cache exactly. -/
theorem terminal_direction (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.second.1.traversal.terminal.direction = parent.1.traversal.terminal.direction := by
  rewrite [subdivision.second_eq]
  rfl

/-- Both children adopt the same retained middle direction cache. -/
theorem middle_directions (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.first.1.traversal.terminal.direction = subdivision.middle.direction ∧
      subdivision.second.1.traversal.initial.direction = subdivision.middle.direction := by
  constructor
  · rewrite [subdivision.first_eq]; rfl
  · rewrite [subdivision.second_eq]; rfl

/-- Both children consume the exact same retained middle normalization factor. -/
theorem middle_lengths (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.first.1.traversal.terminal.length = subdivision.middle.length ∧
      subdivision.second.1.traversal.initial.length = subdivision.middle.length := by
  constructor
  · rewrite [subdivision.first_eq]; rfl
  · rewrite [subdivision.second_eq]; rfl

/-- The original outer normalization factors are adopted without computing replacement endpoint samples. -/
theorem outer_lengths (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.first.1.traversal.initial.length = parent.1.traversal.initial.length ∧
      subdivision.second.1.traversal.terminal.length = parent.1.traversal.terminal.length := by
  constructor
  · rewrite [subdivision.first_eq]; rfl
  · rewrite [subdivision.second_eq]; rfl

/-- The two cached child crossing counts sum to the same actual original parent's crossing cache. -/
theorem crossings (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.joined.crossings = parent.1.traversal.crossings := by
  dsimp only [Join.crossings]
  rewrite [subdivision.first_eq, subdivision.second_eq]
  change (leftResolution.withEndpoints parent.1.interval.lower cut).cover.crossings +
    (rightResolution.withEndpoints cut parent.1.interval.upper).cover.crossings = _
  rewrite [leftResolution.withEndpoints_crossings, rightResolution.withEndpoints_crossings,
    parent.1.traversal.crossings_eq, parent.1.cover_eq, subdivision.resolution_eq]
  rfl

/-- Joining the two actual retained children gives the original parent's signed lifted displacement. -/
theorem turn_eq (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.joined.turn = parent.turn := by
  rewrite [subdivision.joined.turn_readback, subdivision.initial_direction, subdivision.terminal_direction,
    subdivision.crossings]
  rfl

/-- The two original child raw programs add to the exact original parent raw program. -/
theorem raw_eq (subdivision : Subdivision parent cut afterStart beforeStop leftResolution rightResolution) :
    subdivision.joined.raw = prepared.edge.doubledWinding := by
  rewrite [subdivision.joined.raw_eq]
  exact (prepared.edge.doubledWinding_restrict_add parent.1.interval.lower cut parent.1.interval.upper).trans
    (by rewrite [parent.1.start_eq, parent.1.stop_eq]; rfl)

end Subdivision

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Reduction
