module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Closed
-- The port clearance reduces the original sweep and turn side selection.
import Purelib.Data.Rat.Interval.Bisection

/-! # Geometry of the original directed contact ports -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

namespace ContactPort

variable {model : Sparse Rational 2} {box : Box} (saved : ContactPort model box)

/-- The fixed transverse coordinate on the selected original leaf side. -/
@[expose] public def clock : Rational := faceCoordinate saved.axis.other box saved.upper

/-- The original fiber point at the displayed pivot coordinate. -/
@[expose] public def point (parameter : Rational) : Canonical := fiberPoint saved.axis saved.clock parameter

/-- The exact original side midpoint tag in its retained finite root enclosure. -/
@[expose] public def tag : Canonical := saved.point (Interval.Bisection.midpoint saved.bracket.interval)

/-- The tag uses an actual parameter of the retained enclosure. -/
public theorem midpoint_inside : saved.bracket.interval.Contains (Interval.Bisection.midpoint saved.bracket.interval) :=
  ⟨lower_le_midpoint _, midpoint_le_upper _⟩

/-- The fixed transverse coordinate belongs to the original coordinate interval. -/
public theorem clock_inside : (axisSpan saved.axis.other box).Contains saved.clock := by
  unfold clock faceCoordinate
  cases saved.upper
  · exact ⟨le_rfl, (axisSpan saved.axis.other box).valid⟩
  · exact ⟨(axisSpan saved.axis.other box).valid, le_rfl⟩

/-- Read the original pivot carried by the concrete two-coordinate key. -/
@[expose] public def keyAxis (key : Key) : Axis := if key.axisIndex.val = 0 then .x else .y

/-- The incidence key reads the exact original axis. -/
private theorem keyAxis_eq : keyAxis saved.key = saved.axis := by
  cases saved with
  | mk axis upper rising bracket => cases axis <;> rfl

/-- Equal original keys carry the same pivot and same normalized level orientation. -/
public theorem direction_eq_of_key_eq {other : Box} (next : ContactPort model other)
    (same : saved.key = next.key) : saved.axis = next.axis ∧ saved.rising = next.rising :=
  ⟨saved.keyAxis_eq.symm.trans ((congrArg keyAxis same).trans next.keyAxis_eq),
    congrArg Key.rising same⟩

/-- Read the original clock and midpoint using only a concrete incidence key. -/
@[expose] public def keyTag (key : Key) : Canonical :=
  fiberPoint (keyAxis key) key.clock ((key.lower + key.upper) / 2)

/-- Evaluating a key's midpoint reproduces the original side tag. -/
public theorem keyTag_eq : keyTag saved.key = saved.tag := by
  unfold keyTag tag point clock
  rw [saved.keyAxis_eq]
  rfl

/-- Equal original keys give exactly the same rational tag, including when the true meet is nonrational. -/
public theorem tag_eq_of_key_eq {other : Box} (next : ContactPort model other) (same : saved.key = next.key) :
    saved.tag = next.tag :=
  saved.keyTag_eq.symm.trans ((congrArg keyTag same).trans next.keyTag_eq)

end ContactPort

namespace ContactWord

variable {model : Sparse Rational 2} {source : Canonical → Rational} {depth : Nat}

/-- Read the actual retained midpoint tag of one original directed occurrence. -/
@[expose] public def tag (exit : Bool) (arc : Σ cell : ClipCell model source, ContactPiece cell depth) : Canonical :=
  (arc.2.port exit).tag

/-- Transport an original incidence path to the exact tags read from its keys. -/
public theorem tags {word : ContactWord model source depth} {first last : ContactPort.Key × Bool}
    (path : PathEndpoints start finish word first last) :
    PathEndpoints (tag false) (tag true) word (ContactPort.keyTag first.1) (ContactPort.keyTag last.1) := by
  induction path with
  | nil point => exact .nil _
  | @cons arc rest finish tail prior =>
    have left : ContactPort.keyTag (start arc).1 = tag false arc :=
      ContactPort.keyTag_eq (arc.2.port false)
    have right : ContactPort.keyTag (ContactWord.finish arc).1 = tag true arc :=
      ContactPort.keyTag_eq (arc.2.port true)
    exact (PathEndpoints.cons (prior.castStart right)).castStart left.symm

/-- The original closed incidence word has an exact closed word of its rational midpoint tags.

Both paths use the same directed occurrences in the same order. The seam tag is
read from the actual shared fiber and bracket, including when its root is nonrational.
-/
public theorem tagCycle {word : ContactWord model source depth} {anchor : ContactPort.Key × Bool}
    (path : PathEndpoints start finish word anchor anchor) :
    ∃ first, PathEndpoints (tag false) (tag true) word first first :=
  ⟨ContactPort.keyTag anchor.1, tags path⟩

end ContactWord

namespace ContactPiece

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {depth : Nat}
variable (saved : ContactPiece cell depth)

/-- The two transverse original sides retain the selected kept or discarded corner. -/
public theorem turn_exit_face (observed : ContactTurn.AtDepth cell depth) :
    let piece : ContactPiece cell depth := .turn observed
    (piece.port true).axis = (piece.port false).axis.other ∧
      (piece.port true).upper =
        (if observed.turn.keptCorner then !(piece.port false).rising else (piece.port false).rising) := by
  dsimp only [port, ContactTurn.exitAxis]
  cases observed.turn.entryAxis <;> exact ⟨rfl, rfl⟩

/-- The selected endpoint bracket lies within the original pivot span of the leaf. -/
public theorem port_within (exit : Bool) :
    (saved.port exit).bracket.interval.Refines (axisSpan (saved.port exit).axis cell.sample.box) := by
  cases saved with
  | sweep axis arc =>
    change (arc.sideBracket (arc.directedSide exit)).interval.Refines (axisSpan axis cell.sample.box)
    generalize arc.directedSide exit = upper
    cases upper
    · change arc.lower.interval.Refines (axisSpan axis cell.sample.box)
      rw [arc.lower_eq]
      exact (arc.sweep.initial _ _).refine_latest_refines depth
    · change arc.upper.interval.Refines (axisSpan axis cell.sample.box)
      rw [arc.upper_eq]
      exact (arc.sweep.initial _ _).refine_latest_refines depth
  | turn observed =>
    simp only [port]
    split
    · rw [observed.horizontal_eq]
      exact observed.turn.bracket_within .x depth
    · rw [observed.vertical_eq]
      exact observed.turn.bracket_within .y depth

/-- Every actual parameter of the original root enclosure lies in the retained contact leaf. -/
public theorem port_point_inside (exit : Bool) {parameter : Rational}
    (inside : (saved.port exit).bracket.interval.Contains parameter) :
    cell.sample.box.Contains ((saved.port exit).point parameter) :=
  fiberPoint_mem (saved.port exit).clock_inside
    ⟨(saved.port_within exit).1.trans inside.1, inside.2.trans (saved.port_within exit).2⟩

/-- The original signed pivot derivative range for this directed endpoint.

A sweep reuses its pivot range. A turn reuses the directional range of
its displayed entry or exit edge.
-/
@[expose] public def portDerivativeRange (saved : ContactPiece cell depth) (exit : Bool) : Bounds :=
  match saved with
  | .sweep _ arc => orientedRange arc.sweep.rising arc.sweep.ranges.secants
  | .turn observed =>
    let turn := observed.turn
    match (if exit then turn.exitAxis else turn.entryAxis) with
    | .x => orientedRange turn.horizontal.rising turn.horizontal.ranges.secants
    | .y => orientedRange turn.vertical.rising turn.vertical.ranges.secants

/-- The original endpoint's signed derivative interval has a strictly positive lower bound. -/
public theorem port_regular (exit : Bool) : 0 < (saved.portDerivativeRange exit).lower := by
  cases saved with
  | sweep _ arc => exact arc.sweep.regular
  | turn observed =>
    simp only [portDerivativeRange]
    generalize (if exit then observed.turn.exitAxis else observed.turn.entryAxis) = axis
    cases axis
    · exact observed.turn.horizontal.regular
    · exact observed.turn.vertical.regular

/-- An actual point of the retained leaf reads its original signed pivot derivative in the stored interval. -/
public theorem port_derivative_inside (exit : Bool) {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    (saved.portDerivativeRange exit).Contains
      (orientedValue (saved.port exit).rising (clipDerivative model (saved.port exit).axis tag)) := by
  cases saved with
  | sweep _ arc => exact orientedRange_contains _ (arc.sweep.ranges.derivative_inside inside)
  | turn observed =>
    simp only [portDerivativeRange, port]
    generalize (if exit then observed.turn.exitAxis else observed.turn.entryAxis) = axis
    cases axis
    · exact orientedRange_contains _ (observed.turn.horizontal.ranges.derivative_inside inside)
    · exact orientedRange_contains _ (observed.turn.vertical.ranges.derivative_inside inside)

/-- The original normalized port evaluator is strictly increasing on its full pivot side.

The sweep or turn's retained secant interval supplies the strict bound
at each pair of original wall parameters.
-/
public theorem port_lt (exit : Bool) {first last : Rational}
    (firstInside : (axisSpan (saved.port exit).axis cell.sample.box).Contains first)
    (lastInside : (axisSpan (saved.port exit).axis cell.sample.box).Contains last)
    (ordered : first < last) :
    fiberValue model (saved.port exit).axis (saved.port exit).rising (saved.port exit).clock first <
      fiberValue model (saved.port exit).axis (saved.port exit).rising (saved.port exit).clock last := by
  cases saved with
  | sweep _ arc =>
    exact arc.sweep.ranges.oriented_lt _ arc.sweep.regular (arc.sideClock_inside (arc.directedSide exit))
      firstInside lastInside ordered
  | turn observed =>
    simp only [port] at firstInside lastInside ⊢
    generalize (if exit then observed.turn.exitAxis else observed.turn.entryAxis) = axis at firstInside lastInside ⊢
    cases axis
    · exact observed.turn.horizontal.ranges.oriented_lt _ observed.turn.horizontal.regular
        (ContactPort.clock_inside _) firstInside lastInside ordered
    · exact observed.turn.vertical.ranges.oriented_lt _ observed.turn.vertical.regular
        (ContactPort.clock_inside _) firstInside lastInside ordered

/-- Each bracket point has the original retained strict pivot clearance. -/
public theorem port_derivative_lower (exit : Bool) {parameter : Rational}
    (inside : (saved.port exit).bracket.interval.Contains parameter) :
    (saved.portDerivativeRange exit).lower ≤
      orientedValue (saved.port exit).rising
        (clipDerivative model (saved.port exit).axis ((saved.port exit).point parameter)) :=
  (saved.port_derivative_inside exit (saved.port_point_inside exit inside)).1

end ContactPiece

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
