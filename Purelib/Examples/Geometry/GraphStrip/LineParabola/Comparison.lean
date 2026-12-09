module

public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Reading
public import Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology.Exterior
import Purelib.Examples.Geometry.GraphStrip.LineParabola.Euler.Boundary
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Comparison
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Matching the original geometry and observations from independent line–parabola brackets -/

namespace Purelib.Examples.Geometry.GraphStrip.LineParabola

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary (UpperCrossing)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (Cut OmittedArc)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Examples.Geometry.GraphStrip.LineParabola.Topology (InPhysicalFace)

variable {first last : UpperCrossing extent line parabola}
variable {left : Cut first} {right : Cut last}

namespace Topology

/-- Transport the same original reference disk at this candidate's own marker.

The marker lies in the original interior bracket of the topological
reference. The arithmetic comparison keeps its independent source cut.
-/
@[expose] public def atMarker {owner : UpperCrossing extent line parabola}
    (candidate : Cut owner) (inside : (crossing.bracket 0).interval.Contains candidate.marker) : Cut crossing :=
  ⟨0, candidate.marker, inside⟩

/-- The two original transported face families cover precisely the same physical points. -/
public theorem atMarkers_cover (left : Cut first) (right : Cut last)
    (leftInside : (crossing.bracket 0).interval.Contains left.marker)
    (rightInside : (crossing.bracket 0).interval.Contains right.marker) (point : Canonical) :
    (∃ face, InPhysicalFace (atMarker left leftInside) face point) ↔
      ∃ face, InPhysicalFace (atMarker right rightInside) face point :=
  (face_cover (atMarker left leftInside) point).symm.trans (face_cover (atMarker right rightInside) point)

/-- The actual incoming and outgoing directed edges meet at this original marker on the exact upper envelope. -/
public theorem atMarker_meeting {owner : UpperCrossing extent line parabola}
    (candidate : Cut owner) (inside : (crossing.bracket 0).interval.Contains candidate.marker) :
    let native := atMarker candidate inside
    let vertex : Canonical := ⟨candidate.marker, height candidate.marker⟩
    edge native ⟨2, 3⟩ 1 = vertex ∧ edge native ⟨3, 4⟩ 0 = vertex := by
  let native := atMarker candidate inside
  have incoming := right_top native (time := 1) (by decide +kernel)
  have outgoing := left_top native (time := 0) (by decide +kernel)
  dsimp only at incoming outgoing
  have rightMarker : 1 - 1 * (1 - native.marker) = candidate.marker := by
    change 1 - 1 * (1 - candidate.marker) = _
    ring1
  have leftMarker : (1 - 0) * native.marker = candidate.marker := by
    change (1 - 0) * candidate.marker = _
    ring1
  rw [rightMarker] at incoming
  rw [leftMarker] at outgoing
  exact ⟨incoming, outgoing⟩

/-- Both switched readings select the same original graph away from their two uncertainty intervals. -/
public theorem switched_agrees (left : Cut first) (right : Cut last) (x : Rational)
    (inside : extent.Contains x)
    (clearLeft : x < (first.bracket left.depth).interval.lower ∨ (first.bracket left.depth).interval.upper < x)
    (clearRight : x < (last.bracket right.depth).interval.lower ∨ (last.bracket right.depth).interval.upper < x) :
    UpperCrossing.switched line parabola left.marker x = UpperCrossing.switched line parabola right.marker x :=
  (first.upper_eq_switched left.depth left.inside inside clearLeft).symm.trans
    (last.upper_eq_switched right.depth right.inside inside clearRight)

end Topology

/-- The outside line clock shared by both original bracket readings. -/
private def beforeBoth (left : Cut first) (right : Cut last) : Bounds :=
  ⟨0, (left.markerSpan right).lower, (left.markerSpan_inside right).1⟩

/-- The outside parabola clock shared by both original bracket readings. -/
private def afterBoth (left : Cut first) (right : Cut last) : Bounds :=
  ⟨(left.markerSpan right).upper, 1, (left.markerSpan_inside right).2⟩

/-- Observe both actual outside arcs and three unchanged walls on the same chosen subdivision depth. -/
public def fixedSmooth (left : Cut first) (right : Cut last) (depth : Nat) : Rational :=
  Euler.bottomWall depth + Euler.rightWall depth +
    Clock.taggedReading (Clock.dyadic (afterBoth left right) depth) (geodesic parabola) +
    Clock.taggedReading (Clock.dyadic (beforeBoth left right) depth) (geodesic line) + Euler.leftWall depth

namespace BracketComparison

set_option genInjectivity false in
/-- Retained shared exterior smooth reading and central line and parabola bridge readings. -/
public structure Smooth (left : Cut first) (right : Cut last) where
  /-- Both unchanged original arcs and walls are read once on this subdivision depth. -/
  depth : Nat
  /-- The outside original smooth contribution shared by both actual switched exteriors. -/
  common : Rational
  /-- The shared reading retains the original outside clocks and three walls. -/
  common_eq : common = fixedSmooth left right depth
  /-- The original line contribution in the interval between the two markers. -/
  lineBridge : OmittedArc (left.markerSpan right) (geodesic line)
  /-- The line reading uses the full interval between the original marker positions. -/
  lineSpan_eq : lineBridge.span = left.markerSpan right
  /-- The original parabolic contribution in the interval between the two markers. -/
  parabolaBridge : OmittedArc (left.markerSpan right) (geodesic parabola)
  /-- The parabola uses the same full interval between the original marker positions. -/
  parabolaSpan_eq : parabolaBridge.span = left.markerSpan right

set_option genInjectivity false in
/-- Retained moving corner readings of both original switched exteriors on a shared angle clock. -/
public structure Corners (left : Cut first) (right : Cut last) where
  /-- The actual common corner clock for both original affine connectors. -/
  grid : Quadrature
  /-- The actual moving corner in the first original switched exterior. -/
  firstValue : Rational
  /-- The first corner reads the actual original directed rays. -/
  firstValue_eq : firstValue = readCorner left grid
  /-- The actual moving corner in the second original switched exterior. -/
  lastValue : Rational
  /-- The second corner reads the actual original directed rays. -/
  lastValue_eq : lastValue = readCorner right grid

end BracketComparison

set_option genInjectivity false in
/-- The actual signed readings of two original bracket masks and their matched original boundary clocks.

The common physical mesh and original line and parabola retain separate
terms before computing any comparison. The central arc readings cover
the exact marker span. Each exterior uses its own moving corner on the
same retained angle clock.
-/
public structure BracketComparison (left : Cut first) (right : Cut last) {extra : Rational} (positive : 0 < extra) where
  /-- Both independently masked physical curvature observations on one common retained mesh. -/
  area : Cut.AreaComparison left right ordinateModulus Box.unit (ceiling := 1) positive density
  /-- Shared exterior smooth reading and central line and parabola bridge readings. -/
  smooth : BracketComparison.Smooth left right
  /-- Both moving corner readings on the retained angle clock. -/
  corners : BracketComparison.Corners left right

namespace BracketComparison

variable {extra : Rational} {positive : 0 < extra}

/-- Both unchanged original arcs and walls are read once on this subdivision depth. -/
public abbrev depth (saved : BracketComparison left right positive) : Nat :=
  saved.smooth.depth

/-- The outside original smooth contribution shared by both actual switched exteriors. -/
public abbrev commonSmooth (saved : BracketComparison left right positive) : Rational :=
  saved.smooth.common

/-- The shared reading retains the original outside clocks and three walls. -/
public theorem commonSmooth_eq (saved : BracketComparison left right positive) :
    saved.commonSmooth = fixedSmooth left right saved.depth :=
  saved.smooth.common_eq

/-- The original line contribution in the interval between the two markers. -/
public abbrev lineBridge (saved : BracketComparison left right positive) :
    OmittedArc (left.markerSpan right) (geodesic line) :=
  saved.smooth.lineBridge

/-- The line reading uses the full interval between the original marker positions. -/
public theorem lineSpan_eq (saved : BracketComparison left right positive) :
    saved.lineBridge.span = left.markerSpan right :=
  saved.smooth.lineSpan_eq

/-- The original parabolic contribution in the interval between the two markers. -/
public abbrev parabolaBridge (saved : BracketComparison left right positive) :
    OmittedArc (left.markerSpan right) (geodesic parabola) :=
  saved.smooth.parabolaBridge

/-- The parabola uses the same full interval between the original marker positions. -/
public theorem parabolaSpan_eq (saved : BracketComparison left right positive) :
    saved.parabolaBridge.span = left.markerSpan right :=
  saved.smooth.parabolaSpan_eq

/-- The actual common corner clock for both original affine connectors. -/
public abbrev grid (saved : BracketComparison left right positive) : Quadrature :=
  saved.corners.grid

/-- The actual moving corner in the first original switched exterior. -/
public abbrev leftCorner (saved : BracketComparison left right positive) : Rational :=
  saved.corners.firstValue

/-- The first corner reads the actual original directed rays. -/
public theorem leftCorner_eq (saved : BracketComparison left right positive) :
    saved.leftCorner = readCorner left saved.grid :=
  saved.corners.firstValue_eq

/-- The actual moving corner in the second original switched exterior. -/
public abbrev rightCorner (saved : BracketComparison left right positive) : Rational :=
  saved.corners.lastValue

/-- The second corner reads the actual original directed rays. -/
public theorem rightCorner_eq (saved : BracketComparison left right positive) :
    saved.rightCorner = readCorner right saved.grid :=
  saved.corners.lastValue_eq

/-- Construct the two independent original observations with a single physical mesh and split boundary clocks. -/
@[noinline] public def observe (left : Cut first) (right : Cut last) (depth : Nat) (grid : Quadrature)
    {extra : Rational} (positive : 0 < extra) : BracketComparison left right positive :=
  let span := left.markerSpan right
  let inside : span.Refines span := ⟨Basic.le_refl _, Basic.le_refl _⟩
  let area := left.compareArea right ordinateModulus Box.unit (fun point inBox => ⟨inBox.1, inBox.2.1⟩)
    positive (by decide +kernel) density density_bounded
  let firstArc := OmittedArc.read (geodesic line) span inside depth
  let lastArc := OmittedArc.read (geodesic parabola) span inside depth
  ⟨area, ⟨depth, fixedSmooth left right depth, rfl, firstArc, OmittedArc.read_span _ _ _ _,
    lastArc, OmittedArc.read_span _ _ _ _⟩, ⟨grid, readCorner left grid, rfl, readCorner right grid, rfl⟩⟩

/-- The smooth reading follows the first original switch and the shared exterior clocks. -/
public def leftSmooth (saved : BracketComparison left right positive) : Rational :=
  saved.commonSmooth + if left.marker ≤ right.marker then saved.parabolaBridge.total else saved.lineBridge.total

/-- The smooth reading follows the second original switch and the shared exterior clocks. -/
public def rightSmooth (saved : BracketComparison left right positive) : Rational :=
  saved.commonSmooth + if left.marker ≤ right.marker then saved.lineBridge.total else saved.parabolaBridge.total

/-- The two independent bracket widths control the possible discrepancy of their retained markers. -/
@[expose] public def bracketWidth (left : Cut first) (right : Cut last) : Rational :=
  (first.bracket left.depth).interval.width + (last.bracket right.depth).interval.width

/-- The matched exterior clocks reduce the smooth discrepancy to the original central line and parabola. -/
public theorem smooth_sub_le (saved : BracketComparison left right positive) :
    Fraction.abs (saved.leftSmooth - saved.rightSmooth) ≤ 3 * bracketWidth left right := by
  let span := left.markerSpan right
  have within {x : Rational} (inside : span.Contains x) : extent.Contains x :=
    let relation := left.markerSpan_inside right
    ⟨relation.1.trans inside.1, inside.2.trans relation.2⟩
  have paid := OmittedArc.pair_total_le saved.lineBridge saved.parabolaBridge
    (by decide +kernel : (0 : Rational) ≤ 1) (by decide +kernel : (0 : Rational) ≤ 2)
    (fun x inside => geodesic_line_bounds x (within inside))
    (fun x inside => geodesic_parabola_bounds x (within inside))
  have plus : 1 + 2 = (3 : Rational) := by decide +kernel
  rw [plus, left.markerSpan_width right] at paid
  refine LE.le.trans (b := Fraction.abs saved.lineBridge.total + Fraction.abs saved.parabolaBridge.total)
    ?_ (paid.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct (left.markers_sub_le right) (by decide +kernel)))
  have bound : Fraction.abs (saved.lineBridge.total - saved.parabolaBridge.total) ≤
      Fraction.abs saved.lineBridge.total + Fraction.abs saved.parabolaBridge.total := by
    change Fraction.abs (saved.lineBridge.total + -saved.parabolaBridge.total) ≤ _
    exact (abs_add_le_direct _ _).trans_eq (congrArg (_ + ·) (abs_neg_direct _))
  unfold leftSmooth rightSmooth
  by_cases ordered : left.marker ≤ right.marker
  · rw [ite_eq_left ordered, ite_eq_left ordered,
      show saved.commonSmooth + saved.parabolaBridge.total - (saved.commonSmooth + saved.lineBridge.total) =
        saved.parabolaBridge.total - saved.lineBridge.total by ring1, abs_sub_comm_direct]
    exact bound
  · rw [ite_eq_right ordered, ite_eq_right ordered,
      show saved.commonSmooth + saved.lineBridge.total - (saved.commonSmooth + saved.parabolaBridge.total) =
        saved.lineBridge.total - saved.parabolaBridge.total by ring1]
    exact bound

/-- The original signed moving corners on the matched clock are paid by their original bracket widths. -/
public theorem corner_sub_le (saved : BracketComparison left right positive) :
    Fraction.abs (saved.leftCorner - saved.rightCorner) ≤ 6 * bracketWidth left right := by
  have root := left.cornerReading_sub_le_of_distance right saved.grid slopeModulus (left.markers_sub_le right)
  rw [← readCorner_eq, ← readCorner_eq, slopeModulus_ceiling, slopeModulus_rate] at root
  rw [saved.leftCorner_eq, saved.rightCorner_eq]
  change _ ≤ 6 * bracketWidth left right
  exact root.trans_eq (by
    have factor : 2 + 4 * (1 : Rational) ^ 2 = 6 := by decide +kernel
    rw [factor, Fraction.Field.one_mul]
    rfl)

/-- The original common physical cover and matched smooth and corner clocks supply one exact comparison allowance. -/
@[expose] public def allowance (saved : BracketComparison left right positive) : Rational :=
  saved.area.allowance + 9 * bracketWidth left right

/-- Both original widths and the physical cover budget bound the constructed comparison allowance. -/
public theorem observe_allowance_le (left : Cut first) (right : Cut last) (depth : Nat) (grid : Quadrature)
    {extra : Rational} (positive : 0 < extra) :
    let a := (first.bracket left.depth).interval.width
    let b := (last.bracket right.depth).interval.width
    (observe left right depth grid positive).allowance ≤ 2 * (3 * a ^ 2 + 3 * b ^ 2 + extra) + 9 * (a + b) := by
  let a := (first.bracket left.depth).interval.width
  let b := (last.bracket right.depth).interval.width
  have original := left.compareArea_allowance right ordinateModulus Box.unit (fun _ inBox => ⟨inBox.1, inBox.2.1⟩)
    positive (by decide +kernel : (0 : Rational) ≤ 1) density density_bounded
  have ceiling : signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (1 : Rational) = 2 := by decide +kernel
  let actual := left.compareArea right ordinateModulus Box.unit (fun _ inBox => ⟨inBox.1, inBox.2.1⟩)
    positive (by decide +kernel : (0 : Rational) ≤ 1) density density_bounded
  change actual.allowance ≤
    (3 * ordinateModulus.ceiling * a ^ 2 + 3 * ordinateModulus.ceiling * b ^ 2 + extra) *
      signedMaskCeiling (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (1 : Rational) at original
  have normalized : actual.allowance ≤ 2 * (3 * a ^ 2 + 3 * b ^ 2 + extra) :=
    original.trans_eq (by rw [ordinateModulus_ceiling, ceiling]; ring1)
  change actual.allowance + 9 * (a + b) ≤ _
  exact Arithmetic.add_le_add_right_direct normalized _

/-- The actual original physical curvature, exterior smooth, and crossing-turn discrepancies fit the allowance. -/
public theorem components_le (saved : BracketComparison left right positive) :
    Fraction.abs (saved.area.first.total - saved.area.last.total) +
      Fraction.abs (saved.leftSmooth - saved.rightSmooth) + Fraction.abs (saved.leftCorner - saved.rightCorner) ≤
      saved.allowance := by
  have area : Fraction.abs (saved.area.first.total - saved.area.last.total) ≤ saved.area.allowance :=
    Basic.max_le saved.area.upper_bound ((Arithmetic.neg_le_neg_direct saved.area.lower_bound).trans_eq (by ring1))
  exact (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct area saved.smooth_sub_le)
    saved.corner_sub_le).trans_eq (by unfold allowance; ring1)

/-- The combined allowance is nonnegative, as it bounds the actual sum of three absolute errors. -/
public theorem allowance_nonnegative (saved : BracketComparison left right positive) :
    0 ≤ saved.allowance := by
  refine LE.le.trans ?_ saved.components_le
  exact (show (0 : Rational) = 0 + 0 + 0 by decide +kernel).trans_le
    (Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct _)
      (Arithmetic.abs_nonneg_direct _)) (Arithmetic.abs_nonneg_direct _))

/-- The three actual signed differences meet the positive squared request once their retained allowance pays. -/
public theorem paid (saved : BracketComparison left right positive) (request : Request)
    (within : saved.allowance ^ 2 < request.targetSq) :
    ((saved.area.first.total + saved.leftSmooth + saved.leftCorner) -
      (saved.area.last.total + saved.rightSmooth + saved.rightCorner)) ^ 2 < request.targetSq := by
  let a := saved.area.first.total - saved.area.last.total
  let b := saved.leftSmooth - saved.rightSmooth
  let c := saved.leftCorner - saved.rightCorner
  have paid := ((abs_add_le_direct (a + b) c).trans (Arithmetic.add_le_add_direct
    (abs_add_le_direct a b) (Basic.le_refl _))).trans saved.components_le
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) paid 2
  rw [abs_sq_direct] at squared
  exact (show _ = (a + b + c) ^ 2 by dsimp only [a, b, c]; ring1).trans_lt (squared.trans_lt within)

set_option genInjectivity false in
/-- A bounded bracket comparison keeps both original observations in either finite outcome. -/
public inductive Outcome (left : Cut first) (right : Cut last) {extra : Rational}
    (positive : 0 < extra) (request : Request) where
  /-- The retained quantitative allowance pays the original squared request. -/
  | paid (saved : BracketComparison left right positive) (within : saved.allowance ^ 2 < request.targetSq)
  /-- The same retained allowance exceeds the available squared accuracy. -/
  | inconclusive (saved : BracketComparison left right positive) (remaining : request.targetSq ≤ saved.allowance ^ 2)

/-- Check one finite observation without rerunning either original mask or its boundary clocks. -/
public def check (saved : BracketComparison left right positive) (request : Request) :
    Outcome left right positive request :=
  if within : saved.allowance ^ 2 < request.targetSq then .paid saved within
  else .inconclusive saved (Arithmetic.le_of_not_gt_direct within)

end BracketComparison

end Purelib.Examples.Geometry.GraphStrip.LineParabola
