module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillConnector
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature
-- The area identity reads the actual terminal chart coordinates and stellar determinant.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillChart
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillWindow
import Purelib.Geometry.Triangles.BoxRefinement.LineCuts
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Mask
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The original kept turn and signed discarded truncation in the exit ribbon -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (Bracket lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Rational (Box)
open Box.Content (boxContent)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles (LiesOnTriangle)
open Purelib.Geometry.Triangles.BoxRefinement (box_triangleClosed)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {source} {cell : ClipCell model source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth)

set_option genInjectivity false in
/-- The exact last central root knot of the original certain clock. -/
public structure TerminalCut (rootDepth : Nat) where
  /-- The source equation at the last certain clock, before its terminal interval. -/
  anchor : Bracket (value piece piece.exitClock.lower) 0
  /-- The retained bracket lies in the original contact pivot interval. -/
  within : anchor.interval.Refines (pivotSpan piece)
  /-- The bracket comes from the exact original finite check at the stated depth. -/
  anchor_eq : checkFiber piece piece.exitClock.lower rootDepth = .bracketed anchor within

/-- Read the existing window's last root check when it meets the original certain endpoint. -/
public def FilledWindow.terminalCut {window : Bounds} {rootDepth : Nat} (saved : FilledWindow piece window rootDepth)
    (atEnd : window.upper = piece.exitClock.lower) : TerminalCut piece rootDepth := by
  let anchor := atEnd ▸ saved.last
  have placed : anchor.interval.Refines (pivotSpan piece) := by
    exact (show ∀ {first last : Rational} (same : first = last) (root : Bracket (value piece first) 0),
        root.interval.Refines (pivotSpan piece) → (same ▸ root).interval.Refines (pivotSpan piece) from
      fun same root original => by cases same; exact original) atEnd saved.last saved.lastWithin
  have original : checkFiber piece piece.exitClock.lower rootDepth = .bracketed anchor placed := by
    have readKnot {first last : Rational} (same : first = last) (root : Bracket (value piece first) 0)
        (sourceInside : root.interval.Refines (pivotSpan piece))
        (targetInside : (same ▸ root).interval.Refines (pivotSpan piece))
        (actual : checkFiber piece first rootDepth = .bracketed root sourceInside) :
        checkFiber piece last rootDepth = .bracketed (same ▸ root) targetInside := by
      cases same
      exact actual
    exact readKnot atEnd saved.last saved.lastWithin placed saved.last_eq
  exact ⟨anchor, placed, original⟩

/-- Reindexing the final window's exact knot preserves its original rational bracket interval. -/
public theorem FilledWindow.terminalCut_interval {window : Bounds} {rootDepth : Nat}
    (saved : FilledWindow piece window rootDepth) (atEnd : window.upper = piece.exitClock.lower) :
    (saved.terminalCut piece atEnd).anchor.interval = saved.last.interval := by
  have interval_eq {first last : Rational} (same : first = last) (root : Bracket (value piece first) 0) :
      (same ▸ root).interval = root.interval := by
    cases same
    rfl
  exact interval_eq atEnd saved.last

namespace TerminalCut

variable {piece} {rootDepth : Nat} (cut : TerminalCut piece rootDepth)

/-- The actual chord endpoint in the certain chart, before the unresolved meet. -/
@[expose] public def start : Canonical :=
  point piece piece.exitClock.lower (Interval.Bisection.midpoint cut.anchor.interval)

/-- The original kept pivot face in the coordinates of the certain chart. -/
@[expose] public def keptPivot : Rational :=
  faceCoordinate (piece.port false).axis cell.sample.box (!(piece.port false).rising)

/-- The far corner of the final kept pivot cut. -/
@[expose] public def corner (_cut : TerminalCut piece rootDepth) : Canonical :=
  point piece piece.exitClock.lower (keptPivot (piece := piece))

/-- The original finite representative on the outgoing leaf face. -/
@[expose] public def finish (_cut : TerminalCut piece rootDepth) : Canonical := (piece.port true).tag

/-- All three actual terminal vertices lie in the retained original ribbon. -/
public theorem vertices_inside :
    let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
    ribbon.Contains cut.start ∧ ribbon.Contains cut.finish ∧ ribbon.Contains cut.corner := by
  dsimp only
  have clock : piece.exitClock.Contains piece.exitClock.lower := ⟨le_rfl, piece.exitClock.valid⟩
  have wall : (pivotSpan piece).Contains (keptPivot (piece := piece)) := by
    unfold keptPivot faceCoordinate pivotSpan
    cases (piece.port false).rising
    · exact ⟨(axisSpan (piece.port false).axis cell.sample.box).valid, le_rfl⟩
    · exact ⟨le_rfl, (axisSpan (piece.port false).axis cell.sample.box).valid⟩
  exact ⟨tubeBox_contains piece clock
      ⟨cut.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.within.2⟩,
    exitPort_in_ribbon piece (piece.port true).midpoint_inside, tubeBox_contains piece clock wall⟩

end TerminalCut

/-- Transport an original Cartesian point into the existing positively oriented triangle interface. -/
@[expose] public def position (tag : Canonical) : Point Rational := ⟨tag.re, tag.im⟩

/-- The physical signed double area in the order chord, far wall and returning central cut. -/
@[expose] public def terminalDet {piece : ContactPiece cell contactDepth} {rootDepth : Nat}
    (cut : TerminalCut piece rootDepth) : Rational :=
  Determinant.positionDeterminant (Vector.displacement (position cut.start) (position cut.finish))
    (Vector.displacement (position cut.start) (position cut.corner))

/-- The directed physical triangle uses the original signed clock gap times the signed kept cut length. -/
private theorem clock_det (first last root kept : Rational) :
    Determinant.positionDeterminant (Vector.displacement (position (point piece first root))
      (position (point piece last kept))) (Vector.displacement (position (point piece first root))
      (position (point piece first kept))) =
      (last - first) * (signedPivot piece kept - signedPivot piece root) := by
  unfold position Determinant.positionDeterminant Vector.displacement point coordinate signedPivot
    ContactPiece.forwardClock
  dsimp only
  generalize (piece.port false).axis = axis
  generalize (piece.port false).rising = rising
  cases axis <;> cases rising <;>
    simp only [-eq_self, fiberPoint, Axis.replace, Bool.not, orientedValue,
      ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- The outgoing point reads its actual transverse face in the original entry pivot. -/
private theorem pivot_face (entry : Axis) (port : ContactPort model cell.sample.box)
    (adjacent : port.axis = entry.other) (parameter : Rational) :
    entry.read (port.point parameter) = faceCoordinate entry cell.sample.box port.upper := by
  unfold ContactPort.point ContactPort.clock
  rw [adjacent]
  cases entry <;> rfl

/-- The positive signed kept cut length lies within the full original pivot width. -/
private theorem keptGap_le {rootDepth : Nat} (cut : TerminalCut piece rootDepth) :
    let delta := signedPivot piece (TerminalCut.keptPivot (piece := piece)) -
      signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)
    0 ≤ delta ∧ delta ≤ (pivotSpan piece).width := by
  let root := Interval.Bisection.midpoint cut.anchor.interval
  have placed : (pivotSpan piece).Contains root :=
    ⟨cut.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.within.2⟩
  unfold TerminalCut.keptPivot signedPivot
  change _ ≤ orientedValue (!(piece.port false).rising)
      (faceCoordinate (piece.port false).axis cell.sample.box (!(piece.port false).rising)) -
    orientedValue (!(piece.port false).rising) root ∧ _ at ⊢
  cases h : (piece.port false).rising
  · change 0 ≤ (pivotSpan piece).upper - root ∧ (pivotSpan piece).upper - root ≤ (pivotSpan piece).width
    exact ⟨Arithmetic.sub_nonneg_direct placed.2,
      Arithmetic.sub_le_sub_left_direct placed.1 (pivotSpan piece).upper⟩
  · have pos := Arithmetic.sub_nonneg_direct placed.1
    have le := Arithmetic.sub_le_sub_right_direct placed.2 (pivotSpan piece).lower
    change 0 ≤ (-(pivotSpan piece).lower) - (-root) ∧
      (-(pivotSpan piece).lower) - (-root) ≤ (pivotSpan piece).width
    rw [show -(pivotSpan piece).lower - (-root) = root - (pivotSpan piece).lower by ring1]
    exact ⟨pos, le⟩

/-- A transverse port reads the original pivot wall at its retained physical marker. -/
public theorem TerminalCut.finish_on_pivotWall {rootDepth : Nat} (cut : TerminalCut piece rootDepth)
    (axis : (piece.port true).axis = (piece.port false).axis.other) :
    point piece (timeAt piece cut.finish) (faceCoordinate (piece.port false).axis cell.sample.box
      (piece.port true).upper) = cut.finish := by
  have onWall : pivotAt piece cut.finish =
      faceCoordinate (piece.port false).axis cell.sample.box (piece.port true).upper := by
    unfold pivotAt TerminalCut.finish ContactPort.tag
    rw [pivot_face (piece.port false).axis (piece.port true) axis]
  rw [← onWall]
  exact point_readback piece cut.finish

/-- The outgoing kept-face tag is exactly the physical clock point on that original wall. -/
private theorem finish_on_kept_wall {rootDepth : Nat} (cut : TerminalCut piece rootDepth)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (kept : (piece.port true).upper = !(piece.port false).rising) :
    point piece (timeAt piece cut.finish) (TerminalCut.keptPivot (piece := piece)) = cut.finish := by
  have physical := cut.finish_on_pivotWall piece axis
  rw [kept] at physical
  exact physical

/-- The exact signed area factor of an outgoing kept-face turn has its two original rectangle gaps. -/
private theorem terminalDet_eq {rootDepth : Nat} (cut : TerminalCut piece rootDepth)
    (axis : (piece.port true).axis = (piece.port false).axis.other)
    (kept : (piece.port true).upper = !(piece.port false).rising) :
    terminalDet cut = (timeAt piece cut.finish - piece.exitClock.lower) *
      (signedPivot piece (TerminalCut.keptPivot (piece := piece)) -
        signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)) := by
  unfold terminalDet
  conv_lhs => rw [← finish_on_kept_wall piece cut axis kept]
  exact clock_det piece piece.exitClock.lower (timeAt piece cut.finish) _ _

set_option genInjectivity false in
/-- The actual terminal region when the outgoing face is the original kept longitudinal face. -/
public structure ExitTriangle {rootDepth : Nat} (cut : TerminalCut piece rootDepth) where
  /-- The outgoing original face is perpendicular to the entering face. -/
  transverse : (piece.port true).axis = (piece.port false).axis.other
  /-- The outgoing face is the same kept longitudinal side of the chart. -/
  kept : (piece.port true).upper = !(piece.port false).rising
  /-- The rational chord, wall and cut form a strictly positive triangle. -/
  positive : 0 < terminalDet cut

namespace ExitTriangle

variable {piece} {rootDepth : Nat} {cut : TerminalCut piece rootDepth} (saved : ExitTriangle piece cut)

/-- The existing physical triangle owner has the exact original terminal vertices in positive boundary order. -/
@[expose] public def triangle : Triangle :=
  ⟨position cut.start, position cut.finish, position cut.corner, saved.positive⟩

/-- All of the original triangle's barycentric points remain in the retained uncertain terminal ribbon. -/
public theorem contains {tag : Point Rational} (inside : saved.triangle.Contains tag) :
    (tubeBox piece piece.exitClock (pivotSpan piece)).Contains ⟨tag.x, tag.y⟩ := by
  exact box_triangleClosed _ saved.triangle.first saved.triangle.second saved.triangle.third tag
    cut.vertices_inside.1 cut.vertices_inside.2.1 cut.vertices_inside.2.2 inside

include saved in
/-- The finite outgoing tag has the exact original kept pivot coordinate. -/
public theorem finish_on_wall : point piece (timeAt piece cut.finish) (TerminalCut.keptPivot (piece := piece)) =
    cut.finish :=
  finish_on_kept_wall piece cut saved.transverse saved.kept

/-- Its oriented area factor is the original clock advance times the original final kept cut length. -/
public theorem doubleArea_eq :
    saved.triangle.doubleArea = (timeAt piece cut.finish - piece.exitClock.lower) *
      (signedPivot piece (TerminalCut.keptPivot (piece := piece)) -
        signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)) :=
  terminalDet_eq piece cut saved.transverse saved.kept

/-- The original exit ribbon pays twice the triangle's positive signed area. -/
public theorem doubleArea_le :
    saved.triangle.doubleArea ≤ boxContent (tubeBox piece piece.exitClock (pivotSpan piece)) := by
  have time : piece.exitClock.Contains (timeAt piece cut.finish) :=
    exitPort_time piece (piece.port true).midpoint_inside
  have gap := Arithmetic.sub_nonneg_direct time.1
  have wall := keptGap_le piece cut
  rw [doubleArea_eq, exitRibbon_content]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.sub_le_sub_right_direct time.2 piece.exitClock.lower) wall.1).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct wall.2 piece.exitClock.width_nonneg)

/-- Read the actual original signed area source at the existing triangle's weighted original physical tags. -/
@[expose] public def areaReading (depth : Nat) (density : Canonical → Rational) : Rational :=
  saved.triangle.quadrature depth (fun tag _ => density ⟨tag.x, tag.y⟩)

/-- A bound for the original signed source on the terminal ribbon pays its full retained triangular contribution. -/
public theorem areaReading_abs_le (depth : Nat) (density : Canonical → Rational) {ceiling : Rational}
    (nonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, (tubeBox piece piece.exitClock (pivotSpan piece)).Contains tag →
      Fraction.abs (density tag) ≤ ceiling) :
    Fraction.abs (saved.areaReading depth density) ≤
      boxContent (tubeBox piece piece.exitClock (pivotSpan piece)) * ceiling * (1 / 2) := by
  have paid := saved.triangle.quadrature_sub_constant_le depth (fun tag _ => density ⟨tag.x, tag.y⟩)
    (constant := 0) (radius := ceiling) (fun tag inside => by
      rw [show density ⟨tag.x, tag.y⟩ - 0 = density ⟨tag.x, tag.y⟩ by ring1]
      exact bounded ⟨tag.x, tag.y⟩ (saved.contains inside))
  let actual := saved.areaReading depth density
  change Fraction.abs (actual - saved.triangle.doubleArea * 0 * (1 / 2)) ≤ _ at paid
  rw [show saved.triangle.doubleArea * 0 * (1 / 2) = 0 by ring1, show actual - 0 = actual by ring1] at paid
  exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct saved.doubleArea_le nonnegative) (by decide +kernel))

end ExitTriangle

namespace TerminalCut

variable {rootDepth : Nat} (cut : TerminalCut piece rootDepth)

/-- The other original pivot wall, opposite the certain chart's kept wall. -/
@[expose] public def discardedPivot : Rational :=
  faceCoordinate (piece.port false).axis cell.sample.box (piece.port false).rising

/-- The discarded corner at the original terminal bracket's certain endpoint. -/
@[expose] public def discardedCorner (_cut : TerminalCut piece rootDepth) : Canonical :=
  point piece piece.exitClock.lower (discardedPivot piece)

/-- The original discarded wall reads the exiting marker when the transverse port is on that wall. -/
public theorem finish_on_discardedWall (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) :
    point piece (timeAt piece cut.finish) (discardedPivot piece) = cut.finish := by
  have side : (piece.port true).upper = (piece.port false).rising := by
    cases entry : (piece.port false).rising <;> cases exit : (piece.port true).upper
    · rfl
    · exact (outside (by rw [entry, exit]; rfl)).elim
    · exact (outside (by rw [entry, exit]; rfl)).elim
    · rfl
  have physical := cut.finish_on_pivotWall piece axis
  rw [side] at physical
  exact physical

/-- The determinant of the removed region in the directed order root, original exit, discarded corner. -/
public def truncationDet : Rational :=
  Determinant.positionDeterminant (Vector.displacement (position cut.start) (position cut.finish))
    (Vector.displacement (position cut.start) (position (cut.discardedCorner piece)))

/-- The discarded turn keeps its original two signed clock and pivot gaps. -/
public theorem truncationDet_eq (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) :
    cut.truncationDet piece = (timeAt piece cut.finish - piece.exitClock.lower) *
      (signedPivot piece (discardedPivot piece) -
        signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)) := by
  unfold truncationDet
  conv_lhs => rw [← cut.finish_on_discardedWall piece axis outside]
  exact clock_det piece piece.exitClock.lower (timeAt piece cut.finish) _ _

/-- The oriented distance from the discarded wall to the original bracket midpoint is a pivot sublength. -/
private theorem discardedGap_le :
    let delta := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval) -
      signedPivot piece (discardedPivot piece)
    0 ≤ delta ∧ delta ≤ (pivotSpan piece).width := by
  let root := Interval.Bisection.midpoint cut.anchor.interval
  have placed : (pivotSpan piece).Contains root :=
    ⟨cut.within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans cut.within.2⟩
  unfold discardedPivot signedPivot
  cases h : (piece.port false).rising
  · change 0 ≤ root - (pivotSpan piece).lower ∧ root - (pivotSpan piece).lower ≤ (pivotSpan piece).width
    exact ⟨Arithmetic.sub_nonneg_direct placed.1, Arithmetic.sub_le_sub_right_direct placed.2 _⟩
  · change 0 ≤ -root - (-(pivotSpan piece).upper) ∧
      -root - (-(pivotSpan piece).upper) ≤ (pivotSpan piece).width
    rw [show -root - (-(pivotSpan piece).upper) = (pivotSpan piece).upper - root by ring1]
    exact ⟨Arithmetic.sub_nonneg_direct placed.2, Arithmetic.sub_le_sub_left_direct placed.1 _⟩

/-- The negative determinant is paid by the original rectangular terminal ribbon. -/
public theorem truncationDet_neg_le (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) :
    0 ≤ -cut.truncationDet piece ∧
      -cut.truncationDet piece ≤ boxContent (tubeBox piece piece.exitClock (pivotSpan piece)) := by
  let used := timeAt piece cut.finish - piece.exitClock.lower
  let delta := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval) -
    signedPivot piece (discardedPivot piece)
  have time := exitPort_time piece (piece.port true).midpoint_inside
  have clock : 0 ≤ used ∧ used ≤ piece.exitClock.width :=
    ⟨Arithmetic.sub_nonneg_direct time.1, Arithmetic.sub_le_sub_right_direct time.2 _⟩
  have wall : 0 ≤ delta ∧ delta ≤ (pivotSpan piece).width := cut.discardedGap_le piece
  rw [cut.truncationDet_eq piece axis outside, exitRibbon_content]
  rw [show -((timeAt piece cut.finish - piece.exitClock.lower) *
      (signedPivot piece (discardedPivot piece) -
        signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval))) =
      used * delta by dsimp only [used, delta]; ring1]
  exact ⟨Arithmetic.mul_nonneg_direct clock.1 wall.1,
    (Arithmetic.mul_le_mul_of_nonneg_right_direct clock.2 wall.1).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct wall.2 piece.exitClock.width_nonneg)⟩

/-- The orientation test for a discarded-face exit always returns a nonpositive determinant. -/
public theorem truncationDet_nonpos (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) : cut.truncationDet piece ≤ 0 := by
  have signed := Arithmetic.neg_le_neg_direct (cut.truncationDet_neg_le piece axis outside).1
  rwa [neg_neg, neg_zero] at signed

/-- The original discarded corner belongs to the same terminal ribbon as the chord's endpoints. -/
public theorem discardedCorner_inside :
    (tubeBox piece piece.exitClock (pivotSpan piece)).Contains (cut.discardedCorner piece) := by
  apply tubeBox_contains piece ⟨le_rfl, piece.exitClock.valid⟩
  unfold discardedPivot
  cases (piece.port false).rising
  · exact ⟨le_rfl, (pivotSpan piece).valid⟩
  · exact ⟨(pivotSpan piece).valid, le_rfl⟩

/-- Reverse the removed triangle's two final vertices for the positive quadrature support. -/
public def truncationSupport (negative : cut.truncationDet piece < 0) : Triangle := by
  refine ⟨position cut.start, position (cut.discardedCorner piece), position cut.finish, ?_⟩
  have positive := Arithmetic.neg_lt_neg_direct negative
  rw [neg_zero] at positive
  refine positive.trans_eq ?_
  unfold truncationDet Determinant.positionDeterminant
  ring1

/-- The quadrature support preserves the three literal original terminal vertices in its positive order. -/
public theorem truncationSupport_vertices (negative : cut.truncationDet piece < 0) :
    let triangle := cut.truncationSupport piece negative
    triangle.first = ⟨cut.start.re, cut.start.im⟩ ∧
      triangle.second = ⟨(cut.discardedCorner piece).re, (cut.discardedCorner piece).im⟩ ∧
      triangle.third = ⟨cut.finish.re, cut.finish.im⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- The positive quadrature support's determinant is the negative removed determinant. -/
private theorem truncationSupport_doubleArea (negative : cut.truncationDet piece < 0) :
    (cut.truncationSupport piece negative).doubleArea = -cut.truncationDet piece := by
  change Determinant.positionDeterminant
    (Vector.displacement (position cut.start) (position (cut.discardedCorner piece)))
    (Vector.displacement (position cut.start) (position cut.finish)) = _
  unfold truncationDet Determinant.positionDeterminant
  ring1

/-- The actual negative correction is supported inside the whole original exit ribbon. -/
public theorem truncationSupport_inside (negative : cut.truncationDet piece < 0) {tag : Point Rational}
    (inside : (cut.truncationSupport piece negative).Contains tag) :
    (tubeBox piece piece.exitClock (pivotSpan piece)).Contains ⟨tag.x, tag.y⟩ :=
  box_triangleClosed _ (position cut.start) (position (cut.discardedCorner piece)) (position cut.finish) tag
    cut.vertices_inside.1 (cut.discardedCorner_inside piece) cut.vertices_inside.2.1 inside

/-- The original nondegenerate removed cap spans a positive clock gap and a positive signed pivot gap. -/
public theorem truncationGaps_pos (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) (negative : cut.truncationDet piece < 0) :
    0 < timeAt piece cut.finish - piece.exitClock.lower ∧
      0 < signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval) -
        signedPivot piece (discardedPivot piece) := by
  have time := exitPort_time piece (piece.port true).midpoint_inside
  have clock := Arithmetic.sub_nonneg_direct time.1
  have pivot := (cut.discardedGap_le piece).1
  rw [cut.truncationDet_eq piece axis outside] at negative
  refine ⟨lt_of_le_of_ne clock (fun zero => ?_), lt_of_le_of_ne pivot (fun zero => ?_)⟩
  · rw [← zero, zero_mul] at negative
    exact negative.false
  · have equal : signedPivot piece (discardedPivot piece) -
        signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval) = 0 := by
      rw [show _ - _ = -(signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval) -
        signedPivot piece (discardedPivot piece)) by ring1, ← zero, neg_zero]
    rw [equal, mul_zero] at negative
    exact negative.false

/-- The exact chart clock and signed pivot preserve weighted sums of physical points. -/
private theorem weightedChart (a b c : Rational) (p q r : Canonical) :
    let mixed := Affine.affineCombinationThree a (position p) b (position q) c (position r)
    let tag : Canonical := ⟨mixed.x, mixed.y⟩
    timeAt piece tag = a * timeAt piece p + b * timeAt piece q + c * timeAt piece r ∧
      signedPivot piece (pivotAt piece tag) =
        a * signedPivot piece (pivotAt piece p) + b * signedPivot piece (pivotAt piece q) +
          c * signedPivot piece (pivotAt piece r) := by
  unfold timeAt pivotAt signedPivot
  cases (piece.port false).axis <;> cases piece.forwardClock <;> cases (piece.port false).rising <;>
    constructor <;>
    simp only [-eq_self, position, Affine.affineCombinationThree, Axis.read, Axis.other, orientedValue, Bool.not,
      ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- Barycentric interpolation of the original removed triangle reads its two exact affine gaps. -/
private theorem truncation_coordinates (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) (a b c : Rational)
    (sum : a + b + c = 1) :
    let mixed := Affine.affineCombinationThree a (position cut.start)
      b (position (cut.discardedCorner piece)) c (position cut.finish)
    let tag : Canonical := ⟨mixed.x, mixed.y⟩
    let low := signedPivot piece (discardedPivot piece)
    let top := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)
    let begin := piece.exitClock.lower
    timeAt piece tag = begin + c * (timeAt piece cut.finish - begin) ∧
      signedPivot piece (pivotAt piece tag) = low + a * (top - low) := by
  have raw := weightedChart piece a b c cut.start (cut.discardedCorner piece) cut.finish
  have start := read_point piece piece.exitClock.lower (Interval.Bisection.midpoint cut.anchor.interval)
  have corner := read_point piece piece.exitClock.lower (discardedPivot piece)
  have finish : pivotAt piece cut.finish = discardedPivot piece :=
    (congrArg (pivotAt piece) (cut.finish_on_discardedWall piece axis outside)).symm.trans
      (read_point piece (timeAt piece cut.finish) (discardedPivot piece)).2
  change timeAt piece cut.start = _ ∧ pivotAt piece cut.start = _ at start
  change timeAt piece (cut.discardedCorner piece) = _ ∧ pivotAt piece (cut.discardedCorner piece) = _ at corner
  dsimp only at raw ⊢
  rw [start.1, corner.1, start.2, corner.2, finish] at raw
  refine ⟨raw.1.trans ?_, raw.2.trans ?_⟩
  · calc
      _ = (a + b + c) * piece.exitClock.lower + c * (timeAt piece cut.finish - piece.exitClock.lower) := by ring1
      _ = _ := by rw [sum, Fraction.Field.one_mul]
  · calc
      _ = (a + b + c) * signedPivot piece (discardedPivot piece) +
          a * (signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval) -
            signedPivot piece (discardedPivot piece)) := by ring1
      _ = _ := by rw [sum, Fraction.Field.one_mul]

/-- The exact positive quadrature support has the displayed normalized original clock and pivot range.

The barycentric clock starts at the original certain-to-terminal seam.
The pivot starts at the actual discarded physical face. The sum bound
gives the original chord between the retained root and outgoing marker.
-/
public theorem truncationSupport_contains (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) (negative : cut.truncationDet piece < 0)
    (tag : Canonical) :
    let low := signedPivot piece (discardedPivot piece)
    let top := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)
    let begin := piece.exitClock.lower
    let clock := (timeAt piece tag - begin) / (timeAt piece cut.finish - begin)
    let pivot := (signedPivot piece (pivotAt piece tag) - low) / (top - low)
    (cut.truncationSupport piece negative).Contains ⟨tag.re, tag.im⟩ ↔ 0 ≤ clock ∧ 0 ≤ pivot ∧ clock + pivot ≤ 1 := by
  let low := signedPivot piece (discardedPivot piece)
  let top := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)
  let begin := piece.exitClock.lower
  let dt := timeAt piece cut.finish - begin
  let dp := top - low
  let clock := (timeAt piece tag - begin) / dt
  let pivot := (signedPivot piece (pivotAt piece tag) - low) / dp
  have gaps : 0 < dt ∧ 0 < dp := cut.truncationGaps_pos piece axis outside negative
  change LiesOnTriangle (position tag) (position cut.start) (position (cut.discardedCorner piece))
    (position cut.finish) ↔ 0 ≤ clock ∧ 0 ≤ pivot ∧ clock + pivot ≤ 1
  have clockScaled : clock * dt = timeAt piece tag - begin :=
    Fraction.Field.div_mul_cancel_of_ne _ _ gaps.1.ne'
  have pivotScaled : pivot * dp = signedPivot piece (pivotAt piece tag) - low :=
    Fraction.Field.div_mul_cancel_of_ne _ _ gaps.2.ne'
  constructor
  · rintro ⟨a, b, c, first, middle, last, sum, same⟩
    have read := cut.truncation_coordinates piece axis outside a b c sum
    dsimp only at read
    rw [same] at read
    change timeAt piece tag = begin + c * dt ∧ signedPivot piece (pivotAt piece tag) = low + a * dp at read
    have clock_eq : clock = c := by
      apply Fraction.Field.mul_right_cancel_of_ne gaps.1.ne'
      rw [clockScaled, read.1]
      ring1
    have pivot_eq : pivot = a := by
      apply Fraction.Field.mul_right_cancel_of_ne gaps.2.ne'
      rw [pivotScaled, read.2]
      ring1
    have total := Arithmetic.add_le_add_right_direct middle (c + a)
    rw [show (0 : Rational) + (c + a) = c + a by ring1,
      show b + (c + a) = a + b + c by ring1, sum] at total
    rw [clock_eq, pivot_eq]
    exact ⟨last, first, total⟩
  · rintro ⟨clockNonnegative, pivotNonnegative, sumLe⟩
    let middle := 1 - (clock + pivot)
    have sum : pivot + middle + clock = 1 := by dsimp only [middle]; ring1
    refine LiesOnTriangle.ofWeights _ _ _ _ pivot middle clock pivotNonnegative
      (Arithmetic.sub_nonneg_direct sumLe) clockNonnegative sum ?_
    let mixed := Affine.affineCombinationThree pivot (position cut.start)
      middle (position (cut.discardedCorner piece)) clock (position cut.finish)
    let physical : Canonical := ⟨mixed.x, mixed.y⟩
    have read := cut.truncation_coordinates piece axis outside pivot middle clock sum
    change timeAt piece physical = begin + clock * dt ∧
      signedPivot piece (pivotAt piece physical) = low + pivot * dp at read
    have sameTime : timeAt piece physical = timeAt piece tag := by
      rw [read.1, clockScaled]
      ring1
    have samePivot : pivotAt piece physical = pivotAt piece tag := by
      have signed : signedPivot piece (pivotAt piece physical) = signedPivot piece (pivotAt piece tag) := by
        rw [read.2, pivotScaled]
        ring1
      unfold signedPivot at signed
      cases rising : (piece.port false).rising <;> rw [rising] at signed
      · change pivotAt piece physical = pivotAt piece tag at signed
        exact signed
      · change -(pivotAt piece physical) = -(pivotAt piece tag) at signed
        simpa only [neg_neg] using congrArg (fun x : Rational => -x) signed
    have same : physical = tag := by
      rw [← point_readback piece physical, sameTime, samePivot, point_readback]
    exact congrArg position same

/-- The original negative cap occupies the closed clock segment below its actual affine chord.

The upper pivot is affine interpolation from the last certain root at
the beginning of the terminal bracket to the discarded wall at the
outgoing marker. Both endpoints belong to the same original ribbon.
-/
public theorem truncationSupport_contains_chord (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising) (negative : cut.truncationDet piece < 0)
    (tag : Canonical) :
    let lo := signedPivot piece (discardedPivot piece)
    let hi := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)
    let time := timeAt piece tag
    let begin := piece.exitClock.lower
    let finish := timeAt piece cut.finish
    let pivot := signedPivot piece (pivotAt piece tag)
    let u := (time - begin) / (finish - begin)
    (cut.truncationSupport piece negative).Contains ⟨tag.re, tag.im⟩ ↔
      begin ≤ time ∧ time ≤ finish ∧ lo ≤ pivot ∧ pivot ≤ lo + (1 - u) * (hi - lo) := by
  let lo := signedPivot piece (discardedPivot piece)
  let hi := signedPivot piece (Interval.Bisection.midpoint cut.anchor.interval)
  let time := timeAt piece tag
  let begin := piece.exitClock.lower
  let finish := timeAt piece cut.finish
  let pivot := signedPivot piece (pivotAt piece tag)
  let u := (time - begin) / (finish - begin)
  let v := (pivot - lo) / (hi - lo)
  have gaps : 0 < finish - begin ∧ 0 < hi - lo := cut.truncationGaps_pos piece axis outside negative
  have read : (cut.truncationSupport piece negative).Contains ⟨tag.re, tag.im⟩ ↔
      0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 := cut.truncationSupport_contains piece axis outside negative tag
  change _ ↔ begin ≤ time ∧ time ≤ finish ∧ lo ≤ pivot ∧ pivot ≤ lo + (1 - u) * (hi - lo)
  refine read.trans ?_
  have lower {start finish delta : Rational} (positive : 0 < delta) :
      0 ≤ (finish - start) / delta ↔ start ≤ finish := by
    constructor
    · intro h
      have scaled := (Field.le_div_iff_pos positive).mp h
      rw [zero_mul] at scaled
      exact Arithmetic.le_of_sub_nonneg_direct scaled
    · intro h
      exact Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct h) positive.le
  have cap : u + v ≤ 1 ↔ pivot ≤ lo + (1 - u) * (hi - lo) := by
    have remainder : u + v ≤ 1 ↔ v ≤ 1 - u := by
      have base := Arithmetic.sub_le_iff_le_add_direct (left := v) (right := -u) (bound := 1)
      rw [show v - -u = u + v by ring1, show (1 : Rational) + -u = 1 - u by ring1] at base
      exact base
    refine remainder.trans ((Field.div_le_iff_pos gaps.2).trans
      Arithmetic.sub_le_iff_le_add_direct) |>.trans ?_
    rw [show (1 - u) * (hi - lo) + lo = lo + (1 - u) * (hi - lo) by ring1]
  constructor
  · intro h
    have u_le : u ≤ 1 := by
      have hsum := Arithmetic.add_le_add_right_direct h.2.1 u
      rw [show (0 : Rational) + u = u by ring1, show v + u = u + v by ring1] at hsum
      exact hsum.trans h.2.2
    have ordered : time - begin ≤ finish - begin := by
      have scaled := (Field.div_le_iff_pos gaps.1).mp u_le
      rwa [Fraction.Field.one_mul] at scaled
    have endBound := Arithmetic.add_le_add_right_direct ordered begin
    rw [show time - begin + begin = time by ring1, show finish - begin + begin = finish by ring1] at endBound
    exact ⟨(lower gaps.1).mp h.1, endBound, (lower gaps.2).mp h.2.1, cap.mp h.2.2⟩
  · intro h
    exact ⟨(lower gaps.1).mpr h.1, (lower gaps.2).mpr h.2.2.1, cap.mpr h.2.2.2⟩

/-- Read the signed removal on the original negative triangle's reversed quadrature support.

Only its orientation is reversed to use the positive quadrature rule.
The resulting contribution retains the negative chain sign. A zero
triangle gives an exact zero reading.
-/
public def truncationAreaReading (count : Nat) (density : Canonical → Rational) : Rational :=
  if negative : cut.truncationDet piece < 0 then
    -((cut.truncationSupport piece negative).quadrature count fun tag _ => density ⟨tag.x, tag.y⟩)
  else 0

/-- Read the exact signed area on the same retained positive quadrature support. -/
public theorem truncationAreaReading_of_negative (negative : cut.truncationDet piece < 0)
    (count : Nat) (density : Canonical → Rational) :
    cut.truncationAreaReading piece count density =
      -((cut.truncationSupport piece negative).quadrature count fun tag _ => density ⟨tag.x, tag.y⟩) := by
  unfold truncationAreaReading
  rw [dite_eq_left negative]

/-- The zero determinant branch contributes exactly zero to the signed removal. -/
public theorem truncationAreaReading_zero (zero : cut.truncationDet piece = 0)
    (count : Nat) (density : Canonical → Rational) : cut.truncationAreaReading piece count density = 0 := by
  unfold truncationAreaReading
  have notNegative : ¬ cut.truncationDet piece < 0 := by
    intro negative
    rw [zero] at negative
    exact negative.false
  rw [dite_eq_right notNegative]

/-- The original terminal ribbon density bound pays the whole signed removal. -/
public theorem truncationAreaReading_abs_le (axis : (piece.port true).axis = (piece.port false).axis.other)
    (outside : (piece.port true).upper ≠ !(piece.port false).rising)
    (count : Nat) (density : Canonical → Rational) {ceiling : Rational} (nonnegative : 0 ≤ ceiling)
    (bounded : ∀ tag, (tubeBox piece piece.exitClock (pivotSpan piece)).Contains tag →
      Fraction.abs (density tag) ≤ ceiling) :
    Fraction.abs (cut.truncationAreaReading piece count density) ≤
      boxContent (tubeBox piece piece.exitClock (pivotSpan piece)) * ceiling * (1 / 2) := by
  unfold truncationAreaReading
  split
  · rename_i negative
    rw [abs_neg_direct]
    let triangle := cut.truncationSupport piece negative
    have paid := triangle.quadrature_sub_constant_le count (fun tag _ => density ⟨tag.x, tag.y⟩)
      (constant := 0) (radius := ceiling) (fun tag inside => by
        rw [show density ⟨tag.x, tag.y⟩ - 0 = density ⟨tag.x, tag.y⟩ by ring1]
        exact bounded _ (cut.truncationSupport_inside piece negative inside))
    let reading := triangle.quadrature count fun tag _ => density ⟨tag.x, tag.y⟩
    change Fraction.abs (reading - triangle.doubleArea * 0 * (1 / 2)) ≤ _ at paid
    rw [show triangle.doubleArea * 0 * (1 / 2) = 0 by ring1, show reading - 0 = reading by ring1,
      cut.truncationSupport_doubleArea piece negative] at paid
    exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (cut.truncationDet_neg_le piece axis outside).2 nonnegative)
      (by decide +kernel))
  · rw [Bounds.Abs.abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 0)]
    exact Arithmetic.mul_nonneg_direct
      (Arithmetic.mul_nonneg_direct (Box.Content.boxContent_nonneg _) nonnegative) (by decide +kernel)

end TerminalCut

set_option genInjectivity false in
/-- Finite terminal attachment distinguishes a sweep, the kept turn triangle and the discarded-face turn. -/
public inductive TerminalFill {rootDepth : Nat} (cut : TerminalCut piece rootDepth)
  | sweep (axis : (piece.port true).axis = (piece.port false).axis)
  | discarded (axis : (piece.port true).axis = (piece.port false).axis.other)
      (outside : (piece.port true).upper ≠ !(piece.port false).rising)
  | stationary (axis : (piece.port true).axis = (piece.port false).axis.other)
      (kept : (piece.port true).upper = !(piece.port false).rising) (zero : terminalDet cut = 0)
  | triangle (saved : ExitTriangle piece cut)

/-- Exact equality of two selected physical coordinate axes is decidable. -/
private def sameAxis (first last : Axis) : Decidable (first = last) := by
  cases first <;> cases last
  · exact isTrue rfl
  · exact isFalse (fun equal => by cases equal)
  · exact isFalse (fun equal => by cases equal)
  · exact isTrue rfl

/-- Different physical coordinate axes are complementary. -/
private theorem otherAxis {first last : Axis} (different : last ≠ first) : last = first.other := by
  cases first <;> cases last
  · exact False.elim (different rfl)
  · rfl
  · rfl
  · exact False.elim (different rfl)

/-- Construct the original positive terminal triangle, retaining the exact alternate face cases. -/
public def TerminalCut.attach {rootDepth : Nat} (cut : TerminalCut piece rootDepth) : TerminalFill piece cut := by
  letI : Decidable ((piece.port true).axis = (piece.port false).axis) :=
    sameAxis (piece.port true).axis (piece.port false).axis
  exact if same : (piece.port true).axis = (piece.port false).axis then .sweep same
  else
    let across := otherAxis same
    if kept : (piece.port true).upper = !(piece.port false).rising then
      if positive : 0 < terminalDet cut then .triangle ⟨across, kept, positive⟩
      else .stationary across kept (by
        apply Basic.le_antisymm _ _ (Arithmetic.le_of_not_gt_direct positive)
        rw [terminalDet_eq piece cut across kept]
        exact Arithmetic.mul_nonneg_direct
          (Arithmetic.sub_nonneg_direct (exitPort_time piece (piece.port true).midpoint_inside).1)
          (keptGap_le piece cut).1)
    else .discarded across kept

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPiece.Clock
