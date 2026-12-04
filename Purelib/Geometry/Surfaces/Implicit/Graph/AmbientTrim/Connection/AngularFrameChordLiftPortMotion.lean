module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftPort
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.ClockMotion
-- The same original entering and exiting tags are used by the actual port reading.
import Purelib.RationalFunctions.Multivariate.Bounds
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameExpression
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Physical endpoint allowances for the original calibrated port chords -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn.Differential (chordIncrement)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The same physical tag in the rational frame coordinate environment. -/
private def environment (tag : Canonical) : Fin 2 → Rational := (⟨tag.re, tag.im⟩ : Point Rational).environment

/-- Both actual projected rationals have the enclosing physical box quadrance bound. -/
private theorem coordinateRadius {box : Box} {tag : Canonical} (inside : box.Contains tag) (axis : Fin 2) :
    environment tag axis ^ 2 ≤ box.normSqBound := by
  have radius := Box.normSq_le_normSqBound inside
  change tag.re ^ 2 + tag.im ^ 2 ≤ box.normSqBound at radius
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun impossible => Fin.elim0 impossible) index) axis
  · change tag.re ^ 2 ≤ box.normSqBound
    exact (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct tag.im)).trans radius
  · change tag.im ^ 2 ≤ box.normSqBound
    exact (le_add_of_nonneg_left (Arithmetic.sq_nonneg_direct tag.re)).trans radius

/-- A positive floor from the two actual denominators is sufficient for the exact quotient secant. -/
private def endpointFloor (input : RationalFunction 2) (first last : Canonical) : Rational :=
  min (input.denominator.eval (environment first) ^ 2) (input.denominator.eval (environment last) ^ 2)

/-- The exact squared modulus of the same original rational coordinate over both physical endpoints. -/
private def quotientMotion (input : RationalFunction 2) (box : Box) (first last : Canonical)
    (gap : Rational) : Rational :=
  Quotient.differenceBound (Sparse.Bounds.bounds input.numerator box.normSqBound)
    (Sparse.Bounds.bounds input.denominator box.normSqBound) (endpointFloor input first last) * gap ^ 2

/-- Both actual coefficient tables pay squared variation of the same original rational expression. -/
private theorem quotientMotion_paid (input : RationalFunction 2) (box : Box) (first last : Canonical)
    (firstInside : box.Contains first) (lastInside : box.Contains last)
    (firstDefined : input.Defined (environment first)) (lastDefined : input.Defined (environment last))
    (gap : Rational) (near : max (Fraction.abs (last.re - first.re)) (Fraction.abs (last.im - first.im)) ≤ gap) :
    (input.eval (environment last) - input.eval (environment first)) ^ 2 ≤ quotientMotion input box first last gap := by
  let floor := endpointFloor input first last
  have positive : 0 < floor := Basic.lt_min (Arithmetic.exact_rational_sq_pos firstDefined)
    (Arithmetic.exact_rational_sq_pos lastDefined)
  have nonnegative : 0 ≤ gap := ((Arithmetic.abs_nonneg_direct _).trans (Basic.le_max_left _ _)).trans near
  have x := (Basic.le_max_left (Fraction.abs (last.re - first.re)) _).trans near
  have y := (Basic.le_max_right _ (Fraction.abs (last.im - first.im))).trans near
  have difference (axis : Fin 2) : (environment first axis - environment last axis) ^ 2 ≤ gap ^ 2 := by
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun impossible => Fin.elim0 impossible) index) axis
    · change (first.re - last.re) ^ 2 ≤ gap ^ 2
      rw [show (first.re - last.re) ^ 2 = (last.re - first.re) ^ 2 by ring1, ← abs_sq_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) x 2
    · change (first.im - last.im) ^ 2 ≤ gap ^ 2
      rw [show (first.im - last.im) ^ 2 = (last.im - first.im) ^ 2 by ring1, ← abs_sq_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) y 2
  have paid := input.difference_sq_le box.normSqBound (gap ^ 2) box.normSqBound_nonneg
    (Arithmetic.sq_nonneg_direct gap) _ _ rfl rfl floor positive (environment first) (environment last)
    (Basic.min_le_left _ _) (Basic.min_le_right _ _) (coordinateRadius firstInside)
    (coordinateRadius lastInside) difference
  exact (show (input.eval (environment last) - input.eval (environment first)) ^ 2 =
    (input.eval (environment first) - input.eval (environment last)) ^ 2 by ring1).trans_le paid

/-- The physical level residuals and original transverse gap bound the genuine squared frame ray displacement. -/
public def contactFrameMotion {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
    (piece : ContactPiece cell depth) (height : Sparse Rational 2) (grid : Quadrature)
    (first last : Canonical) : Rational :=
  let fields := contactFrameExpressions level height grid
  let motion := piece.motionBound first last
  quotientMotion fields.1 cell.sample.box first last motion + quotientMotion fields.2 cell.sample.box first last motion

/-- The actual retained framed rays have the same certified motion in the original polynomial geometry. -/
public theorem contactFrameMotion_paid {level : Sparse Rational 2} {source} {cell : ClipCell level source} {depth : Nat}
    (piece : ContactPiece cell depth) (height : Sparse Rational 2) (grid : Quadrature) {first last : Canonical}
    (firstInside : cell.sample.box.Contains first) (lastInside : cell.sample.box.Contains last) :
    (chordIncrement (contactFrameJet level height grid first).1 (contactFrameJet level height grid last).1).norm ≤
      contactFrameMotion piece height grid first last := by
  let fields := contactFrameExpressions level height grid
  let motion := piece.motionBound first last
  let leaf := cell.sample.box
  have paid := piece.motionBound_paid firstInside lastInside
  have start := contactFrameExpressions_defined level height grid ⟨first.re, first.im⟩
  have finish := contactFrameExpressions_defined level height grid ⟨last.re, last.im⟩
  have x := quotientMotion_paid fields.1 leaf first last firstInside lastInside start.1 finish.1 motion paid
  have y := quotientMotion_paid fields.2 leaf first last firstInside lastInside start.2 finish.2 motion paid
  unfold contactFrameMotion
  rw [contactFrameExpressions_position, contactFrameExpressions_position]
  refine (show _ = (fields.1.eval (environment last) - fields.1.eval (environment first)) ^ 2 +
      (fields.2.eval (environment last) - fields.2.eval (environment first)) ^ 2 by
        dsimp only [Pair.norm, chordIncrement, fields, environment]
        ring1).trans_le (Arithmetic.add_le_add_direct x y)

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)
variable (height : Sparse Rational 2) (grid : Quadrature)

/-- Both actual ending tags belong to their original physical contact leaf. -/
private theorem portLast_inside (outgoing : Bool) : cell.sample.box.Contains (portTags saved outgoing).2 := by
  cases outgoing with
  | false =>
    let first : Fin (2 ^ clockDepth) := ⟨0, Nat.pow_pos (by decide +kernel)⟩
    have within : (clock.span piece).Refines (clock.fullSpan piece) := ⟨le_rfl, piece.exitClock.valid⟩
    unfold portTags
    exact contactDyadicTag_inside (piece := piece) (clock := clock) within saved.central first
  | true =>
    unfold portTags
    exact piece.port_point_inside true (piece.port true).midpoint_inside

/-- The two exact physical contact residual and transverse gap allowances on the original port pairs. -/
public def portChordMotionBounds : Rational × Rational :=
  let entering := portTags saved false
  let exiting := portTags saved true
  (contactFrameMotion piece height grid entering.1 entering.2, contactFrameMotion piece height grid exiting.1 exiting.2)

attribute [local irreducible] contactFrameJet in
/-- The original loop geometry pays both exact squared endpoint displacements of its port corrections. -/
public theorem portChordMotionBounds_paid :
    (portChordDisplacements saved height grid).1 ≤ (portChordMotionBounds saved height grid).1 ∧
      (portChordDisplacements saved height grid).2 ≤ (portChordMotionBounds saved height grid).2 :=
  ⟨contactFrameMotion_paid piece height grid (portFirst_inside saved false) (portLast_inside saved false),
   contactFrameMotion_paid piece height grid (portFirst_inside saved true) (portLast_inside saved true)⟩

end ContactArcSchedule

end Purelib.Geometry.Surfaces.Implicit.Graph
