module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.Connection
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.Chord
-- Reuse the exact first-axis connection and adjust only the directed tangent argument.
-- The chord identity reads the original coordinate chart's signed tangent components.
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Frozen first-axis connection on a retained original clock chord -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct)
open Interval (Bounds)
open Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open ContactPiece.Clock (point tangent pivotSlope coordinate)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable (piece : ContactPiece cell contactDepth) (height : Sparse Rational 2) (grid : Quadrature)

/-- The original rational period Green connection evaluated at one point in a supplied physical direction. -/
@[expose] public def contactConnectionAlong (tag direction : Canonical) : Rational :=
  let atPoint : Point Rational := ⟨tag.re, tag.im⟩
  let velocity : Point Rational := ⟨direction.re, direction.im⟩
  let form := (polynomialMetric height).formAt atPoint
  (grid.density form.determinant * (((polynomialConnection height).along atPoint velocity).c / form.matrix.a)) /
    grid.fullTurnDenominator

/-- The original signed clock reads the same first-axis connection on the genuinely normalized tangent. -/
public theorem contactClockConnection_eq_tangent {tag : Canonical} (inside : cell.sample.box.Contains tag) :
    contactClockConnection piece height grid tag = contactConnectionAlong height grid tag (tangent piece tag) := by
  let speed := contactClockSpeed piece tag
  let p : Point Rational := ⟨tag.re, tag.im⟩
  let v : Point Rational := ⟨(tangent piece tag).re, (tangent piece tag).im⟩
  let connection := polynomialConnection height
  have nonzero : speed ≠ 0 :=
    ((piece.port_regular false).trans_le (piece.port_derivative_inside false inside).1).ne'
  have exactX := (ContactPiece.Clock.tangent_mul_speed piece inside).1
  have exactY := (ContactPiece.Clock.tangent_mul_speed piece inside).2
  change (tangent piece tag).re * speed = _ at exactX
  change (tangent piece tag).im * speed = _ at exactY
  have scale : (connection.along p v).c * speed = (connection.along p (levelVelocity level p)).c := by
    rw [levelVelocity_eq_clipTangent, ← exactX, ← exactY]
    dsimp only [v, Connection.Expressions.along, Matrix.add, Matrix.scalarScale]
    ring1
  have same : (connection.along p (levelVelocity level p)).c / speed = (connection.along p v).c := by
    apply Fraction.Field.mul_right_cancel_of_ne nonzero
    rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero]
    exact scale.symm
  unfold contactClockConnection contactConnectionAlong
  change (grid.density _ * ((connection.along p (levelVelocity level p)).c / _) / speed) /
    grid.fullTurnDenominator = (grid.density _ * ((connection.along p v).c / _)) / grid.fullTurnDenominator
  rw [← same]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Contract the actual chord displacement with the original connection frozen at its first point. -/
@[expose] public def contactChordConnection (firstTime lastTime firstPivot lastPivot : Rational) :
    Rational :=
  let a := point piece firstTime firstPivot
  let b := point piece lastTime lastPivot
  contactConnectionAlong height grid a ⟨b.re - a.re, b.im - a.im⟩

attribute [local irreducible] contactClockConnection polynomialMetric in
/-- A frozen chord and the original clock differ exactly by the directional pivot error.

The physical transverse displacement already agrees with the normalized
clock. The remaining factor is the same original first-axis connection
on the unit pivot at the same starting point.
-/
public theorem contactChordConnection_sub_eq (firstTime lastTime firstPivot lastPivot : Rational)
    (inside : cell.sample.box.Contains (point piece firstTime firstPivot)) :
    let start := point piece firstTime firstPivot
    let gap := lastTime - firstTime
    let pivot := fiberPoint (piece.port false).axis 0 1
    contactChordConnection piece height grid firstTime lastTime firstPivot lastPivot -
        gap * contactClockConnection piece height grid start =
      ((lastPivot - firstPivot) - gap * pivotSlope piece start) * contactConnectionAlong height grid start pivot := by
  dsimp only
  have startInside : cell.sample.box.Contains (point piece firstTime firstPivot) := inside
  rw [contactClockConnection_eq_tangent piece height grid startInside]
  unfold contactChordConnection
  let a := point piece firstTime firstPivot
  let b := point piece lastTime lastPivot
  let axis := (piece.port false).axis
  let forward := piece.forwardClock
  let unit := fiberPoint axis 0 1
  let first := coordinate piece firstTime
  let last := coordinate piece lastTime
  have a_eq : a = fiberPoint axis first firstPivot := rfl
  have b_eq : b = fiberPoint axis last lastPivot := rfl
  have step : last - first = orientedValue forward (lastTime - firstTime) := by
    change orientedValue forward lastTime - orientedValue forward firstTime = _
    cases forward <;> simp only [-eq_self, -iff_self, orientedValue, ite_eq_left (rfl : true = true),
      ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1
  let x : Rational := (((polynomialConnection height).along ⟨a.re, a.im⟩ ⟨1, 0⟩).c)
  let y : Rational := (((polynomialConnection height).along ⟨a.re, a.im⟩ ⟨0, 1⟩).c)
  let form := (polynomialMetric height).formAt ⟨a.re, a.im⟩
  let paid := grid.density form.determinant / form.matrix.a / grid.fullTurnDenominator
  have split (direction : Canonical) :
      contactConnectionAlong height grid a direction = paid * (direction.re * x + direction.im * y) := by
    unfold contactConnectionAlong paid x y
    dsimp only [Connection.Expressions.along, Matrix.add, Matrix.scalarScale]
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change contactConnectionAlong height grid a ⟨b.re - a.re, b.im - a.im⟩ -
    (lastTime - firstTime) * contactConnectionAlong height grid a (tangent piece a) =
    (lastPivot - firstPivot - (lastTime - firstTime) * pivotSlope piece a) *
      contactConnectionAlong height grid a unit
  have difference : (⟨b.re - a.re, b.im - a.im⟩ : Canonical) =
      fiberPoint axis (last - first) (lastPivot - firstPivot) := by
    rw [a_eq, b_eq]
    cases axis <;> rfl
  rw [difference, step, split, split, split]
  change paid * _ - (lastTime - firstTime) * (paid *
    ((fiberPoint axis (orientedValue forward 1) (pivotSlope piece a)).re * x +
      (fiberPoint axis (orientedValue forward 1) (pivotSlope piece a)).im * y)) =
    (lastPivot - firstPivot - (lastTime - firstTime) * pivotSlope piece a) *
      (paid * ((fiberPoint axis 0 1).re * x + (fiberPoint axis 0 1).im * y))
  cases axis <;> cases forward <;>
    simp only [-eq_self, -iff_self, fiberPoint, Axis.replace, orientedValue,
      ite_eq_left (rfl : true = true), ite_eq_right (by decide +kernel : ¬ (false : Bool) = true)] <;> ring1

/-- Two actual original bracket tags pay the first-axis connection difference of their chord.

The original local secants and independent endpoint root widths charge
only the pivot displacement. The signed transverse displacement is
exact, so the same frozen coefficient on the unit pivot pays the residual.
-/
public theorem contactBracketConnection_error_le (clock : piece.Clock) {window : Bounds} {rootDepth : Nat}
    (tube : ContactPiece.Clock.Tube piece window rootDepth) (windowInside : window.Refines (clock.fullSpan piece))
    {firstTime lastTime : Rational} (firstInside : window.Contains firstTime) (lastInside : window.Contains lastTime)
    {firstDepth lastDepth : Nat} (firstDeeper : rootDepth ≤ firstDepth) (lastDeeper : rootDepth ≤ lastDepth)
    (first : ContactFiberSample piece firstTime firstDepth) (last : ContactFiberSample piece lastTime lastDepth) :
    let firstPivot := midpoint first.bracket.interval
    let lastPivot := midpoint last.bracket.interval
    let a := point piece firstTime firstPivot
    let b := point piece lastTime lastPivot
    let pivot := fiberPoint (piece.port false).axis 0 1
    let xRange := (FiberRanges.ofBox level tube.box .x).secants
    let yRange := (FiberRanges.ofBox level tube.box .y).secants
    let magnitude := ContactPiece.Clock.pivotMagnitude piece
    let rootError := ContactPiece.Clock.rootBracketWidth piece firstDepth * magnitude +
      ContactPiece.Clock.rootBracketWidth piece lastDepth * magnitude
    let curveError := Fraction.abs (b.re - a.re) * xRange.width + Fraction.abs (b.im - a.im) * yRange.width
    Fraction.abs (contactChordConnection piece height grid firstTime lastTime firstPivot lastPivot -
        (lastTime - firstTime) * contactClockConnection piece height grid a) ≤
      ((rootError + curveError) / (piece.portDerivativeRange false).lower) *
        Fraction.abs (contactConnectionAlong height grid a pivot) := by
  dsimp only
  have actual := tube.contains_bracket clock windowInside firstInside firstDeeper first.bracket first.within
    first.checked ⟨lower_le_midpoint _, midpoint_le_upper _⟩
  have saved := tube.box_inside clock windowInside actual
  rw [contactChordConnection_sub_eq piece height grid _ _ _ _ saved, abs_mul_direct]
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (tube.bracketChord_error_le clock windowInside firstInside lastInside firstDeeper lastDeeper
      first.bracket last.bracket first.within last.within first.checked last.checked)
    (Arithmetic.abs_nonneg_direct _)

end Purelib.Geometry.Surfaces.Implicit.Graph
