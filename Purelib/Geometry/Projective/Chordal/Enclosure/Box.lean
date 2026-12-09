module

public import Purelib.Geometry.Projective.Chordal.Enclosure
public import Purelib.Geometry.Rational.Box.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Strict affine boxes for the candidates in a squared-chordal enclosure. -/

public section
namespace Purelib.Geometry.Projective.Chordal.Enclosure

open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Line (GaussianLine)
open Line.Gaussian.Proj (affineReading)
open Purelib.Geometry.Space.Sphere.Stereographic (projectivePosition)

variable {Candidate : GaussianLine → Sort u} {e : Enclosure Candidate} {a b : Rational} {range : Interval}

/-- An actual coordinate observation that excludes the interval or leaves an endpoint unpaid. -/
abbrev IntervalObstruction (e : Enclosure Candidate) (a b : Rational) (range : Interval) :=
  { result : IntervalResult e a b range // ∀ bounds, result ≠ .inside bounds }

/-- Extract the strict bounds or retain the actual excluded or unresolved interval observation. -/
@[expose] def IntervalResult.requireInside (reading : IntervalResult e a b range) :
    Except (IntervalObstruction e a b range) (PLift (∀ {p}, Candidate p → p.q ≠ 0 ∧
      range.lower < a * (affineReading p).re + b * (affineReading p).im ∧
      a * (affineReading p).re + b * (affineReading p).im < range.upper)) :=
  match reading with
  | .inside bounds => .ok ⟨bounds⟩
  | .below bounds => .error ⟨.below bounds, by intro _ same; cases same⟩
  | .above bounds => .error ⟨.above bounds, by intro _ same; cases same⟩
  | .unresolved t g b side hg hb unpaid =>
    .error ⟨.unresolved t g b side hg hb unpaid, by intro _ same; cases same⟩

/-- The first coordinate that failed a strict box test, with its full interval observation. -/
inductive BoxObstruction (e : Enclosure Candidate) (box : Purelib.Geometry.Rational.Box) where
  /-- The real coordinate lies outside its interval or lacks a strict endpoint margin. -/
  | real (reading : IntervalObstruction e 1 0 ⟨box.xLower, box.xUpper, box.x_valid⟩)
  /-- The imaginary coordinate lies outside its interval or lacks a strict endpoint margin. -/
  | imaginary (reading : IntervalObstruction e 0 1 ⟨box.yLower, box.yUpper, box.y_valid⟩)

constructive_injectivity BoxObstruction

/-- Test the four coordinate bounds from one retained projective centre and squared budget.

Success excludes the pole and puts every affine reading in the open box. A failed coordinate
retains its exclusion certificate or its unpaid endpoint, signed gap and squared allowance. -/
@[expose] def readBox (e : Enclosure Candidate) (box : Purelib.Geometry.Rational.Box) :
    Except (BoxObstruction e box) (PLift (∀ {p}, Candidate p → p.q ≠ 0 ∧ box.StrictContains (affineReading p))) := by
  let position := projectivePosition e.center
  match (e.readIntervalAt position rfl 1 0 ⟨box.xLower, box.xUpper, box.x_valid⟩).requireInside with
  | .error why => exact .error (.real why)
  | .ok hx =>
    match (e.readIntervalAt position rfl 0 1 ⟨box.yLower, box.yUpper, box.y_valid⟩).requireInside with
    | .error why => exact .error (.imaginary why)
    | .ok hy =>
      refine .ok ⟨fun candidate => ?_⟩
      obtain ⟨finite, xl, xu⟩ := hx.down candidate
      obtain ⟨_, yl, yu⟩ := hy.down candidate
      simp only [one_mul, zero_mul, add_zero, zero_add] at xl xu yl yu
      exact ⟨finite, xl, xu, yl, yu⟩

end Purelib.Geometry.Projective.Chordal.Enclosure
end
