module

public import Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
import Purelib.Tactic.Ring

/-! # Original polynomial bracket names on the full sphere patch exterior -/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Sphere (environment equation)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Evaluate the original polynomial along the supplied ambient line. -/
public def evaluate (point : Rational → Vector3 Rational) (time : Rational) : Rational :=
  equation.eval (environment (point time))

/-- The coordinatewise affine interpolation law of the supplied original line. -/
public def Affine (point : Rational → Vector3 Rational) : Prop :=
  ∀ start finish time axis,
    Box.segmentPoint (environment (point start)) (environment (point finish)) time axis =
      environment (point (start + (finish - start) * time)) axis

set_option genInjectivity false in
/-- An original affine line and its retained signed bracket for the same sphere polynomial. -/
public structure Anchor where
  /-- The world coordinates of a parameter on the original carrier line. -/
  point : Rational → Vector3 Rational
  /-- The parameter read from an actual original endpoint of that line. -/
  parameter : Vector3 Rational → Rational
  /-- The original signed bracket, including the actual evaluations of the polynomial. -/
  bracket : Bracket (evaluate point) 0
  /-- Every affine interpolation uses these same original world coordinates. -/
  affine : Affine point

/-- Read the original affine interpolation law at an actual coordinate and parameter. -/
public theorem Anchor.affineAt (anchor : Anchor) (start finish time : Rational) (axis : Fin 3) :
    Box.segmentPoint (environment (anchor.point start)) (environment (anchor.point finish)) time axis =
      environment (anchor.point (start + (finish - start) * time)) axis :=
  anchor.affine start finish time axis

/-- Keep the previously checked original anchor and its exact sign and coordinate laws. -/
public def Anchor.original (index : Fin 4) : Anchor :=
  ⟨anchorPoint index, anchorParameter index, anchorBracket index, anchor_affine index⟩

/-- Reflect a point across the original third-coordinate plane. -/
@[expose] public def mirrorZ (point : Vector3 Rational) : Vector3 Rational := ⟨point.t, point.r, -point.s⟩

/-- Reflection reads the same original sparse polynomial. -/
public theorem reflect_level (point : Vector3 Rational) :
    equation.eval (environment (mirrorZ point)) = equation.eval (environment point) := by
  rw [Sphere.equation_eval, Sphere.equation_eval]
  change point.t * point.t + point.r * point.r + (-point.s) * (-point.s) - 1 =
    point.t * point.t + point.r * point.r + point.s * point.s - 1
  ring1

/-- The reflected anchor reuses the exact original bracket values and parameter interval. -/
public def Anchor.reflect (first : Anchor) : Anchor where
  point := fun time => mirrorZ (first.point time)
  parameter := fun point => first.parameter (mirrorZ point)
  bracket := by
    apply Bracket.ofValues first.bracket.interval first.bracket.lowerValue first.bracket.upperValue
    · exact first.bracket.lower_eq.trans (reflect_level (first.point first.bracket.interval.lower)).symm
    · exact first.bracket.upper_eq.trans (reflect_level (first.point first.bracket.interval.upper)).symm
    · exact first.bracket.below
    · exact first.bracket.above
  affine := by
    intro start finish time axis
    have axes : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
    rcases axes axis with rfl | rfl | rfl
    · exact first.affine start finish time 0
    · exact first.affine start finish time 1
    · have read := first.affine start finish time 2
      change (first.point start).s + ((first.point finish).s - (first.point start).s) * time =
        (first.point (start + (finish - start) * time)).s at read
      change -(first.point start).s + (-(first.point finish).s - -(first.point start).s) * time =
        -(first.point (start + (finish - start) * time)).s
      rw [← read]
      ring1

/-- A carrier keeps both actual original endpoint positions and contains the whole named bracket. -/
@[expose] public def Anchor.Carries (anchor : Anchor) (first last : Vector3 Rational) : Prop :=
  let start := anchor.parameter first
  let finish := anchor.parameter last
  first = anchor.point start ∧ last = anchor.point finish ∧ start < finish ∧
    start ≤ anchor.bracket.interval.lower ∧ anchor.bracket.interval.upper ≤ finish

/-- Decide the complete original carrier condition using rational coordinates. -/
public instance (anchor : Anchor) (first last : Vector3 Rational) : Decidable (anchor.Carries first last) := by
  unfold Anchor.Carries
  infer_instance

/-- Place every common bracket sample on the actual original ambient edge that carries it. -/
public theorem Anchor.Carries.locate {anchor : Anchor} {first last : Vector3 Rational}
    (fit : anchor.Carries first last) {parameter : Rational} (within : anchor.bracket.interval.Contains parameter) :
    let start := anchor.parameter first
    let finish := anchor.parameter last
    let time := (parameter - start) / (finish - start)
    (0 ≤ time ∧ time ≤ 1) ∧ ∀ axis,
      Box.segmentPoint (environment first) (environment last) time axis =
        environment (anchor.point parameter) axis := by
  let start := anchor.parameter first
  let finish := anchor.parameter last
  let time := (parameter - start) / (finish - start)
  have placed := locateAffine anchor.point anchor.affineAt start finish parameter fit.2.2.1
    (fit.2.2.2.1.trans within.1) (within.2.trans fit.2.2.2.2)
  exact ⟨placed.1, fun axis =>
    (congrArg₂ (fun a b => Box.segmentPoint (environment a) (environment b) time axis) fit.1 fit.2.1).trans
      (placed.2 axis)⟩

/-- An ordinary affine line read from its original offset and velocity. -/
@[expose] public def line (offset rate : Vector3 Rational) (time : Rational) : Vector3 Rational :=
  ⟨offset.t + rate.t * time, offset.r + rate.r * time, offset.s + rate.s * time⟩

/-- The same affine interpolation law serves all additional oblique anchors. -/
private theorem line_affine (offset rate : Vector3 Rational) (start finish time : Rational) (axis : Fin 3) :
    Box.segmentPoint (environment (line offset rate start)) (environment (line offset rate finish)) time axis =
      environment (line offset rate (start + (finish - start) * time)) axis := by
  have axes : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide +kernel
  have scalar (a b : Rational) :
      a + b * start + (a + b * finish - (a + b * start)) * time =
        a + b * (start + (finish - start) * time) := by ring1
  rcases axes axis with rfl | rfl | rfl
  · exact scalar offset.t rate.t
  · exact scalar offset.r rate.r
  · exact scalar offset.s rate.s

/-- Attach a signed bracket to one original affine line with its coordinate readback. -/
public def Anchor.ofLine (offset rate : Vector3 Rational) (parameter : Vector3 Rational → Rational)
    (bounds : Bounds) (below : equation.eval (environment (line offset rate bounds.lower)) ≤ 0)
    (above : 0 ≤ equation.eval (environment (line offset rate bounds.upper))) : Anchor :=
  ⟨line offset rate, parameter, Bracket.ofInterval _ 0 bounds below above, line_affine offset rate⟩

/-- The original coarse diagonal on the plane of the second coordinate. -/
public def coarseDiagonal : Anchor :=
  Anchor.ofLine ⟨0, 1 / 2, 7 / 10⟩ ⟨-1, 0, -2 / 5⟩ (fun p => -p.t)
    ⟨772 / 1000, 773 / 1000, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)

/-- The refined diagonal on the same original plane crosses at a different ordered point. -/
public def refinedDiagonal : Anchor :=
  Anchor.ofLine ⟨0, 1 / 2, 29 / 38⟩ ⟨-1, 0, -8 / 19⟩ (fun p => -p.t)
    ⟨738 / 1000, 739 / 1000, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)

/-- The unchanged third diagonal is shared by both original meshes. -/
public def fixedDiagonal : Anchor :=
  Anchor.ofLine ⟨-1 / 2, 0, -7 / 10⟩ ⟨0, 1, 2 / 5⟩ (fun p => p.r)
    ⟨772 / 1000, 773 / 1000, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)

end Purelib.Examples.Geometry.Sphere.ShellMesh.ActiveCut.Exterior
