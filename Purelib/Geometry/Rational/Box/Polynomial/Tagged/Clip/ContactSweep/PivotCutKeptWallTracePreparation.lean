module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTraceRetagAdjacency

/-! # Complete endpoint preparation on the original directed trim words -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation

variable {model : Sparse Rational 2} {source}
variable {cell lowCell highCell : ClipCell model source} {axis : Axis} {depth childDepth : Nat}
variable {parent : ContactArc cell axis depth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {original : Triangulation vertices faces}
variable (current : Fan.State original) {entry exit : Fin current.owner.boundary.length}
variable (trace : wall.WallTrace current.checked current.points.get entry exit)

set_option genInjectivity false in
/-- A prepared root move keeps the actual original chord, side word, motion and closed boundary evidence. -/
public structure PreparedMotion where
  /-- The retained original triangulation after the edge insertions. -/
  chord : OriginalChord current trace
  /-- The actual directed side word of its wall. -/
  sides : chord.SidePath
  /-- The checked affine move to the original root representative. -/
  motion : chord.Motion sides
  /-- The full original boundary after every check of the same motion. -/
  boundary : motion.ClosedBoundary

namespace PreparedMotion

variable {current trace} (saved : PreparedMotion current trace)

/-- Read the same original subdivision with its geometrically checked final point bank. -/
@[expose] public def target : Fan.State original := saved.motion.target

/-- Read the actual final contour in the original component and directed occurrence order. -/
public def contour : List (List Canonical) :=
  saved.target.loops.map fun loop =>
    loop.1.map fun side => saved.target.points.get (BoundaryWord.start saved.target.owner side)

/-- The whole preparation preserves the original independent combinatorial Euler count. -/
public theorem euler_eq : saved.target.owner.eulerCharacteristic = original.eulerCharacteristic :=
  saved.target.euler_eq

end PreparedMotion

set_option genInjectivity false in
/-- Preparation has an accepted motion or the precise failed stage of the same original attempt. -/
public inductive MotionPreparation
  | ready (saved : PreparedMotion current trace)
  | sideUnresolved (chord : OriginalChord current trace)
      (failed : OriginalChord.Obstruction chord.state.owner chord.first (chord.interior ++ [chord.last]))
  | motionUnresolved (chord : OriginalChord current trace) (sides : chord.SidePath)
      (attempt : chord.MotionCheck sides) (failed : ∀ success, attempt ≠ .ready success)
  | separationUnresolved (chord : OriginalChord current trace) (sides : chord.SidePath)
      (moved : chord.Motion sides) (attempt : moved.BoundaryCheck)
      (failed : ∀ success, attempt ≠ .clear success)
  | boundaryUnresolved (chord : OriginalChord current trace) (sides : chord.SidePath)
      (moved : chord.Motion sides) (separation : moved.BoundaryCertificate) (attempt : moved.ClosedBoundaryCheck)
      (failed : ∀ success, attempt ≠ .ready success)

/-- Prepare the original fixed vertex and exact directed contour without repeating a checked stage. -/
public def prepareMotion : MotionPreparation current trace :=
  let chord := subdividedChord current trace
  match chord.checkSides with
  | .inl failed => .sideUnresolved chord failed
  | .inr sides =>
    match chord.checkMotion sides with
    | .sideUnresolved index failure =>
      .motionUnresolved chord sides (.sideUnresolved index failure) (fun _ impossible => nomatch impossible)
    | .faceUnresolved directed index failure =>
      .motionUnresolved chord sides (.faceUnresolved directed index failure) (fun _ impossible => nomatch impossible)
    | .ready moved =>
      match moved.checkBoundary with
      | .unresolved first last apart noSeparator =>
        .separationUnresolved chord sides moved (.unresolved first last apart noSeparator)
          (fun _ impossible => nomatch impossible)
      | .clear separation =>
        match moved.checkClosedBoundary separation with
        | .inventoryUnresolved failure =>
          .boundaryUnresolved chord sides moved separation (.inventoryUnresolved failure)
            (fun _ impossible => nomatch impossible)
        | .pairUnresolved first last failure =>
          .boundaryUnresolved chord sides moved separation (.pairUnresolved first last failure)
            (fun _ impossible => nomatch impossible)
        | .ready boundary => .ready ⟨chord, sides, moved, boundary⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactArc.PivotCut.KeptWall.WallTrace
