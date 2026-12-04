module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLift
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

/-! # The actual finite sequence of adjacent raw and calibrated contact chords -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison (RaySquare)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

variable (level height : Sparse Rational 2) (grid : Quadrature) (last : Canonical)

/-- The prepared word keeps every actual forward scan with its directed endpoints. -/
@[expose] public def ContactChordWord : Canonical → List Canonical → Type
  | first, [] => ContactChordSquare level height grid first last
  | first, middle :: remaining =>
    ContactChordSquare level height grid first middle × ContactChordWord middle remaining

namespace ContactChordWord

/-- All original adjacent attempts, with a final comparison against the actual ending tag. -/
@[expose] public def Attempts : Canonical → List Canonical → Type
  | first, [] => ContactChordSquare.Check level height grid first last
  | first, next :: tail => ContactChordSquare.Check level height grid first next × Attempts next tail

/-- Run every original comparison once in the actual chronological order. -/
public def read : ∀ (first : Canonical) (inside : List Canonical), Attempts level height grid last first inside
  | first, [] => ContactChordSquare.read level height grid first last
  | first, next :: tail => ⟨ContactChordSquare.read level height grid first next, read next tail⟩

variable {level height grid last}

/-- Adopt the exact scans in the attempted word when every retained original chord is ready. -/
public def ready? : {first : Canonical} → {inside : List Canonical} →
    Attempts level height grid last first inside → Option (ContactChordWord level height grid last first inside)
  | _, [], .inl scan => some scan
  | _, [], .inr _ => none
  | _, _ :: _, ⟨.inr _, _⟩ => none
  | _, _ :: _, ⟨.inl scan, later⟩ => (ready? later).map (fun tail => (scan, tail))

variable {first : Canonical} {inside : List Canonical}

/-- The first original endpoint connector scan. -/
public def entryScan : {first : Canonical} → {inside : List Canonical} →
    ContactChordWord level height grid last first inside →
    Comparison (Comparison.raySegment (contactRawRay level first) (contactFrameJet level height grid first).1) 1
  | _, [], scan => RaySquare.entry scan
  | _, _ :: _, ⟨scan, _⟩ => RaySquare.entry scan

/-- The final original endpoint connector scan. -/
public def exitScan : {first : Canonical} → {inside : List Canonical} →
    ContactChordWord level height grid last first inside →
    Comparison (Comparison.raySegment (contactRawRay level last) (contactFrameJet level height grid last).1) 1
  | _, [], scan => RaySquare.exit scan
  | _, _ :: _, ⟨_, later⟩ => exitScan later

/-- The ordered finite sum of complete original raw segment turns. -/
@[expose] public def rawTurn : {first : Canonical} → {inside : List Canonical} →
    ContactChordWord level height grid last first inside → Lifted (1 : Rational)
  | _, [], scan => (RaySquare.raw scan).traversal.turn
  | _, _ :: _, ⟨scan, later⟩ => Lifted.compose (RaySquare.raw scan).traversal.turn (rawTurn later)

/-- The ordered finite sum of complete actual affine framed segment turns. -/
@[expose] public def framedTurn : {first : Canonical} → {inside : List Canonical} →
    ContactChordWord level height grid last first inside → Lifted (1 : Rational)
  | _, [], scan => (RaySquare.framed scan).traversal.turn
  | _, _ :: _, ⟨scan, later⟩ => Lifted.compose (RaySquare.framed scan).traversal.turn (framedTurn later)

/-- The actual chained frame squares telescope to the first and last original connector scans.

Independent scans of every common connector have the same complete
lifted turn because they use the literal same retained endpoint pair.
Every signed framed and native segment occurrence remains in the sums.
-/
public theorem turn_eq (actual : ContactChordWord level height grid last first inside) :
    Lifted.compose (entryScan actual).traversal.turn (framedTurn actual) =
      Lifted.compose (rawTurn actual) (exitScan actual).traversal.turn := by
  induction inside generalizing first with
  | nil => exact RaySquare.turn_eq actual
  | cons middle tail retained =>
    let scan := actual.1
    let later := actual.2
    have shared := (RaySquare.exit scan).turn_eq (entryScan later)
    change Lifted.compose (RaySquare.entry scan).traversal.turn
        (Lifted.compose (RaySquare.framed scan).traversal.turn (framedTurn later)) =
      Lifted.compose (Lifted.compose (RaySquare.raw scan).traversal.turn (rawTurn later))
        (exitScan later).traversal.turn
    rw [← Lifted.compose_assoc, RaySquare.turn_eq scan, Lifted.compose_assoc, shared,
      retained later, ← Lifted.compose_assoc]

end ContactChordWord

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)
variable (height : Sparse Rational 2) (grid : Quadrature)

/-- Every original segment and both original port connections contribute their actual bounded attempt. -/
public def readChordWord : ContactChordWord.Attempts level height grid
    (piece.port true).tag (piece.port false).tag saved.chordInteriorTags :=
  ContactChordWord.read level height grid (piece.port true).tag (piece.port false).tag saved.chordInteriorTags

end ContactArcSchedule

end Purelib.Geometry.Surfaces.Implicit.Graph
