module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenFillingRead
public import Purelib.Data.Fin.Check
public import Purelib.Data.Vector.Dependent

/-! # Paid and unresolved whole Green requests on one original trimmed filling -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin (Check)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

/-- An exposed piece is on the actual original root face, or has zero span and therefore no flux. -/
@[expose] public def OnRoot (root : Box) (side : Occurrence) : Prop :=
  side.2.span.width = 0 ∨
    (side.2.clock = faceCoordinate side.2.axis.other root side.2.upper ∧
      side.2.span.Refines (axisSpan side.2.axis root))

/-- Test the exact physical line and incidence of an exposed original side. -/
public instance (root : Box) (side : Occurrence) : Decidable (OnRoot root side) := by
  unfold OnRoot
  infer_instance

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.FillingSide

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {grid : Quadrature} {original : Observation mesh (graphGaussianPeriodSource height grid)} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

/-- Read the exact original indexed Green geometry only when its finite checks all succeeded. -/
public def GreenArcCheck.ready? {index : Fin cycle.word.length} :
    GreenArcCheck saved index → Option (GreenArc saved index)
  | .ready arc _ => some arc
  | .clockUnresolved .. | .windowUnresolved .. | .edgeUnresolved .. | .terminalUnresolved .. => none

/-- Keep all actual original indexed arc attempts before any global budget decision. -/
public abbrev GreenArcAttempts :=
  DependentVector (fun index : Fin cycle.word.length => GreenArcCheck saved index)

set_option genInjectivity false in
/-- A whole finite request retains the actual original failure or the exact measured and sewn Green comparison.

The budget applies to the observed finite original mask and boundary
value. A nonzero exposed original root edge remains in that value.
-/
public inductive GreenOutcome (spatial : Quadrature) (overlayDepth : Nat) (budget : Rational)
  | areaSupportUnresolved (index : Fin bank.rows.length) (missing : index ∉ cycle.order)
  | areaClockUnresolved (index : Fin cycle.word.length) (failed : ¬ (saved.arcs.get index).clock?.isSome = true)
  | arcUnresolved (area : AreaRetag saved spatial.depth) (attempts : GreenArcAttempts saved)
      (original : ∀ index, attempts.get index = saved.checkGreenArc index)
      (index : Fin cycle.word.length) (failed : ¬ ((attempts.get index).ready? saved).isSome = true)
  | interiorExposed (read : GreenReading saved spatial overlayDepth) (index : Fin read.sewn.exposed.length)
      (inside : ¬ FillingSide.OnRoot root (read.sewn.exposed.get index))
  | budgetUnresolved (read : GreenReading saved spatial overlayDepth)
      (rootSides : ∀ index : Fin read.sewn.exposed.length, FillingSide.OnRoot root (read.sewn.exposed.get index))
      (charge : Rational) (actual : charge = read.allowance) (exceeds : budget < charge)
  | paid (read : GreenReading saved spatial overlayDepth)
      (rootSides : ∀ index : Fin read.sewn.exposed.length, FillingSide.OnRoot root (read.sewn.exposed.get index))
      (charge : Rational) (actual : charge = read.allowance) (within : charge ≤ budget)

/-- Run the original area, arc, and exposed-root checks and compare their payment to the budget. -/
public def requestGreen (spatial : Quadrature) (overlayDepth : Nat) (budget : Rational) (_positive : 0 < budget) :
    GreenOutcome saved spatial overlayDepth budget :=
  match saved.readAreaRetag spatial.depth with
  | .supportUnresolved index missing => .areaSupportUnresolved index missing
  | .clockUnresolved index failed => .areaClockUnresolved index failed
  | .ready area =>
    let attempts := DependentVector.ofFn (fun index => saved.checkGreenArc index)
    match Check.check (fun index : Fin cycle.word.length => ((attempts.get index).ready? saved).isSome = true) with
    | .invalid index failed => .arcUnresolved area attempts (DependentVector.ofFn_get _) index failed
    | .valid complete =>
      let read := readGreen area (fun index => ((attempts.get index).ready? saved).get (complete index)) overlayDepth
      match Check.check (fun index : Fin read.sewn.exposed.length =>
          FillingSide.OnRoot root (read.sewn.exposed.get index)) with
      | .invalid index inside => .interiorExposed read index inside
      | .valid rootSides =>
        let charge := read.allowance
        if within : charge ≤ budget then .paid read rootSides charge rfl within
        else .budgetUnresolved read rootSides charge rfl (Arithmetic.lt_of_not_ge_direct within)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
