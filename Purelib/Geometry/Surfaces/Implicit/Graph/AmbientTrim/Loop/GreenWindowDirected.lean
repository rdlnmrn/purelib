module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenWindow
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenCartesian
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Data.Fin.Check
-- These retained bodies identify the original chart, side, period and chord operators.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillChart
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenChart
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordRetag
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source.Variation
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Tactic.Ring

/-! # The original physical chords of a retained contact window's directed Green boundary -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Data.List.Rat.Linear (sum_swap sum_congr sum_mul_right)
open Purelib.Data.List.OfFn.Basic (map_ofFn)
open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Interval.Bisection (midpoint)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric.Curvature.Expressions.Density
open Purelib.Geometry.Plane.RationalForm (value)
open Purelib.Geometry.Plane.RationalForm.Green (directedReading)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box (affineCoefficient)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (FilledWindow point pivotSpan windowMap_defined)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {window : Bounds} (saved : FilledWindow piece window rootDepth)

/-- The original positive window has the directed chord, exit cut, kept wall and returning entry cut. -/
@[expose] public def contactWindowEdge (side : Fin 4) : Canonical × Canonical :=
  let first := point piece window.lower (midpoint saved.tube.anchor.interval)
  let last := point piece window.upper (midpoint saved.last.interval)
  let kept := if (piece.port false).rising then (pivotSpan piece).lower else (pivotSpan piece).upper
  let right := point piece window.upper kept
  let left := point piece window.lower kept
  if side.val = 0 then ⟨first, last⟩
  else if side.val = 1 then ⟨last, right⟩
  else if side.val = 2 then ⟨right, left⟩
  else ⟨left, first⟩

/-- The retained physical map restricted to the existing positive directed side clock. -/
private def sourceSide (side : Fin 4) : RationalMap :=
  (contactWindowMap saved).compose (Boundary.clock saved.strip side)

/-- The affine coordinate matrix of the actual two contact edge endpoints. -/
private def edgeMatrix (side : Fin 4) : Matrix Rational :=
  let edge := contactWindowEdge saved side
  let delta := edge.2 - edge.1
  ⟨delta.re, 0, delta.im, 0⟩

/-- The original edge endpoints give its finite candidate affine map. -/
private def edgeMap (side : Fin 4) : RationalMap :=
  let first := (contactWindowEdge saved side).1
  RationalMap.Affine.ofMatrix (edgeMatrix saved side) ⟨first.re, first.im⟩

/-- Each original restricted coordinate has the exact affine endpoint coefficient identity. -/
public def ContactWindowEdgeIdentity (side : Fin 4) : Prop :=
  (sourceSide saved side).x.Identity (edgeMap saved side).x ∧
    (sourceSide saved side).y.Identity (edgeMap saved side).y

/-- Check the two original coefficient tables of all four directed edges and retain any bad side index. -/
public def checkContactWindowEdges : Check (ContactWindowEdgeIdentity saved) :=
  @Check.check 4 (ContactWindowEdgeIdentity saved) (fun _ => inferInstanceAs (Decidable (_ ∧ _)))

/-- The retained physical window map has its original defined coordinate domains. -/
private theorem contactWindow_defined (native : Point Rational) : (contactWindowMap saved).Defined native := by
  unfold contactWindowMap
  exact RationalMap.compose_defined _ _ _ ((saved.strip.forward_unit rfl rfl).defined native)
    (windowMap_defined piece _)

attribute [local irreducible] contactWindowMap contactWindowEdge in
/-- A finite affine table identity supplies the actual side point and transformed chart velocity. -/
private theorem edge_read (side : Fin 4) (certificate : ContactWindowEdgeIdentity saved side) (time : Rational) :
    let edge := contactWindowEdge saved side
    let native := Boundary.parameter saved.strip side time
    let chart := RationalMap.Expressions.ofMap (contactWindowMap saved)
    let image := (contactWindowMap saved).eval native
    let velocity := transform (Matrix.RationalFunctions.eval (environment native) chart.jacobian)
      (Boundary.velocity saved.strip side)
    (⟨image.x, image.y⟩ : Canonical) = Affine.line edge.1 (edge.2 - edge.1) time ∧
      (⟨velocity.x, velocity.y⟩ : Canonical) = edge.2 - edge.1 := by
  let parameter : Point Rational := ⟨time, 0⟩
  let edge := contactWindowEdge saved side
  let delta := edge.2 - edge.1
  let clock := Boundary.clock saved.strip side
  let native := clock.eval parameter
  let chart := RationalMap.Expressions.ofMap (contactWindowMap saved)
  let sourceExpr := RationalMap.Expressions.ofMap (sourceSide saved side)
  let lineExpr := RationalMap.Expressions.ofMap (edgeMap saved side)
  have clockDefined : clock.Defined parameter := RationalMap.Affine.defined _ _ _
  have mapDefined := contactWindow_defined saved native
  have sourceDefined := RationalMap.compose_defined (contactWindowMap saved) clock parameter clockDefined mapDefined
  have lineDefined : (edgeMap saved side).Defined parameter := RationalMap.Affine.defined _ _ _
  have samePoint : (sourceSide saved side).eval parameter = (edgeMap saved side).eval parameter :=
    Point.ext (certificate.1.eval _ sourceDefined.1 lineDefined.1)
      (certificate.2.eval _ sourceDefined.2 lineDefined.2)
  have sameImage : (contactWindowMap saved).eval native = (edgeMap saved side).eval parameter :=
    (RationalMap.compose_eval (contactWindowMap saved) clock parameter clockDefined mapDefined).symm.trans samePoint
  have clockJacobian := RationalMap.Affine.jacobian _ _ (map := clock) rfl
    (RationalMap.Expressions.ofMap clock) parameter
  have lineJacobian := RationalMap.Affine.jacobian (edgeMatrix saved side) ⟨edge.1.re, edge.1.im⟩ rfl
    lineExpr parameter
  have sourceJacobian := RationalMap.Expressions.jacobian_compose chart (RationalMap.Expressions.ofMap clock)
    sourceExpr parameter clockDefined mapDefined
  rw [clockJacobian] at sourceJacobian
  let a := Matrix.RationalFunctions.eval (environment parameter) sourceExpr.jacobian
  let b := Matrix.RationalFunctions.eval (environment parameter) lineExpr.jacobian
  have first : a.a = b.a := by
    unfold a b
    rw [sourceExpr.jacobian_eq, lineExpr.jacobian_eq, sourceExpr.first_eq 0 0, lineExpr.first_eq 0 0]
    exact certificate.1.derivative_eval 0 _ sourceDefined.1 lineDefined.1
  have second : a.c = b.c := by
    unfold a b
    rw [sourceExpr.jacobian_eq, lineExpr.jacobian_eq, sourceExpr.first_eq 0 1, lineExpr.first_eq 0 1]
    exact certificate.2.derivative_eval 0 _ sourceDefined.2 lineDefined.2
  have firstColumn := (congrArg Matrix.a sourceJacobian).symm.trans (first.trans (congrArg Matrix.a lineJacobian))
  have secondColumn := (congrArg Matrix.c sourceJacobian).symm.trans (second.trans (congrArg Matrix.c lineJacobian))
  dsimp only
  rw [Boundary.parameter_eq_clock, Boundary.velocity_eq_point]
  refine ⟨?_, ?_⟩
  · change (⟨((contactWindowMap saved).eval native).x, ((contactWindowMap saved).eval native).y⟩ : Canonical) = _
    rw [sameImage]
    unfold edgeMap
    rw [RationalMap.Affine.eval]
    apply Basic.ext <;>
      simp only [-eq_self, edgeMatrix, parameter, Point.Affine.translationPoint, transform, Affine.line,
        Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Cast.ofCoordinate_re, Cast.ofCoordinate_im] <;> ring1
  · let jac := Matrix.RationalFunctions.eval (environment native) chart.jacobian
    let dir := Boundary.displacement saved.strip side
    have colX : (transform jac (Boundary.point dir)).x = (Matrix.mul jac ⟨dir.re, 0, dir.im, 0⟩).a := rfl
    have colY : (transform jac (Boundary.point dir)).y = (Matrix.mul jac ⟨dir.re, 0, dir.im, 0⟩).c := rfl
    apply Basic.ext
    · change (transform jac (Boundary.point dir)).x = delta.re
      exact colX.trans firstColumn
    · change (transform jac (Boundary.point dir)).y = delta.im
      exact colY.trans secondColumn

/-- For every retained auxiliary slice the original native side uses exactly its directed physical affine integrand. -/
private theorem edge_coefficient (side : Fin 4) (certificate : ContactWindowEdgeIdentity saved side)
    (height : Sparse Rational 2) (auxiliary time : Rational) :
    let original := graphCurvature height
    let chart := RationalMap.Expressions.ofMap (contactWindowMap saved)
    let edge := contactWindowEdge saved side
    (Box.sideCoefficient saved.strip.box (Period.pulledForms chart original auxiliary) side time).re =
      affineCoefficient (periodConnection original auxiliary) edge.1 edge.2 time := by
  let original := graphCurvature height
  let chart := RationalMap.Expressions.ofMap (contactWindowMap saved)
  let forms := periodConnection original auxiliary
  let point := Boundary.parameter saved.strip side time
  let velocity := Boundary.velocity saved.strip side
  let edge := contactWindowEdge saved side
  let image := (contactWindowMap saved).eval point
  let action := transform (Matrix.RationalFunctions.eval (environment point) chart.jacobian) velocity
  have atSide := Boundary.parameter_eq saved.strip side time
  have alongSide := Boundary.velocity_eq saved.strip side
  have actual := edge_read saved side certificate time
  have physical := RationalMap.pullbackForm_value chart (RationalMap.composeForm_original _ forms)
    point velocity (contactWindow_defined saved point)
    (periodConnection_defined original auxiliary image (polynomialMetric_admitted height image))
  change (Box.sideCoefficient saved.strip.box (Period.pulledForms chart original auxiliary) side time).re = _
  have coeff := congrArg Canonical.re (Box.sideCoefficient_value saved.strip.box
    (Period.pulledForms chart original auxiliary) side time)
  dsimp only at coeff atSide alongSide actual
  rw [← atSide, ← alongSide] at coeff
  change _ = value (Period.pulledForms chart original auxiliary) point velocity at coeff
  change _ = value forms image action at physical
  rw [coeff, show value (Period.pulledForms chart original auxiliary) point velocity = _ from physical]
  unfold affineCoefficient
  dsimp only
  change value forms image action = _
  rw [← actual.1, ← actual.2]

/-- The original mapped Green boundary reads exactly the four physical edges checked from the same window. -/
public theorem periodContactWindowBoundary_edges (height : Sparse Rational 2) (grid clock : Quadrature)
    (checked : ∀ side, ContactWindowEdgeIdentity saved side) :
    periodContactWindowBoundary saved height grid clock = (List.ofFn fun side : Fin 4 =>
      let edge := contactWindowEdge saved side
      periodChordReading height grid clock edge.1 edge.2).sum := by
  let original := graphCurvature height
  let chart := RationalMap.Expressions.ofMap (contactWindowMap saved)
  let edges := List.ofFn (fun side : Fin 4 => side)
  let values (side : Fin 4) (auxiliary : Rational) :=
    let edge := contactWindowEdge saved side
    ClockCell.taggedReading clock.cells (affineCoefficient (periodConnection original auxiliary) edge.1 edge.2)
  have enumeration (f : Fin 4 → Rational) : List.ofFn f = edges.map f := by
    unfold edges
    rw [map_ofFn]
    rfl
  have actual (auxiliary : Rational) :
      directedReading saved.strip.box (Period.pulledForms chart original auxiliary) clock.cells =
        (edges.map fun side => values side auxiliary).sum := by
    unfold directedReading
    rw [enumeration]
    apply sum_congr
    intro side _
    exact ClockCell.taggedReading_congr _ (fun spatial _ =>
      edge_coefficient saved side (checked side) height auxiliary spatial.start)
  unfold periodContactWindowBoundary graphMappedBoundary Period.directedPeriod
  rw [ClockCell.taggedReading_congr _ (last := fun auxiliary => (edges.map fun side => values side auxiliary).sum)
      (fun aux _ => actual aux.start)]
  have rearranged : ClockCell.taggedReading grid.cells (fun aux => (edges.map fun side => values side aux).sum) =
      (edges.map fun side => ClockCell.taggedReading grid.cells (values side)).sum := by
    unfold ClockCell.taggedReading
    let term (side : Fin 4) (cell : ClockCell) := cell.signedLength * values side cell.start
    calc
      _ = (grid.cells.map fun cell => (edges.map fun side => term side cell).sum).sum := by
        apply sum_congr
        intro cell _
        rw [Fraction.Field.mul_comm cell.signedLength, ← sum_mul_right]
        exact sum_congr _ _ edges (fun _ _ => by unfold term; ring1)
      _ = _ := sum_swap term edges grid.cells
  rw [rearranged, enumeration]
  simp only [Fraction.Field.div_eq_mul_inv_direct, ← sum_mul_right]
  apply sum_congr
  intro side _
  rfl

end Purelib.Geometry.Surfaces.Implicit.Graph
