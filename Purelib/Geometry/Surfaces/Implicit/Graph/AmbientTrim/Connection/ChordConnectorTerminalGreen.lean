module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.GreenChart
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Resolution
-- Match the actual retained area reading's stellar quadrature body.
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillTerminal
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # The actual mapped Green and independent radial midpoint readings of a terminal fill -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (TerminalCut ExitTriangle tubeBox pivotSpan)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle (UnitPoint coordinateDistance resolutionCount)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth rootDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {cut : TerminalCut piece rootDepth}
variable (saved : ExitTriangle piece cut)

/-- Every unit-square tag is mapped into the original enclosing triangle box. -/
private theorem triangleImage (triangle : Triangle) (physical : Box)
    (enclosed : ∀ point, triangle.Contains point → physical.Contains ⟨point.x, point.y⟩)
    {tag : Canonical} (inside : Box.unit.Contains tag) :
    let point := triangle.radialMap.eval ⟨tag.re, tag.im⟩
    physical.Contains ⟨point.x, point.y⟩ := by
  dsimp only
  rw [triangle.radialMap_eval]
  exact enclosed _ (triangle.radialPoint_contains ⟨tag.re, tag.im⟩
    ⟨inside.1, inside.2.1⟩ ⟨inside.2.2.1, inside.2.2.2⟩)

/-- The actual radial Jacobian stays between zero and the original triangle's double area. -/
private theorem triangleJacobian (triangle : Triangle) {tag : Canonical} (inside : Box.unit.Contains tag) :
    Fraction.abs (triangle.radialExpressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational))) ≤
      triangle.doubleArea := by
  rw [triangle.radialExpressions_determinant]
  have x : (0 : Rational) ≤ tag.re ∧ tag.re ≤ 1 := ⟨inside.1, inside.2.1⟩
  rw [abs_of_nonnegative (Arithmetic.mul_nonneg_direct x.1 triangle.doubleArea_positive.le)]
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct x.2 triangle.doubleArea_positive.le).trans_eq
    (Fraction.Field.one_mul _)

/-- The actual radial triangle map admits a graph Green fee, including its collapsed boundary edge. -/
public def periodTriangleGreen (triangle : Triangle) (physical : Box)
    (enclosed : ∀ point, triangle.Contains point → physical.Contains ⟨point.x, point.y⟩)
    (height : Sparse Rational 2) (grid clock : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧
      Fraction.abs (graphMappedArea Box.unit height triangle.radialExpressions grid clock.depth +
        graphMappedBoundary Box.unit height triangle.radialExpressions grid clock) ≤ fee} :=
  graphMappedGreen Box.unit height triangle.radialExpressions triangle.radialMap_unitDenominators
    physical (fun _ inside => triangleImage triangle physical enclosed inside) triangle.doubleArea
    (fun _ inside => triangleJacobian triangle inside) grid clock

/-- The real terminal triangle has a computed Green fee on its original map, even at the collapsed side. -/
public def periodTerminalGreen (height : Sparse Rational 2) (grid clock : Quadrature) :
    {fee : Rational // 0 ≤ fee ∧
      Fraction.abs (graphMappedArea Box.unit height saved.triangle.radialExpressions grid clock.depth +
        graphMappedBoundary Box.unit height saved.triangle.radialExpressions grid clock) ≤ fee} :=
  periodTriangleGreen saved.triangle (tubeBox piece piece.exitClock (pivotSpan piece))
    (fun _ inside => saved.contains inside) height grid clock

/-- The actual radial integrand reads the same physical source and original radial coordinate. -/
public def terminalRadialSource (height : Sparse Rational 2) (grid : Quadrature) : UnitPoint → Rational :=
  saved.triangle.radialSource (fun point _ => graphGaussianPeriodSource height grid ⟨point.x, point.y⟩)

/-- The original uniform Green anchor evaluates the same radial density, times the exact triangle area factor. -/
public def terminalAnchorSource (height : Sparse Rational 2) (grid : Quadrature) (tag : Canonical) : Rational :=
  let point := saved.triangle.radialPoint ⟨tag.re, tag.im⟩
  graphGaussianPeriodSource height grid ⟨point.x, point.y⟩ * (tag.re * saved.triangle.doubleArea)

/-- The actual lower anchors use the same original Gaussian source and radial Jacobian. -/
public theorem periodTerminalAnchor_eq (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat) :
    graphMappedArea Box.unit height saved.triangle.radialExpressions grid depth =
      (Mesh.uniform Box.unit depth).reading (terminalAnchorSource saved height grid) := by
  rw [graphMappedArea_eq]
  apply (Mesh.uniform Box.unit depth).reading_congr
  intro tag _
  unfold terminalAnchorSource
  dsimp only
  rw [saved.triangle.radialMap_eval, saved.triangle.radialExpressions_determinant]

/-- Pay the independent actual radial midpoint reading against the native lower-anchor reading.

The same radial function supplies both observations; its secant pays the
tag displacement inside the exact original dyadic cell. The retained
triangle's signed area factor multiplies the same bound.
-/
public theorem periodTerminalArea_sub_anchor_le (height : Sparse Rational 2) (grid : Quadrature) (depth : Nat)
    (slope : Rational) (nonnegative : 0 ≤ slope)
    (secant : ∀ first last : UnitPoint,
      Fraction.abs (terminalRadialSource saved height grid first - terminalRadialSource saved height grid last) ≤
        slope * coordinateDistance first.val last.val) :
    Fraction.abs (saved.areaReading (resolutionCount depth) (graphGaussianPeriodSource height grid) -
      graphMappedArea Box.unit height saved.triangle.radialExpressions grid depth) ≤
      saved.triangle.doubleArea * (slope * (1 / 2 : Rational) ^ depth) := by
  let original := terminalAnchorSource saved height grid
  let anchor := (Mesh.uniform Box.unit depth).observe original
  have exactAnchor : graphMappedArea Box.unit height saved.triangle.radialExpressions grid depth = anchor.total :=
    (periodTerminalAnchor_eq saved height grid depth).trans anchor.total_reading.symm
  let density (point : Point Rational) (_ : saved.triangle.Contains point) :=
    graphGaussianPeriodSource height grid ⟨point.x, point.y⟩
  have originalTag (tag : UnitPoint) : original ⟨tag.val.x, tag.val.y⟩ =
      saved.triangle.doubleArea * saved.triangle.radialSource density tag := by
    unfold original terminalAnchorSource Triangle.radialSource
    dsimp only [density]
    ring1
  have paid := saved.triangle.quadrature_sub_anchor_le depth density original anchor originalTag
    slope nonnegative secant
  let midpoint := saved.areaReading (resolutionCount depth) (graphGaussianPeriodSource height grid)
  have same := congrArg (fun amount : Rational => Fraction.abs (midpoint - amount)) exactAnchor
  exact same.trans_le paid

/-- Read the actual finite retag discrepancy directly from the original physical Gaussian observations. -/
public def periodTerminalMidpointAllowance (height : Sparse Rational 2) (grid clock : Quadrature) : Rational :=
  Fraction.abs (saved.areaReading (resolutionCount clock.depth) (graphGaussianPeriodSource height grid) -
    (Mesh.uniform Box.unit clock.depth).reading (terminalAnchorSource saved height grid))

/-- The retained finite retag allowance compares the actual midpoint and native anchor readings. -/
public theorem periodTerminalMidpointAllowance_eq (height : Sparse Rational 2) (grid clock : Quadrature) :
    periodTerminalMidpointAllowance saved height grid clock =
      Fraction.abs (saved.areaReading (resolutionCount clock.depth) (graphGaussianPeriodSource height grid) -
        graphMappedArea Box.unit height saved.triangle.radialExpressions grid clock.depth) := by
  rw [periodTerminalAnchor_eq]
  rfl

/-- The actual finite retag allowance has the same same-cell radial secant rate. -/
public theorem periodTerminalMidpointAllowance_le (height : Sparse Rational 2) (grid clock : Quadrature)
    (slope : Rational) (nonnegative : 0 ≤ slope)
    (secant : ∀ first last : UnitPoint,
      Fraction.abs (terminalRadialSource saved height grid first - terminalRadialSource saved height grid last) ≤
        slope * coordinateDistance first.val last.val) :
    periodTerminalMidpointAllowance saved height grid clock ≤
      saved.triangle.doubleArea * (slope * (1 / 2 : Rational) ^ clock.depth) := by
  rw [periodTerminalMidpointAllowance_eq]
  exact periodTerminalArea_sub_anchor_le saved height grid clock.depth slope nonnegative secant

/-- The actual midpoint area and mapped directed boundary satisfy an additive paid Green comparison. -/
public theorem periodTerminalGreen_midpoint (height : Sparse Rational 2) (grid clock : Quadrature) :
    Fraction.abs (saved.areaReading (resolutionCount clock.depth) (graphGaussianPeriodSource height grid) +
      graphMappedBoundary Box.unit height saved.triangle.radialExpressions grid clock) ≤
      (periodTerminalGreen saved height grid clock).val + periodTerminalMidpointAllowance saved height grid clock := by
  let m := saved.areaReading (resolutionCount clock.depth) (graphGaussianPeriodSource height grid)
  let a := graphMappedArea Box.unit height saved.triangle.radialExpressions grid clock.depth
  let b := graphMappedBoundary Box.unit height saved.triangle.radialExpressions grid clock
  have green := (periodTerminalGreen saved height grid clock).property.2
  change Fraction.abs (m + b) ≤ _
  rw [periodTerminalMidpointAllowance_eq, show m + b = a + b + (m - a) by ring1]
  exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct green le_rfl)

end Purelib.Geometry.Surfaces.Implicit.Graph
