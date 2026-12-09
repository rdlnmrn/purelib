module

public import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Winding
import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk.Loop
import Purelib.Riemann.Paths.PreparedPathWinding
import Purelib.Polynomial.Winding.Polygon.Power
import Purelib.Polynomial.Winding.Polygon.Normalized
import Purelib.Data.Nat.Subtraction

/-!
# Integer winding of the original returned power-root lift

A returned original grid lift retains its root polygon, synchronized base
polygon and positive common floor. Their existing closed homotopy and phase
formulas construct an integer winding witness for those same saved samples.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Lift

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Winding.Polygon
open Purelib.Riemann.Paths

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}
  {bank : EdgeBank frames} {start middle : Gaussian.Basic.Canonical}
  {edge : Walks.Edge grid start middle} {walk : Walks.Walk grid middle start} {sheet : Fin degree.value}

/-- Returning to the original retained sheet makes the same loop's raw winding a degree multiple.

The actual saved root polygon supplies its closed phase and all positive-power
comparison formulas from its original common floor. Their integer winding
witness belongs to this same returned lift; no reference circuit, new root
selection or independently supplied homotopy is used.
-/
theorem returned_winding_multiple (lifted : Lift bank edge walk sheet)
    (returned : lifted.target = sheet) :
    ∃ turns : Int,
      PreparedPathWinding.ClearPath.rawWinding (Walks.Walk.cons edge walk).path =
        (degree.value : Int) * (4 * turns) := by
  let normal := Normalized.ofPhaseFormula Monomial.Coordinate.coordinatePolynomial
    lifted.base lifted.vertices (lifted.closed_phase returned )
  have formula := Winding.Polygon.Power.ClosedPositivePowerFormula.ofEdges
    lifted.base lifted.vertices lifted.floor lifted.floor_positive
    (fun rootEdge member _time inside =>
      lifted.closed_edge_normSq_lower returned rootEdge member inside) (degree.value - 1)
  have powered := Winding.Polygon.Power.closedRaw_coordinatePositivePower
    lifted.base lifted.vertices (degree.value - 1) formula
  have degreeRead : degree.value - 1 + 1 = degree.value :=
    Nat.Subtraction.sub_add_cancel degree.positive
  have rootWinding := powered.trans
    (congrArg (fun count : Nat => (count : Int) *
      Basic.closedRaw Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices) degreeRead)
  exact ⟨normal.winding, lifted.closed_base_winding.symm.trans
    ((lifted.closed_raw returned).trans
      (rootWinding.trans (congrArg (fun value : Int => (degree.value : Int) * value) normal.raw_eq)))⟩

end Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
