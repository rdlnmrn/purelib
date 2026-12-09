module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Walk
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Endpoints
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Connector
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Polynomial.Winding.Polygon.Basic
import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Geometry.Rational.Affine
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic

/-! A returned original grid loop closes its actual saved root polygon.
Its first and last original prepared fibres compare through the same
cached grid vertex and returned label. That retained comparison constructs
the closing edge, complete closed homotopy and positive phase telescope.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Lift

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon
open Purelib.Approximation.Gaussian.Equivalence
open Frame.Preparation.Segment

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree} {frames : FrameBank grid degree}
  {bank : EdgeBank frames} {start middle : Gaussian.Basic.Canonical}
  {edge : Walks.Edge grid start middle} {walk : Walks.Walk grid middle start} {sheet : Fin degree.value}

/-- A returned original sheet identifies the saved loop's actual terminal and initial root programs.

Both names keep their original prepared fibres and selected indices. The
same grid vertex frame supplies the common original label; equality
transport preserves the stored endpoint comparisons without reselection.
-/
def closing_equivalent (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet) :
    NamedEquivalent
      (((lifted.terminal.fibre.frame.owners lifted.terminal.index).value lifted.terminal.fibre.original.1).name)
      ((((Connection.Lift.source lifted.head.connection lifted.head.samples).frame.owners
        (Connection.Lift.sourceIndex lifted.head.connection lifted.head.samples)).value
        (Connection.Lift.source lifted.head.connection lifted.head.samples).original.1).name) := by
  have last := Connection.Lift.terminal_equivalent lifted.terminal.connection lifted.terminal.samples
  have labelName := congrArg (fun index : Fin degree.value =>
    (((frames.rootFrame start lifted.head.connection.vertices.1).owners index).value
      (frames.nonzero start lifted.head.connection.vertices.1)).name) returned
  exact (last.transport rfl labelName).trans
    (Connection.Lift.source_equivalent lifted.head.connection lifted.head.samples).symm

/-- The returned saved loop constructs its actual final root connector and synchronized closing base edge.

The same cached endpoint fibres and their returned original grid label
supply the root comparison. Both base endpoints are the original loop
vertex, so no closing homotopy or analytic clearance is supplied.
-/
theorem closing_homotopy (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices) lifted.base
      (Polygon.Chain.terminal lifted.basePoint lifted.baseVertices) lifted.basePoint := by
  have raw := Budget.FibreAt.connector_homotopy_of_eq lifted.terminal.fibre
    (Connection.Lift.source lifted.head.connection lifted.head.samples)
    (congrArg polynomial.eval (lifted.terminal.connection.final_point.trans lifted.head.connection.initial_point.symm))
    lifted.terminal.index (Connection.Lift.sourceIndex lifted.head.connection lifted.head.samples)
    (closing_equivalent lifted returned) start (congrArg polynomial.eval lifted.terminal.connection.final_point.symm)
  have roots := (congrArg₂ (fun source target =>
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      source target start start) lifted.endpoint
        (Connection.Lift.base_eq lifted.head.connection lifted.head.samples)).mpr raw
  exact (congrArg₂ (fun source target =>
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Polygon.Chain.terminal lifted.base lifted.vertices) lifted.base source target)
        lifted.base_endpoint lifted.basePoint_eq).mpr roots

/-- A returned saved loop constructs the complete closed comparison of its original root and base polygons. -/
theorem closed_homotopy (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet) :
    Comparison.ClosedHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      lifted.base lifted.vertices lifted.basePoint lifted.baseVertices :=
  lifted.homotopy.append (.cons (closing_homotopy lifted returned) (.nil _ _))

/-- Every point of the returned loop's actual closing root edge retains its same cached positive coordinate floor.

The cached common floor pays both original endpoint preparation budgets.
Their stored root-program comparison pays the whole closing chord without
folding the walk or refining either endpoint again.
-/
theorem closing_normSq_lower (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet)
     {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    lifted.floor ≤ Gaussian.Norm.Basic.normSq
      (Affine.line (Polygon.Chain.terminal lifted.base lifted.vertices)
        (lifted.base - Polygon.Chain.terminal lifted.base lifted.vertices) time) := by
  have raw := Budget.FibreAt.connector_normSq_lower_of_eq lifted.terminal.fibre
    (Connection.Lift.source lifted.head.connection lifted.head.samples)
    (congrArg polynomial.eval (lifted.terminal.connection.final_point.trans lifted.head.connection.initial_point.symm))
     lifted.terminal.index (Connection.Lift.sourceIndex lifted.head.connection lifted.head.samples)
    (closing_equivalent lifted returned) inside
  have paid := (Fraction.Order.Basic.le_min lifted.floor_le_terminal lifted.floor_le_head).trans raw
  exact (congrArg₂ (fun source target =>
    lifted.floor ≤ Gaussian.Norm.Basic.normSq (Affine.line source (target - source) time))
      lifted.endpoint (Connection.Lift.base_eq lifted.head.connection lifted.head.samples)).mpr paid

/-- Every original or closing edge of the returned root polygon retains one same cached positive coordinate floor.

The original saved word supplies its own edge bounds. Its appended return
edge consumes the same first and last preparation budgets, so the common
floor covers the complete original edge list and its closing occurrence.
-/
theorem closed_edge_normSq_lower (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet)
     (rootEdge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : rootEdge ∈ Polygon.Chain.edges lifted.base (lifted.vertices ++ [lifted.base]))
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    lifted.floor ≤ Gaussian.Norm.Basic.normSq (Affine.line rootEdge.1 (rootEdge.2 - rootEdge.1) time) := by
  rewrite [Polygon.Chain.edges_append] at member
  rcases List.Membership.mem_append.mp member with member | member
  · exact lifted.edge_normSq_lower rootEdge member inside
  · change rootEdge ∈ [(Polygon.Chain.terminal lifted.base lifted.vertices, lifted.base)] at member
    have same := List.Membership.mem_singleton.mp member
    cases same
    exact closing_normSq_lower lifted returned inside

/-- The returned original root polygon constructs its complete finite phase telescope, including the closing edge.

The cached joined word is closed once by its same original base. One
retained positive floor supplies every edge certificate, including the
internally constructed connector at the returned original label.
-/
def closed_phase (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet)
     :
    Phase.ClosedPhaseFormula Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices :=
  let vertices := lifted.vertices ++ [lifted.base]
  let floor := lifted.floor
  Phase.ChainPhaseFormula.ofEdges Monomial.Coordinate.coordinatePolynomial lifted.base vertices
    (fun rootEdge member =>
      { bound := floor
        positive := lifted.floor_positive
        lower := by
          intro time inside
          have lower := closed_edge_normSq_lower lifted returned rootEdge member inside
          simpa only [-eq_self, -iff_self, Path.Components.eval_pathReal, Path.Components.eval_pathImag,
            Monomial.Coordinate.coordinatePolynomial_eval, Gaussian.Norm.Basic.normSq] using lower })

/-- The actual closed base and powered root polygons have equal retained integer raw winding. -/
theorem closed_raw (lifted : Lift bank edge walk sheet) (returned : lifted.target = sheet) :
    Basic.closedRaw polynomial lifted.basePoint lifted.baseVertices =
      Basic.closedRaw (Coordinate.coordinatePositivePower (degree.value - 1)) lifted.base lifted.vertices :=
  Comparison.closedRaw_eq_of_homotopy _ _ _ _ _ _ (closed_homotopy lifted returned)

end Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
