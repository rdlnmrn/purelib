module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift.Endpoints
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Connector
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Grid.EdgeBank.Lift
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.Edge
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Winding.Polygon.Phase
import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Geometry.Rational.Polygon.Chain.Edges
import Purelib.Geometry.Rational.Affine
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.Membership

/-! Consecutive signed root polygons retain their original endpoint fibres,
indices and program comparisons. Their common cached grid vertex composes
those comparisons for all four orientation pairs, constructing the same
constant-base connector and its positive whole-chord coordinate bound.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.EdgeBank.Connection.Lift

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
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
  {frames : FrameBank grid degree} {start middle finish : Gaussian.Basic.Canonical}
  {sheet : Fin degree.value}

/-- Consecutive signed endpoint roots agree through their same cached grid vertex and original shared label.

Both retained endpoint comparisons read the original raw transport rows.
Their common grid-frame program has the incoming lift's cached final
label, including reverse orientation's original inverse selection.
-/
def corner_equivalent (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target) :
    NamedEquivalent
      ((((terminal first incoming).frame.owners (terminalIndex first incoming)).value
        (terminal first incoming).original.1).name)
      ((((source last outgoing).frame.owners (sourceIndex last outgoing)).value
        (source last outgoing).original.1).name) :=
  (terminal_equivalent first incoming).trans (source_equivalent last outgoing).symm

/-- Every pair of signed grid transports constructs its actual rational corner homotopy internally.

The actual incoming polygon terminal and outgoing polygon base retain
their original endpoint fibres and indices. The stored program comparisons
and original segment endpoint laws supply the constant-base comparison;
no orientation case requires another preparation or analytic witness.
-/
theorem corner_homotopy (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Polygon.Chain.terminal incoming.base incoming.vertices) outgoing.base middle middle := by
  have raw := Budget.FibreAt.connector_homotopy_of_eq (terminal first incoming) (source last outgoing)
    (congrArg polynomial.eval (first.final_point.trans last.initial_point.symm))
    (terminalIndex first incoming) (sourceIndex last outgoing) (corner_equivalent first last incoming outgoing)
    middle (congrArg polynomial.eval first.final_point.symm)
  exact (congrArg₂ (fun source target =>
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      source target middle middle) (endpoint first incoming) (base_eq last outgoing)).mpr raw

/-- The entire connector between consecutive signed root polygons retains a positive floor from their original budgets.

Both original preparation radii are retained. Their minimum coordinate
floor applies at every point of the same actual chord, independently of
the two edge orientations or the ordering of their radii.
-/
theorem corner_normSq_lower (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (Polygon.Chain.terminal incoming.base incoming.vertices)
          (outgoing.base - Polygon.Chain.terminal incoming.base incoming.vertices) time) := by
  have raw := Budget.FibreAt.connector_normSq_lower_of_eq (terminal first incoming) (source last outgoing)
    (congrArg polynomial.eval (first.final_point.trans last.initial_point.symm))
     (terminalIndex first incoming) (sourceIndex last outgoing)
    (corner_equivalent first last incoming outgoing) inside
  exact (congrArg₂ (fun source target =>
    min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Affine.line source (target - source) time))
        (endpoint first incoming) (base_eq last outgoing)).mpr raw

/-- Prepend an actual signed root word and its connector to a synchronized continuation from the next retained root.

The continuation may contain further original edges and connectors. Both
words start at the outgoing lift's same cached root and base point, so the
original corner comparison applies without rebuilding that lift.
-/
theorem prepend_homotopy (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target)
    {rootVertices baseVertices : List Gaussian.Basic.Canonical}
    (continuation : Comparison.ChainHomotopyFormula
      (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      outgoing.base rootVertices outgoing.basePoint baseVertices) :
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      incoming.base (incoming.vertices ++ outgoing.base :: rootVertices)
      incoming.basePoint (incoming.baseVertices ++ outgoing.basePoint :: baseVertices) := by
  have corner := (congrArg₂ (fun first last =>
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Polygon.Chain.terminal incoming.base incoming.vertices) outgoing.base first last)
        incoming.base_endpoint.symm outgoing.basePoint_eq.symm).mp (corner_homotopy first last incoming outgoing)
  exact incoming.homotopy.append (.cons corner continuation)

/-- Concatenate the actual signed sample polygons and their constructed connector into one synchronized homotopy.

The inserted root edge joins the original incoming terminal to the outgoing
cached base. Its base edge repeats the same original grid vertex, retaining
both complete sample words in order and their original endpoint geometry.
-/
theorem append_homotopy (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target) :
    Comparison.ChainHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      incoming.base (incoming.vertices ++ outgoing.base :: outgoing.vertices)
      incoming.basePoint (incoming.baseVertices ++ outgoing.basePoint :: outgoing.baseVertices) :=
  prepend_homotopy first last incoming outgoing outgoing.homotopy

/-- Prepending a retained signed root word and connector preserves a supplied common bound on its continuation.

The same bound pays both original edge budgets and every edge of the
continuation. Ordered concatenation preserves each incoming, connector and
continuation occurrence without changing any retained root label.
-/
theorem prepend_edge_normSq_lower (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target)
    {bound : Fraction.Rational} (firstBound : bound ≤ first.entry.transport.budget.rootQuadranceFloor)
    (lastBound : bound ≤ last.entry.transport.budget.rootQuadranceFloor)
    {vertices : List Gaussian.Basic.Canonical}
    (continuation : ∀ edge ∈ Polygon.Chain.edges outgoing.base vertices,
      ∀ time : Fraction.Rational, 0 ≤ time ∧ time ≤ 1 →
        bound ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time))
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges incoming.base (incoming.vertices ++ outgoing.base :: vertices))
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    bound ≤ Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) := by
  rewrite [Polygon.Chain.edges_append] at member
  rcases List.Membership.mem_append.mp member with member | member
  · exact firstBound.trans (incoming.edge_normSq_lower edge member inside)
  · change edge ∈ (Polygon.Chain.terminal incoming.base incoming.vertices, outgoing.base) ::
      Polygon.Chain.edges outgoing.base vertices at member
    rcases List.Membership.mem_cons.mp member with same | member
    · cases same
      exact (Fraction.Order.Basic.le_min firstBound lastBound).trans
        (corner_normSq_lower first last incoming outgoing inside)
    · exact continuation edge member time inside

/-- Every edge of the two actual signed sample words and their connector retains one positive common coordinate floor.

The retained minimum bounds each original edge budget. Ordered edge
concatenation distinguishes incoming, connector and outgoing occurrences,
so the same bound covers stationary and repeated edges without reindexing.
-/
theorem append_edge_normSq_lower (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Polygon.Chain.edges incoming.base (incoming.vertices ++ outgoing.base :: outgoing.vertices))
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq (Affine.line edge.1 (edge.2 - edge.1) time) :=
  prepend_edge_normSq_lower first last incoming outgoing
    (Fraction.Order.Basic.min_le_left _ _) (Fraction.Order.Basic.min_le_right _ _)
    (fun edge member _ inside => (Fraction.Order.Basic.min_le_right _ _).trans
      (outgoing.edge_normSq_lower edge member inside)) edge member inside

/-- Construct a finite phase telescope on both original signed root words and their internally certified connector.

The two retained numerical budgets supply one common positive floor.
The actual concatenated root word is materialized once before constructing
its edge family, and all three kinds of original edges reuse that floor.
-/
def append_phase (first : Connection frames start middle) (last : Connection frames middle finish)
    (incoming : Lift first sheet) (outgoing : Lift last incoming.target) :
    Phase.ChainPhaseFormula Monomial.Coordinate.coordinatePolynomial incoming.base
      (incoming.vertices ++ outgoing.base :: outgoing.vertices) :=
  let vertices := incoming.vertices ++ outgoing.base :: outgoing.vertices
  let floor := min first.entry.transport.budget.rootQuadranceFloor last.entry.transport.budget.rootQuadranceFloor
  Phase.ChainPhaseFormula.ofEdges Monomial.Coordinate.coordinatePolynomial incoming.base vertices
    (fun edge member =>
      { bound := floor
        positive := Fraction.Order.Basic.lt_min first.entry.transport.budget.rootQuadranceFloor_positive
          last.entry.transport.budget.rootQuadranceFloor_positive
        lower := by
          intro time inside
          have lower := append_edge_normSq_lower first last incoming outgoing edge member inside
          simpa only [-eq_self, -iff_self, Path.Components.eval_pathReal, Path.Components.eval_pathImag,
            Monomial.Coordinate.coordinatePolynomial_eval, Gaussian.Norm.Basic.normSq] using lower })

end Purelib.RootIsolation.Power.Grid.EdgeBank.Connection.Lift
