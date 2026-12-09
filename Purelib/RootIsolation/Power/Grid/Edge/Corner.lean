module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Grid.Edge
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Connector

/-! At a common original grid vertex, the incoming terminal comparison and
outgoing source comparison share its same cached frame and label. Their
composition constructs the rational root connector without another root
preparation or caller-supplied analytic comparison.
-/

public section

namespace Purelib.RootIsolation.Power.Grid.FrameBank.EdgeTransport

open Purelib.RootIsolation.Power.Frame
open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding.Polygon
open Purelib.Approximation.Gaussian.Equivalence
open Frame.Preparation.Segment

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {grid : ClearGrid polynomial ambient} {degree : Nat.Positive.RootDegree}
  {frames : FrameBank grid degree} {start middle finish : Gaussian.Basic.Canonical}
  {firstEdge : Walks.Edge grid start middle} {lastEdge : Walks.Edge grid middle finish}
  {sheet : Fin degree.value}

/-- The actual retained corner roots agree through their common cached grid vertex and original endpoint label.

The incoming lift reads its stored terminal classification. The outgoing
transport reads its retained preparation row at that same cached label.
Equality transport only identifies the two views of the original vertex
frame; neither comparison selects or prepares another root.
-/
def corner_equivalent (first : EdgeTransport frames firstEdge) (last : EdgeTransport frames lastEdge)
    (incoming : Budget.Transport.Lift first.transport sheet) :
    NamedEquivalent
      (((incoming.terminal.frame.owners incoming.samples.finish).value incoming.terminal.original.1).name)
      (((last.transport.source.frame.owners incoming.target).value last.transport.source.original.1).name) :=
  (Budget.Transport.Lift.terminal_equivalent first.transport incoming).trans
    ((last.transport.source_equivalent incoming.target).transport
      ((frames.initialFrame_name lastEdge incoming.target).trans
        (frames.finalFrame_name firstEdge incoming.target).symm) rfl)

/-- The entire actual grid-corner connector retains a positive coordinate floor from its two original budgets. -/
theorem corner_normSq_lower (first : EdgeTransport frames firstEdge) (last : EdgeTransport frames lastEdge)
    (incoming : Budget.Transport.Lift first.transport sheet)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (Preparation.Budget.FibreAt.center incoming.terminal incoming.samples.finish)
          (Preparation.Budget.FibreAt.center last.transport.source incoming.target -
            Preparation.Budget.FibreAt.center incoming.terminal incoming.samples.finish) time) :=
  Budget.FibreAt.connector_normSq_lower_of_eq incoming.terminal last.transport.source
    (congrArg polynomial.eval (firstEdge.segment.pointAt_one.trans lastEdge.segment.pointAt_zero.symm))
     incoming.samples.finish incoming.target (corner_equivalent first last incoming) inside

/-- The two original retained edge budgets construct their corner homotopy over the common grid vertex.

The actual terminal fibre and outgoing source fibre keep their original
preparations and selected labels. The internally composed root comparison
and the two endpoint readbacks supply the constant-base connector.
-/
theorem corner_homotopy (first : EdgeTransport frames firstEdge) (last : EdgeTransport frames lastEdge)
    (incoming : Budget.Transport.Lift first.transport sheet) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Preparation.Budget.FibreAt.center incoming.terminal incoming.samples.finish)
      (Preparation.Budget.FibreAt.center last.transport.source incoming.target) middle middle :=
  Budget.FibreAt.connector_homotopy_of_eq incoming.terminal last.transport.source
    (congrArg polynomial.eval (firstEdge.segment.pointAt_one.trans lastEdge.segment.pointAt_zero.symm))
    incoming.samples.finish incoming.target (corner_equivalent first last incoming) middle
    (congrArg polynomial.eval firstEdge.segment.pointAt_one.symm)

/-- Consecutive actual sampled edge polygons have a constructed connector over their original common grid vertex.

Both root endpoints are the retained polygon readings. The outgoing lift
starts at the incoming lift's cached original-target label, so the connector
needs no supplied radius ordering, root comparison or clearance witness.
-/
theorem sample_corner_homotopy (first : EdgeTransport frames firstEdge) (last : EdgeTransport frames lastEdge)
    (incoming : Budget.Transport.Lift first.transport sheet)
    (outgoing : Budget.Transport.Lift last.transport incoming.target) :
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      (Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices) outgoing.samples.base middle middle :=
  (congrArg₂ (fun source target =>
    Comparison.SegmentHomotopyFormula (Coordinate.coordinatePositivePower (degree.value - 1)) polynomial
      source target middle middle) incoming.endpoint outgoing.samples.base_eq).mpr (corner_homotopy first last incoming)

/-- Every point of the connector between the actual cached sample words has the same original positive floor. -/
theorem sample_corner_normSq_lower (first : EdgeTransport frames firstEdge) (last : EdgeTransport frames lastEdge)
    (incoming : Budget.Transport.Lift first.transport sheet)
    (outgoing : Budget.Transport.Lift last.transport incoming.target)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices)
          (outgoing.samples.base - Polygon.Chain.terminal incoming.samples.base incoming.samples.vertices) time) :=
  (congrArg₂ (fun source target => min first.budget.rootQuadranceFloor last.budget.rootQuadranceFloor ≤
    Gaussian.Norm.Basic.normSq (Affine.line source (target - source) time))
      incoming.endpoint outgoing.samples.base_eq).mpr (corner_normSq_lower first last incoming inside)

end Purelib.RootIsolation.Power.Grid.FrameBank.EdgeTransport
