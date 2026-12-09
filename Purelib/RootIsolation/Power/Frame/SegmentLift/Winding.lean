module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Clearance
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace
public import Purelib.RootIsolation.Power.Frame.SegmentLift
public import Purelib.Polynomial.Winding.Polygon.Phase
public import Purelib.Polynomial.Winding.Polygon.Product
import Purelib.Polynomial.Winding.Polygon.Power
public import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Path.Components
import Purelib.Polynomial.Winding.Edge.Product
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Polynomial.Geometry.ClearPath

/-! The original sampled root path constructs its own finite phase
telescope and coordinate-power product formulas from the retained common
quadrance floor. Numerical preparation and root transport are reused.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.Trace

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Polygon
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Power
open Purelib.Polynomial.Winding
open Purelib.Polynomial.Winding.Polygon
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Riemann.Branches

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {start stop : Gaussian.Basic.Canonical} {degree : Nat.Positive.RootDegree}
  {segment : Geometry.ClearPath.ClearSegment polynomial baseAmbient start stop}

/-- The original trace's ordered parameter targets preserve its full affine polynomial winding.

Each retained node restricts the same original affine parameterization.
Finite Cauchy-index additivity telescopes those restrictions to the exact
original first and terminal parameters, including an empty trace.
-/
theorem targets_winding {budget : Budget segment degree}
    {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre budget first}
    (trace : Trace budget first source) :
    Basic.chainRaw polynomial (segment.pointAt first.parameter)
      (trace.targets.map fun endpoint => segment.pointAt endpoint.parameter) =
        (Dense.Rational.Pair.Path.Basic.PolynomialEdge.ofLine polynomial start (stop - start)
          first.parameter trace.endpoint.parameter).doubledWinding := by
  induction trace with
  | nil => exact (Int.Arithmetic.sub_eq_zero_of_eq (Eq.refl _)).symm
  | @cons first source next nextFibre ordered small move remaining ih =>
      have nonzero := segment.pointAt_eval_ne_zero first.parameter first.inside
      rewrite [segment.pointAt_eq_line] at nonzero
      have edge := Subdivision.segmentRaw_eq_ofLine polynomial start (stop - start)
        first.parameter next.parameter nonzero
      rewrite [← segment.pointAt_eq_line, ← segment.pointAt_eq_line] at edge
      change (Dense.Gaussian.Path.Segment.segment polynomial (segment.pointAt first.parameter)
        (segment.pointAt next.parameter)).doubledWinding +
          Basic.chainRaw polynomial (segment.pointAt next.parameter)
            (remaining.targets.map fun endpoint => segment.pointAt endpoint.parameter) = _
      rewrite [edge, ih]
      exact (Dense.Rational.CauchyIndex.Basic.cauchyIndex2_add _ _ _ _ _).symm

namespace Lift

/-- The saved synchronized base samples retain the same original trace's complete polynomial winding. -/
theorem parameter_winding (retainedBudget : Budget segment degree)
    {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre retainedBudget first}
    {trace : Trace retainedBudget first source} {sheet : Fin degree.value}
    (lifted : Lift source trace sheet) :
    Basic.chainRaw polynomial (segment.pointAt first.parameter)
      (lifted.parameters.map fun endpoint => segment.pointAt endpoint.parameter) =
        (Dense.Rational.Pair.Path.Basic.PolynomialEdge.ofLine polynomial start (stop - start)
          first.parameter trace.endpoint.parameter).doubledWinding := by
  rewrite [lifted.parameters_eq]
  exact targets_winding (budget := retainedBudget) (first := first) (source := source) trace

/-- Certify every positive coordinate power on one same retained sample edge.

The supplied numerical budget is consumed as a value. Its same cached
Taylor coefficient and derivative margin compute the displayed clearance;
the sampled path supplies the whole-edge lower bound internally.
-/
def edgePowerClearance (retainedBudget : Budget segment degree)
    {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre retainedBudget first}
    {trace : Trace retainedBudget first source} {sheet : Fin degree.value}
    (lifted : Lift source trace sheet)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Chain.edges lifted.base lifted.vertices) (exponent : Nat) :
    Certificate (Path.Components.pathReal (Coordinate.coordinatePositivePower exponent) edge.1 (edge.2 - edge.1))
      (Path.Components.pathImag (Coordinate.coordinatePositivePower exponent) edge.1 (edge.2 - edge.1))
      { lower := 0, upper := 1, valid := by decide } :=
  Power.edgePowerClearance retainedBudget.rootQuadranceFloor retainedBudget.rootQuadranceFloor_positive edge
    (fun _time inside => lifted.edge_normSq_lower edge member inside) exponent

/-- Compute the actual finite coordinate-phase telescope of the same retained rational root path.

The positive quadrance floor is computed once outside the edge family.
The original cached vertices supply each affine edge in order, without
another fibre preparation, continuation or matching composition.
-/
def phase (retainedBudget : Budget segment degree)
    {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre retainedBudget first}
    {trace : Trace retainedBudget first source} {sheet : Fin degree.value}
    (lifted : Lift source trace sheet) :
    Phase.ChainPhaseFormula Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices :=
  let floor := retainedBudget.rootQuadranceFloor
  Phase.ChainPhaseFormula.ofEdges Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices
    (fun edge member =>
      { bound := floor
        positive := retainedBudget.rootQuadranceFloor_positive
        lower := by
          intro time inside
          have coordinateLower := lifted.edge_normSq_lower edge member inside
          simpa only [Path.Components.eval_pathReal, Path.Components.eval_pathImag,
            Monomial.Coordinate.coordinatePolynomial_eval, Gaussian.Norm.Basic.normSq] using coordinateLower })

/-- Every original sample edge satisfies the product formula for a positive coordinate power and one coordinate factor.
-/
theorem edgeProductFormula (retainedBudget : Budget segment degree)
    {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre retainedBudget first}
    {trace : Trace retainedBudget first source} {sheet : Fin degree.value}
    (lifted : Lift source trace sheet)
    (edge : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (member : edge ∈ Chain.edges lifted.base lifted.vertices) (exponent : Nat) :
    Edge.Product.LineProductFormula (Coordinate.coordinatePositivePower exponent)
      Monomial.Coordinate.coordinatePolynomial edge.1 (edge.2 - edge.1) 0 1 :=
  Power.edgeProductFormula retainedBudget.rootQuadranceFloor retainedBudget.rootQuadranceFloor_positive edge
    (fun _time inside => lifted.edge_normSq_lower edge member inside) exponent

/-- The complete original sample path retains the ordered product telescope for every positive coordinate power. -/
theorem productFormula (retainedBudget : Budget segment degree)
    {first : ClearSheetContinuation.Subdivision.Endpoint} {source : Fibre retainedBudget first}
    {trace : Trace retainedBudget first source} {sheet : Fin degree.value}
    (lifted : Lift source trace sheet) (exponent : Nat) :
    Product.ChainProductFormula (Coordinate.coordinatePositivePower exponent)
      Monomial.Coordinate.coordinatePolynomial lifted.base lifted.vertices :=
  Product.ChainProductFormula.ofEdges _ _ lifted.base lifted.vertices
    (fun edge member => edgeProductFormula retainedBudget lifted edge member exponent)

end Lift

end Purelib.RootIsolation.Power.Frame.Preparation.Segment.Budget.Trace
