module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnector
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Contact.Ports
import Purelib.Data.Rat.Bounds.Abs

/-! # Pay directed changes of representative along the actual shared original contact face -/

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPort

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Polynomial.Multivariate (Sparse)

variable {model : Sparse Rational 2} {box : Box} (port : ContactPort model box)

/-- The original root interval occupies a degenerate Cartesian rectangle on its exact original face. -/
public def rootRibbon : Box :=
  let span := port.bracket.interval
  match port.axis with
  | .x => ⟨span.lower, span.upper, port.clock, port.clock, span.valid, le_rfl⟩
  | .y => ⟨port.clock, port.clock, span.lower, span.upper, le_rfl, span.valid⟩

/-- Each retained root-interval coordinate gives its original physical point in this rectangle. -/
public theorem rootRibbon_contains {parameter : Rational} (inside : port.bracket.interval.Contains parameter) :
    port.rootRibbon.Contains (port.point parameter) := by
  rcases port with ⟨axis, upper, rising, bracket⟩
  cases axis
  · exact ⟨inside.1, inside.2, le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl, inside.1, inside.2⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.ContactPort

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {model : Sparse Rational 2} {source mate : Box}
variable (first : ContactPort model source) (last : ContactPort model mate)

/-- The two actual finite tags may be joined through a common checked representative without changing their owners.

Each directed segment is paid within its original root interval. The
common representative is a parameter from the intersection of the same
two original face brackets, even when their rational midpoint tags differ.
-/
public theorem periodPortConnectors_abs_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (axis : first.axis = last.axis) (clock : first.clock = last.clock) (marker : Rational)
    (firstInside : first.bracket.interval.Contains marker) (lastInside : last.bracket.interval.Contains marker) :
    first.point marker = last.point marker ∧
    Fraction.abs (periodChordReading height grid spatial first.tag (first.point marker) +
      periodChordReading height grid spatial (last.point marker) last.tag) ≤
      periodConnectorAllowance height grid first.rootRibbon first.tag (first.point marker) +
        periodConnectorAllowance height grid last.rootRibbon (last.point marker) last.tag := by
  have same : first.point marker = last.point marker := by
    unfold ContactPort.point
    rw [axis, clock]
  let entering := periodChordReading height grid spatial first.tag (first.point marker)
  let leaving := periodChordReading height grid spatial (last.point marker) last.tag
  have firstPaid := periodConnector_abs_le height grid spatial first.rootRibbon first.tag (first.point marker)
    (first.rootRibbon_contains first.midpoint_inside) (first.rootRibbon_contains firstInside)
  have lastPaid := periodConnector_abs_le height grid spatial last.rootRibbon (last.point marker) last.tag
    (last.rootRibbon_contains lastInside) (last.rootRibbon_contains last.midpoint_inside)
  refine ⟨same, ?_⟩
  exact (abs_add_le_direct entering leaving).trans (Arithmetic.add_le_add_direct firstPaid lastPaid)

end Purelib.Geometry.Surfaces.Implicit.Graph
