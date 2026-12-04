module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordRetag
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillConnector
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Pay the original directed connection flux of a terminal ribbon connector -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket midpoint lower_le_midpoint midpoint_le_upper)
open Bounds.Abs (abs_add_le_direct)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactPiece.Clock (point tubeBox pivotSpan value tubeBox_contains exitPort_in_ribbon)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Pay the actual rational directed connector using its original first-point connection and ribbon variation. -/
public def periodConnectorAllowance (height : Sparse Rational 2) (grid : Quadrature) (ribbon : Box)
    (first last : Canonical) : Rational :=
  Fraction.abs (contactConnectionAlong height grid first (last - first)) +
    periodChordRetagAllowance height grid ribbon first last

/-- The entire directed connector is paid by two endpoint memberships in its original intervening box. -/
public theorem periodConnector_abs_le (height : Sparse Rational 2) (grid spatial : Quadrature) (ribbon : Box)
    (first last : Canonical) (firstInside : ribbon.Contains first) (lastInside : ribbon.Contains last) :
    Fraction.abs (periodChordReading height grid spatial first last) ≤
      periodConnectorAllowance height grid ribbon first last := by
  let chord := periodChordReading height grid spatial first last
  let frozen := contactConnectionAlong height grid first (last - first)
  let moving := periodChordRetagAllowance height grid ribbon first last
  have difference : Fraction.abs (chord - frozen) ≤ moving :=
    periodChordReading_sub_frozen_le height grid spatial ribbon first last firstInside lastInside
  change Fraction.abs chord ≤ Fraction.abs frozen + moving
  rw [show chord = frozen + (chord - frozen) by ring1]
  exact (abs_add_le_direct frozen (chord - frozen)).trans
    (Arithmetic.add_le_add_direct le_rfl difference)

variable {level : Sparse Rational 2} {source} {cell nextCell : ClipCell level source}
variable {depth nextDepth : Nat} (piece : ContactPiece cell depth) (next : ContactPiece nextCell nextDepth)

/-- The exact directed connection reading on the rational endpoint connector to the retained mate. -/
public def periodExitConnectorReading (height : Sparse Rational 2) (grid spatial : Quadrature)
    (anchor : Bracket (value piece piece.exitClock.lower) 0) : Rational :=
  periodChordReading height grid spatial (point piece piece.exitClock.lower (midpoint anchor.interval))
    (next.port false).tag

/-- The connector fee retains the actual first-tangent reading and pays its variation on the original terminal ribbon.

It uses the original directed displacement and positive original metric
denominator floors. A zero displacement contributes zero to the two
coordinate rates and to the frozen connection contraction.
-/
public def periodExitConnectorAllowance (height : Sparse Rational 2) (grid : Quadrature)
    (anchor : Bracket (value piece piece.exitClock.lower) 0) : Rational :=
  let first := point piece piece.exitClock.lower (midpoint anchor.interval)
  let last := (next.port false).tag
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  periodConnectorAllowance height grid ribbon first last

/-- The original terminal ribbon pays the actual connector's signed flux in either direction. -/
public theorem periodExitConnectorReading_abs_le (height : Sparse Rational 2) (grid spatial : Quadrature)
    (anchor : Bracket (value piece piece.exitClock.lower) 0)
    (within : anchor.interval.Refines (pivotSpan piece))
    (same : (piece.port true).key = (next.port false).key) :
    Fraction.abs (periodExitConnectorReading piece next height grid spatial anchor) ≤
      periodExitConnectorAllowance piece next height grid anchor := by
  let first := point piece piece.exitClock.lower (midpoint anchor.interval)
  let last := (next.port false).tag
  let ribbon := tubeBox piece piece.exitClock (pivotSpan piece)
  have firstInside : ribbon.Contains first :=
    tubeBox_contains piece ⟨le_rfl, piece.exitClock.valid⟩
      ⟨within.1.trans (lower_le_midpoint _), (midpoint_le_upper _).trans within.2⟩
  have lastInside : ribbon.Contains last := by
    unfold last
    rw [← (piece.port true).tag_eq_of_key_eq (next.port false) same]
    exact exitPort_in_ribbon piece (piece.port true).midpoint_inside
  exact periodConnector_abs_le height grid spatial ribbon first last firstInside lastInside

end Purelib.Geometry.Surfaces.Implicit.Graph
