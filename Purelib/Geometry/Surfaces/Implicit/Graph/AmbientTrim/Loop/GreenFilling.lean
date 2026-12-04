module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.FillingTerminal
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling.SideComparisonSewing
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.ChordConnectorTerminal
-- The existing terminal overlay uses the literal list of original Cartesian occurrences.

/-! # The complete retained Cartesian word and its original exposed boundary allowance -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {cycle : OrderedContact bank}
variable {clockDepth rootDepth : Nat} (saved : Filling cycle clockDepth rootDepth)

/-- The actual retag costs of kept leaves, longitudinal window walls and original terminal face pieces. -/
public def periodCartesianRetagAllowance (grid : Quadrature) (depth overlayDepth : Nat) : Rational :=
  FillingSide.sewingRetagAllowance (saved.keptSides ++ saved.longitudinalSides ++ saved.shortSides)
    depth overlayDepth (axisConnection height grid)

/-- The same retained signed physical word compares to its actual exposed Cartesian pieces after cancellation.

The original kept rectangles, contact-chart walls, and admitted short
sides keep their corresponding terms. An actual exposed piece remains
in the output, with its original physical tag reading.
-/
public theorem periodCartesian_sub_exposed_le (grid : Quadrature) (depth overlayDepth : Nat) :
    let coefficient := axisConnection height grid
    let original := saved.keptSides ++ saved.longitudinalSides ++ saved.shortSides
    Fraction.abs (FillingSide.fluxSum original depth coefficient -
        FillingSide.fluxSum saved.sewWithTerminal.exposed overlayDepth coefficient) ≤
      saved.periodCartesianRetagAllowance grid depth overlayDepth :=
  FillingSide.flux_sub_sewn_le (saved.keptSides ++ saved.longitudinalSides ++ saved.shortSides)
    depth overlayDepth (axisConnection height grid)

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Filling
