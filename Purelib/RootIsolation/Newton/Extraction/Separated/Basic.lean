module

import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
public import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Budget.Separated
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Certificate
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Square.Bounds
public import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Square.Separated
import Purelib.Polynomial.Winding.Box.Basic
public import Purelib.RootIsolation.State.Raw
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian.Newton.Box

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

public section

/-!
# Choice-free local Newton-square extraction

A finite raw-winding subdivision first crosses explicit residual, protected
boundary, displacement, and Taylor thresholds.  The exact rational Newton
point then centers a strictly nested winding-one square.  No root is selected
and no completed or infinite carrier is used.
-/

namespace Purelib.RootIsolation.Newton.Extraction.Separated.Basic

set_option genInjectivity false in
/-- Protected-source, radius, displacement and Taylor laws for a separated Newton extraction. -/
structure SeparatedSourceLaws
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (current : State.Raw.RawWindingState p ambient)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p current.box)
    (epsilon : Fraction.Rational)
    (source : State.Raw.RawWindingState p current.box)
    (radius : Fraction.Rational) : Prop where
  /-- The original source diagonal fits the current owner's protected-boundary radius. -/
  sourceProtected : source.box.diagonalSq ≤
    Clearance.Box.ProtectedRadius.protectedBoundaryRadius p current.box current.clearance ^ 2
  /-- The retained radius is the original separated-extraction budget for the current box, clearance and accuracy. -/
  radius_eq : radius = Budget.Separated.separatedExtractionRadius separation current.box current.clearance epsilon
  /-- The retained extraction radius is strictly positive. -/
  radiusPositive : 0 < radius
  /-- The squared Newton-center displacement from the source anchor is at most the squared radius. -/
  displacementSmall : Gaussian.Norm.Basic.normSq
    (Anchor.anchorNewtonCenter p source.box - source.box.anchor) ≤ radius ^ 2
  /-- The radius-scaled Taylor remainder fits within the supplied derivative-separation margin. -/
  taylorSmall :
    2 * (36 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p current.box * radius ^ 2) ≤
      separation.margin

set_option genInjectivity false in
/-- Centered-square geometry, clearance-bound, winding and diagonal-accuracy laws for a separated Newton box. -/
structure SeparatedBoxLaws
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (current : State.Raw.RawWindingState p ambient)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p current.box)
    (epsilon : Fraction.Rational)
    (source : State.Raw.RawWindingState p current.box)
    (radius : Fraction.Rational) (radiusPositive : 0 < radius)
    (box : Box) (clearance : Clearance.Box.Boundary.Basic.BoundaryClearance p box) : Prop where
  /-- The retained box is exactly the radius square centered at the original source's Newton point. -/
  box_eq : box = Box.Square.Centered.Affine.centeredSquare
    (Anchor.anchorNewtonCenter p source.box) radius radiusPositive.le
  /-- The extracted box lies strictly inside the original current box. -/
  strictCurrent : box.StrictInterior current.box
  /-- The extracted box refines the original fixed ambient box. -/
  refinesAmbient : box.Refines ambient
  /-- The extracted box has strictly positive width and height. -/
  proper : box.Proper
  /-- The retained clearance has the exact squared dominance-margin quotient determined by the original linearization
    majorant. -/
  clearance_bound : clearance.bound =
    Square.Separated.separatedNewtonDominanceMargin separation radius ^ 2 /
      (4 * Square.Bounds.separatedNewtonLinearizationMajorant p current.box radius)
  /-- The original polynomial has quadrupled winding four on the extracted box. -/
  rawWindingFour : Winding.Box.Basic.quadrupledBoxWinding p box = 4
  /-- The extracted box's squared diagonal is at most the squared requested accuracy. -/
  diagonalSq_le : box.diagonalSq ≤ epsilon ^ 2

set_option genInjectivity false in
/-- Strictly nested Newton-square output obtained without a global
squarefree certificate for the displayed polynomial.

The original raw source, separation and requested epsilon index the retained
Newton center, selected radius, centered box, strictness, winding and clearance
witnesses. Every readback identifies those exact cached fields. -/
structure SeparatedOutput
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (current : State.Raw.RawWindingState p ambient)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p current.box)
    (epsilon : Fraction.Rational) where
  /-- The retained nonzero-winding source box inside the original current box. -/
  source : State.Raw.RawWindingState p current.box
  /-- The rational radius used by this Newton extraction. -/
  radius : Fraction.Rational
  /-- The Newton-center certificate for the same polynomial, current box and retained source box. -/
  newton : Certificate.SeparatedNewtonCenterCertificate p current.box source.box separation
  /-- Protected-source, radius, displacement and Taylor laws. -/
  sourceLaws : SeparatedSourceLaws current separation epsilon source radius
  /-- The retained centered Newton square. -/
  box : Box
  /-- A retained positive boundary-clearance certificate for the original polynomial on the extracted box. -/
  clearance : Clearance.Box.Boundary.Basic.BoundaryClearance p box
  /-- Centered-square geometry, clearance-bound, winding and diagonal-accuracy laws. -/
  boxLaws : SeparatedBoxLaws current separation epsilon source radius sourceLaws.radiusPositive box clearance

constructive_injectivity SeparatedOutput

namespace SeparatedOutput

variable {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
  {current : State.Raw.RawWindingState p ambient}
  {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p current.box}
  {epsilon : Fraction.Rational}

/-- The original source diagonal fits the current owner's protected-boundary radius. -/
theorem sourceProtected (output : SeparatedOutput current separation epsilon) :
    output.source.box.diagonalSq ≤
      Clearance.Box.ProtectedRadius.protectedBoundaryRadius p current.box current.clearance ^ 2 :=
  output.sourceLaws.sourceProtected

/-- The retained radius is the original separated-extraction budget for the current box, clearance and accuracy. -/
theorem radius_eq (output : SeparatedOutput current separation epsilon) :
    output.radius =
      Budget.Separated.separatedExtractionRadius separation current.box current.clearance epsilon :=
  output.sourceLaws.radius_eq

/-- The retained extraction radius is strictly positive. -/
theorem radiusPositive (output : SeparatedOutput current separation epsilon) : 0 < output.radius :=
  output.sourceLaws.radiusPositive

/-- The squared Newton-center displacement from the source anchor is at most the squared radius. -/
theorem displacementSmall (output : SeparatedOutput current separation epsilon) :
    Gaussian.Norm.Basic.normSq
      (Anchor.anchorNewtonCenter p output.source.box - output.source.box.anchor) ≤ output.radius ^ 2 :=
  output.sourceLaws.displacementSmall

/-- The radius-scaled Taylor remainder fits within the supplied derivative-separation margin. -/
theorem taylorSmall (output : SeparatedOutput current separation epsilon) :
    2 * (36 * Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p current.box * output.radius ^ 2) ≤
      separation.margin :=
  output.sourceLaws.taylorSmall

/-- The retained box is exactly the radius square centered at the original source's Newton point. -/
theorem box_eq (output : SeparatedOutput current separation epsilon) :
    output.box = Box.Square.Centered.Affine.centeredSquare
      (Anchor.anchorNewtonCenter p output.source.box) output.radius output.radiusPositive.le :=
  output.boxLaws.box_eq

/-- The extracted box lies strictly inside the original current box. -/
theorem strictCurrent (output : SeparatedOutput current separation epsilon) :
    output.box.StrictInterior current.box :=
  output.boxLaws.strictCurrent

/-- The extracted box refines the original fixed ambient box. -/
theorem refinesAmbient (output : SeparatedOutput current separation epsilon) :
    output.box.Refines ambient :=
  output.boxLaws.refinesAmbient

/-- The extracted box has strictly positive width and height. -/
theorem proper (output : SeparatedOutput current separation epsilon) :
    output.box.Proper :=
  output.boxLaws.proper

/-- The retained clearance has the exact squared dominance-margin quotient determined by the original linearization
majorant. -/
theorem clearance_bound (output : SeparatedOutput current separation epsilon) :
    output.clearance.bound =
      Square.Separated.separatedNewtonDominanceMargin separation output.radius ^ 2 /
        (4 * Square.Bounds.separatedNewtonLinearizationMajorant p current.box output.radius) :=
  output.boxLaws.clearance_bound

/-- The original polynomial has quadrupled winding four on the extracted box. -/
theorem rawWindingFour (output : SeparatedOutput current separation epsilon) :
    Winding.Box.Basic.quadrupledBoxWinding p output.box = 4 :=
  output.boxLaws.rawWindingFour

/-- The extracted box's squared diagonal is at most the squared requested accuracy. -/
theorem diagonalSq_le (output : SeparatedOutput current separation epsilon) :
    output.box.diagonalSq ≤ epsilon ^ 2 :=
  output.boxLaws.diagonalSq_le

end SeparatedOutput

end Purelib.RootIsolation.Newton.Extraction.Separated.Basic

end
