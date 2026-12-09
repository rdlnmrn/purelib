module

import Purelib.Data.Rat.Fraction
public import Purelib.Geometry.Rational.Box.Band.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
public import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
public import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Squarefree
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Polynomial.Winding.Box.Basic
public import Purelib.RootIsolation.State.Raw
import Purelib.Geometry.Rational.Box.Bounds
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Bezout
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Certificate
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Clearance.Box.Line

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

/-!
# Certified local Newton band outputs

The original polynomial, squarefree witness, current raw state and accuracy request index the retained source, positive
radius and band, together with their displacement, nesting, winding and quantitative clearance certificates.
-/

public section

namespace Purelib.RootIsolation.Newton.Band.Basic

set_option genInjectivity false in
/-- Four full-line polynomial clearances along the sides of a box throughout a containing box. -/
structure BoxLineClearances (p : CoefficientPolynomial)
    (container box : Box) where
  /-- The polynomial is clear on the box's left vertical line throughout the containing box. -/
  left : Basic.VerticalLineClearance p container box.xLower
  /-- The polynomial is clear on the box's right vertical line throughout the containing box. -/
  right : Basic.VerticalLineClearance p container box.xUpper
  /-- The polynomial is clear on the box's bottom horizontal line throughout the containing box. -/
  bottom : Basic.HorizontalLineClearance p container box.yLower
  /-- The polynomial is clear on the box's top horizontal line throughout the containing box. -/
  top : Basic.HorizontalLineClearance p container box.yUpper

set_option genInjectivity false in
/-- Positivity, displacement, nesting, winding and accuracy laws for a certified Newton band output. -/
structure OutputLaws {p : CoefficientPolynomial} {ambient : Box}
    (current : State.Raw.RawWindingState p ambient) (epsilon : Fraction.Rational)
    (source : State.Raw.RawWindingState p current.box) (radius : Fraction.Rational)
    (band : Box.Band.Basic.BandBox (Dense.Gaussian.Newton.Box.Anchor.anchorNewtonCenter p source.box) radius) :
    Prop where
  /-- The retained extraction radius is strictly positive. -/
  radiusPositive : 0 < radius
  /-- The squared Newton-center displacement from the source anchor is at most the squared radius. -/
  displacementSmall : Gaussian.Basic.Canonical.normSq
    (Dense.Gaussian.Newton.Box.Anchor.anchorNewtonCenter p source.box - source.box.anchor) ≤ radius ^ 2
  /-- The extracted box lies strictly inside the original current box. -/
  strictCurrent : band.box.StrictInterior current.box
  /-- The extracted box refines the original fixed ambient box. -/
  refinesAmbient : band.box.Refines ambient
  /-- The extracted box has strictly positive width and height. -/
  proper : band.box.Proper
  /-- The original polynomial has quadrupled winding four on the extracted box. -/
  rawWindingFour : Winding.Box.Basic.quadrupledBoxWinding p band.box = 4
  /-- The band's squared diagonal is at most half the squared requested accuracy. -/
  diagonalSq_le_half : band.box.diagonalSq ≤ (1 / 2 : Fraction.Rational) * epsilon ^ 2
  /-- The extracted box's squared diagonal is at most the squared requested accuracy. -/
  diagonalSq_le : band.box.diagonalSq ≤ epsilon ^ 2

set_option genInjectivity false in
/-- A strictly nested winding-four band together with four full-line
clearances in both the current and fixed ambient boxes.

The original polynomial, squarefree witness, current raw state and accuracy request index the retained source, positive
radius and band, together with their displacement, nesting, winding and quantitative clearance certificates. -/
structure Output
    {p : CoefficientPolynomial} {ambient : Box}
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    (current : State.Raw.RawWindingState p ambient) (epsilon : Fraction.Rational) where
  /-- The retained nonzero-winding source box inside the original current box. -/
  source : State.Raw.RawWindingState p current.box
  /-- The rational radius used by this Newton extraction. -/
  radius : Fraction.Rational
  /-- The retained band around the actual source Newton center, with the original extraction radius. -/
  band : Box.Band.Basic.BandBox (Dense.Gaussian.Newton.Box.Anchor.anchorNewtonCenter p source.box) radius
  /-- The Newton-center certificate for the same polynomial, current box and retained source box. -/
  newton : Dense.Gaussian.Newton.Box.Squarefree.NewtonCenterCertificate p current.box source.box squarefree
  /-- Four full-line clearances along the band's sides throughout the current box. -/
  currentLines : BoxLineClearances p current.box band.box
  /-- Four full-line clearances along the band's sides throughout the original ambient box. -/
  ambientLines : BoxLineClearances p ambient band.box
  /-- A retained positive boundary-clearance certificate for the original polynomial on the extracted box. -/
  clearance : Clearance.Box.Boundary.Basic.BoundaryClearance p band.box
  /-- Positivity, displacement, nesting, winding and accuracy laws. -/
  laws : OutputLaws current epsilon source radius band

constructive_injectivity Output

namespace Output

variable {p : CoefficientPolynomial} {ambient : Box}
  {squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p}
  {current : State.Raw.RawWindingState p ambient} {epsilon : Fraction.Rational}

/-- The polynomial is clear on the band's left vertical line throughout the current box. -/
abbrev leftLineClearance (output : Output squarefree current epsilon) :
    Basic.VerticalLineClearance p current.box output.band.box.xLower :=
  output.currentLines.left

/-- The polynomial is clear on the band's right vertical line throughout the current box. -/
abbrev rightLineClearance (output : Output squarefree current epsilon) :
    Basic.VerticalLineClearance p current.box output.band.box.xUpper :=
  output.currentLines.right

/-- The polynomial is clear on the band's bottom horizontal line throughout the current box. -/
abbrev bottomLineClearance (output : Output squarefree current epsilon) :
    Basic.HorizontalLineClearance p current.box output.band.box.yLower :=
  output.currentLines.bottom

/-- The polynomial is clear on the band's top horizontal line throughout the current box. -/
abbrev topLineClearance (output : Output squarefree current epsilon) :
    Basic.HorizontalLineClearance p current.box output.band.box.yUpper :=
  output.currentLines.top

/-- The polynomial is clear on the band's left vertical line throughout the original ambient box. -/
abbrev ambientLeftClearance (output : Output squarefree current epsilon) :
    Basic.VerticalLineClearance p ambient output.band.box.xLower :=
  output.ambientLines.left

/-- The polynomial is clear on the band's right vertical line throughout the original ambient box. -/
abbrev ambientRightClearance (output : Output squarefree current epsilon) :
    Basic.VerticalLineClearance p ambient output.band.box.xUpper :=
  output.ambientLines.right

/-- The polynomial is clear on the band's bottom horizontal line throughout the original ambient box. -/
abbrev ambientBottomClearance (output : Output squarefree current epsilon) :
    Basic.HorizontalLineClearance p ambient output.band.box.yLower :=
  output.ambientLines.bottom

/-- The polynomial is clear on the band's top horizontal line throughout the original ambient box. -/
abbrev ambientTopClearance (output : Output squarefree current epsilon) :
    Basic.HorizontalLineClearance p ambient output.band.box.yUpper :=
  output.ambientLines.top

/-- The retained extraction radius is strictly positive. -/
theorem radiusPositive (output : Output squarefree current epsilon) : 0 < output.radius :=
  output.laws.radiusPositive

/-- The squared Newton-center displacement from the source anchor is at most the squared radius. -/
theorem displacementSmall (output : Output squarefree current epsilon) :
    Gaussian.Basic.Canonical.normSq
      (Dense.Gaussian.Newton.Box.Anchor.anchorNewtonCenter p output.source.box - output.source.box.anchor) ≤
      output.radius ^ 2 :=
  output.laws.displacementSmall

/-- The extracted box lies strictly inside the original current box. -/
theorem strictCurrent (output : Output squarefree current epsilon) :
    output.band.box.StrictInterior current.box :=
  output.laws.strictCurrent

/-- The extracted box refines the original fixed ambient box. -/
theorem refinesAmbient (output : Output squarefree current epsilon) : output.band.box.Refines ambient :=
  output.laws.refinesAmbient

/-- The extracted box has strictly positive width and height. -/
theorem proper (output : Output squarefree current epsilon) : output.band.box.Proper :=
  output.laws.proper

/-- The original polynomial has quadrupled winding four on the extracted box. -/
theorem rawWindingFour (output : Output squarefree current epsilon) :
    Winding.Box.Basic.quadrupledBoxWinding p output.band.box = 4 :=
  output.laws.rawWindingFour

/-- The band's squared diagonal is at most half the squared requested accuracy. -/
theorem diagonalSq_le_half (output : Output squarefree current epsilon) :
    output.band.box.diagonalSq ≤ (1 / 2 : Fraction.Rational) * epsilon ^ 2 :=
  output.laws.diagonalSq_le_half

/-- The extracted box's squared diagonal is at most the squared requested accuracy. -/
theorem diagonalSq_le (output : Output squarefree current epsilon) :
    output.band.box.diagonalSq ≤ epsilon ^ 2 :=
  output.laws.diagonalSq_le

end Output

/-- Transport only a band's squarefree-certificate index along an exact complete-certificate equality.

The polynomial, original raw state and accuracy stay fixed. The same retained
source, radius, band, numerical clearances and Newton data are consumed.
-/
@[expose] def Output.castSquarefree
    {p : CoefficientPolynomial} {ambient : Box}
    {left right : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p}
    {current : State.Raw.RawWindingState p ambient} {epsilon : Fraction.Rational}
    (same : left = right) (output : Output left current epsilon) : Output right current epsilon := by
  cases same
  exact output

/-- Read the rational box of the retained eliminant-safe Newton band. -/
@[expose] def Output.box
    {p : CoefficientPolynomial} {ambient : Box}
    {squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p}
    {current : State.Raw.RawWindingState p ambient} {epsilon : Fraction.Rational}
    (output : Output squarefree current epsilon) : Box :=
  output.band.box

end Purelib.RootIsolation.Newton.Band.Basic

end
