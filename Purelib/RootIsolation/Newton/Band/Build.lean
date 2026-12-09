module
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Bounds.Radius
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Square.Centered.Interior
import Purelib.Polynomial.Clearance.Box.Boundary.Basic
import Purelib.Polynomial.Clearance.Box.Boundary.Lines
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Clearance.Box.Line.Elimination.Band
import Purelib.Polynomial.Clearance.Box.ProtectedRadius
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Newton.Box.Anchor
import Purelib.Polynomial.Dense.Gaussian.Squarefree.Basic
import Purelib.Polynomial.Elimination.Axis.Band
import Purelib.Polynomial.Elimination.Axis.Certificate
import Purelib.Polynomial.Winding.Box.Basic
import Purelib.Polynomial.Winding.Box.Newton.Band
import Purelib.RootIsolation.Newton.Band.Basic
public import Purelib.RootIsolation.Newton.Extraction.Separated.Build
public import Purelib.RootIsolation.Refinement.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.RootIsolation.State.Raw
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Band.Basic
import Purelib.Geometry.Rational.Box.Band.Bounds
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Tactic.Ring

public import Purelib.RootIsolation.Newton.Band.Prepare
import Purelib.RootIsolation.Newton.Extraction.Source
import Purelib.RootIsolation.Newton.Extraction.Geometry

open Purelib.Data.Rat.Fraction
open Purelib.Polynomial.Dense.Gaussian

public section

namespace Purelib.RootIsolation.Newton.Band.Build

open Purelib
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation

/-- Run original source refinement and consume its retained radius and Newton point for the same canonical band.

The original safe-coordinate scans and eight full-line certificates remain
unchanged. Direct extraction geometry avoids constructing the unused Newton
square and its clearance before selecting the original band.
-/
@[expose] def extract
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate p)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) {epsilon : Fraction.Rational}
    (epsilonPositive : 0 < epsilon) : Basic.Output squarefree current epsilon :=
  let source := Extraction.Source.selectSource squarefree elimination current epsilonPositive
  let geometry := Extraction.Geometry.fromSource degreeAtLeastTwo squarefree current epsilonPositive source
  Prepare.fromGeometry degreeAtLeastTwo squarefree elimination current geometry

/-- Extract a globally line-cleared Newton band using the retained local derivative separation.

The original raw owner, derivative certificate and axis elimination govern
the same finite band construction. A smaller accuracy request pays the
radius-two Taylor budget; the output retains its original ambient and
strict source containment without requiring global squarefreeness.
-/
@[expose] def extractSeparated
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degreeAtLeastTwo : 2 ≤ p.natDegree)
    (current : State.Raw.RawWindingState p ambient)
    (separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate p current.box)
    (elimination : Elimination.Axis.Certificate.AxisSafeCuts.AxisEliminationCertificate p degreeBound)
    {epsilon : Fraction.Rational}
    (positive : 0 < epsilon) : Refinement current epsilon := open Purelib in by
  let taylor := Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound p current.box
  let coefficient := Newton.Box.Band.Parameters.extractionBandTaylorCoefficient
  let denominator := 2 * coefficient * taylor
  have denominatorPositive : 0 < denominator :=
    Order.Arithmetic.mul_pos_direct
      (Order.Arithmetic.mul_pos_direct (by decide)
        Newton.Box.Band.Parameters.extractionBandTaylorCoefficient_pos)
      (Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound_pos p current.box)
  let request := min epsilon (separation.margin / denominator)
  have requestPositive : 0 < request := Fraction.Order.Basic.lt_min positive
    (Fraction.Order.Field.div_pos_direct separation.margin_pos denominatorPositive)
  let core := Extraction.Separated.Build.extractSeparated degreeAtLeastTwo current separation elimination
    requestPositive
  let r := core.radius
  let source := core.source
  let center := Newton.Box.Anchor.anchorNewtonCenter p source.box
  have radiusPositive : 0 < r := core.radiusPositive
  have radiusLeOne : r ≤ 1 := by
    dsimp only [r]
    rw [core.radius_eq]
    exact Newton.Box.Budget.Separated.separatedExtractionRadius_le_one
      separation current.clearance request
  have radiusEighthRequest : r ≤ (1 / 8 : Fraction.Rational) * request := by
    dsimp only [r]
    rw [core.radius_eq]
    exact Newton.Box.Budget.Separated.separatedExtractionRadius_le_eighth
      separation current.clearance request
  have radiusLeRequest : r ≤ request := by
    apply radiusEighthRequest.trans
    calc
      (1 / 8 : Fraction.Rational) * request ≤ 1 * request :=
        Order.Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide) requestPositive.le
      _ = request := Fraction.Field.one_mul _
  have radiusScaled : r * denominator ≤ separation.margin :=
    (Fraction.Order.Field.le_div_iff_pos denominatorPositive).mp
      (radiusLeRequest.trans (Fraction.Order.Basic.min_le_right _ _))
  have radiusSquareLe : r ^ 2 ≤ r := by
    rw [pow_two]
    exact (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct radiusLeOne radiusPositive.le).trans
      (by rw [Fraction.Field.one_mul])
  have taylorSmall : 2 * (coefficient * taylor * r ^ 2) ≤ separation.margin := by
    calc
      2 * (coefficient * taylor * r ^ 2) = denominator * r ^ 2 := by dsimp only [denominator]; ring1
      _ ≤ denominator * r :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radiusSquareLe denominatorPositive.le
      _ = r * denominator := Fraction.Field.mul_comm _ _
      _ ≤ separation.margin := radiusScaled
  have twiceRadiusLeProtected :
      2 * r ≤ Clearance.Box.ProtectedRadius.protectedBoundaryRadius p current.box current.clearance := by
    dsimp only [r]
    rw [core.radius_eq]
    exact Newton.Box.Budget.Separated.separatedExtractionRadius_twice_le_protected
      separation current.clearance request
  have twicePositive : 0 < 2 * r := Order.Arithmetic.mul_pos_direct (by decide) radiusPositive
  have radiusLeTwice : r ≤ 2 * r := (Data.Rat.Bounds.Radius.radius_lt_twice radiusPositive).le
  have displacementOuter : Data.Gaussian.Norm.Basic.normSq (center - source.box.anchor) ≤ (2 * r) ^ 2 :=
    core.displacementSmall.trans (Order.Arithmetic.pow_le_pow_direct radiusPositive.le radiusLeTwice 2)
  have stripBounds := Winding.Box.ProtectedBoundary.strictly_inside_protectedBoundary
    (p := p) ((show (0 : Nat) < 2 by decide).trans_le degreeAtLeastTwo)
    current.clearance current.proper source.proper source.refinesAmbient source.rawWinding_ne core.sourceProtected
  let outer := Box.Square.Centered.Affine.centeredSquare center (2 * r) twicePositive.le
  have outerStrict : outer.StrictInterior current.box :=
    Box.Square.Centered.Interior.centeredSquare_strictInterior twicePositive twiceRadiusLeProtected
      stripBounds displacementOuter
  let band := Elimination.Axis.Band.selectedBand elimination center r radiusPositive
  have strict : band.box.StrictInterior current.box :=
    Geometry.Rational.Box.Refinement.StrictInterior.of_refines outerStrict (band.refines_outerSquare radiusPositive.le)
  have refinesCurrent := Geometry.Rational.Box.Refinement.StrictInterior.refines strict
  let left := Clearance.Box.Line.Elimination.Band.selectedBandLeftClearance elimination ambient center radiusPositive
  let right := Clearance.Box.Line.Elimination.Band.selectedBandRightClearance elimination ambient center radiusPositive
  let bottom := Clearance.Box.Line.Elimination.Band.selectedBandBottomClearance elimination ambient center
    radiusPositive
  let top := Clearance.Box.Line.Elimination.Band.selectedBandTopClearance elimination ambient center radiusPositive
  have refinesAmbient := refinesCurrent.trans current.refinesAmbient
  let clearance := Clearance.Box.Boundary.Lines.boundaryOfLines
    (Clearance.Box.Line.Basic.VerticalLineClearance.restrict left refinesAmbient)
    (Clearance.Box.Line.Basic.VerticalLineClearance.restrict right refinesAmbient)
    (Clearance.Box.Line.Basic.HorizontalLineClearance.restrict bottom refinesAmbient)
    (Clearance.Box.Line.Basic.HorizontalLineClearance.restrict top refinesAmbient)
  have winding : Winding.Box.Basic.quadrupledBoxWinding p band.box = 4 :=
    Winding.Box.Newton.Band.quadrupledBoxWinding_eq_four_of_newtonBand degreeAtLeastTwo core.newton
      source.refinesAmbient radiusPositive band refinesCurrent core.displacementSmall taylorSmall
  have radiusEighth : r ≤ (1 / 8 : Fraction.Rational) * epsilon :=
    radiusEighthRequest.trans (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Fraction.Order.Basic.min_le_left _ _) (by decide))
  have radiusSquare := Order.Arithmetic.pow_le_pow_direct radiusPositive.le radiusEighth 2
  have diagonal : band.box.diagonalSq ≤ epsilon ^ 2 := by
    calc
      band.box.diagonalSq ≤ 32 * r ^ 2 := band.diagonalSq_le radiusPositive
      _ ≤ 32 * ((1 / 8 : Fraction.Rational) * epsilon) ^ 2 :=
        Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radiusSquare
          (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)).le
      _ = (32 * (1 / 8 : Fraction.Rational) ^ 2) * epsilon ^ 2 := by ring1
      _ = (1 / 2 : Fraction.Rational) * epsilon ^ 2 := by
        have coefficientIdentity : (32 * (1 / 8 : Fraction.Rational) ^ 2) = 1 / 2 := by
          change ((32 : Nat) : Fraction.Rational) *
            (((1 : Nat) : Fraction.Rational) / ((8 : Nat) : Fraction.Rational)) ^ 2 =
              ((1 : Nat) : Fraction.Rational) / ((2 : Nat) : Fraction.Rational)
          rw [Fraction.Cast.natCast_eq_fromInt 32, Fraction.Cast.natCast_eq_fromInt 8,
            Fraction.Cast.natCast_eq_fromInt 1, Fraction.Cast.natCast_eq_fromInt 2]
          decide
        rw [coefficientIdentity]
      _ ≤ 1 * epsilon ^ 2 := Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by decide) (Order.Arithmetic.sq_nonneg_direct epsilon)
      _ = epsilon ^ 2 := Fraction.Field.one_mul _
  exact
    { state :=
        { box := band.box
          refinesAmbient := refinesAmbient
          proper := band.proper radiusPositive
          clearance := clearance
          rawWindingFour := winding
          ambientLeftClearance := left
          ambientRightClearance := right
          ambientBottomClearance := bottom
          ambientTopClearance := top }
      strict := strict
      accurate := diagonal }

end Purelib.RootIsolation.Newton.Band.Build
