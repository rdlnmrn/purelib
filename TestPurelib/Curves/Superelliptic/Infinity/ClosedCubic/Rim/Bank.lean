module

public import Purelib.Curves.Superelliptic.Infinity.RimBank
public import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Rim.Parameters
import TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic.Fixture

/-! # The retained reciprocal primitive bank of the fixed closed cubic -/

namespace TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic

open Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
open Purelib.Data.Rat.Fraction (Rational)

/-- The actual cubic banks keep one shared reciprocal primitive on each installed infinity disk. -/
public def cubicDiskPrimitiveBank (_ : Unit) :=
  @BoundaryGrid.SourcePayments.prepareCappedDiskPrimitiveBank
    3 cubicInput neighborhoods higher products coefficients rows 3
    source domains ordinary.1 ordinary.2 3 (1 : Rational) _ refined.1 refined.2.1 refined.2.2 caps capped
    charts reciprocal perimeter closed attachedMatch.val.forward cubicRimParameters 3 4

end TestPurelib.Curves.Superelliptic.Infinity.ClosedCubic
