module

import TestPurelib.Geometry.Rational.TurningPaths

/-- Execute the original-path adaptive coordinate-cover regression. -/
public def main : IO Unit :=
  do
    TestPurelib.Geometry.Rational.TurningPaths.checkCoordinateCovers
    TestPurelib.Geometry.Rational.TurningPaths.checkDirectCoordinateCovers
    TestPurelib.Geometry.Rational.TurningPaths.checkSequentialBranches
    TestPurelib.Geometry.Rational.TurningPaths.Products.checkProductBranches
    TestPurelib.Geometry.Rational.TurningPaths.GaussianProducts.checkProductBranches
