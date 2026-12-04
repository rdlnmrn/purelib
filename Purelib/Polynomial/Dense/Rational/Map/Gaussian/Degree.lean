module

public import Purelib.Polynomial.Dense.Rational.Map.Gaussian
import Purelib.Polynomial.Dense.Map.Ring
import Purelib.Data.Gaussian.Cast.Real

/-!
# Degree of the original Gaussian coefficient embedding

The exact ordered coefficient map preserves normalization and degree. No
coefficient table or source polynomial is replaced.
-/

public section

namespace Purelib.Polynomial.Dense.Rational.Map.Gaussian

open Purelib.Data.Gaussian.Cast
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)

/-- The original Gaussian coefficient embedding preserves the rational polynomial's natural degree. -/
theorem gaussianPolynomial_natDegree (polynomial : CoordinatePolynomial) :
    (gaussianPolynomial polynomial).natDegree = polynomial.natDegree := by
  change (Dense.Map.map CoordinateTaylor.ofCoordinate polynomial).natDegree = polynomial.natDegree
  exact Dense.Map.map_natDegree CoordinateTaylor.ofCoordinate ofCoordinate_zero ofCoordinate_injective polynomial

/-- A normalized rational table remains normalized under its original Gaussian coefficient embedding. -/
theorem gaussianPolynomial_normalized (polynomial : CoordinatePolynomial)
    (normalized : polynomial.normalize = polynomial) :
    (gaussianPolynomial polynomial).normalize = gaussianPolynomial polynomial := by
  change (Dense.Map.map CoordinateTaylor.ofCoordinate polynomial).normalize =
    Dense.Map.map CoordinateTaylor.ofCoordinate polynomial
  calc
    _ = Dense.Map.map CoordinateTaylor.ofCoordinate polynomial.normalize :=
      (Dense.Map.map_normalize CoordinateTaylor.ofCoordinate ofCoordinate_zero ofCoordinate_injective polynomial).symm
    _ = _ := congrArg (Dense.Map.map CoordinateTaylor.ofCoordinate) normalized

end Purelib.Polynomial.Dense.Rational.Map.Gaussian

end
