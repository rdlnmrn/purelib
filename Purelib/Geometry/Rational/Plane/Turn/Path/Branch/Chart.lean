module

public import Purelib.Geometry.Rational.Plane.Turn.Path.Branch
import Purelib.Tactic.QuotientFreeOmega

/-! # Signed chart passage through an original product branch -/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Branch

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)

variable {parameter : Rational}

/-- The original chart entry and inverse exit recover the source's signed crossing count.

Both terms use the stored phase lift and its actual product carry, once
at each end of the same mapped interval. The middle term is the
independently scanned image, so the formula preserves its winding even
when a chart multiplier is stationary along the interval.
-/
theorem product_phase_crossings {phaseEdge sourceEdge imageEdge : PolynomialEdge}
    {phase : Winding.Comparison phaseEdge parameter} {source : Winding.Comparison sourceEdge parameter}
    {image : Winding.Comparison imageEdge parameter} {phaseInitial sourceInitial : Lifted parameter}
    (phaseBranch : Branch phase.traversal phaseInitial) (sourceBranch : Branch source.traversal sourceInitial)
    (product : {branch : Branch image.traversal (Lifted.compose phaseInitial sourceInitial) //
      branch.final = Lifted.compose phaseBranch.final sourceBranch.final}) :
    (phaseInitial.winding + Direction.carry phaseInitial.positive phaseInitial.direction sourceInitial.direction) +
      image.traversal.crossings -
        (phaseBranch.final.winding + Direction.carry phaseBranch.final.positive
          phaseBranch.final.direction sourceBranch.final.direction) = source.traversal.crossings := by
  have actual := congrArg Lifted.winding product.property
  rewrite [product.val.winding_eq, Lifted.compose_winding, Lifted.compose_winding, sourceBranch.winding_eq] at actual
  omega0

end Purelib.Geometry.Rational.Plane.Turn.Path.Branch

end
