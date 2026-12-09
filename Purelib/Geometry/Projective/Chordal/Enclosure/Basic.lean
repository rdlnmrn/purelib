module

public import Purelib.Geometry.Projective.Chordal.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Homogeneous centres and squared-chordal budgets for an indexed family of readings. -/

public section

namespace Purelib.Geometry.Projective.Chordal

open Purelib.Data.Rat.Fraction (Rational)
open Line (GaussianLine)
open Line.Gaussian.Proj (HasNonzeroCoordinate)

/-- A valid homogeneous centre and squared-chordal bound shared by all the original candidates.

The candidate evidence is supplied by its owner, so observing the enclosure requires no enumeration. -/
structure Enclosure (Candidate : GaussianLine → Sort u) where
  /-- The homogeneous centre of the retained ball. -/
  center : GaussianLine
  /-- The paid upper bound on squared chordal distance. -/
  radiusSq : Rational
  /-- The centre is a valid projective representative. -/
  centerValid : HasNonzeroCoordinate center
  /-- The squared allowance is nonnegative. -/
  nonnegative : 0 ≤ radiusSq
  /-- Every candidate supplies a valid representative. -/
  valid : ∀ {point}, Candidate point → HasNonzeroCoordinate point
  /-- Every candidate lies within the displayed allowance. -/
  near : ∀ {point}, Candidate point → Basic.chordalSq center point ≤ radiusSq

constructive_injectivity Enclosure

end Purelib.Geometry.Projective.Chordal
