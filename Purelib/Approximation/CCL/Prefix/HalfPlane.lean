module

public import Purelib.Geometry.Projective.Chordal.Enclosure
public import Purelib.Approximation.CCL.Cylinder.Spread
public import Purelib.Data.CCL.Encoding.Cylinder.Projective

/-! Rational affine half-plane tests on completed projective CCL prefixes. -/

public section

namespace Purelib.Approximation.CCL.Prefix

open Purelib.Data.CCL.Encoding (Block)
open Purelib.Data.CCL.Encoding.Cylinder.Projective (ProjectiveRealizes)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective
open Line (GaussianLine)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Use the stored homogeneous realization and the diameter of its completed blocks to enclose every realization. -/
@[expose] def chordalEnclosure {blocks : List Block} {witness : GaussianLine}
    (realizes : ProjectiveRealizes blocks witness) : Chordal.Enclosure (ProjectiveRealizes blocks) :=
  ⟨witness, Cylinder.cylinderSpread blocks, realizes.valid, Cylinder.cylinderSpread_nonneg blocks,
    fun candidate => candidate.valid, fun candidate => realizes.chordalSq_le_half_pow candidate⟩

/-- A strict affine classification with the original completed blocks, homogeneous witness and squared budget. -/
abbrev HalfPlaneResult (axis : Vector3 Rational) (blocks : List Block) (witness : GaussianLine) :=
  Chordal.Enclosure.HalfPlaneResult (ProjectiveRealizes blocks) axis witness (Cylinder.cylinderSpread blocks)

/-- Classify all realizations of the completed blocks against the supplied oriented affine line. -/
@[expose] def readHalfPlane (axis : Vector3 Rational) {blocks : List Block} {witness : GaussianLine}
    (realizes : ProjectiveRealizes blocks witness) : HalfPlaneResult axis blocks witness :=
  (chordalEnclosure realizes).readHalfPlane axis

end Purelib.Approximation.CCL.Prefix
