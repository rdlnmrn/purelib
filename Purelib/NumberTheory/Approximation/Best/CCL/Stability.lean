module

public import Purelib.NumberTheory.Approximation.Best.Cylinder.Stability
public import Purelib.Data.CCL.Encoding.Prefix.Enclosure
public import Purelib.Data.CCL.Name.Boxed.Process
public import Purelib.Geometry.Projective.Chordal.CCL.Box
import Purelib.Geometry.Rational.Box.Bounds

/-! # Persistent strict-exterior and consecutive-best certificates for CCL readings -/

public section

namespace Purelib.NumberTheory.Approximation.Best.CCL

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.GaussianInt.Pair.Basic (ConvergentPair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.CCL.Encoding
open Purelib.Data.CCL.Name.Boxed.Process (ProgressiveName)
open Purelib.Geometry
open Purelib.Geometry.Rational.Box
open Cylinder.Basis (StrictExteriorCertificate)
open Cylinder.Stability

variable {center sample : Canonical} {lower upper : ConvergentPair}

/-- Refine the existing parser enclosure around a strictly interior certified centre.

The new box pays every finite competitor comparison. Its word, parser state and cached inverse
are inherited from the original prefix. -/
@[expose] def exteriorEnclosure (enclosure : Prefix.Enclosure) (inside : enclosure.box.StrictContains center)
    (certificate : StrictExteriorCertificate center lower upper) : Prefix.Enclosure :=
  let positive := exteriorDistanceSq_pos certificate
  enclosure.refine (Neighborhood.innerBox enclosure.box center inside (exteriorDistanceSq center lower upper) positive)
    (Neighborhood.innerBox_proper inside positive)
    (Refinement.StrictInterior.refines (Neighborhood.innerBox_strictInterior inside positive))

/-- Every child of the chosen neighbourhood preserves the complete strict-exterior certificate.

The centre can disappear at a later refinement. Only the child's reading must belong to that child. -/
theorem strictExterior_of_refines (enclosure : Prefix.Enclosure) (inside : enclosure.box.StrictContains center)
    (certificate : StrictExteriorCertificate center lower upper)
    (window : (Error.denominatorQuadrance upper : Rational) * Error.errorQuadrance center lower ≤ 9 / 2)
    {child : Geometry.Rational.Box} (nested : child.Refines (exteriorEnclosure enclosure inside certificate).box)
    (reading : child.Contains sample) : StrictExteriorCertificate sample lower upper :=
  strictExteriorCertificate_of_distance certificate window
    (Neighborhood.innerBox_distance_lt inside (exteriorDistanceSq_pos certificate) (nested.contains reading))

/-- The full strict-exterior certificate (and hence consecutive-best status) persists at every reading admitted
by a refining boxed word.

The base box contains the reference centre and pays the full exterior budget. Subsequent boxes
may move their anchors and discard the centre while retaining the same convergent pair. -/
theorem consecutive_of_boxed {name : ProgressiveName} {base child : name.State}
    (certificate : StrictExteriorCertificate center lower upper)
    (window : (Error.denominatorQuadrance upper : Rational) * Error.errorQuadrance center lower ≤ 9 / 2)
    (inside : (name.certificate base).box.Contains center)
    (small : (name.certificate base).box.diagonalSq < exteriorDistanceSq center lower upper)
    (nested : (name.certificate child).box.Refines (name.certificate base).box)
    (reading : (name.certificate child).Possible sample) : StrictExteriorCertificate sample lower upper :=
  strictExteriorCertificate_of_distance certificate window
    (((name.certificate base).box.normSq_sub_le_diagonalSq
      (nested.contains ((name.certificate child).possible_inside reading)) inside).trans_lt small)

open Purelib.Geometry.Projective
open Cylinder.Projective (ProjectiveRealizes)

/-- One interior reference point certifies every affine reading of a sufficiently narrow completed prefix.

The rational boundary gap of the chosen exterior neighbourhood determines the required spread,
including when the second representative has arbitrarily large affine coordinates. -/
theorem strictExterior_of_completed {blocks : List Block} {a b : Line.GaussianLine}
    (enclosure : Prefix.Enclosure) (inside : enclosure.box.StrictContains center)
    (certificate : StrictExteriorCertificate center lower upper)
    (window : (Error.denominatorQuadrance upper : Rational) * Error.errorQuadrance center lower ≤ 9 / 2)
    (first : ProjectiveRealizes blocks a) (second : ProjectiveRealizes blocks b)
    (firstAffine : a.Equivalent (Line.Proj.affine center)) (secondAffine : b.Equivalent (Line.Proj.affine sample))
    (small : (1 / 2 : Rational) ^ blocks.length <
      Chordal.Box.Interior.strictChordalGap (exteriorEnclosure enclosure inside certificate).box center) :
    StrictExteriorCertificate sample lower upper :=
  strictExterior_of_refines enclosure inside certificate window (refines_refl _)
    (Chordal.CCL.Box.contains_of_completed_gap first second firstAffine secondAffine
      (Neighborhood.innerBox_strictContains_center inside (exteriorDistanceSq_pos certificate)) small)

end Purelib.NumberTheory.Approximation.Best.CCL

end
