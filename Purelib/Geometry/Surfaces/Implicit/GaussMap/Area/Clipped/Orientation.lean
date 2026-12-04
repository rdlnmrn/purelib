module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Area.Clipped
-- The original clipped functions provide the signed and absolute coefficient folds.
public import Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary.Reverse
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Orientation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_neg)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.BoxRefinement.IncidenceBoundary (reverseFace reverseFaces)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan (cellArea cellArea_reverse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- The incidence reversal preserves each original face index and negates its clipped weight. -/
private theorem clippedWeight_reverse {faceCount : Nat} (box : Box)
    (faces : Fin faceCount → CoordinateTriangle) (face : Fin faceCount) :
    cellArea box (reverseFaces faces face) = -cellArea box (faces face) := by
  unfold reverseFaces reverseFace
  exact cellArea_reverse box (faces face).first (faces face).second (faces face).third

/-- Reversing the indexed physical faces negates the clipped reading at the same tags.

Each original face index retains its original tag. The independently computed
clipped weight changes sign even for faces crossing the clipping rectangle. -/
public theorem clippedQuarter_reverseFaces {faceCount : Nat} (box : Box)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (period : QuarterPeriod.Quadrature) :
    clippedQuarter box (reverseFaces faces) tags period = -clippedQuarter box faces tags period := by
  unfold clippedQuarter
  calc
    _ = sumFin (fun face => -(cellArea box (faces face) * projectiveQuarterArea period (tags face))) := by
      apply sumFin_congr
      intro face
      rw [clippedWeight_reverse box faces face]
      ring1
    _ = _ := sumFin_neg _

/-- The absolute clipped mass is unchanged by reversing the original indexed faces. -/
public theorem clippedMass_reverseFaces {faceCount : Nat} (box : Box)
    (faces : Fin faceCount → CoordinateTriangle) :
    clippedMass box (reverseFaces faces) = clippedMass box faces := by
  unfold clippedMass
  apply sumFin_congr
  intro face
  rw [clippedWeight_reverse box faces face, Bounds.Abs.abs_neg_direct]

/-- Transfer a positive-cover retag estimate back to the original signed clipped reading.

The original face indices, tags, quadrature and absolute clipped mass are
retained. The signed reference is negated with the original weights. -/
public theorem abs_clippedQuarter_add_le_of_reverse {faceCount : Nat} (box : Box)
    (faces : Fin faceCount → CoordinateTriangle) (tags : Fin faceCount → Point Rational)
    (period : QuarterPeriod.Quadrature) {reference allowance : Rational}
    (paid : Fraction.abs (clippedQuarter box (reverseFaces faces) tags period - reference) ≤
      clippedMass box (reverseFaces faces) * allowance) :
    Fraction.abs (clippedQuarter box faces tags period + reference) ≤ clippedMass box faces * allowance := by
  have reverse := clippedQuarter_reverseFaces box faces tags period
  have signed : clippedQuarter box faces tags period + reference =
      -(clippedQuarter box (reverseFaces faces) tags period - reference) := by
    rw [reverse]
    ring1
  rw [signed, Bounds.Abs.abs_neg_direct]
  rw [clippedMass_reverseFaces] at paid
  exact paid

end Purelib.Geometry.Surfaces.Implicit.GaussMap
