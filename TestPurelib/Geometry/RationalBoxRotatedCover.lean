module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.QuarterRotation

/-! # Rotation of an actual ordered boundary cover -/

namespace TestPurelib.Geometry.RationalBoxRotatedCover

open Purelib.Geometry.Rational
open Purelib.Geometry.Plane
open Purelib.Data.Rat.Fraction (Rational)
open Box.PolynomialBoundary.Tagged.Mesh

/-- A rectangular original leaf. -/
def leaf : Box := ⟨0, 2, 0, 1, by decide, by decide⟩

/-- A point at the leaf's corner, also a degenerate cover box. -/
def corner : Box := ⟨2, 2, 1, 1, by decide, by decide⟩

/-- A distant degenerate box. -/
def distant : Box := ⟨4, 4, 4, 4, by decide, by decide⟩

/-- The actual cover retains both occurrences of the touching corner. -/
def cover : List Box := [distant, corner, corner, leaf]

/-- Empty covers remain empty and do not meet any rotated leaf. -/
example (q : Quadrant) : meetsCover (Box.QuarterRotation.rotate q leaf) ([] : List Box) = false := rfl

/-- The original cover contains two separate occurrences of the same point box. -/
example : cover = [distant, corner, corner, leaf] := rfl

/-- Closed touching selects the original leaf, including after any quarter rotation. -/
example (q : Quadrant) :
    meetsCover (Box.QuarterRotation.rotate q leaf) (cover.map (Box.QuarterRotation.rotate q)) = true :=
  (meetsCover_rotate q leaf cover).trans (by decide)

/-- The repeated corner boxes alone meet the leaf at their shared endpoint. -/
example (q : Quadrant) :
    meetsCover (Box.QuarterRotation.rotate q leaf)
      ([corner, corner].map (Box.QuarterRotation.rotate q)) = true :=
  (meetsCover_rotate q leaf [corner, corner]).trans (by decide)

/-- A distant point does not meet the original leaf, before or after rotation. -/
example (q : Quadrant) :
    meetsCover (Box.QuarterRotation.rotate q leaf) ([distant].map (Box.QuarterRotation.rotate q)) = false :=
  (meetsCover_rotate q leaf [distant]).trans (by decide)

/-- Repeated and degenerate occurrences remain in the content sum. -/
example (q : Quadrant) :
    ((cover.map (Box.QuarterRotation.rotate q)).map Box.Content.boxContent).sum = 2 :=
  (rotatedCover_content q cover).trans (by decide)

/-- Each repeated point occurrence contributes separately to the enlargement weight. -/
example (q : Quadrant) :
    coverEnlargementWeight (cover.map (Box.QuarterRotation.rotate q)) = 22 :=
  (rotatedCover_enlargementWeight q cover).trans (by decide)

/-- The same request retains its original margin, including for the empty cover. -/
example (q : Quadrant) (extra : Rational) :
    coverMargin (cover.map (Box.QuarterRotation.rotate q)) extra = coverMargin cover extra ∧
      coverMargin (([] : List Box).map (Box.QuarterRotation.rotate q)) extra = coverMargin [] extra :=
  ⟨rotatedCover_margin q cover extra, rotatedCover_margin q [] extra⟩

/-- The existing payment applies to the actual rotated list and the original request. -/
example (q : Quadrant) {extra : Rational} (positive : 0 < extra) :
    ((cover.map (Box.QuarterRotation.rotate q)).map fun candidate => Box.Content.boxContent
      (candidate.enlarge (coverMargin cover extra) (coverMargin_positive cover positive).le)).sum ≤
      (cover.map Box.Content.boxContent).sum + extra :=
  rotatedCover_enlarged_content_le q cover positive

end TestPurelib.Geometry.RationalBoxRotatedCover
