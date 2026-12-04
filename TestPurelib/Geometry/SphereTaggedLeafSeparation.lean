module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Separation
import Purelib.Geometry.Rational.Box.Sample

/-! # Original nested tagged leaf separation -/

namespace TestPurelib.Geometry.SphereTaggedLeafSeparation

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- Each leaf retains its box and the original anchor tag. -/
def leaf (box : Box) : Mesh box := .leaf ⟨box.anchor, box.contains_anchor⟩

/-- Nested cuts include a repeated zero-width box and ordinary shared edges. -/
def nested : Mesh Box.unit :=
  .vertical 0 (by constructor <;> decide)
    (.horizontal (1 / 2) (by constructor <;> decide)
      (.vertical 0 (by constructor <;> decide) (leaf _) (leaf _)) (leaf _))
    (.horizontal (1 / 2) (by constructor <;> decide) (leaf _) (leaf _))

/-- The original source evaluated at each leaf tag. -/
def source (point : Canonical) : Rational := point.re + point.im

/-- The two repeated collapsed leaves remain distinct occurrences. -/
example : ((nested.observe source).samples.get ⟨0, by decide⟩).box =
    ((nested.observe source).samples.get ⟨1, by decide⟩).box := by rfl

/-- The original observation separates even those two equal, zero-width boxes. -/
example : ((nested.observe source).samples.get ⟨0, by decide⟩).box.InteriorSeparated
    ((nested.observe source).samples.get ⟨1, by decide⟩).box :=
  (nested.observe source).samples_interiorSeparated ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)

/-- Leaves across nested horizontal and vertical cuts remain separated in reverse order. -/
example : ((nested.observe source).samples.get ⟨4, by decide⟩).box.InteriorSeparated
    ((nested.observe source).samples.get ⟨2, by decide⟩).box :=
  (nested.observe source).samples_interiorSeparated ⟨4, by decide⟩ ⟨2, by decide⟩ (by decide)

end TestPurelib.Geometry.SphereTaggedLeafSeparation
