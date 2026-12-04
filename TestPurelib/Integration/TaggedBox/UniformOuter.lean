module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Outer

/-! Ordinary-import clients for original right-edge mesh occurrences. -/

namespace TestPurelib.Integration.TaggedBox.UniformOuter

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Approximation.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

/-- Any bounded row index selects a sample from the original chronological list. -/
example (depth : Nat) (index : Fin (2 ^ depth)) (source : Canonical → Rational) :
    outerSample Box.unit depth index source ∈ (uniform Box.unit depth).samples source :=
  outerSample_mem Box.unit depth index source

/-- The selected original leaf remains on the unit box's right edge. -/
example (depth : Nat) (index : Fin (2 ^ depth)) (source : Canonical → Rational) :
    (outerSample Box.unit depth index source).box.xUpper = 1 :=
  outerSample_xUpper Box.unit depth index source

/-- Every selected original unit-box sample has its indexed dyadic endpoints. -/
example (depth : Nat) (index : Fin (2 ^ depth)) (source : Canonical → Rational) :
    (outerSample Box.unit depth index source).box.yLower = Grid.Unit.node (2 ^ depth) index.castSucc ∧
    (outerSample Box.unit depth index source).box.yUpper = Grid.Unit.node (2 ^ depth) index.succ :=
  outerSample_unit_vertical depth index source

/-- One retained sample has its original membership and all three outer-row coordinates. -/
example (depth : Nat) (index : Fin (2 ^ depth)) (source : Canonical → Rational) :
    let sample := outerSample Box.unit depth index source
    sample ∈ (uniform Box.unit depth).samples source ∧ sample.box.xUpper = 1 ∧
      sample.box.yLower = Grid.Unit.node (2 ^ depth) index.castSucc ∧
      sample.box.yUpper = Grid.Unit.node (2 ^ depth) index.succ :=
  ⟨outerSample_mem Box.unit depth index source, outerSample_xUpper Box.unit depth index source,
    (outerSample_unit_vertical depth index source).1, (outerSample_unit_vertical depth index source).2⟩

/-- The first and last positive-depth rows retain the original vertical endpoints. -/
example (source : Canonical → Rational) :
    (outerSample Box.unit 2 ⟨0, by decide⟩ source).box.yLower = 0 ∧
    (outerSample Box.unit 2 ⟨3, by decide⟩ source).box.yUpper = 1 := by
  change (0 : Rational) = 0 ∧ (1 : Rational) = 1
  exact ⟨rfl, rfl⟩

/-- At depth zero the original box supplies both boundary endpoints. -/
example (source : Canonical → Rational) :
    (outerSample Box.unit 0 ⟨0, by decide⟩ source).box.yLower = 0 ∧
    (outerSample Box.unit 0 ⟨0, by decide⟩ source).box.yUpper = 1 := ⟨rfl, rfl⟩

/-- A lower-then-upper path retains its actual quarter and half endpoints. -/
example (source : Canonical → Rational) :
    (outerSample Box.unit 2 ⟨1, by decide⟩ source).box.yLower = 1 / 4 ∧
    (outerSample Box.unit 2 ⟨1, by decide⟩ source).box.yUpper = 1 / 2 := by
  change (1 / 4 : Rational) = 1 / 4 ∧ (1 / 2 : Rational) = 1 / 2
  exact ⟨rfl, rfl⟩

end TestPurelib.Integration.TaggedBox.UniformOuter
