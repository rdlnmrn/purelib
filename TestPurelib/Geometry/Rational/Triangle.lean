module

import Purelib.Geometry.Rational.Affine.Triangle.Parameters
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
meta import Purelib.Geometry.Rational.Affine.Triangle.Parameters
meta import Purelib.Data.Gaussian.Basic
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Executed parameter selection for original rational triangles -/

namespace TestPurelib.Geometry.Rational.Triangle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational

/-- Execute the original selector and check its actual returned clocks and reconstructed point.

Successful readings must be unit clocks on the original triangle. The
expected branch is fixed independently for each displayed geometry;
the selected clock values are not prescribed by a second recipe.
-/
private def checkCase (label : String) (first second third candidate : Canonical)
    (expectSuccess : Bool) : IO Unit := do
  match Affine.Triangle.locate first second third candidate with
  | .inl selected =>
      unless expectSuccess do
        throw (IO.userError s!"triangle {label}: an outside point was accepted")
      let times := selected.val
      unless (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
          Affine.Triangle.point first second third times.1 times.2 = candidate do
        throw (IO.userError s!"triangle {label}: returned clocks failed actual unit or reconstruction checks")
  | .inr _ =>
      if expectSuccess then
        throw (IO.userError s!"triangle {label}: a contained point was rejected")
      else pure ()

/-- Run fixed interior, boundary, invalid, collinear and stationary triangle selections.

Both orientations and all three positions of a collinear third vertex
are exercised. Repeated initial vertices and fully stationary triangles
retain their expected success or proved-invalidity branch.
-/
def check : IO Unit := do
  let first : Canonical := ⟨0, 0⟩
  let second : Canonical := ⟨2, 0⟩
  let third : Canonical := ⟨0, 2⟩
  checkCase "positive interior" first second third ⟨1 / 2, 1 / 2⟩ true
  checkCase "reversed interior" first third second ⟨1 / 2, 1 / 2⟩ true
  checkCase "first vertex" first second third first true
  checkCase "second vertex" first second third second true
  checkCase "third vertex" first second third third true
  checkCase "outside" first second third ⟨2, 2⟩ false
  checkCase "collinear below" first second ⟨-2, 0⟩ ⟨-1, 0⟩ true
  checkCase "collinear within" first second ⟨1, 0⟩ ⟨3 / 2, 0⟩ true
  checkCase "collinear above" first second ⟨4, 0⟩ ⟨3, 0⟩ true
  checkCase "repeated initial" ⟨1, 1⟩ ⟨1, 1⟩ ⟨3, 1⟩ ⟨2, 1⟩ true
  checkCase "stationary inside" ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩ true
  checkCase "stationary outside" ⟨1, 1⟩ ⟨1, 1⟩ ⟨1, 1⟩ ⟨2, 1⟩ false
  checkCase "off line" first second ⟨4, 0⟩ ⟨1, 1⟩ false

#eval check

end TestPurelib.Geometry.Rational.Triangle
