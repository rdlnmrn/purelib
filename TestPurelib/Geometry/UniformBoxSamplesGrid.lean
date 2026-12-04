module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid

/-! # Arbitrary original uniform-box sample endpoints -/

namespace TestPurelib.Geometry.UniformBoxSamplesGrid

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Rational

/-- An arbitrary original sample retains two bounded consecutive-node witnesses. -/
example (depth : Nat) (source : Canonical → Rational) (sample : Mesh.Sample source)
    (member : sample ∈ (Mesh.uniform Box.unit depth).samples source) :
    ∃ i j : Fin (2 ^ depth),
      sample.box.xLower = Grid.Unit.node (2 ^ depth) i.castSucc ∧
      sample.box.xUpper = Grid.Unit.node (2 ^ depth) i.succ ∧
      sample.box.yLower = Grid.Unit.node (2 ^ depth) j.castSucc ∧
      sample.box.yUpper = Grid.Unit.node (2 ^ depth) j.succ :=
  Mesh.samples_unit_grid depth source sample member

end TestPurelib.Geometry.UniformBoxSamplesGrid
