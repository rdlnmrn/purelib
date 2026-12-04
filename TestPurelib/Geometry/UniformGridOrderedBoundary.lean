module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Grid
import Purelib.Data.List.OfFn.Basic

/-! Ordinary-import checks for ordered original uniform-mesh boundary samples. -/

namespace TestPurelib.Geometry.UniformGridOrderedBoundary

open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)

/-- A nonconstant source preserves the original anchor-dependent readings. -/
def source (point : Canonical) : Rational := point.re + 2 * point.im

example (depth : Nat) :
    List.Sublist
      (List.ofFn (fun i : Fin (2 ^ depth) =>
        Mesh.gridSample Box.unit depth (Mesh.lastIndex depth) i source))
      ((Mesh.uniform Box.unit depth).observe source).samples :=
  Mesh.gridSample_right_sublist Box.unit depth source

example (depth : Nat) :
    List.Sublist
      (List.ofFn (fun i : Fin (2 ^ depth) =>
        Mesh.gridSample Box.unit depth i (Mesh.lastIndex depth) source))
      ((Mesh.uniform Box.unit depth).observe source).samples :=
  Mesh.gridSample_upper_sublist Box.unit depth source

example : (Mesh.lastIndex 0).val = 0 := rfl

example : (Mesh.lastIndex 2).val = 3 := rfl

example : List.Sublist
    [Mesh.gridSample Box.unit 2 (Mesh.lastIndex 2) (0 : Fin 4) source,
     Mesh.gridSample Box.unit 2 (Mesh.lastIndex 2) (Fin.succ (0 : Fin 3)) source,
     Mesh.gridSample Box.unit 2 (Mesh.lastIndex 2) (Fin.succ (Fin.succ (0 : Fin 2))) source,
     Mesh.gridSample Box.unit 2 (Mesh.lastIndex 2) (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) source]
    ((Mesh.uniform Box.unit 2).samples source) := by
  simpa only [Purelib.Data.List.OfFn.Basic.ofFn_succ, List.ofFn_zero] using
    Mesh.gridSample_right_sublist Box.unit 2 source

example : List.Sublist
    [Mesh.gridSample Box.unit 2 (0 : Fin 4) (Mesh.lastIndex 2) source,
     Mesh.gridSample Box.unit 2 (Fin.succ (0 : Fin 3)) (Mesh.lastIndex 2) source,
     Mesh.gridSample Box.unit 2 (Fin.succ (Fin.succ (0 : Fin 2))) (Mesh.lastIndex 2) source,
     Mesh.gridSample Box.unit 2 (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))) (Mesh.lastIndex 2) source]
    ((Mesh.uniform Box.unit 2).samples source) := by
  simpa only [Purelib.Data.List.OfFn.Basic.ofFn_succ, List.ofFn_zero] using
    Mesh.gridSample_upper_sublist Box.unit 2 source

end TestPurelib.Geometry.UniformGridOrderedBoundary
