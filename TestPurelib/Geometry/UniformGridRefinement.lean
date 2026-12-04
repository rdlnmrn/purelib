module

import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Uniform.Refinement

/-! Ordinary-import clients for original uniform mesh refinement indices. -/

open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Approximation.Rational.Grid

example (depth extra : Nat) (coarse : Fin (2 ^ depth)) (offset : Fin (2 ^ extra)) :
    (refinedIndex depth extra coarse offset).val = coarse.val * 2 ^ extra + offset.val :=
  refinedIndex_val depth extra coarse offset

example (depth extra : Nat) (index : Fin (2 ^ (depth + extra))) :
    refinedIndex depth extra (refinedCoarse depth extra index) (refinedOffset depth extra index) = index :=
  refinedIndex_decode depth extra index

example (depth extra : Nat) :
    (refinedIndices depth extra).reverse = List.ofFn (fun index : Fin (2 ^ (depth + extra)) => index.rev) :=
  refinedIndices_reverse depth extra

example (depth extra : Nat) (coarse : Fin (2 ^ depth)) (offset : Fin (2 ^ extra)) :
    refinedIndex depth extra coarse.rev offset.rev = reversedRefinedIndex depth extra coarse offset :=
  refinedIndex_reverse depth extra coarse offset

example (depth extra : Nat) (coarse : Fin (2 ^ depth)) (offset : Fin (2 ^ extra)) :
    let fine := refinedIndex depth extra coarse offset
    Unit.node (2 ^ (depth + extra)) fine.castSucc =
        (1 - Unit.node (2 ^ extra) offset.castSucc) * Unit.node (2 ^ depth) coarse.castSucc +
          Unit.node (2 ^ extra) offset.castSucc * Unit.node (2 ^ depth) coarse.succ ∧
      Unit.node (2 ^ (depth + extra)) fine.succ =
        (1 - Unit.node (2 ^ extra) offset.succ) * Unit.node (2 ^ depth) coarse.castSucc +
          Unit.node (2 ^ extra) offset.succ * Unit.node (2 ^ depth) coarse.succ :=
  refinedIndex_node_endpoints depth extra coarse offset

example : (refinedIndices 0 0).map Fin.val = [0] := by decide

example : (refinedIndices 1 2).map Fin.val = [0, 1, 2, 3, 4, 5, 6, 7] := by decide

example : ((refinedIndices 1 2).reverse).map Fin.val = [7, 6, 5, 4, 3, 2, 1, 0] := by decide

example : (refinedIndices 0 2).map Fin.val = [0, 1, 2, 3] := by decide

example : (refinedIndices 2 0).map Fin.val = [0, 1, 2, 3] := by decide

example (depth extra : Nat) (coarse : Fin (2 ^ depth)) (offset : Fin (2 ^ extra))
    (source : Purelib.Data.Gaussian.Basic.Canonical → Purelib.Data.Rat.Fraction.Rational) :
    refinedOuterSample Purelib.Geometry.Rational.Box.unit depth extra coarse offset source ∈
      (uniform Purelib.Geometry.Rational.Box.unit (depth + extra)).samples source :=
  refinedOuterSample_mem _ depth extra coarse offset source
