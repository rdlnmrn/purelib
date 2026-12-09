module

import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Interval.Proper
import Purelib.Polynomial.Dense.Rational.Basic
public import Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition.Cut
import Purelib.Data.Rat.Interval.Width
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Interval.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Interval.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

namespace Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition

open Purelib
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational

-- The retained nominal datatype intentionally repeats its module basename.

@[expose] public section

set_option genInjectivity false in
/-- Finite binary subdivision syntax.  Cells and cut certificates are stored
explicitly instead of in dependent indices, keeping elaboration inexpensive.

Each leaf stores its proper rational cell. Each internal node retains
the original safe cut certificate and its two displayed child trees,
without replacing their interval owners or recomputing any cut. -/
inductive Subdivision (numerator denominator : Basic.CoordinatePolynomial) where
  /-- A terminal subdivision cell with its rational interval retained. -/ | leaf (cell : Interval.Proper.Cell)
  /-- An internal cell with its safe cut certificate and two displayed child subdivisions. -/ | split (cell :
    Interval.Proper.Cell) (data : Cut.SafeSplit numerator denominator cell)
      (left right : Subdivision numerator
        denominator)

constructive_injectivity Subdivision

end

namespace Subdivision

/-- Execute exactly the requested number of safe central-third rounds.

Zero depth retains the original cell as one leaf. Each successor depth
retains one actual safe split and recursively builds its two original
child cells at the preceding depth. -/
@[expose] public def build
    (numerator denominator : Basic.CoordinatePolynomial)
    (denominatorNonzero : denominator.isZero = false) :
    Nat → Interval.Proper.Cell → Subdivision numerator denominator
  | 0, cell => .leaf cell
  | depth + 1, cell =>
      let data := Cut.safeSplit numerator denominator denominatorNonzero cell
      .split cell data
        (build numerator
          denominator denominatorNonzero depth data.leftCell)
        (build numerator
          denominator denominatorNonzero depth data.rightCell)

/-- Read the terminal cells in left-to-right order.

An internal node concatenates the two child leaf lists without recomputing any safe cut. -/
@[expose] public def leaves {numerator denominator : Basic.CoordinatePolynomial} :
    Subdivision numerator denominator → List Interval.Proper.Cell
  | .leaf cell => [cell]
  | .split _ _ left right => left.leaves ++ right.leaves

/-- Every leaf produced by a finite sequence of safe central-third cuts refines the original interval.

A zero-depth occurrence identifies the original cell. At a split, its
retained occurrence selects one child; that child refinement composes
with the recursively retained leaf refinement. -/
public theorem build_leaf_refines
    (numerator denominator : Basic.CoordinatePolynomial)
    (denominatorNonzero : denominator.isZero = false)
    (depth : Nat) (root : Interval.Proper.Cell) {leaf : Interval.Proper.Cell}
    (member : leaf ∈
      (build numerator denominator denominatorNonzero depth root).leaves) :
    leaf.interval.Refines root.interval := by
  induction depth generalizing root with
  | zero =>
      change leaf ∈ [root] at member
      have sameCell := Data.List.Membership.mem_singleton.mp member
      cases sameCell
      exact ⟨le_rfl, le_rfl⟩
  | succ depth inductionHypothesis =>
      let data := Cut.safeSplit numerator denominator denominatorNonzero root
      change leaf ∈
        (build numerator denominator denominatorNonzero depth data.leftCell).leaves ++
          (build numerator denominator denominatorNonzero depth
            data.rightCell).leaves at member
      have childMember := Data.List.Membership.mem_append.mp member
      rcases childMember with leftMember | rightMember
      · have leafChild := inductionHypothesis data.leftCell leftMember
        have childRoot := Interval.Bounds.leftChild_refines root.interval data.cut
          data.lowerLt.le data.upperLt.le
        exact Interval.Refinement.intervalRefines_trans leafChild childRoot
      · have leafChild := inductionHypothesis data.rightCell rightMember
        have childRoot := Interval.Bounds.rightChild_refines root.interval data.cut
          data.lowerLt.le data.upperLt.le
        exact Interval.Refinement.intervalRefines_trans leafChild childRoot

/-- The closed leaves of the generated subdivision cover every rational point of the original cell. -/
public theorem build_leaves_cover
    (numerator denominator : Basic.CoordinatePolynomial) (nonzero : denominator.isZero = false)
    (depth : Nat) (root : Interval.Proper.Cell) (x : Fraction.Rational) (inside : root.interval.Contains x) :
    ∃ leaf ∈ (build numerator denominator nonzero depth root).leaves, leaf.interval.Contains x := by
  induction depth generalizing root with
  | zero => exact ⟨root, List.Mem.head _, inside⟩
  | succ depth ih =>
    let cut := Cut.safeSplit numerator denominator nonzero root
    change ∃ leaf ∈ (build numerator denominator nonzero depth cut.leftCell).leaves ++
      (build numerator denominator nonzero depth cut.rightCell).leaves, leaf.interval.Contains x
    rcases le_total x cut.cut with left | right
    · obtain ⟨leaf, member, covers⟩ := ih cut.leftCell ⟨inside.1, left⟩
      exact ⟨leaf, Data.List.Membership.mem_append.mpr (Or.inl member), covers⟩
    · obtain ⟨leaf, member, covers⟩ := ih cut.rightCell ⟨right, inside.2⟩
      exact ⟨leaf, Data.List.Membership.mem_append.mpr (Or.inr member), covers⟩

/-- Every leaf built at a requested depth is at most the fixed `2/3`
contraction power times the initial width.

The retained safe split contracts each original child by less than
two thirds. The same positive contraction power transports the recursive
leaf width bound without altering the requested depth or cell owners. -/
public theorem build_leaf_width_le
    (numerator denominator : Basic.CoordinatePolynomial)
    (denominatorNonzero : denominator.isZero = false)
    (depth : Nat) (root : Interval.Proper.Cell) {leaf : Interval.Proper.Cell}
    (member : leaf ∈
      (build numerator denominator denominatorNonzero depth root).leaves) :
    (Interval.Bounds.width leaf.interval) ≤
      (2 / 3 : Fraction.Rational) ^ depth * (Interval.Bounds.width root.interval) := by
  induction depth generalizing root with
  | zero =>
      change leaf ∈ [root] at member
      have sameCell := Data.List.Membership.mem_singleton.mp member
      cases sameCell
      change Interval.Bounds.width leaf.interval ≤
        (1 : Fraction.Rational) * Interval.Bounds.width leaf.interval
      have identity : (1 : Fraction.Rational) * Interval.Bounds.width leaf.interval =
          Interval.Bounds.width leaf.interval := by
        rw [Fraction.Field.mul_comm]
        exact Fraction.Field.mul_one_direct _
      exact le_of_eq identity.symm
  | succ depth inductionHypothesis =>
      let data := Cut.safeSplit numerator denominator denominatorNonzero root
      change leaf ∈
        (build numerator denominator denominatorNonzero depth data.leftCell).leaves ++
          (build numerator denominator denominatorNonzero depth
            data.rightCell).leaves at member
      have childMember := Data.List.Membership.mem_append.mp member
      rcases childMember with leftMember | rightMember
      · exact (inductionHypothesis data.leftCell leftMember).trans
          (Geometric.Depth.contracted_width_le (by decide) depth data.leftContracts.le)
      · exact (inductionHypothesis data.rightCell rightMember).trans
          (Geometric.Depth.contracted_width_le (by decide) depth data.rightContracts.le)

end Subdivision

end Purelib.Polynomial.Dense.Rational.CauchyIndex.EventPartition
