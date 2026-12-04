module

import Purelib.Examples.RationalFunctions.MappedBoxes

import TestPurelib.RationalFunctions.MappedBoxStokes
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Map
import Purelib.Geometry.Rectangle.Partition.PreparedRectangleOverlap
import Purelib.Geometry.Rational.Box.CoordinateMap
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Square
import Purelib.Integration.CertifiedProgram.Process
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Tactic.Ring

/-!
# Exact mapped cells for the retained non-affine reversing chart

Import-all is needed only to reduce the original MappedBoxStokes private map,
box, denominator, inverse, expression and source-program caches. The actual
coordinate images and weights use those same original parents; no duplicate
map or replacement source controller is constructed.
-/

namespace TestPurelib.RationalFunctions.MappedBoxStokes.Area

open Purelib.Examples.RationalFunctions.ReversingChart
open Purelib.Examples.RationalFunctions.ReversingChart.Source
open Purelib.Examples.RationalFunctions.MappedBoxes

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Integration
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian
open Purelib.Data.Gaussian
open Purelib.Data.List

/-- The four genuine source quadrants and their actual nonlinear images are captured once. -/
private def quarters := Cells.build 1

/-- The same retained nonlinear image frontier has exactly the original target rectangle weight. -/
example : PreparedBoxPartitions.sumCells Content.boxContent quarters.target = Content.boxContent imageBox :=
  quarters.weight

/-- Separate source and mesh payments derive the same prepared source sample's requested image-area error. -/
private theorem chosen_sample {sourceCurrent meshCurrent : Nat} {target : Rational} {positive : 0 < target}
    (actual : Chosen sourceCurrent meshCurrent target positive) :
    -target < actual.1.cache.sample.re - Content.boxContent imageBox ∧
      actual.1.cache.sample.re - Content.boxContent imageBox < target := by
  have radiusPositive : (0 : Rational) < target / 8 :=
    Fraction.Order.Field.div_pos_direct positive (by decide)
  have sourcePaid := quarterRadius_scale_mono integrates.scale_le actual.1.index
  rewrite [← actual.1.radiusSq_eq] at sourcePaid
  have paid : quarterRadius (Family.reciprocalCurlScale data) actual.1.index ≤ (target / 8) ^ 2 :=
    sourcePaid.trans actual.1.radiusSq_accurate.le
  have source := actual.2.2.sample_image_error actual.1.index (target / 8) radiusPositive.le paid
  have mesh := actual.2.2.mesh_budget (target / 8)
  have scalar : 2 * Content.boxContent box * (target / 8) = target / 2 := by
    change 2 * (1 - 0) * (2 - 0) * (target / 8) = target / 2
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    exact (show 2 * (1 - 0) * (2 - 0) * (target * (8 : Rational)⁻¹) =
      target * (4 * (8 : Rational)⁻¹) by ring1).trans
        (congrArg (fun factor : Rational => target * factor) (by decide))
  have meshPaid : quarterRadius (4 * (Content.boxContent box * PreparedBoxPartitions.span box))
      actual.2.1.stage < target / 2 := by
    have actualPaid := actual.2.1.accurate
    rewrite [actual.2.1.allowance_eq] at actualPaid
    exact actualPaid
  have total : PreparedBoxPartitions.sumCells (fun small =>
      2 * Content.boxContent small * (target / 8 + 2 * small.widthX)) actual.2.2.source < target :=
    mesh.trans_lt ((Arithmetic.add_lt_add_left_direct meshPaid
      (2 * Content.boxContent box * (target / 8))).trans_eq
        (by rewrite [scalar]; exact Fraction.Field.two_halves target))
  have sample : actual.1.cache.sample = areaProgram.approximation.sample actual.1.index :=
    congrArg (fun cache => cache.sample) actual.1.cache_eq
  rewrite [← sample] at source
  exact ⟨(Arithmetic.neg_lt_neg_direct total).trans_le source.1, source.2.trans_lt total⟩

/-- The genuine finite change-of-variables estimate concerns the full original Gaussian source sample. -/
private theorem chosen_sample_norm {sourceCurrent meshCurrent : Nat} {target : Rational} {positive : 0 < target}
    (actual : Chosen sourceCurrent meshCurrent target positive) :
    Norm.Basic.normSq (actual.1.cache.sample - (⟨Content.boxContent imageBox, 0⟩ : Canonical)) ≤ target ^ 2 := by
  have signed := chosen_sample actual
  have square := Bounds.Square.sq_le_sq_of_bounds signed.1.le signed.2.le
  have imaginary := congrArg (fun value : Canonical => value.im) (integrates.prepared_sample_moment actual.1)
  dsimp only [] at imaginary
  rewrite [Norm.Basic.normSq_eq_canonical]
  change (actual.1.cache.sample.re - Content.boxContent imageBox) *
      (actual.1.cache.sample.re - Content.boxContent imageBox) +
    (actual.1.cache.sample.im - 0) * (actual.1.cache.sample.im - 0) ≤ target ^ 2
  rewrite [imaginary]
  exact (show (actual.1.cache.sample.re - Content.boxContent imageBox) *
      (actual.1.cache.sample.re - Content.boxContent imageBox) + (0 - 0) * (0 - 0) =
    (actual.1.cache.sample.re - Content.boxContent imageBox) ^ 2 by ring1).trans_le square

/-- An actual retained original output ball inherits the derived non-affine physical-area estimate.

The operational sample-to-ball payment is separate from the genuine
model and mapped-partition payments. The original output, state and
supplied ball are consumed directly; no replacement output or completed
integral relation is supplied or constructed.
-/
private theorem chosen_output_center {sourceCurrent meshCurrent : Nat} {target : Rational} {positive : 0 < target}
    (actual : Chosen sourceCurrent meshCurrent target positive)
    (state : areaOutput.name.process.State) (ball : Enclosure.Ball)
    (original : ball = areaOutput.name.process.ball state) :
    Norm.Basic.normSq (ball.center - (⟨Content.boxContent imageBox, 0⟩ : Canonical)) ≤
      8 * (actual.1.radiusSq + ball.radiusSq) + 2 * target ^ 2 := by
  have operational := actual.1.output_center_le areaOutput rfl state ball original
  have reversed : Norm.Basic.normSq (ball.center - actual.1.cache.sample) ≤
      4 * (actual.1.radiusSq + ball.radiusSq) :=
    (Norm.Bounds.normSq_sub_symm ball.center actual.1.cache.sample).trans_le operational
  have both := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct reversed (chosen_sample_norm actual)) (by decide : (0 : Rational) ≤ 2)
  exact (Norm.Bounds.normSq_sub_le_via ball.center actual.1.cache.sample
    (⟨Content.boxContent imageBox, 0⟩ : Canonical)).trans (both.trans_eq (by ring1))

/-- Independent chronological starts select genuine source and mapped-mesh caches at every positive request. -/
example (sourceCurrent meshCurrent : Nat) (target : Rational) (positive : 0 < target) :
    -target < (choose sourceCurrent meshCurrent target positive).1.cache.sample.re - Content.boxContent imageBox ∧
      (choose sourceCurrent meshCurrent target positive).1.cache.sample.re - Content.boxContent imageBox < target :=
  chosen_sample (choose sourceCurrent meshCurrent target positive)

/-- The original source-to-four-side observation law remains the independently derived retained Stokes controller. -/
example : Equivalence.NamedEquivalent areaOutput.name sideOutput.name := stokes

/-- Every retained original output ball has the finite physical image-area meaning with all payments displayed. -/
example (sourceCurrent meshCurrent : Nat) (target : Rational) (positive : 0 < target)
    (state : areaOutput.name.process.State) (ball : Enclosure.Ball)
    (original : ball = areaOutput.name.process.ball state) :
    Norm.Basic.normSq (ball.center - (⟨Content.boxContent imageBox, 0⟩ : Canonical)) ≤
      8 * ((choose sourceCurrent meshCurrent target positive).1.radiusSq + ball.radiusSq) + 2 * target ^ 2 :=
  chosen_output_center (choose sourceCurrent meshCurrent target positive) state ball original

/-- Arbitrary actual tags retain the signed finite-cell secant defect rather than an exact Jacobian weight. -/
example (source : Box) (within : source.Refines box) (point : Canonical) (inside : source.Contains point) :
    -(2 * Content.boxContent source * source.widthX) ≤ Content.boxContent (image source within) +
        Content.boxContent source * expressions.determinant.eval (environment point) ∧
      Content.boxContent (image source within) +
          Content.boxContent source * expressions.determinant.eval (environment point) ≤
        2 * Content.boxContent source * source.widthX :=
  image_weight_error source within point inside

end TestPurelib.RationalFunctions.MappedBoxStokes.Area
