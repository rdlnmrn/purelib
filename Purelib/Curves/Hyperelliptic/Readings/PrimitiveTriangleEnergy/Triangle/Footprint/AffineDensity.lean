module

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint
import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Rectangle.Bounds
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order

/-! # Affine coefficient densities compared to the actual signed descendant clips -/

namespace Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Purelib.Roots.Power.Frame.Preparation.Region.Budget (Mesh)

variable {polynomial : CoefficientPolynomial} {box : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon : Rational}
  {defining : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell defining ambient}
  {clearance : Clearance.Box.Region.RegionClearance defining cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree} {coarse : Mesh coarseBudget} {fine : Mesh fineBudget}
  {saved : PreparedTriangle primitive center radius epsilon reading} {extra : Nat}
  {depthRead : fineBudget.depth = coarseBudget.depth + extra} {parent : Fin coarse.leaves.length}

/-- Read the same true fine leaf rectangle as the original stored clip at that bounded position. -/
@[expose] public def targetBox (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) : Box :=
  let leaf := footprint.1.val[index.val]'index.isLt
  (fine.leaves[leaf.val]'leaf.isLt).1.val

/-- A nonnegative affine density bounds its share of the original signed clip.

For a positive clip the actual box-content bound pays its signed weight.
For a nonpositive clip nonnegativity of the exact box reference suffices.
-/
public theorem weighted_density_le (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (index : Fin footprint.1.val.length) (lower density : Rational)
    (lowerNonnegative : 0 ≤ lower) (densityNonnegative : 0 ≤ density)
    (paid : 0 < footprint.weight index → lower ≤ density) :
    (lower / 256) * footprint.weight index ≤ Box.Content.boxContent (targetBox footprint index) * density := by
  let content := Box.Content.boxContent (targetBox footprint index)
  have areaNonnegative : 0 ≤ content := Box.Content.boxContent_nonneg _
  have divisor : 0 < (256 : Rational) := Fraction.Cast.Order.natCast_pos_direct (by decide : 0 < (256 : Nat))
  have scaledNonnegative : 0 ≤ lower / 256 := Field.div_nonneg_direct lowerNonnegative divisor.le
  by_cases positive : 0 < footprint.weight index
  · have read : footprint.weight index = cellArea (targetBox footprint index) saved.coordinateTriangle :=
      Overlaps.weight_singleton (sources := [()]) (targets := footprint.1.val)
        (sourceFaces := fun _ => [saved.coordinateTriangle])
        (targetBox := fun leaf => (fine.leaves[leaf.val]'leaf.isLt).1.val)
        footprint.2 0 index saved.coordinateTriangle rfl
    have area : footprint.weight index ≤ 256 * content :=
      (Bounds.Abs.abs_of_nonnegative positive.le).symm.trans_le
        ((congrArg Fraction.abs read).trans_le (cellArea_abs_le_boxContent _ _))
    calc
      _ ≤ (lower / 256) * (256 * content) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct area scaledNonnegative
      _ = content * lower :=
        (Fraction.Field.mul_assoc (lower / 256) 256 content).symm.trans
          ((congrArg (fun factor => factor * content)
            (Fraction.Field.div_mul_cancel_of_ne lower 256 divisor.ne')).trans
              (Fraction.Field.mul_comm _ _))
      _ ≤ content * density := Arithmetic.mul_le_mul_of_nonneg_left_direct (paid positive) areaNonnegative
  · have nonpositive := Arithmetic.le_of_not_gt_direct positive
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct nonpositive scaledNonnegative
    exact (scaled.trans_eq (Fraction.Field.mul_zero_direct _)).trans
      (Arithmetic.mul_nonneg_direct areaNonnegative densityNonnegative)

/-- Sum the original signed clips against the actual retained fine box densities.

Only positive clips need the local positive density bound. Every original
occurrence stays in the stored order, including zero and negative clips.
-/
public theorem weighted_density_sum_le (footprint : DescendantFootprint saved coarse fine extra depthRead parent)
    (lower : Rational) (density : Fin footprint.1.val.length → Rational) (lowerNonnegative : 0 ≤ lower)
    (nonnegative : ∀ index, 0 ≤ density index)
    (paid : ∀ index, 0 < footprint.weight index → lower ≤ density index) :
    (lower / 256) * sumFin footprint.weight ≤
      sumFin (fun index => Box.Content.boxContent (targetBox footprint index) * density index) := by
  rw [← sumFin_mul_left]
  exact sumFin_mono _ _ (fun index => weighted_density_le footprint index lower (density index) lowerNonnegative
    (nonnegative index) (paid index))

end Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
