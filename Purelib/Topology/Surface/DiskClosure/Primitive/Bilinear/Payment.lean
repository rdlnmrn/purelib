module

public import Purelib.Topology.Surface.DiskClosure.Primitive.Bilinear
public import Purelib.Approximation.Rational.Budget.Aggregate
public import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Bounds.Quarter
import Purelib.Tactic.Ring

/-! # Finite paired-area payments for the three original chart families -/

namespace Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Rational.Budget.Aggregate
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_lt_of_quarter_bounds)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (normSq_sumFin_le)
open Purelib.Data.Rat.Bounds.Quarter (quarter_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment
open FamilyPreparation (pairedCornerArea)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)

/-- A separate allowance for each retained row pays its complete finite sum. -/
private theorem normSq_rows_lt {count : Nat} (values : Fin count → Canonical)
    {target : Rational} (positive : 0 < target)
    (paid : ∀ row, normSq (values row) ≤ perTerm target count) :
    normSq (sumFin values) < target := by
  refine (normSq_sumFin_le values _ paid).trans_lt ?_
  calc
    (count : Rational) ^ 2 * perTerm target count =
        (count : Rational) * ((count : Rational) * perTerm target count) := by ring1
    _ < target := count_mul_perTerm_lt positive count

/-- Two quarter allowances pay the sum of the original readings. -/
private theorem normSq_add_lt {first last : Canonical} {target : Rational}
    (left : normSq first < target / 4) (right : normSq last < target / 4) :
    normSq (first + last) < target := by
  have together := normSq_sub_lt_of_quarter_bounds (first := first + last) (middle := last) (last := 0)
    ((congrArg normSq (show (first + last) - last = first by ring1)).trans_lt left)
    ((congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero last)).trans_lt right)
  exact (congrArg normSq (Purelib.Data.Gaussian.Basic.sub_zero (first + last))).symm.trans_lt together

variable {original target sourceCount capCount diskCount : Nat}
  {source : Triangulation original sourceCount} {vertex : Fin original → Fin target}
  {selected remaining : List (List (OrientedEdge original))}
  {triangles : Fin capCount → List (OrientedTriangle target)}
  {words : Fin diskCount → List (OrientedEdge target)}

/-- Pay the complete paired source area using the original ordinary, branch-cap and infinity-disk readings.

The ordinary mesh pays one quarter allowance. Each cap or disk pays its
own row allowance, with each count taken from the corresponding retained
attachment. Both corner tables still select the same ordered native faces.
-/
public theorem pairedCornerArea_lt_of_native
    (finite : FamilyPreparation source vertex selected remaining capCount triangles)
    (closed : DiskClosure finite.attachment.indexed.triangulation words)
    (ordinaryLeft ordinaryRight : Fin sourceCount → PrimitiveValues 3)
    (capLeft capRight : (row : Fin capCount) → Fin (triangles row).length → PrimitiveValues 3)
    (diskLeft diskRight : (row : Fin diskCount) → Fin (closed.1.get row).1.length → PrimitiveValues 3)
    {allowance : Rational} (positive : 0 < allowance)
    (ordinaryPaid : normSq (sumFin (fun face => pairedCornerArea (ordinaryLeft face) (ordinaryRight face))) <
      allowance / 4)
    (capPaid : ∀ row, normSq (sumFin (fun face => pairedCornerArea (capLeft row face) (capRight row face))) ≤
      perTerm ((allowance / 4) / 4) capCount)
    (diskPaid : ∀ row, normSq (sumFin (fun face => pairedCornerArea (diskLeft row face) (diskRight row face))) ≤
      perTerm ((allowance / 4) / 4) diskCount) :
    let left := closed.2.val.cornerValues (finite.cornerValues ordinaryLeft capLeft) diskLeft
    let right := closed.2.val.cornerValues (finite.cornerValues ordinaryRight capRight) diskRight
    normSq (sumFin (fun face => pairedCornerArea (left face) (right face))) < allowance := by
  intro left right
  let ordinary := sumFin (fun face => pairedCornerArea (ordinaryLeft face) (ordinaryRight face))
  let caps := fun row => sumFin (fun face => pairedCornerArea (capLeft row face) (capRight row face))
  let disks := fun row => sumFin (fun face => pairedCornerArea (diskLeft row face) (diskRight row face))
  have readback : sumFin (fun face => pairedCornerArea (left face) (right face)) =
      ordinary + sumFin caps + sumFin disks :=
    closed.pairedCornerArea_sum finite ordinaryLeft ordinaryRight capLeft capRight diskLeft diskRight
  have chartPositive := quarter_pos (quarter_pos positive)
  have chartPaid : normSq (sumFin caps + sumFin disks) < allowance / 4 :=
    normSq_add_lt (normSq_rows_lt caps chartPositive capPaid) (normSq_rows_lt disks chartPositive diskPaid)
  exact (congrArg normSq (readback.trans (add_assoc _ _ _))).trans_lt (normSq_add_lt ordinaryPaid chartPaid)

end Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure
