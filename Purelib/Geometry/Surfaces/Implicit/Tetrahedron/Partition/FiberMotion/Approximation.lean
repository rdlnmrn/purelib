module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion
-- The inverse variation reduces the original checked location and fiber selector.
public import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse.Modulus
-- The common bound reads the exact local inverse radius computed from the original cell.
-- The spatial bound reads the inverse barycentric fibers at the actual chosen clocks.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.FiberMotion.Inverse
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Fin
public import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-! # Uniform productive approximations of the original finite ambient motion -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_eq_mul_pow)
open Purelib.Data.Fin (divNat modNat divNat_mkDivMod modNat_mkDivMod)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List.Rat (maximum floor_le_maximum le_maximum_of_mem)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Location locate)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (Inspection)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {point : Fin 3 → Rational}

/-- Read the local inverse factor of a mixed original inspection. -/
private def cellMotionFactor {child : Box} {index : Fin 6}
    (inspection : Inspection equation child index) : Rational :=
  match inspection with
  | .mixed _ attempt => 1 / (inspection.clearance / (2 * attempt.slopeMagnitude))
  | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0

/-- The exact mixed-cell motion factor is the reciprocal of the same admitted root margin. -/
private theorem cellMotionFactor_eq {child : Box} {index : Fin 6}
    {inspection : Inspection equation child index} {barycentric : Barycentric}
    (crossing : inspection.CrossingAt barycentric) :
    cellMotionFactor inspection = 1 / crossing.rootMargin := by
  let same : Inspection equation child index := .mixed inspection.readings crossing.attempt
  unfold Inspection.CrossingAt.rootMargin
  calc
    _ = cellMotionFactor same := congrArg cellMotionFactor crossing.original
    _ = 1 / (same.clearance / (2 * crossing.attempt.slopeMagnitude)) := rfl
    _ = _ := congrArg (fun current => 1 / (current.clearance / (2 * crossing.attempt.slopeMagnitude)))
      crossing.original.symm

set_option genInjectivity false in
/-- The cached nonnegative factor paying both finite motions on an entire original partition.

The factor dominates the forward unit rate and every original mixed
cell's inverse rate. Its witnesses use the original cell and arbitrary
admitted points in that same cell.
-/
public structure MotionModulus (volume : SectionVolume equation partition) where
  /-- The common clock factor over the full original bank. -/
  factor : Rational
  /-- The common factor covers the forward unit rate. -/
  one_le : 1 ≤ factor
  /-- The same factor covers every inverse from its original local root margin. -/
  inverse_le : ∀ leaf index {barycentric : Barycentric}
    (crossing : ((volume.get leaf).get index).CrossingAt barycentric), 1 / crossing.rootMargin ≤ factor

/-- Compute a common factor from the actual finite original cell inventory. -/
public def motionModulus (volume : SectionVolume equation partition) : volume.MotionModulus := by
  let localValue (packed : Fin (partition.leaves.length * 6)) :=
    cellMotionFactor ((volume.get (divNat packed)).get (modNat packed))
  let rates := List.ofFn localValue
  refine ⟨maximum 1 rates, floor_le_maximum 1 rates, ?_⟩
  intro leaf index barycentric crossing
  let packed := Fin.mkDivMod leaf index
  have paid := le_maximum_of_mem 1 (mem_ofFn.mpr ⟨packed, rfl⟩ : localValue packed ∈ rates)
  change cellMotionFactor ((volume.get (divNat packed)).get (modNat packed)) ≤ maximum 1 rates at paid
  rw [show divNat packed = leaf from divNat_mkDivMod _ _,
    show modNat packed = index from modNat_mkDivMod _ _, cellMotionFactor_eq crossing] at paid
  exact paid

namespace MotionModulus

variable {volume : SectionVolume equation partition}

/-- The common factor is nonnegative. -/
private theorem factor_nonneg (saved : volume.MotionModulus) : 0 ≤ saved.factor :=
  (by decide +kernel : (0 : Rational) ≤ 1).trans saved.one_le

/-- The same original ambient width converts the global clock bound to an axis displacement. -/
public def spatialRate (saved : volume.MotionModulus) (axis : Fin 3) : Rational :=
  saved.factor * (box.axis axis).width

/-- Each whole-box displacement scale is nonnegative. -/
public theorem spatialRate_nonneg (saved : volume.MotionModulus) (axis : Fin 3) :
    0 ≤ saved.spatialRate axis :=
  Arithmetic.mul_nonneg_direct saved.factor_nonneg (box.axis axis).width_nonneg

/-- The actual leaf width is within the corresponding original ambient width. -/
private theorem leaf_width_le (location : Location partition point) (axis : Fin 3) :
    ((partition.leaves.get location.1).axis axis).width ≤ (box.axis axis).width :=
  let child := partition.leaf_refines (List.getElem_mem location.1.isLt) axis
  Arithmetic.sub_le_sub_direct child.2 child.1

/-- The forward result obeys the common spatial modulus in every original location. -/
public theorem moveLocation_gap (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs (volume.moveLocation ready location later axis - volume.moveLocation ready location earlier axis) ≤
      (1 / 2 : Rational) ^ earlier * saved.spatialRate axis := by
  have width := (leaf_width_le location axis).trans
    ((show (box.axis axis).width = 1 * (box.axis axis).width by ring1).trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct saved.one_le (box.axis axis).width_nonneg))
  exact (volume.moveLocation_gap ready location ordered axis).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct width (Arithmetic.pow_nonneg_direct (by decide +kernel) _))

/-- The inverse result obeys the same spatial modulus in every original location. -/
public theorem unmoveLocation_gap (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs (volume.unmoveLocation ready location later axis - volume.unmoveLocation ready location earlier axis) ≤
      (1 / 2 : Rational) ^ earlier * saved.spatialRate axis := by
  let child := partition.leaves.get location.1
  let inspection := volume.inspectionAt location
  let barycentric := location.2.barycentric
  let values := child.tetrahedronCoordinate location.2.index axis
  let dyadic := (1 / 2 : Rational) ^ earlier
  have dyadicNonnegative : 0 ≤ dyadic := Arithmetic.pow_nonneg_direct (by decide +kernel) earlier
  by_cases mixed : barycentric.Mixed inspection.readings.label
  · let crossing := crossingAtMixed inspection (ready location.1 location.2.index) barycentric mixed
    let left := crossing.fiber.first.affine values
    let right := crossing.fiber.last.affine values
    let before := crossing.unmovedClock earlier crossing.time
    let after := crossing.unmovedClock later crossing.time
    have span : Fraction.abs (right - left) ≤ (box.axis axis).width :=
      (Interval.Bounds.abs_sub_le_width (child.tetrahedron_contains location.2.index crossing.fiber.last axis)
        (child.tetrahedron_contains location.2.index crossing.fiber.first axis)).trans (leaf_width_le location axis)
    have clock := crossing.unmovedClock_gap ordered crossing.time ⟨mixed.2.le, mixed.clock_lt_one.le⟩
    have ratio : dyadic / crossing.rootMargin = dyadic * (1 / crossing.rootMargin) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      rw [Fraction.Field.one_mul]
    have clockGap : Fraction.abs (after - before) ≤ dyadic * saved.factor :=
      (clock.trans_eq ratio).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct (saved.inverse_le location.1 location.2.index crossing)
          dyadicNonnegative)
    unfold unmoveLocation locationMotion
    dsimp only
    rw [dite_eq_left mixed, dite_eq_left mixed]
    change Fraction.abs ((crossing.unmove later).affine values - (crossing.unmove earlier).affine values) ≤ _
    unfold Inspection.CrossingAt.unmove
    rw [crossing.fiber.atTime_affine, crossing.fiber.atTime_affine]
    change Fraction.abs (((1 - after) * left + after * right) -
      ((1 - before) * left + before * right)) ≤ _
    rw [show ((1 - after) * left + after * right) - ((1 - before) * left + before * right) =
      (after - before) * (right - left) by ring1, Bounds.Abs.abs_mul_direct]
    calc
      _ ≤ Fraction.abs (after - before) * (box.axis axis).width :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct span (Arithmetic.abs_nonneg_direct _)
      _ ≤ (dyadic * saved.factor) * (box.axis axis).width :=
        Arithmetic.mul_le_mul_of_nonneg_right_direct clockGap (box.axis axis).width_nonneg
      _ = dyadic * saved.spatialRate axis := by unfold spatialRate; ring1
  · unfold unmoveLocation locationMotion
    dsimp only
    rw [dite_eq_right mixed, dite_eq_right mixed, sub_self]
    exact (show Fraction.abs (0 : Rational) = 0 by decide +kernel).trans_le
      (Arithmetic.mul_nonneg_direct dyadicNonnegative (saved.spatialRate_nonneg axis))

/-- The largest original displacement scale pays all three coordinate requests together. -/
public def commonRate (saved : volume.MotionModulus) : Rational :=
  maximum 0 (List.ofFn saved.spatialRate)

/-- The common scale covers the exact coordinate rate on every original axis. -/
public theorem spatialRate_le (saved : volume.MotionModulus) (axis : Fin 3) :
    saved.spatialRate axis ≤ saved.commonRate :=
  le_maximum_of_mem 0 (mem_ofFn.mpr ⟨axis, rfl⟩)

/-- Select one finite depth for both directions and every input and coordinate of the box. -/
public def depth (saved : volume.MotionModulus) (radius : Rational) : Nat :=
  Depth.rateDepth (1 / 2) saved.commonRate radius

/-- At and beyond the chosen depth every original axis pays the same requested radius. -/
public theorem depth_paid (saved : volume.MotionModulus) {radius : Rational} (positive : 0 < radius)
    {index : Nat} (enough : saved.depth radius ≤ index) (axis : Fin 3) :
    (1 / 2 : Rational) ^ index * saved.spatialRate axis ≤ radius := by
  have scale : 0 ≤ saved.commonRate := floor_le_maximum 0 _
  have half : (0 : Rational) ≤ 1 / 2 := by decide +kernel
  have paid := Depth.rateDepth_tail half (by decide +kernel) scale positive index enough
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (saved.spatialRate_le axis)
    (Arithmetic.pow_nonneg_direct half _)).trans paid

/-- The same uniform bound holds at every original ambient input of the public forward evaluator. -/
public theorem movePoint_gap (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs ((volume.movePoint ready proper point inside later).val axis -
      (volume.movePoint ready proper point inside earlier).val axis) ≤
      (1 / 2 : Rational) ^ earlier * saved.spatialRate axis := by
  exact saved.moveLocation_gap ready (locate partition proper point inside) ordered axis

/-- The same uniform bound holds at every original ambient input of the public inverse evaluator. -/
public theorem unmovePoint_gap (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    Fraction.abs ((volume.unmovePoint ready proper point inside later).val axis -
      (volume.unmovePoint ready proper point inside earlier).val axis) ≤
      (1 / 2 : Rational) ^ earlier * saved.spatialRate axis := by
  exact saved.unmoveLocation_gap ready (locate partition proper point inside) ordered axis

/-- The exact square of a dyadic allowance is the corresponding quarter-radius. -/
private theorem dyadic_square (scale : Rational) (depth : Nat) :
    ((1 / 2 : Rational) ^ depth * scale) ^ 2 = quarterRadius (scale ^ 2) depth := by
  rw [quarterRadius_eq_mul_pow, Fraction.Field.mul_pow_direct, ← pow_mul, Nat.mul_comm depth 2,
    pow_mul, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide +kernel, Fraction.Field.mul_comm]

/-- Form a productive coordinate by reading the original finite motion at each stage. -/
private def coordinateApproximation (saved : volume.MotionModulus) (backward : Bool)
    (ready : ∀ leaf, volume.LeafResolved leaf) (location : Location partition point) (axis : Fin 3) :
    GeometricApproximation where
  sample depth := realPoint ((locationMotion backward volume ready location depth).1 axis)
  errorScale := (saved.spatialRate axis) ^ 2
  errorScale_nonneg := Arithmetic.sq_nonneg_direct _
  later_close := by
    intro earlier later ordered
    rw [realPoint_sub, normSq_realPoint]
    let difference := (locationMotion backward volume ready location later).1 axis -
      (locationMotion backward volume ready location earlier).1 axis
    have gap : Fraction.abs difference ≤ (1 / 2 : Rational) ^ earlier * saved.spatialRate axis := by
      cases backward
      · exact saved.moveLocation_gap ready location ordered axis
      · exact saved.unmoveLocation_gap ready location ordered axis
    have squared := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct difference) gap 2
    rw [Bounds.Abs.abs_sq_direct, dyadic_square] at squared
    exact squared
  centerBound := (box.axis axis).squareBound
  centerBound_nonneg := (Arithmetic.sq_nonneg_direct (box.axis axis).lower).trans
    ((box.axis axis).sq_le_squareBound ⟨Basic.le_refl _, (box.axis axis).valid⟩)
  sample_bounded := fun depth => by
    rw [normSq_realPoint]
    exact (box.axis axis).sq_le_squareBound (locationMotion_inside backward volume ready location depth axis)

/-- A productive forward coordinate for any original rational input in the ambient box. -/
public def moveApproximation (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (axis : Fin 3) : GeometricApproximation :=
  saved.coordinateApproximation false ready (locate partition proper point inside) axis

/-- A productive inverse coordinate for any original rational input in the ambient box. -/
public def unmoveApproximation (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (axis : Fin 3) : GeometricApproximation :=
  saved.coordinateApproximation true ready (locate partition proper point inside) axis

/-- The productive forward coordinate uses the exact original finite public image at every stage. -/
public theorem moveApproximation_sample (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (axis : Fin 3) (depth : Nat) :
    (saved.moveApproximation ready proper point inside axis).sample depth =
      realPoint ((volume.movePoint ready proper point inside depth).val axis) := (rfl)

/-- The productive inverse coordinate uses the exact original finite public image at every stage. -/
public theorem unmoveApproximation_sample (saved : volume.MotionModulus)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper)
    (point : Fin 3 → Rational) (inside : box.Contains point) (axis : Fin 3) (depth : Nat) :
    (saved.unmoveApproximation ready proper point inside axis).sample depth =
      realPoint ((volume.unmovePoint ready proper point inside depth).val axis) := (rfl)

end MotionModulus

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
