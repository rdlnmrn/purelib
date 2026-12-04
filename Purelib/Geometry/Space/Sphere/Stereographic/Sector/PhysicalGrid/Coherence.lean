module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid
public import Purelib.Approximation.Gaussian.Geometric.Refinement
public import Purelib.Approximation.Rational.Geometric.Search
public import Purelib.Approximation.Gaussian.Equivalence.Observation

meta import Purelib.Elab.ConstructiveInjectivity

import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring
import Purelib.Algebra.NatCast
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Coherence of original physical grid readings

All samples are the independently constructed signed readings at their original
chronological grid depths. Their retained grid areas and density bounds supply
uniform bounds without identifying the readings with another area.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Algebra
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_const)

/-- Pointwise bounds pass to the same ordered finite list of rational values. -/
private theorem sum_bounds {α : Type} (items : List α) (value : α → Rational)
    (lower upper : Rational) (bounds : ∀ item, lower ≤ value item ∧ value item ≤ upper) :
    coordinateSum (items.map (fun _ => lower)) ≤ coordinateSum (items.map value) ∧
      coordinateSum (items.map value) ≤ coordinateSum (items.map (fun _ => upper)) := by
  induction items with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons item tail ih =>
      constructor
      · exact Arithmetic.add_le_add_direct (bounds item).1 ih.1
      · exact Arithmetic.add_le_add_direct (bounds item).2 ih.2

/-- Every original reading lies between the global density bounds times unit grid area.

The proof sums the actual selected signed densities over the original square
indices and uses their retained square-area identity.
-/
theorem Reading.value_range {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    -4 ≤ reading.value ∧ reading.value ≤ 0 := by
  let indices := Grid.squares (2 ^ depth)
  let values := fun index : Grid.Index (2 ^ depth) => (Cell.build quarter index).contribution
  have sums := sum_bounds indices values (-4) 0 (fun index => (Cell.build quarter index).contribution_range)
  rewrite [coordinateSum_map_const, coordinateSum_map_const, Grid.squares_length] at sums
  have mesh : (0 : Rational) ≤ 1 / ((2 ^ depth : Nat) : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct reading.grid.positive)).le
  have area : (0 : Rational) ≤ Grid.area (2 ^ depth) := Arithmetic.mul_nonneg_direct mesh mesh
  have lower := Arithmetic.mul_le_mul_of_nonneg_right_direct sums.1 area
  have upper := Arithmetic.mul_le_mul_of_nonneg_right_direct sums.2 area
  have mass := grid_area_total reading.grid.positive
  rewrite [reading.value_eq_indexed_sum]
  constructor
  · calc
      (-4 : Rational) = (((2 ^ depth * 2 ^ depth : Nat) : Rational) * (-4)) * Grid.area (2 ^ depth) := by
        rewrite [show (((2 ^ depth * 2 ^ depth : Nat) : Rational) * (-4)) * Grid.area (2 ^ depth) =
          (((2 ^ depth * 2 ^ depth : Nat) : Rational) * Grid.area (2 ^ depth)) * (-4) by ring1, mass]
        ring1
      _ ≤ _ := lower
  · calc
      _ ≤ (((2 ^ depth * 2 ^ depth : Nat) : Rational) * 0) * Grid.area (2 ^ depth) := upper
      _ = 0 := by ring1

/-- The real Gaussian sample contains the actual original signed reading at its chronological depth. -/
@[expose] def gaussianSample (quarter : Quadrant) (depth : Nat) : Canonical :=
  ⟨(Reading.build quarter depth).value, 0⟩

/-- All original Gaussian samples satisfy the uniform squared norm bound sixteen. -/
theorem gaussianSample_bounded (quarter : Quadrant) (depth : Nat) :
    Norm.Basic.normSq (gaussianSample quarter depth) ≤ 16 := by
  have range := (Reading.build quarter depth).value_range
  have squared := Bounds.Square.sq_le_sq_of_bounds range.1
    (range.2.trans (show (0 : Rational) ≤ 4 by decide))
  change (Reading.build quarter depth).value ^ 2 + (0 : Rational) ^ 2 ≤ 16
  have equal : (Reading.build quarter depth).value ^ 2 + (0 : Rational) ^ 2 =
      (Reading.build quarter depth).value ^ 2 := by ring1
  rewrite [equal]
  exact squared.trans_eq (by decide)

/-- The squared adjacent mesh-payment scale, embedded directly as an integer. -/
@[expose] def adjacentScale : Rational := Fraction.Cast.fromInt 4064256

/-- The direct integer embedding equals the corresponding rational numeral. -/
theorem adjacentScale_eq : adjacentScale = (4064256 : Rational) :=
  (Fraction.Cast.natCast_eq_fromInt 4064256).symm

/-- The reciprocal-mesh payment squared is the corresponding quarter-power allowance. -/
private theorem payment_square (depth : Nat) :
    (2016 / ((2 ^ depth : Nat) : Rational)) ^ 2 = quarterRadius adjacentScale depth := by
  rewrite [adjacentScale_eq]
  have castPower : ((2 ^ depth : Nat) : Rational) = (2 : Rational) ^ depth := NatCast.pow 2 depth
  have half : (1 / 2 : Rational) = (2 : Rational)⁻¹ := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
    rfl
  have power : ((1 / 2 : Rational) ^ depth) ^ 2 = (1 / 4 : Rational) ^ depth := by
    rewrite [← pow_mul, Nat.mul_comm depth 2, pow_mul]
    rfl
  rewrite [castPower, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.inv_pow_direct,
    ← half, quarterRadius_eq_mul_pow]
  calc
    _ = 4064256 * ((1 / 2 : Rational) ^ depth) ^ 2 := by ring1
    _ = _ := by rewrite [power]; rfl

/-- Consecutive original samples obey the squared reciprocal-mesh estimate. -/
theorem gaussianSample_adjacent (quarter : Quadrant) (depth : Nat) :
    Norm.Basic.normSq (gaussianSample quarter (depth + 1) - gaussianSample quarter depth) ≤
      quarterRadius adjacentScale depth := by
  let first := Reading.build quarter depth
  let last := Reading.build quarter (depth + 1)
  have bound := first.adjacent_bound last
  have squared := Bounds.Square.sq_le_sq_of_bounds bound.1 bound.2
  change (last.value - first.value) ^ 2 + (0 - 0 : Rational) ^ 2 ≤ _
  have equal : (last.value - first.value) ^ 2 + (0 - 0 : Rational) ^ 2 =
      (first.value - last.value) ^ 2 := by ring1
  rewrite [equal]
  exact squared.trans_eq (payment_square depth)

/-- The squared adjacent payment scale is nonnegative. -/
theorem adjacentScale_nonnegative : (0 : Rational) ≤ adjacentScale := by
  rewrite [adjacentScale_eq]
  exact Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 4064256) (Nat.zero_le 4064256)

/-- The coherent Gaussian family preserves each independently built original grid reading. -/
def approximation (quarter : Quadrant) : GeometricApproximation :=
  GeometricApproximation.ofAdjacent (gaussianSample quarter) adjacentScale adjacentScale_nonnegative
    (gaussianSample_adjacent quarter) 16 (by decide) (gaussianSample_bounded quarter)

/-- The coherent family's sample is the same original signed reading at the same depth. -/
theorem approximation_sample (quarter : Quadrant) (depth : Nat) :
    (approximation quarter).sample depth = gaussianSample quarter depth :=
  GeometricApproximation.ofAdjacent_sample _ _ _ _ _ _ _ _

/-- Every later original sample is paid by the earlier original depth's quarter-radius. -/
theorem approximation_later (quarter : Quadrant) {earlier later : Nat} (ordered : earlier ≤ later) :
    Norm.Basic.normSq (gaussianSample quarter later - gaussianSample quarter earlier) ≤
      quarterRadius (4 * adjacentScale) earlier := by
  exact GeometricApproximation.later_close_of_adjacent _ _ adjacentScale_nonnegative
    (gaussianSample_adjacent quarter) ordered

set_option genInjectivity false in
/-- A positive request retains its computed original depth and original physical grid reading.

The quarter-radius selection pays all later original readings at the same depth.
The reading retains its own cell, circle and axis caches.
-/
structure CoherentObservation (quarter : Quadrant) (request : Rational) where
  /-- The bounded search for a depth paying the requested squared error. -/
  selection : Search.Selection (4 * adjacentScale) 0 request
  /-- The original grid reading at the selected chronological depth. -/
  reading : Reading quarter selection.stage
  /-- The retained reading is built from that same original depth. -/
  reading_eq : reading = Reading.build quarter selection.stage

constructive_injectivity CoherentObservation

/-- Build a paid observation from an actual positive squared-error request. -/
@[expose] def CoherentObservation.build (quarter : Quadrant) (request : Rational) (positive : 0 < request) :
    CoherentObservation quarter request :=
  let selection := Search.Selection.build (4 * adjacentScale)
    (Arithmetic.mul_nonneg_direct (by decide) adjacentScale_nonnegative) 0 request positive
  ⟨selection, Reading.build quarter selection.stage, rfl⟩

/-- The displayed Gaussian center is the same retained original signed reading. -/
theorem CoherentObservation.sample_eq {quarter : Quadrant} {request : Rational}
    (observation : CoherentObservation quarter request) :
    gaussianSample quarter observation.selection.stage = ⟨observation.reading.value, 0⟩ := by
  rewrite [observation.reading_eq]
  rfl

/-- Adopt the saved grid reading at its own original sequence-process state.

The original finite sample itself witnesses possibility at the saved stage.
The value is read from the supplied observation without rebuilding its reading.
-/
@[expose] def CoherentObservation.toReading {quarter : Quadrant} {request : Rational}
    (observation : CoherentObservation quarter request) :
    Observation.Reading (CoherentNamed.ofApproximation (approximation quarter).toApproximation) := by
  apply Observation.Reading.retain _ observation.selection.stage ⟨observation.reading.value, 0⟩
  change (approximation quarter).toApproximation.Possible observation.selection.stage _
  rw [← observation.sample_eq, ← approximation_sample]
  exact (approximation quarter).toApproximation.sample_possible observation.selection.stage

/-- Adoption preserves the saved stage and signed grid value. -/
theorem CoherentObservation.toReading_readback {quarter : Quadrant} {request : Rational}
    (observation : CoherentObservation quarter request) :
    observation.toReading.state = observation.selection.stage ∧
      observation.toReading.value = ⟨observation.reading.value, 0⟩ :=
  ⟨rfl, rfl⟩

/-- Every later original reading pays the same positive request from the retained observation depth. -/
theorem CoherentObservation.later_within_request {quarter : Quadrant} {request : Rational}
    (observation : CoherentObservation quarter request) {later : Nat}
    (ordered : observation.selection.stage ≤ later) :
    Norm.Basic.normSq (gaussianSample quarter later - ⟨observation.reading.value, 0⟩) < request := by
  have bound := approximation_later quarter ordered
  rewrite [observation.sample_eq] at bound
  have paid := observation.selection.accurate
  rewrite [observation.selection.allowance_eq] at paid
  exact bound.trans_lt paid

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
