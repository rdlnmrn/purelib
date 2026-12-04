module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Projection
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Basic
public import Purelib.Data.Vector.Dependent
import Purelib.Geometry.Rectangle.Partition.PreparedSegmentCuts
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Tactic.Ring

/-!
# Original diamond images and their actual axis partitions

The supplied matrix and original quadrant axes determine one retained
image-vertex table. The existing axis-event procedure supplies each actual
partition. Applying the same construction to the retained inverse gives
canonical-side cuts at the source vertex rays. Coordinate and positive
cell laws concern those original tables and partitions, without a source
integral, winding or desired occurrence-pairing premise.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → PartitionCell
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Projective.Homography

/-- Materialize the images of the four original quadrant axes under the same retained matrix. -/
@[expose] def imageVertices (matrix : Matrix2 Rational) : VectorData Canonical 4 :=
  vectorOfFn fun index =>
    let actual := transform matrix (Quadrant.axis index)
    ⟨actual.x, actual.y⟩

/-- Each stored image vertex reads the same actual matrix action on its original axis. -/
theorem imageVertices_at (matrix : Matrix2 Rational) (index : Quadrant) :
    imageVertices matrix index =
      ⟨(transform matrix (Quadrant.axis index)).x, (transform matrix (Quadrant.axis index)).y⟩ :=
  vectorOfFn_apply _ index

/-- The adjacent original image axes retain exactly the original matrix determinant. -/
theorem imageVertices_determinant (matrix : Matrix2 Rational) (index : Quadrant) :
    (imageVertices matrix index).re * (imageVertices matrix (Quadrant.next index)).im -
      (imageVertices matrix index).im * (imageVertices matrix (Quadrant.next index)).re = matrix.determinant := by
  rewrite [imageVertices_at, imageVertices_at]
  have actual := transform_determinant matrix (Quadrant.axis index) (Quadrant.axis (Quadrant.next index))
  dsimp only [positionDeterminant] at actual
  rewrite [Fraction.Field.mul_comm (Quadrant.axis (Quadrant.next index)).x (Quadrant.axis index).y,
    Quadrant.axis_determinant, mul_one] at actual
  rewrite [Fraction.Field.mul_comm (transform matrix (Quadrant.axis index)).y
    (transform matrix (Quadrant.axis (Quadrant.next index))).x]
  exact actual

/-- Original affine image coordinates are the matrix action on the same original diamond-side point. -/
theorem image_coordinates (matrix : Matrix2 Rational) (index : Quadrant) (time : Rational) :
    coordinates (imageVertices matrix index) (imageVertices matrix (Quadrant.next index)) time =
      transform matrix ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ := by
  rewrite [coordinates_eq, imageVertices_at, imageVertices_at, diamondSide, segment_point]
  apply Point.ext <;> dsimp only [transform] <;> ring1

/-- A retained original inverse table maps every canonical-side point back to its actual source coordinate. -/
theorem inverse_image_coordinates (map inverse : Matrix2.Invertible Rational) (original : inverse = map.inverse)
    (index : Quadrant) (time : Rational) :
    transform map.matrix
      (coordinates (imageVertices inverse.matrix index) (imageVertices inverse.matrix (Quadrant.next index)) time) =
        ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ := by
  rewrite [image_coordinates]
  cases original
  exact transform_after_inverse map _

/-- The actual retained inverse has a positive determinant when its same original matrix is oriented. -/
theorem inverse_oriented (map inverse : Matrix2.Invertible Rational) (original : inverse = map.inverse)
    (positive : 0 < map.matrix.determinant) : 0 < inverse.matrix.determinant := by
  cases original
  change 0 < (Matrix2.scalarScale map.matrix.determinant⁻¹ map.matrix.adjugate).determinant
  rewrite [Matrix2.determinant_normalized_adjugate _ map.determinantNonzero]
  exact Field.inv_pos_direct positive

/-- Actual original axis partitions are indexed by the supplied retained vertex table and its next original axes. -/
abbrev PartitionBank (vertices : VectorData Canonical 4) :=
  DependentVector (fun index : Quadrant =>
    AxisPartition 0 1 (cuts (vertices index) (vertices (Quadrant.next index))))

/-- Each original side and bounded cell index retain their same original partition-bank parents. -/
abbrev Occurrence (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) :=
  Σ index : Quadrant, Fin (actual.get index).count

/-- Materialize the original axis-event partition once on each supplied original image side. -/
@[expose] def partitions (vertices : VectorData Canonical 4) : PartitionBank vertices :=
  DependentVector.ofFn fun index => partition (vertices index) (vertices (Quadrant.next index))

/-- Every retained partition is the actual original axis-cut procedure on its same supplied vertex occurrences. -/
theorem partitions_at (vertices : VectorData Canonical 4) (index : Quadrant) :
    (partitions vertices).get index = partition (vertices index) (vertices (Quadrant.next index)) :=
  DependentVector.ofFn_get _ index

/-- Every actual adopted image partition has at most three retained closed-cell occurrences. -/
theorem partition_count_le (vertices : VectorData Canonical 4) (actual : PartitionBank vertices) (index : Quadrant) :
    (actual.get index).count ≤ 3 := count_le _ _ (actual.get index)

/-- Actual image-table readbacks identify the original closed-cell coordinates with the same matrix action. -/
theorem cell_coordinates (matrix : Matrix2 Rational) (vertices : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index) (index : Quadrant) (time : Rational) :
    coordinates (vertices index) (vertices (Quadrant.next index)) time =
      transform matrix ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ := by
  rewrite [original index, original (Quadrant.next index)]
  exact image_coordinates matrix index time

/-- Each actual image cell stays in its original selected closed quadrant throughout its whole original interval. -/
theorem cell_contains (matrix : Matrix2 Rational) (vertices : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index)
    (actual : PartitionBank vertices) (index : Quadrant) {cell : PartitionCell}
    (member : cell ∈ (actual.get index).intervals) (time : Rational)
    (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    Quadrant.Contains (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
      (transform matrix ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩) := by
  have retained := quadrant_contains _ _ (actual.get index) member time inside
  rewrite [cell_coordinates matrix vertices original index time] at retained
  exact retained

/-- Positive original orientation gives each same original image-cell radial denominator a genuine uniform floor. -/
theorem cell_floor_positive (matrix : Matrix2 Rational) (vertices : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index) (positive : 0 < matrix.determinant)
    (actual : PartitionBank vertices) (index : Quadrant) {cell : PartitionCell}
    (member : cell ∈ (actual.get index).intervals) :
    0 < floor (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
      (vertices index) (vertices (Quadrant.next index)) cell := by
  have oriented : 0 < (vertices index).re * (vertices (Quadrant.next index)).im -
      (vertices index).im * (vertices (Quadrant.next index)).re := by
    rewrite [original index, original (Quadrant.next index), imageVertices_determinant]
    exact positive
  exact floor_positive _ _ (actual.get index) oriented.ne' member

/-- The same actual cached radial parameter has a positive denominator throughout its original retained cell. -/
theorem cell_denominator_positive (matrix : Matrix2 Rational) (vertices : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index) (positive : 0 < matrix.determinant)
    (actual : PartitionBank vertices) (index : Quadrant) {cell : PartitionCell}
    (member : cell ∈ (actual.get index).intervals) (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
      (vertices index) (vertices (Quadrant.next index)))
    (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
    0 < Parameter.denominator parameter time := by
  rewrite [parameter_eq, parameterMatrix_denominator]
  exact (cell_floor_positive matrix vertices original positive actual index member).trans_le
    (floor_le _ _ _ cell time inside)

/-- The actual canonical point maps back to the original physical side by its same positive radial scale.

Both supplied curve owners and the retained scalar parameter matrix remain
inputs. The original source denominator and exact parameter-domain evidence
justify quotient evaluation; the same original inverse matrix recovers the
physical point. Positivity on retained cells is proved separately by their
actual denominator floor.
-/
theorem inverse_projection (map inverse : Matrix2.Invertible Rational) (inverse_eq : inverse = map.inverse)
    (vertices : VectorData Canonical 4) (original : ∀ index, vertices index = imageVertices map.matrix index)
    (index target : Quadrant) (physical source canonical : RationalCurve)
    (physical_eq : physical = diamondSide index)
    (source_eq : source = segment (vertices index) (vertices (Quadrant.next index)))
    (canonical_eq : canonical = diamondSide target) (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index)))
    (time : Rational) (nonzero : Parameter.denominator parameter time ≠ 0) :
    transform inverse.matrix
      ⟨(canonical.point (Parameter.value parameter time)).re, (canonical.point (Parameter.value parameter time)).im⟩ =
        scale (Parameter.denominator parameter time)⁻¹ ⟨(physical.point time).re, (physical.point time).im⟩ := by
  have defined : source.denominatorAt time ≠ 0 := by
    rewrite [source_eq]
    exact segment_defined _ _ time
  have projected := (project_point source parameter time defined nonzero).symm.trans
    (project_diamondSide_point source canonical parameter target _ _ source_eq parameter_eq canonical_eq time nonzero)
  have planar := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) projected
  change scale (Parameter.denominator parameter time)⁻¹ ⟨(source.point time).re, (source.point time).im⟩ =
    ⟨(canonical.point (Parameter.value parameter time)).re, (canonical.point (Parameter.value parameter time)).im⟩
      at planar
  have sourcePoint : (⟨(source.point time).re, (source.point time).im⟩ : Point Rational) =
      transform map.matrix ⟨(physical.point time).re, (physical.point time).im⟩ := by
    rewrite [source_eq, ← coordinates_point, physical_eq]
    exact cell_coordinates map.matrix vertices original index time
  have restored := congrArg (transform inverse.matrix) planar
  rewrite [transform_scale, sourcePoint] at restored
  have recovered : transform inverse.matrix
      (transform map.matrix ⟨(physical.point time).re, (physical.point time).im⟩) =
        ⟨(physical.point time).re, (physical.point time).im⟩ := by
    cases inverse_eq
    exact transform_inverse_after map _
  rewrite [recovered] at restored
  exact restored.symm

/-- The actual original image-side parameter strictly increases on each same retained closed cell. -/
theorem cell_parameter_increasing (matrix : Matrix2 Rational) (vertices : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index) (positive : 0 < matrix.determinant)
    (actual : PartitionBank vertices) (index : Quadrant) {cell : PartitionCell}
    (member : cell ∈ (actual.get index).intervals) (first last : Rational)
    (firstInside : cell.lower ≤ first ∧ first ≤ cell.upper)
    (lastInside : cell.lower ≤ last ∧ last ≤ cell.upper) (ordered : first < last) :
    Parameter.value (parameterMatrix (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
      (vertices index) (vertices (Quadrant.next index))) first <
    Parameter.value (parameterMatrix (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
      (vertices index) (vertices (Quadrant.next index))) last := by
  have oriented : 0 < (vertices index).re * (vertices (Quadrant.next index)).im -
      (vertices index).im * (vertices (Quadrant.next index)).re := by
    rewrite [original index, original (Quadrant.next index), imageVertices_determinant]
    exact positive
  exact parameter_increasing _ _ (actual.get index) oriented member first last firstInside lastInside ordered

/-- The actual retained inverse-image side reads the original physical side at the same original forward parameter. -/
theorem inverse_coordinates (map inverse : Matrix2.Invertible Rational) (inverse_eq : inverse = map.inverse)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (index target : Quadrant) (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index)))
    (time : Rational) (defined : Parameter.denominator parameter time ≠ 0) :
    coordinates (preimages target) (preimages (Quadrant.next target)) (Parameter.value parameter time) =
      scale (Parameter.denominator parameter time)⁻¹
        ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ :=
  (cell_coordinates inverse.matrix preimages inverseOriginal target (Parameter.value parameter time)).trans
    (inverse_projection map inverse inverse_eq vertices original index target
      (diamondSide index) (segment (vertices index) (vertices (Quadrant.next index))) (diamondSide target)
      rfl rfl rfl parameter parameter_eq time defined)

/-- Actual forward and inverse radial parameters recover their original denominator, numerator and input reading.

Both scalar matrices retain their literal equations from the two
original image tables and the two original side indices. The actual
inverse coordinate relation derives all three scalar readbacks on the
same original forward denominator domain.
-/
theorem inverse_parameter (map inverse : Matrix2.Invertible Rational) (inverse_eq : inverse = map.inverse)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (index target : Quadrant) (parameter inverseParameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index)))
    (inverseParameter_eq : inverseParameter = parameterMatrix index (preimages target)
      (preimages (Quadrant.next target))) (time : Rational) (defined : Parameter.denominator parameter time ≠ 0) :
    Parameter.denominator inverseParameter (Parameter.value parameter time) = (Parameter.denominator parameter time)⁻¹ ∧
      Parameter.numerator inverseParameter (Parameter.value parameter time) =
        (Parameter.denominator parameter time)⁻¹ * time ∧
      Parameter.value inverseParameter (Parameter.value parameter time) = time := by
  have relation := congrArg (Quadrant.unrotate index)
    (inverse_coordinates map inverse inverse_eq vertices preimages original inverseOriginal index target
      parameter parameter_eq time defined)
  rewrite [Quadrant.unrotate_scale, diamondSide_local] at relation
  have first : (localCoordinates index (preimages target) (preimages (Quadrant.next target))
      (Parameter.value parameter time)).x = (Parameter.denominator parameter time)⁻¹ * (1 - time) :=
    congrArg Point.x relation
  have last : (localCoordinates index (preimages target) (preimages (Quadrant.next target))
      (Parameter.value parameter time)).y = (Parameter.denominator parameter time)⁻¹ * time :=
    congrArg Point.y relation
  have denominator : Parameter.denominator inverseParameter (Parameter.value parameter time) =
      (Parameter.denominator parameter time)⁻¹ := by
    rewrite [inverseParameter_eq, parameterMatrix_denominator]
    dsimp only [radius]
    rewrite [first, last]
    ring1
  have numerator : Parameter.numerator inverseParameter (Parameter.value parameter time) =
      (Parameter.denominator parameter time)⁻¹ * time := by
    rewrite [inverseParameter_eq, parameterMatrix_numerator]
    exact last
  refine ⟨denominator, numerator, ?_⟩
  change Parameter.numerator inverseParameter (Parameter.value parameter time) /
    Parameter.denominator inverseParameter (Parameter.value parameter time) = time
  rewrite [numerator, denominator]
  apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.inv_ne_zero_direct defined)
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ (Fraction.Field.inv_ne_zero_direct defined)]
  ring1

/-- No original inverse-image cut lies strictly between the actual mapped endpoints of one original source cell.

The retained forward homography and original inverse matrix recover the
same physical side point. A hypothetical interior inverse-image axis cut
would put that strict physical side point on an axis. Actual endpoint
cuts are excluded by the forward map's original unit-side bounds.
-/
theorem cell_image_coordinate_outside (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (index target : Quadrant)
    {cell : PartitionCell} (member : cell ∈ (sources.get index).intervals)
    (target_eq : target = quadrant (vertices index) (vertices (Quadrant.next index)) cell)
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index)))
    (value : Rational) (present : value ∈ (targets.get target).coordinates) :
    value ≤ Parameter.value parameter cell.lower ∨ Parameter.value parameter cell.upper ≤ value := by
  by_cases before : value ≤ Parameter.value parameter cell.lower
  · exact Or.inl before
  by_cases after : Parameter.value parameter cell.upper ≤ value
  · exact Or.inr after
  have middle : Parameter.value parameter cell.lower < value ∧ value < Parameter.value parameter cell.upper :=
    ⟨Arithmetic.lt_of_not_ge_direct before, Arithmetic.lt_of_not_ge_direct after⟩
  have parameterOriginal : parameter = parameterMatrix
      (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
        (vertices index) (vertices (Quadrant.next index)) := by
    rewrite [parameter_eq, target_eq]
    rfl
  have sourceOrientation : (vertices index).re * (vertices (Quadrant.next index)).im -
      (vertices index).im * (vertices (Quadrant.next index)).re ≠ 0 := by
    rewrite [original index, original (Quadrant.next index), imageVertices_determinant]
    exact positive.ne'
  have determinantPositive : 0 < parameter.determinant := by
    rewrite [parameter_eq, parameterMatrix_determinant, original index, original (Quadrant.next index),
      imageVertices_determinant]
    exact positive
  have denominatorPositive (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
      0 < Parameter.denominator parameter time :=
    cell_denominator_positive map.matrix vertices original positive sources index member parameter parameterOriginal
      time inside
  have firstPositive := denominatorPositive cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have lastPositive := denominatorPositive cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  have mappedBounds (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper) :
      0 ≤ Parameter.value parameter time ∧ Parameter.value parameter time ≤ 1 := by
    rewrite [parameterOriginal]
    exact parameter_between _ _ (sources.get index) sourceOrientation member time inside
  have firstBounds := mappedBounds cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have lastBounds := mappedBounds cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  have inverseOrientation : (preimages target).re * (preimages (Quadrant.next target)).im -
      (preimages target).im * (preimages (Quadrant.next target)).re ≠ 0 := by
    rewrite [inverseOriginal target, inverseOriginal (Quadrant.next target), imageVertices_determinant]
    exact (inverse_oriented map inverse inverse_eq positive).ne'
  rcases (coordinates_spec _ _ (targets.get target) inverseOrientation value).mp present with first | last | crossing
  · cases first
    exact (not_lt_of_ge firstBounds.1 middle.1).elim
  · cases last
    exact (not_lt_of_ge lastBounds.2 middle.2).elim
  · let time := Parameter.value parameter.adjugate value
    have strict := Parameter.inverse_inside parameter cell.lower cell.upper value determinantPositive firstPositive
      lastPositive middle
    have inside : cell.lower ≤ time ∧ time ≤ cell.upper := ⟨strict.1.le, strict.2.le⟩
    have defined := denominatorPositive time inside
    have backwardDefined := Parameter.inverse_denominator_positive parameter cell.lower cell.upper value
      determinantPositive firstPositive lastPositive ⟨middle.1.le, middle.2.le⟩
    have mapped : Parameter.value parameter time = value :=
      Parameter.value_adjugate parameter value determinantPositive.ne' backwardDefined.ne'
    have relation := inverse_coordinates map inverse inverse_eq vertices preimages original inverseOriginal index target
      parameter parameter_eq time defined.ne'
    rewrite [mapped] at relation
    have unitBounds := (sources.get index).interval_bounds member
    have timeBounds : 0 < time ∧ time < 1 :=
      ⟨unitBounds.1.trans_lt strict.1, strict.2.trans_le unitBounds.2⟩
    have physicalAxes : ¬ (((diamondSide index).point time).re = 0 ∨
        ((diamondSide index).point time).im = 0) := by
      intro onAxis
      rcases (diamondSide_axes index time).mp onAxis with first | last
      · exact timeBounds.1.ne' first
      · exact timeBounds.2.ne last
    have scaleNonzero := Fraction.Field.inv_ne_zero_direct defined.ne'
    rcases crossing.2 with first | last
    · have scaledZero := (congrArg Point.x relation).symm.trans first
      change (Parameter.denominator parameter time)⁻¹ * ((diamondSide index).point time).re = 0 at scaledZero
      exact (Fraction.Field.mul_ne_zero_direct scaleNonzero (fun zero => physicalAxes (Or.inl zero)) scaledZero).elim
    · have scaledZero := (congrArg Point.y relation).symm.trans last
      change (Parameter.denominator parameter time)⁻¹ * ((diamondSide index).point time).im = 0 at scaledZero
      exact (Fraction.Field.mul_ne_zero_direct scaleNonzero (fun zero => physicalAxes (Or.inr zero)) scaledZero).elim

/-- A retained source-cell coordinate maps to an actual coordinate of the original inverse-image bank.

Original source-side endpoints become inverse-image axis cuts. Original
axis cuts become canonical-side endpoints. Both alternatives follow
from the actual forward and inverse radial coordinate equations and
the same original partition coordinate specifications.
-/
theorem cell_image_coordinate_mem (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (index target : Quadrant)
    {cell : PartitionCell} (member : cell ∈ (sources.get index).intervals)
    (target_eq : target = quadrant (vertices index) (vertices (Quadrant.next index)) cell)
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index)))
    (time : Rational) (inside : cell.lower ≤ time ∧ time ≤ cell.upper)
    (present : time ∈ (sources.get index).coordinates) :
    Parameter.value parameter time ∈ (targets.get target).coordinates := by
  have parameterOriginal : parameter = parameterMatrix
      (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
        (vertices index) (vertices (Quadrant.next index)) := by
    rewrite [parameter_eq, target_eq]
    rfl
  have sourceOrientation : (vertices index).re * (vertices (Quadrant.next index)).im -
      (vertices index).im * (vertices (Quadrant.next index)).re ≠ 0 := by
    rewrite [original index, original (Quadrant.next index), imageVertices_determinant]
    exact positive.ne'
  have inverseOrientation : (preimages target).re * (preimages (Quadrant.next target)).im -
      (preimages target).im * (preimages (Quadrant.next target)).re ≠ 0 := by
    rewrite [inverseOriginal target, inverseOriginal (Quadrant.next target), imageVertices_determinant]
    exact (inverse_oriented map inverse inverse_eq positive).ne'
  have defined := cell_denominator_positive map.matrix vertices original positive sources index member parameter
    parameterOriginal time inside
  have mappedBounds : 0 ≤ Parameter.value parameter time ∧ Parameter.value parameter time ≤ 1 := by
    rewrite [parameterOriginal]
    exact parameter_between _ _ (sources.get index) sourceOrientation member time inside
  have scaleAxes (factor : Rational) (point : Point Rational) (onAxis : point.x = 0 ∨ point.y = 0) :
      (scale factor point).x = 0 ∨ (scale factor point).y = 0 := by
    rcases onAxis with first | last
    · left
      change factor * point.x = 0
      rewrite [first]
      ring1
    · right
      change factor * point.y = 0
      rewrite [last]
      ring1
  have inverseEndpoint (endpoint : time = 0 ∨ time = 1) :
      Parameter.value parameter time ∈ (targets.get target).coordinates := by
    have physicalAxis := (diamondSide_axes index time).mpr endpoint
    have scaled := scaleAxes (Parameter.denominator parameter time)⁻¹
      ⟨((diamondSide index).point time).re, ((diamondSide index).point time).im⟩ physicalAxis
    have relation := inverse_coordinates map inverse inverse_eq vertices preimages original inverseOriginal index target
      parameter parameter_eq time defined.ne'
    rewrite [← relation] at scaled
    exact (coordinates_spec _ _ (targets.get target) inverseOrientation _).mpr (Or.inr (Or.inr ⟨mappedBounds, scaled⟩))
  rcases (coordinates_spec _ _ (sources.get index) sourceOrientation time).mp present with first | last | crossing
  · exact inverseEndpoint (Or.inl first)
  · exact inverseEndpoint (Or.inr last)
  · have scaled := scaleAxes (Parameter.denominator parameter time)⁻¹
      (coordinates (vertices index) (vertices (Quadrant.next index)) time) crossing.2
    have projected := (project_point (segment (vertices index) (vertices (Quadrant.next index))) parameter time
      (segment_defined _ _ time) defined.ne').symm.trans
        (project_diamondSide_point (segment (vertices index) (vertices (Quadrant.next index))) (diamondSide target)
          parameter target _ _ rfl parameter_eq rfl time defined.ne')
    have planar := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) projected
    change scale (Parameter.denominator parameter time)⁻¹
      ⟨((segment (vertices index) (vertices (Quadrant.next index))).point time).re,
        ((segment (vertices index) (vertices (Quadrant.next index))).point time).im⟩ =
        ⟨((diamondSide target).point (Parameter.value parameter time)).re,
          ((diamondSide target).point (Parameter.value parameter time)).im⟩ at planar
    rewrite [← coordinates_point] at planar
    rewrite [planar] at scaled
    rcases (diamondSide_axes target _).mp scaled with first | last
    · rewrite [first]
      exact (targets.get target).lower_mem
    · rewrite [last]
      exact (targets.get target).upper_mem

/-- Locate the actual mapped strict source-cell midpoint in the same supplied target partition bank.

The genuine original source geometry derives the unit-side parameter
bounds. The existing original interval locator consumes the retained
target partition directly, without reconstructing either partition.
-/
@[expose] def imageCell (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (index target : Quadrant)
    {cell : PartitionCell} (member : cell ∈ (sources.get index).intervals)
    (target_eq : target = quadrant (vertices index) (vertices (Quadrant.next index)) cell)
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index))) :
    (targets.get target).Located (Parameter.value parameter ((cell.lower + cell.upper) / 2)) :=
  let middle := (cell.lower + cell.upper) / 2
  let between := PreparedSegmentCuts.midpoint_bounds cell
  have oriented : (vertices index).re * (vertices (Quadrant.next index)).im -
      (vertices index).im * (vertices (Quadrant.next index)).re ≠ 0 := by
    rewrite [original index, original (Quadrant.next index), imageVertices_determinant]
    exact positive.ne'
  (targets.get target).locate (Parameter.value parameter middle) (by
    rewrite [parameter_eq, target_eq]
    exact parameter_between _ _ (sources.get index) oriented member middle ⟨between.1.le, between.2.le⟩)

/-- The actual located inverse-image cell has exactly the two original mapped source-cell endpoints.

Original coordinate membership and absence of interior inverse-image cuts
derive both endpoint equalities. No target interval, endpoint equality,
winding or source-output comparison is supplied as a premise.
-/
theorem imageCell_endpoints (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (index target : Quadrant)
    {cell : PartitionCell} (member : cell ∈ (sources.get index).intervals)
    (target_eq : target = quadrant (vertices index) (vertices (Quadrant.next index)) cell)
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index))) :
    let actual := imageCell map.matrix positive vertices preimages original sources targets index target
      member target_eq parameter parameter_eq
    actual.interval.lower = Parameter.value parameter cell.lower ∧
      actual.interval.upper = Parameter.value parameter cell.upper := by
  let actual := imageCell map.matrix positive vertices preimages original sources targets index target member target_eq
    parameter parameter_eq
  let middle := (cell.lower + cell.upper) / 2
  have between := PreparedSegmentCuts.midpoint_bounds cell
  have parameterOriginal : parameter = parameterMatrix
      (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
        (vertices index) (vertices (Quadrant.next index)) := by
    rewrite [parameter_eq, target_eq]
    rfl
  have firstStrict := cell_parameter_increasing map.matrix vertices original positive sources index member
    cell.lower middle ⟨Basic.le_refl _, cell.ordered.le⟩ ⟨between.1.le, between.2.le⟩ between.1
  have lastStrict := cell_parameter_increasing map.matrix vertices original positive sources index member
    middle cell.upper ⟨between.1.le, between.2.le⟩ ⟨cell.ordered.le, Basic.le_refl _⟩ between.2
  rewrite [← parameterOriginal] at firstStrict lastStrict
  have endpoints := (sources.get index).endpoints_mem member
  have firstMember := cell_image_coordinate_mem map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets index target member target_eq parameter parameter_eq cell.lower
      ⟨Basic.le_refl _, cell.ordered.le⟩ endpoints.1
  have lastMember := cell_image_coordinate_mem map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets index target member target_eq parameter parameter_eq cell.upper
      ⟨cell.ordered.le, Basic.le_refl _⟩ endpoints.2
  exact (targets.get target).interval_endpoints_of_gap (Parameter.value parameter cell.lower)
    (Parameter.value parameter cell.upper) (Parameter.value parameter middle) firstMember lastMember
    (fun value present => cell_image_coordinate_outside map inverse inverse_eq positive vertices preimages original
      inverseOriginal sources targets index target member target_eq parameter parameter_eq value present)
    ⟨firstStrict, lastStrict⟩ actual.member actual.inside

/-- The actual paired inverse-image cell retains exactly the original source-side quadrant.

Its strict mapped midpoint is a positive multiple of the same original
physical side point. Axis exclusion on the actual inverse-image cell
therefore identifies its selected quadrant with the original side index.
-/
theorem imageCell_quadrant (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (index target : Quadrant)
    {cell : PartitionCell} (member : cell ∈ (sources.get index).intervals)
    (target_eq : target = quadrant (vertices index) (vertices (Quadrant.next index)) cell)
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index))) :
    let actual := imageCell map.matrix positive vertices preimages original sources targets index target
      member target_eq parameter parameter_eq
    quadrant (preimages target) (preimages (Quadrant.next target)) actual.interval = index := by
  let actual := imageCell map.matrix positive vertices preimages original sources targets index target
    member target_eq parameter parameter_eq
  let middle := (cell.lower + cell.upper) / 2
  have between := PreparedSegmentCuts.midpoint_bounds cell
  have originalBounds := (sources.get index).interval_bounds member
  have unitBounds : 0 ≤ middle ∧ middle ≤ 1 :=
    ⟨originalBounds.1.trans between.1.le, between.2.le.trans originalBounds.2⟩
  have parameterOriginal : parameter = parameterMatrix
      (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
        (vertices index) (vertices (Quadrant.next index)) := by
    rewrite [parameter_eq, target_eq]
    rfl
  have firstStrict := cell_parameter_increasing map.matrix vertices original positive sources index member
    cell.lower middle ⟨Basic.le_refl _, cell.ordered.le⟩ ⟨between.1.le, between.2.le⟩ between.1
  have lastStrict := cell_parameter_increasing map.matrix vertices original positive sources index member
    middle cell.upper ⟨between.1.le, between.2.le⟩ ⟨cell.ordered.le, Basic.le_refl _⟩ between.2
  rewrite [← parameterOriginal] at firstStrict lastStrict
  have endpoints := imageCell_endpoints map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets index target member target_eq parameter parameter_eq
  have strictInside : actual.interval.lower < Parameter.value parameter middle ∧
      Parameter.value parameter middle < actual.interval.upper := by
    rewrite [endpoints.1, endpoints.2]
    exact ⟨firstStrict, lastStrict⟩
  have defined := cell_denominator_positive map.matrix vertices original positive sources index member parameter
    parameterOriginal middle ⟨between.1.le, between.2.le⟩
  have physicalContains : Quadrant.Contains index
      ⟨((diamondSide index).point middle).re, ((diamondSide index).point middle).im⟩ := by
    change 0 ≤ (Quadrant.unrotate index _).x ∧ 0 ≤ (Quadrant.unrotate index _).y
    rewrite [diamondSide_local]
    exact ⟨Arithmetic.sub_nonneg_direct unitBounds.2, unitBounds.1⟩
  have contains := Quadrant.contains_scale index _ physicalContains (Parameter.denominator parameter middle)⁻¹
    (Field.inv_pos_direct defined).le
  have relation := inverse_coordinates map inverse inverse_eq vertices preimages original inverseOriginal index target
    parameter parameter_eq middle defined.ne'
  rewrite [← relation] at contains
  have inverseOrientation : (preimages target).re * (preimages (Quadrant.next target)).im -
      (preimages target).im * (preimages (Quadrant.next target)).re ≠ 0 := by
    rewrite [inverseOriginal target, inverseOriginal (Quadrant.next target), imageVertices_determinant]
    exact (inverse_oriented map inverse inverse_eq positive).ne'
  exact quadrant_eq_of_contains _ _ (targets.get target) inverseOrientation actual.member
    (Parameter.value parameter middle) strictInside index contains

/-- Pairing the actual matched cell back through the same retained inverse recovers its original source cell.

The actual forward locator derives the first matched interval and its
original source quadrant. The inverse locator uses that same retained
interval and its actual original scalar parameter matrix. Both original
mapped endpoint laws and the genuine inverse parameter equations identify
the returned original interval payload.
-/
theorem imageCell_inverse (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (index target : Quadrant)
    {cell : PartitionCell} (member : cell ∈ (sources.get index).intervals)
    (target_eq : target = quadrant (vertices index) (vertices (Quadrant.next index)) cell)
    (parameter inverseParameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices index) (vertices (Quadrant.next index)))
    (inverseParameter_eq : inverseParameter = parameterMatrix index (preimages target)
      (preimages (Quadrant.next target))) :
    let actual := imageCell map.matrix positive vertices preimages original sources targets index target
      member target_eq parameter parameter_eq
    let inversePositive := inverse_oriented map inverse inverse_eq positive
    let actualQuadrant := imageCell_quadrant map inverse inverse_eq positive vertices preimages original inverseOriginal
      sources targets index target member target_eq parameter parameter_eq
    let returned := imageCell inverse.matrix inversePositive preimages vertices inverseOriginal targets sources
      target index actual.member actualQuadrant.symm inverseParameter inverseParameter_eq
    returned.interval = cell := by
  let actual := imageCell map.matrix positive vertices preimages original sources targets index target
    member target_eq parameter parameter_eq
  have inversePositive := inverse_oriented map inverse inverse_eq positive
  have originalQuadrant := imageCell_quadrant map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets index target member target_eq parameter parameter_eq
  let returned := imageCell inverse.matrix inversePositive preimages vertices inverseOriginal targets sources
    target index actual.member originalQuadrant.symm inverseParameter inverseParameter_eq
  have twice : map = inverse.inverse := by
    rewrite [inverse_eq, Matrix2.Invertible.inverse_inverse]
    rfl
  have forwardEndpoints := imageCell_endpoints map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets index target member target_eq parameter parameter_eq
  have backwardEndpoints := imageCell_endpoints inverse map twice inversePositive preimages vertices inverseOriginal
    original targets sources target index actual.member originalQuadrant.symm inverseParameter inverseParameter_eq
  have parameterOriginal : parameter = parameterMatrix
      (quadrant (vertices index) (vertices (Quadrant.next index)) cell)
        (vertices index) (vertices (Quadrant.next index)) := by
    rewrite [parameter_eq, target_eq]
    rfl
  have firstDefined := cell_denominator_positive map.matrix vertices original positive sources index member parameter
    parameterOriginal cell.lower ⟨Basic.le_refl _, cell.ordered.le⟩
  have lastDefined := cell_denominator_positive map.matrix vertices original positive sources index member parameter
    parameterOriginal cell.upper ⟨cell.ordered.le, Basic.le_refl _⟩
  have firstInverse := inverse_parameter map inverse inverse_eq vertices preimages original inverseOriginal index target
    parameter inverseParameter parameter_eq inverseParameter_eq cell.lower firstDefined.ne'
  have lastInverse := inverse_parameter map inverse inverse_eq vertices preimages original inverseOriginal index target
    parameter inverseParameter parameter_eq inverseParameter_eq cell.upper lastDefined.ne'
  have firstSame : returned.interval.lower = cell.lower := backwardEndpoints.1.trans
    ((congrArg (Parameter.value inverseParameter) forwardEndpoints.1).trans firstInverse.2.2)
  have lastSame : returned.interval.upper = cell.upper := backwardEndpoints.2.trans
    ((congrArg (Parameter.value inverseParameter) forwardEndpoints.2).trans lastInverse.2.2)
  have same (first last : PartitionCell) (lower : first.lower = last.lower) (upper : first.upper = last.upper) :
      first = last := by
    cases first with
    | mk firstLower firstUpper firstProper =>
        cases last with
        | mk lastLower lastUpper lastProper =>
            change firstLower = lastLower at lower
            change firstUpper = lastUpper at upper
            cases lower
            cases upper
            rfl
  exact same returned.interval cell firstSame lastSame

/-- Compute the original bounded target occurrence of the same actual mapped source cell.

The original target locator is executed once, then the original partition
membership lookup selects that same cached interval payload. Both source
and target occurrence types retain their original partition-bank parents.
-/
@[expose] def imageOccurrence (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1))) :
    Occurrence preimages targets :=
  let actual := imageCell matrix positive vertices preimages original sources targets source.1 target
    (cellAt_mem (sources.get source.1) source.2) target_eq parameter parameter_eq
  let selected := (targets.get target).indexOf actual.interval actual.member
  ⟨target, selected.val⟩

/-- The actual paired bounded occurrence has the same original supplied target-side index. -/
theorem imageOccurrence_side (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1))) :
    (imageOccurrence matrix positive vertices preimages original sources targets source target target_eq
      parameter parameter_eq).1 = target := rfl

/-- The actual paired bounded occurrence reads the same original located target interval payload. -/
theorem imageOccurrence_cell (matrix : Matrix2 Rational) (positive : 0 < matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1))) :
    let paired := imageOccurrence matrix positive vertices preimages original sources targets source target target_eq
      parameter parameter_eq
    cellAt (targets.get paired.1) paired.2 =
      (imageCell matrix positive vertices preimages original sources targets source.1 target
        (cellAt_mem (sources.get source.1) source.2) target_eq parameter parameter_eq).interval :=
  let actual := imageCell matrix positive vertices preimages original sources targets source.1 target
    (cellAt_mem (sources.get source.1) source.2) target_eq parameter parameter_eq
  ((targets.get target).indexOf actual.interval actual.member).property

/-- The actual paired bounded occurrence derives its exact original mapped source-cell endpoints. -/
theorem imageOccurrence_endpoints (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1))) :
    let paired := imageOccurrence map.matrix positive vertices preimages original sources targets source target
      target_eq parameter parameter_eq
    (cellAt (targets.get paired.1) paired.2).lower =
        Parameter.value parameter (cellAt (sources.get source.1) source.2).lower ∧
      (cellAt (targets.get paired.1) paired.2).upper =
        Parameter.value parameter (cellAt (sources.get source.1) source.2).upper := by
  have retained := imageOccurrence_cell map.matrix positive vertices preimages original sources targets source
    target target_eq parameter parameter_eq
  have endpoints := imageCell_endpoints map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets source.1 target (cellAt_mem (sources.get source.1) source.2) target_eq parameter parameter_eq
  exact ⟨(congrArg (fun interval : PartitionCell => interval.lower) retained).trans endpoints.1,
    (congrArg (fun interval : PartitionCell => interval.upper) retained).trans endpoints.2⟩

/-- The actual paired bounded occurrence derives its original source-side quadrant from the retained inverse table. -/
theorem imageOccurrence_quadrant (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1))) :
    let paired := imageOccurrence map.matrix positive vertices preimages original sources targets source target
      target_eq parameter parameter_eq
    quadrant (preimages paired.1) (preimages (Quadrant.next paired.1))
      (cellAt (targets.get paired.1) paired.2) = source.1 := by
  have retained := imageOccurrence_cell map.matrix positive vertices preimages original sources targets source
    target target_eq parameter parameter_eq
  have actualQuadrant := imageCell_quadrant map inverse inverse_eq positive vertices preimages original inverseOriginal
    sources targets source.1 target (cellAt_mem (sources.get source.1) source.2) target_eq parameter parameter_eq
  exact (congrArg (quadrant (preimages target) (preimages (Quadrant.next target))) retained).trans actualQuadrant

/-- Symmetric pairing recovers the same original bounded source occurrence and its original side and cell parents.

Both actual located occurrence maps use the original forward and inverse
partition banks. The genuine inverse parameter readings recover the same
original lower endpoint, whose strictly ordered original cache identifies
the original bounded cell index.
-/
theorem imageOccurrence_inverse (map inverse : Matrix2.Invertible Rational)
    (inverse_eq : inverse = map.inverse) (positive : 0 < map.matrix.determinant)
    (vertices preimages : VectorData Canonical 4)
    (original : ∀ index, vertices index = imageVertices map.matrix index)
    (inverseOriginal : ∀ index, preimages index = imageVertices inverse.matrix index)
    (sources : PartitionBank vertices) (targets : PartitionBank preimages) (source : Occurrence vertices sources)
    (target : Quadrant)
    (target_eq : target = quadrant (vertices source.1) (vertices (Quadrant.next source.1))
      (cellAt (sources.get source.1) source.2))
    (parameter inverseParameter : Matrix2 Rational)
    (parameter_eq : parameter = parameterMatrix target (vertices source.1) (vertices (Quadrant.next source.1)))
    (inverseParameter_eq : inverseParameter = parameterMatrix source.1 (preimages target)
      (preimages (Quadrant.next target))) :
    let paired := imageOccurrence map.matrix positive vertices preimages original sources targets source target
      target_eq parameter parameter_eq
    let inversePositive := inverse_oriented map inverse inverse_eq positive
    let actualQuadrant := imageOccurrence_quadrant map inverse inverse_eq positive vertices preimages original
      inverseOriginal sources targets source target target_eq parameter parameter_eq
    imageOccurrence inverse.matrix inversePositive preimages vertices inverseOriginal targets sources paired source.1
      actualQuadrant.symm inverseParameter inverseParameter_eq = source := by
  let paired := imageOccurrence map.matrix positive vertices preimages original sources targets source target
    target_eq parameter parameter_eq
  have inversePositive := inverse_oriented map inverse inverse_eq positive
  have actualQuadrant := imageOccurrence_quadrant map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets source target target_eq parameter parameter_eq
  let returned := imageOccurrence inverse.matrix inversePositive preimages vertices inverseOriginal targets sources
    paired source.1 actualQuadrant.symm inverseParameter inverseParameter_eq
  have twice : map = inverse.inverse := by
    rewrite [inverse_eq, Matrix2.Invertible.inverse_inverse]
    rfl
  have forwardEndpoints := imageOccurrence_endpoints map inverse inverse_eq positive vertices preimages original
    inverseOriginal sources targets source target target_eq parameter parameter_eq
  have backwardEndpoints := imageOccurrence_endpoints inverse map twice inversePositive preimages vertices
    inverseOriginal original targets sources paired source.1 actualQuadrant.symm inverseParameter inverseParameter_eq
  have parameterOriginal : parameter = parameterMatrix
      (quadrant (vertices source.1) (vertices (Quadrant.next source.1)) (cellAt (sources.get source.1) source.2))
        (vertices source.1) (vertices (Quadrant.next source.1)) := by
    rewrite [parameter_eq, target_eq]
    rfl
  let originalCell := cellAt (sources.get source.1) source.2
  have firstDefined := cell_denominator_positive map.matrix vertices original positive sources source.1
    (cellAt_mem (sources.get source.1) source.2) parameter parameterOriginal originalCell.lower
      ⟨Basic.le_refl _, originalCell.ordered.le⟩
  have firstInverse := inverse_parameter map inverse inverse_eq vertices preimages original inverseOriginal
    source.1 target parameter inverseParameter parameter_eq inverseParameter_eq originalCell.lower firstDefined.ne'
  have firstSame : (cellAt (sources.get source.1) returned.2).lower = originalCell.lower := backwardEndpoints.1.trans
    ((congrArg (Parameter.value inverseParameter) forwardEndpoints.1).trans firstInverse.2.2)
  have indexSame := (sources.get source.1).index_eq_of_lower returned.2 source.2 firstSame
  cases source with
  | mk side position =>
      exact congrArg (fun index : Fin (sources.get side).count =>
        (⟨side, index⟩ : Occurrence vertices sources)) indexSame

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
