module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Boundary
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Permutation
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Tactic.Ring

/-! # Angle coefficient readbacks for the retained sewn boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.List
open Purelib.Data.List.Rat (sum_sub_le)
open Purelib.Data.List.Rat.Linear (sum_add sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedAngularCoefficient weightedAngularCoefficient_scale)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {bankCount vertexCount : Nat}
  {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
  {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
  {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
  {inside : Point Rational → Prop} {region : Region prepared inside} {metric : Field}
  {grid clock : Quadrature} {spatial : Nat}

namespace BoundaryJets

variable {accepted : prepared.Accepted} {partials : Field.Expressions metric}

/-- Read the original boundary angles in Euclidean-quarter-scaled units. -/
@[expose] public def normalizedAngle (jets : BoundaryJets prepared accepted)
    (connection : Connection.Expressions metric partials) (grid : Quadrature)
    (item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :
    Rational → Rational :=
  match item with
  | .inl index =>
    let jet := jets.edges.get index
    weightedAngularCoefficient jet.first jet.second connection (fun value => grid.density value / grid.read 1)
  | .inr index => fun time => jets.cornerCoefficient metric grid index time / grid.read 1

/-- The chronological side-and-corner occurrences of the original exterior. -/
@[expose] public def angleWord (jets : BoundaryJets prepared accepted) :
    List (Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :=
  jets.boundary.decomposition.components.flatMap jets.calibratedComponentWord

end BoundaryJets

namespace PeriodSamples

/-- Subtraction distributes over the same complete finite word. -/
private theorem sum_map_sub {Item : Type} (items : List Item) (first last : Item → Rational) :
    (items.map first).sum - (items.map last).sum = (items.map fun item => first item - last item).sum := by
  have add := sum_add (fun item => first item - last item) last items
  have original : (items.map fun item => first item - last item + last item).sum = (items.map first).sum :=
    congrArg List.sum (Map.map_congr_left (fun _ _ => by ring1))
  have values := original.symm.trans add
  exact (congrArg (· - (items.map last).sum) values).trans (by ring1)

/-- The stored signed exterior and connection folds give the actual angular coefficients on their original tags. -/
public theorem rawAngular_tagged (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawAngular = (List.ofFn fun index =>
      let jet := samples.jetsCache.value.edges.get index
      ClockCell.taggedReading clock.cells
        (weightedAngularCoefficient jet.first jet.second samples.connection grid.density)).sum := by
  rw [samples.rawAngular_eq, samples.rawGeodesic_eq, samples.rawConnection_eq]
  let indices := List.ofFn (fun index : Fin layout.triangulation.boundary.length => index)
  have fold := sum_map_sub indices samples.exterior.smooth.get samples.exterior.connections.get
  unfold indices at fold
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at fold
  refine fold.trans (congrArg List.sum (OfFn.Basic.ofFn_congr ?_))
  intro index
  change samples.exterior.smooth.get index - samples.exterior.connections.get index = _
  rw [samples.exterior.smooth_eq, samples.exterior.connections_eq]
  let intrinsic := samples.jetsCache.value.geodesicCoefficient samples.connection grid index
  let connection := samples.jetsCache.value.connectionCoefficient samples.connection grid index
  change ClockCell.taggedReading clock.cells intrinsic - ClockCell.taggedReading clock.cells connection = _
  unfold ClockCell.taggedReading
  refine (sum_map_sub clock.cells _ _).trans (congrArg List.sum (Map.map_congr_left ?_))
  intro tag _
  change tag.signedLength * intrinsic tag.start - tag.signedLength * connection tag.start =
    tag.signedLength * (intrinsic tag.start - connection tag.start)
  ring1

/-- Dividing a finite word of original scalar observations divides each retained term by the same constant. -/
private theorem ofFn_sum_div {count : Nat} (read : Fin count → Rational) (divisor : Rational) :
    (List.ofFn read).sum / divisor = (List.ofFn fun index => read index / divisor).sum := by
  have original := sum_mul_right read divisor⁻¹ (List.ofFn fun index : Fin count => index)
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at original
  have scale (index : Fin count) : read index * divisor⁻¹ = read index / divisor :=
    (Fraction.Field.div_eq_mul_inv_direct _ _).symm
  exact (Fraction.Field.div_eq_mul_inv_direct _ _).trans
    (original.symm.trans (congrArg List.sum (OfFn.Basic.ofFn_congr scale)))

/-- Quarter normalization acts on the original exterior angular coefficients at the same retained tags. -/
public theorem rawAngular_div_quarter (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawAngular / grid.read 1 = (List.ofFn fun index =>
      let jet := samples.jetsCache.value.edges.get index
      ClockCell.taggedReading clock.cells
        (weightedAngularCoefficient jet.first jet.second samples.connection
          (fun value => grid.density value / grid.read 1))).sum := by
  rw [samples.rawAngular_tagged, ofFn_sum_div]
  apply congrArg List.sum
  apply OfFn.Basic.ofFn_congr
  intro index
  let jet := samples.jetsCache.value.edges.get index
  let coefficient := weightedAngularCoefficient jet.first jet.second samples.connection grid.density
  refine (ClockCell.taggedReading_div clock.cells coefficient (grid.read 1)).symm.trans ?_
  apply ClockCell.taggedReading_congr
  intro cell _
  rw [Fraction.Field.div_eq_mul_inv_direct (coefficient _)]
  have scale := weightedAngularCoefficient_scale jet.first jet.second samples.connection grid.density
    (grid.read 1)⁻¹ cell.start
  change coefficient cell.start * (grid.read 1)⁻¹ = _
  exact scale.symm

/-- The raw corner sum reads the actual adjacent jet ramps at the same original corner tags. -/
public theorem rawCorners_tagged (samples : PeriodSamples region metric grid clock spatial) :
    samples.rawCorners = (List.ofFn fun index =>
      ClockCell.taggedReading clock.cells (samples.jetsCache.value.cornerCoefficient metric grid index)).sum := by
  have positive : 0 < samples.divisorCache.value :=
    (by decide +kernel : (0 : Rational) < 4).trans_le
      (samples.divisorCache.eq.symm ▸ grid.four_le_fullTurnDenominator)
  rw [samples.rawCorners_eq, samples.corners_eq,
    Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  exact congrArg List.sum (OfFn.Basic.ofFn_congr samples.exterior.corners_eq)

/-- Read one native exterior angle coefficient in Euclidean-quarter-scaled units. -/
@[expose] public def nativeAngularCoefficient (samples : PeriodSamples region metric grid clock spatial)
    (item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :
    Rational → Rational :=
  samples.jetsCache.value.normalizedAngle samples.connection grid item

/-- Read the same original angle occurrence in the actual calibrated curve model. -/
@[expose] public def calibratedAngularCoefficient (samples : PeriodSamples region metric grid clock spatial)
    (item : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length))
    (time : Rational) : Rational :=
  ((samples.jetsCache.value.calibratedSource metric grid item).2.turningCoefficient 1 time).re

/-- The complete original angle word follows each retained exterior component in its own orientation. -/
@[expose] public def angleWord (samples : PeriodSamples region metric grid clock spatial) :
    List (Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length)) :=
  samples.jetsCache.value.angleWord

/-- The same original angle occurrences may be grouped into the two finite scalar folds. -/
theorem angleWord_permutation (samples : PeriodSamples region metric grid clock spatial) :
    samples.angleWord.Perm
      ((List.ofFn (fun index : Fin layout.triangulation.boundary.length => Sum.inl index)) ++
        (List.ofFn (fun index : Fin layout.triangulation.boundary.length => Sum.inr index))) := by
  let first := fun index : Fin layout.triangulation.boundary.length => (Sum.inl index :
    Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length))
  let last := fun index : Fin layout.triangulation.boundary.length => (Sum.inr index :
    Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length))
  let both := fun index => [first index, last index]
  let indices := List.ofFn fun index : Fin layout.triangulation.boundary.length => index
  have original := Permutation.flatMap both samples.jetsCache.value.boundary.inventory_permutation
  rw [Flatten.flatMap_assoc_direct] at original
  have grouped := (Permutation.interleave_maps first last indices).symm
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at grouped
  exact original.trans grouped

/-- A permutation preserves the exact sum of the same original rational observations. -/
private theorem sum_map_perm {Item : Type} (read : Item → Rational) {first last : List Item}
    (same : first.Perm last) : (first.map read).sum = (last.map read).sum := by
  induction same with
  | nil => rfl
  | cons head _ retained => exact congrArg (read head + ·) retained
  | swap left right _ =>
    change read right + (read left + _) = read left + (read right + _)
    ring1
  | trans _ _ left right => exact left.trans right

/-- The literal native angle word reads the separately retained exterior and corner samples. -/
public theorem nativeAngular_tagged (samples : PeriodSamples region metric grid clock spatial) :
    (samples.angleWord.map (fun item => ClockCell.taggedReading clock.cells
      (samples.nativeAngularCoefficient item))).sum =
      samples.rawAngular / grid.read 1 + samples.rawCorners / grid.read 1 := by
  let read (item) := ClockCell.taggedReading clock.cells (samples.nativeAngularCoefficient item)
  have order := sum_map_perm read samples.angleWord_permutation
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
    OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at order
  rw [samples.rawAngular_div_quarter, samples.rawCorners_tagged, ofFn_sum_div]
  refine order.trans (congrArg ((List.ofFn fun index => read (.inl index)).sum + ·) ?_)
  apply congrArg List.sum
  exact OfFn.Basic.ofFn_congr (fun index => ClockCell.taggedReading_div clock.cells
    (samples.jetsCache.value.cornerCoefficient metric grid index) (grid.read 1))

/-- The framed clock differs from the same native angle word by the sum of its proved tag allowances. -/
public theorem calibratedAngular_tagged_error_le (samples : PeriodSamples region metric grid clock spatial)
    (payment : Sum (Fin layout.triangulation.boundary.length) (Fin layout.triangulation.boundary.length) → Rational)
    (paid : ∀ item ∈ samples.angleWord, ∀ cell ∈ clock.cells,
      Fraction.abs (samples.calibratedAngularCoefficient item cell.start -
        samples.nativeAngularCoefficient item cell.start) ≤ payment item) :
    Fraction.abs ((samples.angleWord.map (fun item => ClockCell.taggedReading clock.cells
        (samples.calibratedAngularCoefficient item))).sum -
      (samples.rawAngular / grid.read 1 + samples.rawCorners / grid.read 1)) ≤
      (samples.angleWord.map payment).sum := by
  let framed (item) := ClockCell.taggedReading clock.cells (samples.calibratedAngularCoefficient item)
  let native (item) := ClockCell.taggedReading clock.cells (samples.nativeAngularCoefficient item)
  have localPaid (item) (member : item ∈ samples.angleWord) :
      Fraction.abs (framed item - native item) ≤ payment item := by
    have close := clock.chain.weightedReading_sub_le clock.ordered
      (fun cell => samples.calibratedAngularCoefficient item cell.start)
      (fun cell => samples.nativeAngularCoefficient item cell.start) (paid item member)
    change Fraction.abs (framed item - native item) ≤ (1 - 0) * payment item at close
    rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at close
    exact close
  have bounded := sum_sub_le framed native payment samples.angleWord localPaid
  rw [← samples.nativeAngular_tagged]
  exact bounded

/-- The calibrated boundary allowance pays the raw signed Euler winding residual.

The first error pays the difference between the original and calibrated
tag readings. The second pays the winding of the same calibrated word
against the independently counted Euler characteristic.
-/
public theorem winding_error_le (samples : PeriodSamples region metric grid clock spatial)
    (tagError windingError : Rational)
    (tags : Fraction.abs ((samples.angleWord.map (fun item => ClockCell.taggedReading clock.cells
      (samples.calibratedAngularCoefficient item))).sum -
      (samples.rawAngular / grid.read 1 + samples.rawCorners / grid.read 1)) ≤ tagError)
    (winding : Fraction.abs ((samples.angleWord.map (fun item => ClockCell.taggedReading clock.cells
      (samples.calibratedAngularCoefficient item))).sum -
      (layout.triangulation.eulerCharacteristic : Rational) * (4 * grid.read 1)) ≤ windingError) :
    Fraction.abs (samples.rawAngular + samples.rawCorners -
      (layout.triangulation.eulerCharacteristic : Rational) * samples.divisorCache.value) ≤
      2 * (tagError + windingError) := by
  let quarter := grid.read 1
  let euler := (layout.triangulation.eulerCharacteristic : Rational)
  let native := samples.rawAngular / quarter + samples.rawCorners / quarter
  let framed := (samples.angleWord.map (fun item => ClockCell.taggedReading clock.cells
    (samples.calibratedAngularCoefficient item))).sum
  let expected := euler * (4 * quarter)
  have positive : 0 < quarter := (show (0 : Rational) < 1 by decide +kernel).trans_le grid.one_le_read_one
  have nativeError : Fraction.abs (native - framed) ≤ tagError :=
    (Bounds.Abs.abs_sub_comm_direct native framed).trans_le tags
  have total : Fraction.abs (native - expected) ≤ tagError + windingError := by
    rw [show native - expected = (native - framed) + (framed - expected) by ring1]
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct nativeError winding)
  have raw : samples.rawAngular + samples.rawCorners - euler * samples.divisorCache.value =
      quarter * (native - expected) := by
    have first := Fraction.Field.div_mul_cancel_of_ne samples.rawAngular quarter positive.ne'
    have last := Fraction.Field.div_mul_cancel_of_ne samples.rawCorners quarter positive.ne'
    calc
      _ = (samples.rawAngular / quarter) * quarter + (samples.rawCorners / quarter) * quarter -
        euler * (4 * quarter ^ 2) := by
        rw [first, last, samples.divisorCache.eq]
        rfl
      _ = _ := by
        dsimp only [native, expected]
        ring1
  change Fraction.abs (samples.rawAngular + samples.rawCorners - euler * samples.divisorCache.value) ≤ _
  rw [raw, Bounds.Abs.abs_mul_direct, Bounds.Abs.abs_of_nonnegative positive.le]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct total positive.le).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct grid.read_one_le_two
      ((Arithmetic.abs_nonneg_direct _).trans total))

end PeriodSamples

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
