module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.TaggedMeshReading
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
import Purelib.Geometry.Rational.Box.Bounds.Diameter
import Purelib.Data.List.Membership
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Density

/-!
# Original cut-tree and physical-grid comparison

The bounds below use the retained original sample occurrence and the actual
squared diagonal of its leaf, including leaves with zero content.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List.Rat.Linear
open Purelib.Geometry.Rectangle.Partition
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_congr_size sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap

/-- Each retained sample of a fine cut tree has the same diagonal allowance. -/
theorem mesh_samples_diagonal {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    {distance : Rational} (fine : mesh.Fine distance) (sample : Mesh.Sample source)
    (member : sample ∈ mesh.samples source) : sample.box.diagonalSq ≤ distance := by
  induction mesh with
  | leaf tag =>
      have equal := Purelib.Data.List.Membership.mem_singleton.mp member
      cases equal
      exact fine
  | vertical _ _ left right leftIH rightIH =>
      change sample ∈ left.samples source ++ right.samples source at member
      rcases Purelib.Data.List.Membership.mem_append.mp member with first | last
      · exact leftIH fine.1 first
      · exact rightIH fine.2 last
  | horizontal _ _ lower upper lowerIH upperIH =>
      change sample ∈ lower.samples source ++ upper.samples source at member
      rcases Purelib.Data.List.Membership.mem_append.mp member with first | last
      · exact lowerIH fine.1 first
      · exact upperIH fine.2 last

/-- The indexed original observation retains its leaf's squared-diagonal bound. -/
theorem mesh_sample_diagonal {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) {distance : Rational} (fine : mesh.Fine distance)
    (index : Fin observation.samples.length) :
    (observation.samples.get index).box.diagonalSq ≤ distance := by
  have member := Eq.mp (congrArg (fun xs => observation.samples.get index ∈ xs)
    observation.samples_eq) (List.get_mem observation.samples index)
  exact mesh_samples_diagonal mesh source fine _ member

/-- Both original leaf widths are bounded by the same nonnegative mesh margin. -/
theorem mesh_sample_widths {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) {margin : Rational} (nonnegative : 0 ≤ margin)
    (fine : mesh.Fine (margin ^ 2)) (index : Fin observation.samples.length) :
    (observation.samples.get index).box.widthX ≤ margin ∧
      (observation.samples.get index).box.widthY ≤ margin :=
  Box.Bounds.Diameter.widths_le_of_diagonal nonnegative (mesh_sample_diagonal observation fine index)

/-- The original tag and any point in its own leaf have a linear density payment.

The point can be an overlap point on an edge or corner. The estimate uses the
original sample's tag and the squared diagonal certified by the original tree.
-/
theorem mesh_sample_density_paid {quarter : Quadrant} {mesh : Mesh Box.unit}
    {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Fin observation.samples.length) (point : Canonical)
    (inside : (observation.samples.get index).box.Contains point) :
    let first := (observation.samples.get index).tag.point
    let difference := -density.eval (Point.environment (Quadrant.rotate quarter
      (⟨first.re, first.im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)));
    -(2000 * margin) ≤ difference ∧ difference ≤ 2000 * margin := by
  let sample := observation.samples.get index
  let first := sample.tag.point
  have firstInside : sample.box.Contains first := sample.tag.inside
  have unit := sample_refines_unit observation index
  have firstUnit := unit.contains firstInside
  have lastUnit := unit.contains inside
  have variation := negative_density_difference_signed_square
    (⟨first.re, first.im⟩ : Point Rational) (⟨point.re, point.im⟩ : Point Rational)
    ((show (-1 : Rational) ≤ 0 by decide).trans firstUnit.1) firstUnit.2.1
    ((show (-1 : Rational) ≤ 0 by decide).trans firstUnit.2.2.1) firstUnit.2.2.2
    ((show (-1 : Rational) ≤ 0 by decide).trans lastUnit.1) lastUnit.2.1
    ((show (-1 : Rational) ≤ 0 by decide).trans lastUnit.2.2.1) lastUnit.2.2.2
  have distance := sample.box.normSq_sub_le_diagonalSq firstInside inside
  change (first.re - point.re) ^ 2 + (first.im - point.im) ^ 2 ≤ sample.box.diagonalSq at distance
  have slope : (0 : Rational) ≤ 1351680 := by
    rw [← densitySlope_value]
    exact densitySlope_nonnegative
  have square := variation.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (distance.trans (mesh_sample_diagonal observation fine index)) slope)
  have constants : (1351680 : Rational) ≤ 2000 ^ 2 := by
    rw [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
      Fraction.Cast.natCast_eq_fromInt 1351680,
      show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have paid := square.trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct constants
    (Arithmetic.sq_nonneg_direct margin)).trans_eq (show (2000 : Rational) ^ 2 * margin ^ 2 =
      (2000 * margin) ^ 2 by ring1))
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have radius := Arithmetic.mul_nonneg_direct coefficient nonnegative
  have bounds : -(2000 * margin) ≤
      -density.eval (Point.environment (⟨first.re, first.im⟩ : Point Rational)) -
        -density.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ∧
      -density.eval (Point.environment (⟨first.re, first.im⟩ : Point Rational)) -
        -density.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) ≤ 2000 * margin :=
    ⟨Arithmetic.neg_le_of_sq_le_sq_direct radius paid, Arithmetic.le_of_sq_le_sq_direct radius paid⟩
  change -(2000 * margin) ≤ -density.eval (Point.environment (Quadrant.rotate quarter
      (⟨first.re, first.im⟩ : Point Rational))) -
      -density.eval (Point.environment (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational))) ∧ _
  rw [density_rotate, density_rotate]
  exact bounds

/-- A point in an indexed target box belongs to that same original physical square. -/
theorem mesh_target_inside_grid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation tagged.reading.grid.productPartition) (point : Canonical)
    (inside : (targetBox index).Contains point) :
    Grid.Contains (meshGridIndex tagged observation index) (⟨point.re, point.im⟩ : Point Rational) := by
  let grid := tagged.reading.grid
  have readX := Purelib.Data.List.getElem?_eq_getElem (Grid.coordinatePartition (2 ^ depth)).intervals
    index.2.1.val index.2.1.isLt
  have readY := Purelib.Data.List.getElem?_eq_getElem (Grid.coordinatePartition (2 ^ depth)).intervals
    index.2.2.val index.2.2.isLt
  have xeq := Option.some.inj (readX.symm.trans (Grid.coordinatePartition_read grid.positive
    (meshGridCoordinate grid index.2.1)))
  have yeq := Option.some.inj (readY.symm.trans (Grid.coordinatePartition_read grid.positive
    (meshGridCoordinate grid index.2.2)))
  change (Grid.coordinatePartition (2 ^ depth)).intervals.get index.2.1 = _ at xeq
  change (Grid.coordinatePartition (2 ^ depth)).intervals.get index.2.2 = _ at yeq
  change ((Grid.coordinatePartition (2 ^ depth)).intervals.get index.2.1).start ≤ point.re ∧
    point.re ≤ ((Grid.coordinatePartition (2 ^ depth)).intervals.get index.2.1).finish ∧
    ((Grid.coordinatePartition (2 ^ depth)).intervals.get index.2.2).start ≤ point.im ∧
    point.im ≤ ((Grid.coordinatePartition (2 ^ depth)).intervals.get index.2.2).finish at inside
  rw [xeq, yeq] at inside
  exact inside

/-- A nonseparated occurrence supplies the actual overlap point in both original owners. -/
theorem mesh_overlap_inside {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation tagged.reading.grid.productPartition)
    (overlap : ¬ (GridOverlap.sample index).box.Separated (targetBox index)) :
    let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    (GridOverlap.sample index).box.Contains point ∧
      Grid.Contains (meshGridIndex tagged observation index) (⟨point.re, point.im⟩ : Point Rational) := by
  have common := common_point index overlap
  exact ⟨common.1, mesh_target_inside_grid tagged observation index _ common.2⟩

/-- A bounded signed density retains the same global range after Boolean masking. -/
private theorem mesh_masked_range (value : Rational) (range : -4 ≤ value ∧ value ≤ 0) (selected : Bool) :
    -4 ≤ (if selected then value else 0) ∧ (if selected then value else 0) ≤ 0 := by
  cases selected with
  | false =>
      change (-4 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 0
      exact ⟨by decide, le_rfl⟩
  | true => exact range

/-- Same-mask oscillation and witnessed mismatches pay the actual masked difference. -/
private theorem mesh_masked_density_paid (first last payment : Rational) (paymentNonneg : 0 ≤ payment)
    (firstRange : -4 ≤ first ∧ first ≤ 0) (lastRange : -4 ≤ last ∧ last ≤ 0)
    (oscillation : -payment ≤ first - last ∧ first - last ≤ payment)
    (firstSelected lastSelected : Bool) (crossed : Prop) [Decidable crossed]
    (forward : firstSelected = true → lastSelected = false → crossed)
    (reverse : firstSelected = false → lastSelected = true → crossed) :
    -(if crossed then 4 else payment) ≤
        (if firstSelected then first else 0) - (if lastSelected then last else 0) ∧
      (if firstSelected then first else 0) - (if lastSelected then last else 0) ≤
        (if crossed then 4 else payment) := by
  by_cases crossing : crossed
  · rw [ite_eq_left crossing]
    have firstBound := mesh_masked_range first firstRange firstSelected
    have lastBound := mesh_masked_range last lastRange lastSelected
    have lower := Arithmetic.sub_le_sub_direct firstBound.1 lastBound.2
    have upper := Arithmetic.sub_le_sub_direct firstBound.2 lastBound.1
    constructor
    · have equal : (-4 : Rational) = -4 - 0 := by ring1
      exact equal.trans_le lower
    · have equal : (0 : Rational) - (-4) = 4 := by ring1
      exact upper.trans_eq equal
  · rw [ite_eq_right crossing]
    cases firstSelected with
    | false =>
        cases lastSelected with
        | false =>
            change -payment ≤ (0 : Rational) - 0 ∧ (0 : Rational) - 0 ≤ payment
            have zero : (0 : Rational) - 0 = 0 := by ring1
            rw [zero]
            have negative := Arithmetic.neg_le_neg_direct paymentNonneg
            have negZero : -(0 : Rational) = 0 := by ring1
            rw [negZero] at negative
            exact ⟨negative, paymentNonneg⟩
        | true => exact False.elim (crossing (reverse rfl rfl))
    | true =>
        cases lastSelected with
        | false => exact False.elim (crossing (forward rfl rfl))
        | true => exact oscillation

/-- Pay an original leaf by its mesh allowance or its once-selected cover charge. -/
@[expose] def meshSamplePayment {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) (cover : List Box) (margin : Rational)
    (index : Fin observation.samples.length) : Rational :=
  if Mesh.meetsCover (observation.samples.get index).box cover = true then 4 else 2000 * margin

/-- The original tag and a point in the same leaf use the witnessed cover selection.

The two implications concern the very same retained leaf and actual point.
A selected leaf costs four; otherwise its fine-mesh oscillation is paid.
-/
theorem mesh_sample_reading_paid {quarter : Quadrant} {mesh : Mesh Box.unit}
    {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (cover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Fin observation.samples.length) (point : Canonical)
    (inside : (observation.samples.get index).box.Contains point)
    (forward : Contains quarter (Quadrant.rotate quarter
        (⟨(observation.samples.get index).tag.point.re, (observation.samples.get index).tag.point.im⟩ :
          Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (observation.samples.get index).box cover = true)
    (reverse : ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(observation.samples.get index).tag.point.re, (observation.samples.get index).tag.point.im⟩ :
          Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (observation.samples.get index).box cover = true) :
    let difference := signedReading quarter (observation.samples.get index).tag.point - signedReading quarter point;
    -meshSamplePayment observation cover margin index ≤ difference ∧
      difference ≤ meshSamplePayment observation cover margin index := by
  let first := (observation.samples.get index).tag.point
  let parent := Quadrant.rotate quarter (⟨first.re, first.im⟩ : Point Rational)
  let child := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have paid := mesh_masked_density_paid (-density.eval (Point.environment parent))
    (-density.eval (Point.environment child)) (2000 * margin)
    (Arithmetic.mul_nonneg_direct coefficient nonnegative)
    (negative_density_magnitude parent) (negative_density_magnitude child)
    (mesh_sample_density_paid (quarter := quarter) observation nonnegative fine index point inside)
    (decide (Contains quarter parent)) (decide (Contains quarter child))
    (Mesh.meetsCover (observation.samples.get index).box cover = true)
    (fun first last => forward (of_decide_eq_true first) (of_decide_eq_false last))
    (fun first last => reverse (of_decide_eq_false first) (of_decide_eq_true last))
  exact paid

/-- Convert the retained density-square estimate into its linear mesh payment. -/
private theorem mesh_grid_density_square_paid {n : Nat} (positive : 0 < n) (difference : Rational)
    (square : difference ^ 2 ≤ 1351680 * (2 * (1 / (n : Rational)) ^ 2)) :
    -(2000 * (1 / (n : Rational))) ≤ difference ∧ difference ≤ 2000 * (1 / (n : Rational)) := by
  have mesh : (0 : Rational) ≤ 1 / (n : Rational) :=
    (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct positive)).le
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have constants : (1351680 : Rational) * 2 ≤ 2000 ^ 2 := by
    rw [show (1351680 : Rational) = Fraction.Cast.fromInt 1351680 from
      Fraction.Cast.natCast_eq_fromInt 1351680,
      show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have squares := Arithmetic.mul_le_mul_of_nonneg_right_direct constants
    (Arithmetic.sq_nonneg_direct (1 / (n : Rational)))
  have lower : (1351680 : Rational) * (2 * (1 / (n : Rational)) ^ 2) =
      (1351680 * 2) * (1 / (n : Rational)) ^ 2 := by ring1
  have upper : (2000 : Rational) ^ 2 * (1 / (n : Rational)) ^ 2 =
      (2000 * (1 / (n : Rational))) ^ 2 := by ring1
  have paid := square.trans (lower.le.trans (squares.trans_eq upper))
  have radius := Arithmetic.mul_nonneg_direct coefficient mesh
  exact ⟨Arithmetic.neg_le_of_sq_le_sq_direct radius paid, Arithmetic.le_of_sq_le_sq_direct radius paid⟩

/-- A point in the original target square and its independent tag use that square's circle cache. -/
theorem mesh_grid_reading_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation tagged.reading.grid.productPartition) (point : Canonical)
    (inside : Grid.Contains (meshGridIndex tagged observation index) (⟨point.re, point.im⟩ : Point Rational)) :
    let gridIndex := meshGridIndex tagged observation index;
    -tagged.reading.childPayment gridIndex ≤ signedReading quarter point - tagged.contribution gridIndex ∧
      signedReading quarter point - tagged.contribution gridIndex ≤ tagged.reading.childPayment gridIndex := by
  let gridIndex := meshGridIndex tagged observation index
  let child := Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)
  let last := tagged.point gridIndex
  let : Decidable (gridIndex ∈ tagged.reading.grid.circleCells) :=
    Purelib.Data.List.Membership.decideEq gridIndex tagged.reading.grid.circleCells
  have childInside : Grid.QuadrantContains quarter gridIndex child := by
    change Grid.Contains gridIndex (Quadrant.unrotate quarter
      (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)))
    rw [Quadrant.unrotate_rotate]
    exact inside
  have forward (first : decide (Contains quarter child) = true)
      (lastValue : decide (Contains quarter last) = false) : gridIndex ∈ tagged.reading.grid.circleCells :=
    circle_of_sector_disagreement tagged.reading.grid quarter gridIndex child last childInside
      (tagged.cell_contains gridIndex) (of_decide_eq_true first) (of_decide_eq_false lastValue)
  have reverse (first : decide (Contains quarter child) = false)
      (lastValue : decide (Contains quarter last) = true) : gridIndex ∈ tagged.reading.grid.circleCells :=
    circle_of_sector_disagreement tagged.reading.grid quarter gridIndex last child
      (tagged.cell_contains gridIndex) childInside (of_decide_eq_true lastValue) (of_decide_eq_false first)
  have square := signed_density_square tagged.reading.grid.positive quarter gridIndex point
    ⟨(tagged.tag gridIndex).x, (tagged.tag gridIndex).y⟩ inside (tagged.inside gridIndex)
  have oscillation := mesh_grid_density_square_paid tagged.reading.grid.positive _ square
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have meshNonnegative : (0 : Rational) ≤ 2000 * (1 / ((2 ^ depth : Nat) : Rational)) :=
    Arithmetic.mul_nonneg_direct coefficient
      (Field.div_pos_direct (by decide) (Fraction.Cast.Order.natCast_pos_direct tagged.reading.grid.positive)).le
  have paid := mesh_masked_density_paid (-density.eval (Point.environment child))
    (-density.eval (Point.environment last)) (2000 * (1 / ((2 ^ depth : Nat) : Rational))) meshNonnegative
    (negative_density_magnitude child) (negative_density_magnitude last) oscillation
    (decide (Contains quarter child)) (decide (Contains quarter last))
    (gridIndex ∈ tagged.reading.grid.circleCells) forward reverse
  exact paid

/-- The two retained payments weighted by the actual indexed overlap content. -/
@[expose] def meshOverlapPayment {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (cover : List Box) (margin : Rational)
    (index : Index observation tagged.reading.grid.productPartition) : Rational :=
  content index * (meshSamplePayment observation cover margin index.1 +
    tagged.reading.childPayment (meshGridIndex tagged observation index))

/-- The weighted discrepancy between the actual original leaf and independently tagged square. -/
@[expose] def meshOverlapDifference {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (index : Index observation tagged.reading.grid.productPartition) : Rational :=
  weighted index - meshGridWeighted tagged observation index

/-- An indexed overlap discrepancy is paid by its original leaf and physical square.

The caller's two selection implications refer to the overlap point of the
same indexed leaf and square. A strict gap uses the original zero-content law.
-/
theorem mesh_overlap_difference_paid {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (cover : List Box) {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (index : Index observation tagged.reading.grid.productPartition)
    (forward : ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true)
    (reverse : ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true) :
    -meshOverlapPayment tagged observation cover margin index ≤ meshOverlapDifference tagged observation index ∧
      meshOverlapDifference tagged observation index ≤ meshOverlapPayment tagged observation cover margin index := by
  by_cases separated : (GridOverlap.sample index).box.Separated (targetBox index)
  · have disjoint : (targetBox index).InteriorSeparated (GridOverlap.sample index).box := by
      rcases separated with left | right | lower | upper
      · exact Or.inr (Or.inl left.le)
      · exact Or.inl right.le
      · exact Or.inr (Or.inr (Or.inr lower.le))
      · exact Or.inr (Or.inr (Or.inl upper.le))
    have zero := content_zero_of_separated index disjoint
    unfold meshOverlapPayment meshOverlapDifference weighted meshGridWeighted
    rw [zero]
    have equal : (0 : Rational) = 0 * (meshSamplePayment observation cover margin index.1 +
        tagged.reading.childPayment (meshGridIndex tagged observation index)) := by ring1
    have difference : (GridOverlap.sample index).value * 0 - signedReading quarter
        (meshGridPoint tagged observation index) * 0 = 0 := by ring1
    rw [← equal, difference]
    have negZero : -(0 : Rational) = 0 := by ring1
    rw [negZero]
    exact ⟨le_rfl, le_rfl⟩
  · let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
    have inside := mesh_overlap_inside tagged observation index separated
    have first := mesh_sample_reading_paid (quarter := quarter) observation cover nonnegative fine index.1 point
      inside.1 (forward separated) (reverse separated)
    have last := mesh_grid_reading_paid tagged observation index point inside.2
    have lower := Arithmetic.add_le_add_direct first.1 last.1
    have upper := Arithmetic.add_le_add_direct first.2 last.2
    let payment := meshSamplePayment observation cover margin index.1 +
      tagged.reading.childPayment (meshGridIndex tagged observation index)
    have combine : (signedReading quarter (observation.samples.get index.1).tag.point - signedReading quarter point) +
        (signedReading quarter point - tagged.contribution (meshGridIndex tagged observation index)) =
      signedReading quarter (observation.samples.get index.1).tag.point -
        tagged.contribution (meshGridIndex tagged observation index) := by ring1
    have negative : -meshSamplePayment observation cover margin index.1 +
        -tagged.reading.childPayment (meshGridIndex tagged observation index) = -payment := by ring1
    rw [negative, combine] at lower
    rw [combine] at upper
    have area := content_nonnegative index
    have weightedLower := Arithmetic.mul_le_mul_of_nonneg_left_direct lower area
    have weightedUpper := Arithmetic.mul_le_mul_of_nonneg_left_direct upper area
    have value := (GridOverlap.sample index).value_eq
    have gridValue := signedReading_gridTag tagged (meshGridIndex tagged observation index)
    change content index * -payment ≤ content index *
      (signedReading quarter (GridOverlap.sample index).tag.point -
        tagged.contribution (meshGridIndex tagged observation index)) at weightedLower
    change content index *
      (signedReading quarter (GridOverlap.sample index).tag.point -
        tagged.contribution (meshGridIndex tagged observation index)) ≤ content index * payment at weightedUpper
    have lowerEq : content index * -payment = -meshOverlapPayment tagged observation cover margin index := by
      unfold meshOverlapPayment
      ring1
    have diffEq : content index * (signedReading quarter (GridOverlap.sample index).tag.point -
        tagged.contribution (meshGridIndex tagged observation index)) =
          meshOverlapDifference tagged observation index := by
      unfold meshOverlapDifference weighted meshGridWeighted
      rw [value]
      change content index * (_ - tagged.contribution _) = _ -
        signedReading quarter ⟨(tagged.tag (meshGridIndex tagged observation index)).x,
          (tagged.tag (meshGridIndex tagged observation index)).y⟩ * content index
      rw [gridValue]
      ring1
    rw [lowerEq, diffEq] at weightedLower
    rw [diffEq] at weightedUpper
    exact ⟨weightedLower, weightedUpper⟩

/-- The ordered weighted discrepancies recover the two retained whole readings. -/
theorem meshOverlapDifference_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (meshOverlapDifference tagged observation)).sum =
      observation.total - tagged.value := by
  let occurrences := indices observation tagged.reading.grid.productPartition
  have split : ∀ values : List (Index observation tagged.reading.grid.productPartition),
      (values.map (meshOverlapDifference tagged observation)).sum =
        (values.map weighted).sum - (values.map (meshGridWeighted tagged observation)).sum := by
    intro values
    induction values with
    | nil => change (0 : Rational) = 0 - 0; ring1
    | cons head tail ih =>
        change (weighted head - meshGridWeighted tagged observation head) +
            (tail.map (meshOverlapDifference tagged observation)).sum =
          (weighted head + (tail.map weighted).sum) -
            (meshGridWeighted tagged observation head + (tail.map (meshGridWeighted tagged observation)).sum)
        rw [ih]
        ring1
  change (occurrences.map (meshOverlapDifference tagged observation)).sum = _
  rw [split, indices_weighted_observation, meshGridWeighted_sum]

/-- The rational coordinate fold preserves the same ordered list sum. -/
private theorem mesh_coordinateSum_eq_sum : ∀ values : List Rational, coordinateSum values = values.sum
  | [] => rfl
  | value :: rest => congrArg (value + ·) (mesh_coordinateSum_eq_sum rest)

/-- Regroup actual indexed overlaps by their original retained leaf payment. -/
theorem mesh_parentPayment_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (cover : List Box) (margin : Rational) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * meshSamplePayment observation cover margin index.1)).sum =
      (observation.samples.map (fun sample => sample.weight *
        (if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin))).sum := by
  let target := tagged.reading.grid.productPartition
  let pay := meshSamplePayment observation cover margin
  rw [indices_sum]
  have grouped (i : Fin observation.samples.length) :
      sumFin (fun x : Fin target.horizontal.intervals.length =>
        sumFin (fun y : Fin target.vertical.intervals.length =>
          content (observation := observation) (target := target) (i, x, y) * pay i)) =
        (observation.samples.get i).weight * pay i := by
    calc
      _ = sumFin (fun x : Fin target.horizontal.intervals.length =>
          (sumFin (fun y : Fin target.vertical.intervals.length =>
            content (observation := observation) (target := target) (i, x, y))) * pay i) :=
        sumFin_congr (fun x => sumFin_mul_right _ _)
      _ = (sumFin (fun x : Fin target.horizontal.intervals.length =>
          sumFin (fun y : Fin target.vertical.intervals.length =>
            content (observation := observation) (target := target) (i, x, y)))) * pay i :=
        sumFin_mul_right _ _
      _ = _ := congrArg (· * pay i) (sample_content observation target i)
  change sumFin (fun i : Fin observation.samples.length => sumFin (fun x : Fin target.horizontal.intervals.length =>
    sumFin (fun y : Fin target.vertical.intervals.length =>
      content (observation := observation) (target := target) (i, x, y) * pay i))) = _
  rw [sumFin_congr grouped]
  let term := fun sample : Mesh.Sample (signedReading quarter) => sample.weight *
    (if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin)
  have fold := Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_eq_sumFin observation.samples term
  change coordinateSum (observation.samples.map term) =
    sumFin (fun i : Fin observation.samples.length => (observation.samples.get i).weight * pay i) at fold
  exact fold.symm.trans (mesh_coordinateSum_eq_sum _)

/-- The retained original leaf weights add to the original unit square's content. -/
theorem mesh_sample_weights_sum {mesh : Mesh Box.unit} {source : Canonical → Rational}
    (observation : Mesh.Observation mesh source) : (observation.samples.map Mesh.Sample.weight).sum = 1 := by
  have equal : (observation.samples.map (fun sample => PreparedRectangleOverlap.content Box.unit sample.box)).sum =
      (observation.samples.map Mesh.Sample.weight).sum := by
    apply congrArg List.sum
    apply Purelib.Data.List.Map.map_congr_left
    intro sample member
    have member' : sample ∈ mesh.samples source := Eq.mp
      (congrArg (fun entries => sample ∈ entries) observation.samples_eq) member
    have inside := samples_refines mesh source sample member'
    exact (PreparedRectangleOverlap.content_refines inside).trans sample.weight_eq.symm
  have all := observation_content observation Box.unit
  rw [equal, PreparedRectangleOverlap.content_refines (Box.refines_refl Box.unit)] at all
  exact all.trans (by decide)

/-- The indexed parent payment is bounded by the mesh and once-selected original leaf weights. -/
theorem mesh_parentPayment_sum_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * meshSamplePayment observation cover margin index.1)).sum ≤
      2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum := by
  rw [mesh_parentPayment_sum]
  let selected := fun sample : Mesh.Sample (signedReading quarter) => Mesh.meetsCover sample.box cover
  let meshPayment : Rational := 2000 * margin
  have coefficient : (0 : Rational) ≤ 2000 := by
    rw [show (2000 : Rational) = Fraction.Cast.fromInt 2000 from Fraction.Cast.natCast_eq_fromInt 2000]
    decide
  have meshNonnegative : 0 ≤ meshPayment := Arithmetic.mul_nonneg_direct coefficient nonnegative
  have pointwise (sample : Mesh.Sample (signedReading quarter)) :
      sample.weight * (if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin) ≤
        sample.weight * meshPayment + (if selected sample then sample.weight * 4 else 0) := by
    have weight : 0 ≤ sample.weight := sample.weight_eq.symm ▸ Box.Content.boxContent_nonneg sample.box
    cases hit : selected sample with
    | false =>
        have no : Mesh.meetsCover sample.box cover ≠ true := by
          change selected sample ≠ true
          rw [hit]
          decide
        rw [ite_eq_right no]
        change sample.weight * meshPayment ≤ sample.weight * meshPayment + 0
        exact (show sample.weight * meshPayment = sample.weight * meshPayment + 0 by ring1).le
    | true =>
        have yes : Mesh.meetsCover sample.box cover = true := hit
        have bound : (4 : Rational) ≤ meshPayment + 4 := by
          have add := Arithmetic.add_le_add_direct meshNonnegative (show (4 : Rational) ≤ 4 from le_rfl)
          exact (show (0 : Rational) + 4 = 4 by ring1).symm.trans_le add
        have weighted := Arithmetic.mul_le_mul_of_nonneg_left_direct bound weight
        rw [ite_eq_left yes]
        change sample.weight * 4 ≤ sample.weight * meshPayment + sample.weight * 4
        exact weighted.trans_eq (by ring1)
  have filtered : ∀ values : List (Mesh.Sample (signedReading quarter)),
      (values.map (fun sample => if selected sample then sample.weight * 4 else 0)).sum =
        ((values.filter selected).map (fun sample => sample.weight * 4)).sum := by
    intro values
    induction values with
    | nil => rfl
    | cons head tail ih =>
        cases hit : selected head with
        | false =>
            rw [Purelib.Data.List.Filter.filter_cons_of_neg (by rw [hit]; intro impossible; nomatch impossible)]
            change (if selected head then head.weight * 4 else 0) +
              (tail.map (fun sample => if selected sample then sample.weight * 4 else 0)).sum = _
            rw [hit, ih]
            change (0 : Rational) + _ = _
            ring1
        | true =>
            rw [Purelib.Data.List.Filter.filter_cons_of_pos hit]
            change (if selected head then head.weight * 4 else 0) +
              (tail.map (fun sample => if selected sample then sample.weight * 4 else 0)).sum =
              head.weight * 4 + ((tail.filter selected).map (fun sample => sample.weight * 4)).sum
            rw [hit, ih]
            rfl
  have bound := sum_le
    (fun sample => sample.weight * (if Mesh.meetsCover sample.box cover = true then 4 else 2000 * margin))
    (fun sample => sample.weight * meshPayment + (if selected sample then sample.weight * 4 else 0))
    observation.samples (fun sample _ => pointwise sample)
  rw [sum_add, sum_mul_right, filtered, sum_mul_right, mesh_sample_weights_sum observation] at bound
  change _ ≤ 1 * (2000 * margin) +
    (((observation.boundarySamples cover).map Mesh.Sample.weight).sum * 4) at bound
  exact bound.trans_eq (by ring1)

/-- The area of a target occurrence is the original physical square area. -/
private theorem meshTargetBox_area {n : Nat} (grid : Grid.BoundaryGrid n)
    (x y : Fin (Grid.coordinatePartition n).intervals.length) :
    Box.Content.boxContent (boxAt grid.productPartition x y) = Grid.area n := by
  have readX := Purelib.Data.List.getElem?_eq_getElem (Grid.coordinatePartition n).intervals x.val x.isLt
  have readY := Purelib.Data.List.getElem?_eq_getElem (Grid.coordinatePartition n).intervals y.val y.isLt
  have xeq := Option.some.inj (readX.symm.trans (Grid.coordinatePartition_read grid.positive
    (meshGridCoordinate grid x)))
  have yeq := Option.some.inj (readY.symm.trans (Grid.coordinatePartition_read grid.positive
    (meshGridCoordinate grid y)))
  change (Grid.coordinatePartition n).intervals.get x = _ at xeq
  change (Grid.coordinatePartition n).intervals.get y = _ at yeq
  change (((Grid.coordinatePartition n).intervals.get x).finish -
      ((Grid.coordinatePartition n).intervals.get x).start) *
        (((Grid.coordinatePartition n).intervals.get y).finish -
          ((Grid.coordinatePartition n).intervals.get y).start) = Grid.area n
  rw [xeq, yeq]
  exact Grid.area_eq_widths (meshGridCoordinate grid x, meshGridCoordinate grid y)

/-- Distribute a common square area over the ordered physical square word. -/
private theorem mesh_coordinateSum_area {α : Type} (indices : List α) (value : α → Rational) (area : Rational) :
    coordinateSum (indices.map (fun i => value i * area)) = coordinateSum (indices.map value) * area := by
  induction indices with
  | nil => change (0 : Rational) = 0 * area; ring1
  | cons head tail ih =>
      change value head * area + coordinateSum (tail.map (fun i => value i * area)) =
        (value head + coordinateSum (tail.map value)) * area
      rw [ih]
      ring1

/-- The indexed overlaps regroup the exact physical square payments and their original areas. -/
theorem mesh_gridPayment_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * tagged.reading.childPayment (meshGridIndex tagged observation index))).sum =
      coordinateSum ((Grid.squares (2 ^ depth)).map tagged.reading.childPayment) * Grid.area (2 ^ depth) := by
  let grid := tagged.reading.grid
  let value := fun x y => tagged.reading.childPayment (meshGridCoordinate grid x, meshGridCoordinate grid y)
  have conserved := indices_weighted_target observation grid.productPartition value
  have original : ((indices observation grid.productPartition).map (fun index =>
      content index * tagged.reading.childPayment (meshGridIndex tagged observation index))).sum =
      ((indices observation grid.productPartition).map (fun index =>
        value index.2.1 index.2.2 * content index)).sum := by
    apply congrArg List.sum
    apply Purelib.Data.List.Map.map_congr_left
    intro index _
    change content index * value index.2.1 index.2.2 = value index.2.1 index.2.2 * content index
    ring1
  rw [original, conserved]
  have area : sumFin (fun x => sumFin (fun y => value x y * Box.Content.boxContent
      (boxAt grid.productPartition x y))) =
      sumFin (fun x => sumFin (fun y => value x y * Grid.area (2 ^ depth))) := by
    apply sumFin_congr
    intro x
    apply sumFin_congr
    intro y
    exact congrArg (value x y * ·) (meshTargetBox_area grid x y)
  change sumFin (fun x : Fin (Grid.coordinatePartition (2 ^ depth)).intervals.length =>
    sumFin (fun y : Fin (Grid.coordinatePartition (2 ^ depth)).intervals.length =>
      value x y * Box.Content.boxContent (boxAt grid.productPartition x y))) = _
  rw [area]
  have size := Grid.coordinatePartition_length grid.positive
  have reindex : sumFin (fun x => sumFin (fun y => value x y * Grid.area (2 ^ depth))) =
      sumFin (fun x : Fin (2 ^ depth) => sumFin (fun y : Fin (2 ^ depth) =>
        tagged.reading.childPayment (x, y) * Grid.area (2 ^ depth))) := by
    apply sumFin_congr_size size
    intro x x' xeq
    apply sumFin_congr_size size
    intro y y' yeq
    have ix : meshGridCoordinate grid x = x' := Fin.ext xeq
    have iy : meshGridCoordinate grid y = y' := Fin.ext yeq
    change tagged.reading.childPayment (meshGridCoordinate grid x, meshGridCoordinate grid y) * _ = _
    rw [ix, iy]
  rw [reindex]
  have fold := Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_flatten_ofFn
    (fun x : Fin (2 ^ depth) => List.ofFn (fun y : Fin (2 ^ depth) => (x, y)))
    (fun index => tagged.reading.childPayment index * Grid.area (2 ^ depth))
  have inner := fun x : Fin (2 ^ depth) =>
    Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_ofFn
      (fun y : Fin (2 ^ depth) => (x, y))
      (fun index => tagged.reading.childPayment index * Grid.area (2 ^ depth))
  have sums := fold.trans (sumFin_congr inner)
  change coordinateSum ((Grid.squares (2 ^ depth)).map
    (fun index => tagged.reading.childPayment index * Grid.area (2 ^ depth))) = _ at sums
  rw [← sums, mesh_coordinateSum_area]

/-- The physical-square payment uses its original mesh and cached circle area. -/
theorem mesh_gridPayment_sum_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (fun index =>
      content index * tagged.reading.childPayment (meshGridIndex tagged observation index))).sum ≤
      2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea := by
  rw [mesh_gridPayment_sum]
  exact tagged.reading.childPayment_area_le

/-- The complete indexed payment is bounded by the original leaf and grid charges. -/
theorem meshOverlapPayment_sum_le {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) :
    ((indices observation tagged.reading.grid.productPartition).map
      (meshOverlapPayment tagged observation cover margin)).sum ≤
      (2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum) +
        (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea) := by
  let occurrences := indices observation tagged.reading.grid.productPartition
  let parent := fun index : Index observation tagged.reading.grid.productPartition =>
    content index * meshSamplePayment observation cover margin index.1
  let child := fun index : Index observation tagged.reading.grid.productPartition =>
    content index * tagged.reading.childPayment (meshGridIndex tagged observation index)
  have split : (occurrences.map (meshOverlapPayment tagged observation cover margin)).sum =
      (occurrences.map parent).sum + (occurrences.map child).sum := by
    calc
      _ = (occurrences.map (fun index => parent index + child index)).sum := by
        apply sum_congr
        intro index _
        unfold meshOverlapPayment
        change content index * (_ + _) = content index * _ + content index * _
        ring1
      _ = _ := sum_add parent child occurrences
  rw [split]
  exact Arithmetic.add_le_add_direct (mesh_parentPayment_sum_le tagged observation cover margin nonnegative)
    (mesh_gridPayment_sum_le tagged observation)

/-- The original cut-tree observation and independent physical-grid reading have a finite comparison.

Each nonseparated original overlap uses its actual common point. The supplied
selection witnesses charge both directions of leaf-tag sector disagreement to
the same retained leaf; the independent square uses its original circle cache.
The bound retains the ordered selected sample weights and both mesh allowances.
-/
theorem meshObservation_physicalGrid_bound {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter))
    (cover : List Box) (margin : Rational) (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2))
    (forward : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      ¬ Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true)
    (reverse : ∀ index : Index observation tagged.reading.grid.productPartition,
      ¬ (GridOverlap.sample index).box.Separated (targetBox index) →
      let point := Box.overlapPoint (GridOverlap.sample index).box (targetBox index)
      ¬ Contains quarter (Quadrant.rotate quarter
        (⟨(GridOverlap.sample index).tag.point.re, (GridOverlap.sample index).tag.point.im⟩ : Point Rational)) →
      Contains quarter (Quadrant.rotate quarter (⟨point.re, point.im⟩ : Point Rational)) →
      Mesh.meetsCover (GridOverlap.sample index).box cover = true) :
    let bound := (2000 * margin + 4 * ((observation.boundarySamples cover).map Mesh.Sample.weight).sum) +
      (2000 * (1 / ((2 ^ depth : Nat) : Rational)) + 4 * tagged.reading.grid.circleArea);
    -bound ≤ observation.total - tagged.value ∧ observation.total - tagged.value ≤ bound := by
  let occurrences := indices observation tagged.reading.grid.productPartition
  have paid : ∀ values : List (Index observation tagged.reading.grid.productPartition),
      -((values.map (meshOverlapPayment tagged observation cover margin)).sum) ≤
          (values.map (meshOverlapDifference tagged observation)).sum ∧
        (values.map (meshOverlapDifference tagged observation)).sum ≤
          (values.map (meshOverlapPayment tagged observation cover margin)).sum := by
    intro values
    induction values with
    | nil =>
        change -(0 : Rational) ≤ 0 ∧ 0 ≤ 0
        have zero : -(0 : Rational) = 0 := by ring1
        rw [zero]
        exact ⟨le_rfl, le_rfl⟩
    | cons head tail ih =>
        have point := mesh_overlap_difference_paid tagged observation cover nonnegative fine head
          (forward head) (reverse head)
        change -(meshOverlapPayment tagged observation cover margin head +
            (tail.map (meshOverlapPayment tagged observation cover margin)).sum) ≤
            meshOverlapDifference tagged observation head + (tail.map (meshOverlapDifference tagged observation)).sum ∧
          meshOverlapDifference tagged observation head + (tail.map (meshOverlapDifference tagged observation)).sum ≤
            meshOverlapPayment tagged observation cover margin head +
              (tail.map (meshOverlapPayment tagged observation cover margin)).sum
        constructor
        · have negSum : -(meshOverlapPayment tagged observation cover margin head +
              (tail.map (meshOverlapPayment tagged observation cover margin)).sum) =
              -meshOverlapPayment tagged observation cover margin head -
                (tail.map (meshOverlapPayment tagged observation cover margin)).sum := by ring1
          rw [negSum]
          exact Arithmetic.add_le_add_direct point.1 ih.1
        · exact Arithmetic.add_le_add_direct point.2 ih.2
  have actual := paid occurrences
  rw [meshOverlapDifference_sum] at actual
  have payment := meshOverlapPayment_sum_le tagged observation cover margin nonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct payment).trans actual.1, actual.2.trans payment⟩

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
