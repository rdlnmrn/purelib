module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Dyadic.Power
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-!
# Quantitative sufficient widths for original tetrahedral sections

A common quadratic charge pays both original face interpolation and
the anisotropic directional variation. The ordinary checker resolves
at that width if the actual grid vertices have the supplied clearance.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin.Rational (le_maximum maximum maximum_le maximum_nonnegative)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (VertexReadings inspectReadings_resolved_of_margin)

variable {equation : Sparse Rational 3} {box : Box}

/-- Read the largest actual endpoint magnitude of the original box. -/
private def radius (box : Box) : Rational :=
  maximum (fun axis => (box.axis axis).magnitude)

/-- Read the largest actual coordinate width of the original box. -/
private def diameter (box : Box) : Rational :=
  maximum (fun axis => (box.axis axis).width)

/-- The three original secant width coefficients give one quadratic allowance coefficient. -/
private def coefficient (equation : Sparse Rational 3) (radius : Rational) : Rational :=
  let read := equation.secantWidthCoefficient radius
  read 0 + read 1 + read 2

/-- The summed secant coefficient is nonnegative and increases with radius. -/
private theorem coefficient_order (equation : Sparse Rational 3) {small large : Rational}
    (nonnegative : 0 ≤ small) (ordered : small ≤ large) :
    0 ≤ coefficient equation small ∧ coefficient equation small ≤ coefficient equation large := by
  have pay (axis : Fin 3) := equation.secantWidthCoefficient_order axis nonnegative ordered
  have positive := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (pay 0).1 (pay 1).1) (pay 2).1
  rw [show (0 : Rational) + 0 + 0 = 0 by decide +kernel] at positive
  exact ⟨positive, Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (pay 0).2 (pay 1).2) (pay 2).2⟩

/-- The common charge at a maximum coordinate width within the stated original box. -/
public def widthCharge (equation : Sparse Rational 3) (box : Box) (width : Rational) : Rational :=
  coefficient equation (radius box) * width ^ 2

/-- The common quadratic width charge is nonnegative. -/
public theorem widthCharge_nonnegative (equation : Sparse Rational 3) (box : Box) (width : Rational) :
    0 ≤ widthCharge equation box width :=
  Arithmetic.mul_nonneg_direct
    (coefficient_order equation (maximum_nonnegative _) (Basic.le_refl (radius box))).1
    (Arithmetic.sq_nonneg_direct width)

/-- A refined box stays within the original radius. -/
private theorem magnitude_le_radius {inner outer : Box} (refines : inner.Refines outer) (axis : Fin 3) :
    (inner.axis axis).magnitude ≤ radius outer := by
  apply (Basic.max_le ?_ ?_).trans (le_maximum _ axis)
  · exact (Arithmetic.neg_le_neg_direct (refines axis).1).trans (Basic.le_max_left _ _)
  · exact (refines axis).2.trans (Basic.le_max_right _ _)

/-- Enclosing the original labeled vertices gives a box refining the original cell. -/
private theorem faceBox_refines (cell : Box) (index : Fin 6) {labels : Fin 4 → Bool} (side : Bool)
    (seed : {vertex : Fin 4 // labels vertex = side}) : (faceBox cell index side seed).Refines cell := by
  intro axis
  let values := cell.tetrahedronCoordinate index axis
  obtain ⟨first, _, lower⟩ := Barycentric.faceBounds_lower_attained values labels side seed.val seed.property
  obtain ⟨last, _, upper⟩ := Barycentric.faceBounds_upper_attained values labels side seed.val seed.property
  rw [faceBox_axis]
  exact ⟨(cell.tetrahedronCoordinate_contains index axis first).1.trans_eq lower.symm,
    upper.trans_le (cell.tetrahedronCoordinate_contains index axis last).2⟩

/-- The original quadratic face allowance is paid by the common width and enclosing radius. -/
public theorem interpolationAllowance_le {geometry : Box} {width : Rational}
    (refines : geometry.Refines box) (nonnegative : 0 ≤ width)
    (widths : ∀ axis, (geometry.axis axis).width ≤ width) :
    FaceValueRange.remainderBound equation geometry ≤ widthCharge equation box width := by
  have radiusOrder : radius geometry ≤ radius box := by
    unfold radius
    exact maximum_le _ (maximum_nonnegative _) (magnitude_le_radius refines)
  have radiusPositive : 0 ≤ radius geometry := maximum_nonnegative _
  have retained := coefficient_order equation radiusPositive radiusOrder
  have diameterOrder : diameter geometry ≤ width := maximum_le _ nonnegative widths
  have diameterNonnegative : 0 ≤ diameter geometry := maximum_nonnegative _
  have widthOrder := Arithmetic.pow_le_pow_direct diameterNonnegative diameterOrder 2
  have charge := Arithmetic.mul_le_mul_direct retained.2 widthOrder
    (Arithmetic.pow_nonneg_direct diameterNonnegative 2) (retained.1.trans retained.2)
  have costPositive := Arithmetic.mul_nonneg_direct (retained.1.trans retained.2)
    (Arithmetic.pow_nonneg_direct nonnegative 2)
  rw [FaceValueRange.remainderBound_eq]
  exact Basic.max_le costPositive charge

/-- The original anisotropic secant variation is paid by the same common quadratic width bound. -/
private theorem variationAllowance_le {cell : Box} {width : Rational}
    (secants : SecantRanges equation cell) (refines : cell.Refines box) (nonnegative : 0 ≤ width)
    (widths : ∀ axis, (cell.axis axis).width ≤ width) :
    secants.allowance ≤ coefficient equation (radius box) * width ^ 2 := by
  let read := equation.secantWidthCoefficient (radius box)
  have pay (axis : Fin 3) :
      (cell.axis axis).width * (secants axis).range.width ≤ width * (read axis * width) := by
    have bound : (secants axis).range.width ≤ read axis * width := by
      rw [(secants axis).range_eq]
      exact equation.encloseSecant_width_le cell.axis axis (magnitude_le_radius refines) widths
    exact Arithmetic.mul_le_mul_direct (widths axis) bound (secants axis).range.width_nonneg nonnegative
  let allowance := (cell.axis 0).width * (secants 0).range.width +
    (cell.axis 1).width * (secants 1).range.width + (cell.axis 2).width * (secants 2).range.width
  have sum :
      allowance ≤ width * (read 0 * width) + width * (read 1 * width) + width * (read 2 * width) :=
    Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (pay 0) (pay 1)) (pay 2)
  rw [SecantRanges.allowance_eq]
  change allowance ≤ coefficient equation (radius box) * width ^ 2
  exact sum.trans_eq (by
    change _ = (read 0 + read 1 + read 2) * width ^ 2
    ring1)

/-- At a bounded width, every original tetrahedron resolves if its supplied vertex cache meets the margin.

The bound covers any original partition with the stated widths, including
one obtained by anisotropic refinement. The hypothesis concerns exact
original vertex values, so it is strictly stronger than avoiding zeros.
-/
public theorem inspectWith_resolved_of_width (equation : Sparse Rational 3) (box : Box)
    (partition : box.Partition) (readings : (leaf : Fin partition.leaves.length) → (index : Fin 6) →
      VertexReadings equation (partition.leaves.get leaf) index)
    (fallback : Option (FaceValueRange.Fallback equation)) {width margin : Rational}
    (nonnegative : 0 ≤ width) (positive : 0 < margin)
    (widths : ∀ leaf : Fin partition.leaves.length, ∀ axis,
      ((partition.leaves.get leaf).axis axis).width ≤ width)
    (paid : widthCharge equation box width < margin)
    (observed : ∀ leaf index vertex, margin ≤ Fraction.abs ((readings leaf index).value vertex)) :
    ∀ leaf, (inspectWith equation partition readings fallback).LeafResolved leaf := by
  intro leaf index
  rw [inspectWith_get equation partition readings leaf index fallback]
  let cell := partition.leaves.get leaf
  have cellRefines : cell.Refines box := partition.leaf_refines (List.get_mem partition.leaves leaf)
  apply inspectReadings_resolved_of_margin (readings leaf index) fallback positive (observed leaf index)
  · intro side seed
    have faceRefines := faceBox_refines cell index side seed
    have faceWidths (axis : Fin 3) : ((faceBox cell index side seed).axis axis).width ≤ width :=
      (Arithmetic.sub_le_sub_direct (faceRefines axis).2 (faceRefines axis).1).trans (widths leaf axis)
    exact (interpolationAllowance_le (equation := equation) (faceRefines.trans cellRefines)
      nonnegative faceWidths).trans_lt paid
  · intro secants
    exact (variationAllowance_le secants cellRefines nonnegative (widths leaf)).trans_lt paid

/-- Choose complete dyadic rounds which make both original interpolation and directional variation small.

The depth depends only on the original equation, enclosing box and supplied
positive vertex margin to be checked on the resulting finite grid.
-/
public def sufficientDepth (equation : Sparse Rational 3) (box : Box) (margin : Rational) : Nat :=
  Depth.geometricDepth (widthCharge equation box (diameter box)) (margin / 2)

/-- The common width after the chosen rounds pays less than the supplied grid margin. -/
private theorem depth_paid {margin : Rational} (positive : 0 < margin) :
    coefficient equation (radius box) * ((1 / 2 : Rational) ^ sufficientDepth equation box margin * diameter box) ^ 2 <
      margin := by
  let depth := sufficientDepth equation box margin
  let initial := coefficient equation (radius box) * diameter box ^ 2
  have radiusNonnegative : 0 ≤ radius box := maximum_nonnegative _
  have coeff := (coefficient_order equation radiusNonnegative (le_rfl : radius box ≤ radius box)).1
  have initialNonnegative : 0 ≤ initial := Arithmetic.mul_nonneg_direct coeff
    (Arithmetic.pow_nonneg_direct (maximum_nonnegative _) 2)
  have epsilonPositive : 0 < margin / 2 := Field.div_pos_direct positive (by decide +kernel)
  have paid : (2 / 3 : Rational) ^ depth * initial ≤ margin / 2 :=
    Depth.geometricDepth_sufficient initialNonnegative epsilonPositive
  let rate := (1 / 2 : Rational) ^ depth
  have rateNonnegative : 0 ≤ rate := Arithmetic.pow_nonneg_direct (by decide +kernel) depth
  have rateLe : rate ≤ (2 / 3 : Rational) ^ depth :=
    Arithmetic.pow_le_pow_direct (by decide +kernel) (by decide +kernel) depth
  have rateOne : rate ≤ 1 := (Arithmetic.pow_le_pow_direct
    (by decide +kernel : (0 : Rational) ≤ 1 / 2) (by decide +kernel : (1 / 2 : Rational) ≤ 1) depth).trans_eq
      (one_pow _)
  have contraction : rate * rate ≤ (2 / 3 : Rational) ^ depth :=
    (Arithmetic.mul_le_mul_direct rateLe rateOne rateNonnegative
      (Arithmetic.pow_nonneg_direct (by decide +kernel) depth)).trans_eq (mul_one _)
  have halfStrict : margin / 2 < margin := by
    apply (Field.div_lt_iff_pos (by decide +kernel : (0 : Rational) < 2)).mpr
    have gain := Arithmetic.add_lt_add_left_direct positive margin
    rw [add_zero] at gain
    exact gain.trans_eq (by ring1)
  change coefficient equation (radius box) * (rate * diameter box) ^ 2 < margin
  rw [show coefficient equation (radius box) * (rate * diameter box) ^ 2 = (rate * rate) * initial by
    dsimp only [initial]
    ring1]
  exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct contraction initialNonnegative).trans paid).trans_lt halfStrict

/-- Read a paid width for the original box and transport later dyadic coordinate bounds to it.

The coefficient charge is strictly below the given positive margin.
Each independently constructed child with the corresponding dyadic
width bounds fits this same retained common width.
-/
public def sufficientWidth (equation : Sparse Rational 3) (box : Box) {margin : Rational}
    (positive : 0 < margin) : {width : Rational // 0 ≤ width ∧ widthCharge equation box width < margin ∧
      ∀ (geometry : Box) {rounds : Nat}, sufficientDepth equation box margin ≤ rounds →
        (∀ axis, (geometry.axis axis).width ≤ (1 / 2 : Rational) ^ rounds * (box.axis axis).width) →
        ∀ axis, (geometry.axis axis).width ≤ width} := by
  let depth := sufficientDepth equation box margin
  let width := (1 / 2 : Rational) ^ depth * diameter box
  have scaleNonnegative : 0 ≤ (1 / 2 : Rational) ^ depth :=
    Arithmetic.pow_nonneg_direct (by decide +kernel) depth
  refine ⟨width, Arithmetic.mul_nonneg_direct scaleNonnegative (maximum_nonnegative _),
    depth_paid positive, ?_⟩
  intro geometry rounds enough axisWidths axis
  exact (axisWidths axis).trans (Arithmetic.mul_le_mul_direct (Dyadic.Power.halfPow_antitone enough)
    (le_maximum _ axis) (box.axis axis).width_nonneg scaleNonnegative)

/-- Coordinate widths at a sufficient dyadic scale pay the actual cached tetrahedron checks.

The leaf bank may be transported or otherwise constructed separately.
Its original vertex readings and the exact absolute-value margin must
belong to that same bank.
-/
public theorem inspectWith_resolved_of_round_widths (equation : Sparse Rational 3) (box : Box)
    (partition : box.Partition) (readings : (leaf : Fin partition.leaves.length) → (index : Fin 6) →
      VertexReadings equation (partition.leaves.get leaf) index)
    (fallback : Option (FaceValueRange.Fallback equation)) {depth : Nat} {margin : Rational}
    (positive : 0 < margin) (enough : sufficientDepth equation box margin ≤ depth)
    (widths : ∀ leaf : Fin partition.leaves.length, ∀ axis,
      ((partition.leaves.get leaf).axis axis).width ≤ (1 / 2 : Rational) ^ depth * (box.axis axis).width)
    (observed : ∀ leaf index vertex, margin ≤ Fraction.abs ((readings leaf index).value vertex)) :
    ∀ leaf, (inspectWith equation partition readings fallback).LeafResolved leaf := by
  let width := sufficientWidth equation box positive
  exact inspectWith_resolved_of_width equation box partition readings fallback width.property.1 positive
    (fun leaf => width.property.2.2 (partition.leaves.get leaf) enough (widths leaf)) width.property.2.1 observed

/-- A positive observed grid margin at the computed dyadic depth gives an actual resolved section volume. -/
public theorem inspect_resolved_at_depth (equation : Sparse Rational 3) (box : Box) {margin : Rational}
    (positive : 0 < margin) (fallback : Option (FaceValueRange.Fallback equation))
    (observed :
      let partition := Box.Partition.bisect (Box.Partition.roundSchedule (sufficientDepth equation box margin)) box
      ∀ (leaf : Fin partition.leaves.length) (index : Fin 6) (vertex : Fin 4),
        margin ≤ Fraction.abs (spatialEval equation ((partition.leaves.get leaf).tetrahedronVertices index vertex))) :
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule (sufficientDepth equation box margin)) box
    ∀ leaf, (inspect equation partition fallback).LeafResolved leaf := by
  let depth := sufficientDepth equation box margin
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule depth) box
  let readings leaf index := VertexReadings.ofEquation equation (partition.leaves.get leaf) index
  have retained (leaf index vertex) : margin ≤ Fraction.abs ((readings leaf index).value vertex) := by
    rw [(readings leaf index).value_eq]
    exact observed leaf index vertex
  change ∀ leaf, (inspect equation partition fallback).LeafResolved leaf
  rw [inspect_eq_inspectWith]
  apply inspectWith_resolved_of_round_widths equation box partition readings fallback positive
    (le_rfl : sufficientDepth equation box margin ≤ depth) _ retained
  intro leaf axis
  exact (Box.Partition.round_leaf_width depth box _ axis (List.get_mem partition.leaves leaf)).le

/-- An exact zero at a grid vertex obstructs the ordinary checker on that original leaf. -/
public theorem inspectWith_unresolved_of_gridZero {partition : box.Partition}
    (readings : (leaf : Fin partition.leaves.length) → (index : Fin 6) →
      VertexReadings equation (partition.leaves.get leaf) index)
    (fallback : Option (FaceValueRange.Fallback equation)) (leaf : Fin partition.leaves.length)
    (index : Fin 6) (vertex : Fin 4) (zero : (readings leaf index).value vertex = 0) :
    ¬ (inspectWith equation partition readings fallback).LeafResolved leaf := by
  intro ready
  have resolution := ready index
  rw [inspectWith_get equation partition readings leaf index fallback] at resolution
  have nonzero := (TetrahedronInspection.inspectReadings (readings leaf index) fallback).nonzero resolution vertex
  rw [TetrahedronInspection.inspectReadings_readings (readings leaf index) fallback] at nonzero
  exact nonzero zero

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
