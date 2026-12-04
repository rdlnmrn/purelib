module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
-- Both scalar period expressions use the original auxiliary tagged fold.
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Slope
-- The triangle reading is the three directed endpoint readings on each auxiliary tag.
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Tactic.Ring

/-! # Original graph triangle curvature and slope-chord period comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection

open Purelib.Data.List.Rat
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_of_nonnegative)
open Purelib.Geometry.Plane (Point)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)

/-- A directed endpoint reading keeps all original auxiliary tags and their full-turn divisor. -/
@[expose] public def chordPeriod (grid : Quadrature) (first last : Point Rational) : Rational :=
  ClockCell.taggedReading grid.cells (fun time => chordSlice time first last) / grid.fullTurnDenominator

/-- Read the original auxiliary tags and full-turn divisor of a directed slope chord. -/
public theorem chordPeriod_read (grid : Quadrature) (first last : Point Rational) :
    chordPeriod grid first last =
      ClockCell.taggedReading grid.cells (fun time => chordSlice time first last) / grid.fullTurnDenominator := (rfl)

/-- The unchanged three boundary tags are summed in their directed order. -/
@[expose] public def triangleBoundaryPeriod (grid : Quadrature) (anchor first last : Point Rational) :
    Rational :=
  chordPeriod grid anchor first + chordPeriod grid first last + chordPeriod grid last anchor

/-- Integrating a sum retains every original auxiliary cell and tag. -/
private theorem tagged_add (cells : List ClockCell) (left right : Rational → Rational) :
    ClockCell.taggedReading cells (fun time => left time + right time) =
      ClockCell.taggedReading cells left + ClockCell.taggedReading cells right := by
  calc
    _ = ClockCell.taggedReading cells (fun time => (1 : Rational) * left time + right time) :=
      ClockCell.taggedReading_congr _ (fun _ _ => by ring1)
    _ = _ := by rw [ClockCell.taggedReading_linear, Fraction.Field.one_mul]

/-- Integrating a scalar multiple retains every original auxiliary cell and tag. -/
private theorem tagged_mul (cells : List ClockCell) (factor : Rational) (read : Rational → Rational) :
    ClockCell.taggedReading cells (fun time => factor * read time) = factor * ClockCell.taggedReading cells read := by
  unfold ClockCell.taggedReading
  calc
    _ = (cells.map fun cell => (cell.signedLength * read cell.start) * factor).sum :=
      Linear.sum_congr _ _ _ (fun _ _ => by ring1)
    _ = _ := (Linear.sum_mul_right _ _ _).trans (Fraction.Field.mul_comm _ _)

/-- Reversing a shared chord negates its full exact rational period reading. -/
public theorem chordPeriod_reverse (grid : Quadrature) (first last : Point Rational) :
    chordPeriod grid last first = -chordPeriod grid first last := by
  unfold chordPeriod
  have tags := ClockCell.taggedReading_congr grid.cells
    (first := fun time => chordSlice time last first)
    (last := fun time => (-1) * chordSlice time first last) (fun cell _ => by
      rw [chordSlice_reverse cell.start first last]
      ring1)
  rw [tags, tagged_mul]
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The exact sum of full chord periods is the same as reading their sum per original auxiliary tag. -/
private theorem triangleBoundaryPeriod_eq (grid : Quadrature) (anchor first last : Point Rational) :
    triangleBoundaryPeriod grid anchor first last =
      ClockCell.taggedReading grid.cells (fun time => triangleBoundarySlice time anchor first last) /
        grid.fullTurnDenominator := by
  unfold triangleBoundaryPeriod triangleBoundarySlice chordPeriod
  rw [tagged_add, tagged_add]
  simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

variable {equation : Sparse Rational 3} {space : Space.Box} {normal : Fin 3}
  {derivatives : DerivativeRanges equation space}

/-- Read the two original slopes from the ambient gradient at each actual retained tag. -/
@[expose] public def slopeTag (derivatives : DerivativeRanges equation space) (normal : Fin 3)
    (tag : Fin 3 → Rational) : Point Rational :=
  slope (PolynomialJet.gradient derivatives normal tag)

/-- Compare the literal signed area of the slope chords against the original source jet prediction. -/
@[expose] public def triangleAreaDefect (patch : Patch equation space normal)
    (jet : PolynomialJet derivatives)
    (anchor first last : Fin 3 → Rational) : Rational :=
  let gradient := PolynomialJet.gradient derivatives normal anchor
  let ambient := jet.hessian normal anchor
  let read := slopeTag derivatives normal
  let area := signedTriangleArea (patch.project anchor) (patch.project first) (patch.project last)
  Fraction.abs (signedTriangleArea (read anchor) (read first) (read last) -
    (hessian gradient.s ambient (read anchor)).determinant * area)

/-- The boundary comparison pays slope coefficient retagging, signed area retagging and the auxiliary primitive.

The first fee uses the observed coefficient residuals at the original
three slope endpoints.
The measured area defect compares exactly the same tags in the source
and the slope plane. The last fee retains the original graph jet and
its auxiliary grid. All three terms use signed source area or absolute
error as appropriate, including for collapsed triangles.
-/
public def triangleGreenAllowance (patch : Patch equation space normal) (jet : PolynomialJet derivatives)
    (grid : Quadrature) (anchor first last : Fin 3 → Rational) : Rational :=
  let gradient := PolynomialJet.gradient derivatives normal anchor
  let ambient := jet.hessian normal anchor
  let read := slopeTag derivatives normal
  let area := signedTriangleArea (patch.project anchor) (patch.project first) (patch.project last)
  let spatial := ClockCell.taggedReading grid.cells
    (fun time => triangleSpatialAllowance time (read anchor) (read first) (read last))
  let magnitude := ClockCell.taggedReading grid.cells (fun time => Fraction.abs (sliceCurl (read anchor) time))
  (spatial + magnitude * triangleAreaDefect patch jet anchor first last) / grid.fullTurnDenominator +
    Fraction.abs area * periodExteriorAllowance gradient ambient grid

/-- Lift a pointwise auxiliary comparison to the original finite positive weights. -/
private theorem tagged_sub_le (grid : Quadrature) (left right error : Rational → Rational)
    (paid : ∀ time, Fraction.abs (left time - right time) ≤ error time) :
    Fraction.abs (ClockCell.taggedReading grid.cells left - ClockCell.taggedReading grid.cells right) ≤
      ClockCell.taggedReading grid.cells error := by
  unfold ClockCell.taggedReading
  apply sum_sub_le
  intro cell member
  have nonnegative : 0 ≤ cell.signedLength := Arithmetic.sub_nonneg_direct (grid.ordered cell member)
  rw [show cell.signedLength * left cell.start - cell.signedLength * right cell.start =
    cell.signedLength * (left cell.start - right cell.start) by ring1,
    abs_mul_direct, abs_of_nonnegative nonnegative]
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct (paid _) nonnegative

/-- The original slope chord loop and original tagged Gaussian area sum to an explicitly bounded residual.

The three retained ambient points project through the same implicit
patch and supply the same ambient gradients to all boundary terms.
The theorem does not require slope injectivity, a polynomial height,
or taking a square root. Its conclusion compares the polygon of sampled
slope values. Original curved arcs additionally require transport
bounds.
-/
public theorem triangleBoundaryPeriod_add_fullTurn_le (patch : Patch equation space normal)
    (jet : PolynomialJet derivatives) (grid : Quadrature) (anchor first last : Fin 3 → Rational)
    (regular : (PolynomialJet.gradient derivatives normal anchor).s ≠ 0) :
    let read := slopeTag derivatives normal
    let area := signedTriangleArea (patch.project anchor) (patch.project first) (patch.project last)
    Fraction.abs (triangleBoundaryPeriod grid (read anchor) (read first) (read last) +
      area * jet.fullTurnValue normal grid anchor) ≤
      triangleGreenAllowance patch jet grid anchor first last := by
  let gradient := PolynomialJet.gradient derivatives normal anchor
  let ambient := jet.hessian normal anchor
  let read := slopeTag derivatives normal
  let area := signedTriangleArea (patch.project anchor) (patch.project first) (patch.project last)
  let signed := (hessian gradient.s ambient (read anchor)).determinant
  let spatial time := triangleSpatialAllowance time (read anchor) (read first) (read last)
  let curl time := sliceCurl (read anchor) time
  let defect := triangleAreaDefect patch jet anchor first last
  let boundary time := triangleBoundarySlice time (read anchor) (read first) (read last)
  let exterior time := area * pulledExterior gradient ambient time
  let fee time := spatial time + Fraction.abs (curl time) * defect
  have localPaid (time : Rational) : Fraction.abs (boundary time - exterior time) ≤ fee time := by
    have triangle := triangleBoundarySlice_sub_exterior_le time (read anchor) (read first) (read last)
    let slopeArea := signedTriangleArea (read anchor) (read first) (read last)
    rw [show boundary time - exterior time =
      (boundary time - curl time * slopeArea) + curl time * (slopeArea - signed * area) by
        have same : exterior time = area * (curl time * signed) := rfl
        rw [same]
        ring1]
    have second : Fraction.abs (curl time * (slopeArea - signed * area)) = Fraction.abs (curl time) * defect :=
      abs_mul_direct _ _
    exact (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct triangle second.le)
  let divisor := grid.fullTurnDenominator
  have divisorPositive : 0 < divisor :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have inverseNonnegative := (Field.inv_pos_direct divisorPositive).le
  have periodPaid : Fraction.abs (triangleBoundaryPeriod grid (read anchor) (read first) (read last) -
      area * periodExterior gradient ambient grid) ≤ ClockCell.taggedReading grid.cells fee / divisor := by
    rw [triangleBoundaryPeriod_eq]
    change Fraction.abs (ClockCell.taggedReading grid.cells boundary / divisor -
      area * periodExterior gradient ambient grid) ≤ _
    unfold periodExterior
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    rw [show ClockCell.taggedReading grid.cells boundary * divisor⁻¹ -
      area * (ClockCell.taggedReading grid.cells (pulledExterior gradient ambient) * divisor⁻¹) =
        (ClockCell.taggedReading grid.cells boundary - ClockCell.taggedReading grid.cells exterior) * divisor⁻¹ by
          rw [tagged_mul]
          ring1, abs_mul_direct, abs_of_nonnegative inverseNonnegative]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct (tagged_sub_le grid boundary exterior fee localPaid)
      inverseNonnegative
  have auxiliary := periodExterior_add_fullTurn_le jet normal grid anchor regular
  change Fraction.abs (triangleBoundaryPeriod grid (read anchor) (read first) (read last) +
    area * jet.fullTurnValue normal grid anchor) ≤ _
  rw [show triangleBoundaryPeriod grid (read anchor) (read first) (read last) +
    area * jet.fullTurnValue normal grid anchor =
      (triangleBoundaryPeriod grid (read anchor) (read first) (read last) -
        area * periodExterior gradient ambient grid) +
      area * (periodExterior gradient ambient grid + jet.fullTurnValue normal grid anchor) by ring1]
  have weightedAux : Fraction.abs (area * (periodExterior gradient ambient grid +
      jet.fullTurnValue normal grid anchor)) ≤ Fraction.abs area * periodExteriorAllowance gradient ambient grid := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct auxiliary (Arithmetic.abs_nonneg_direct area)
  apply ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct periodPaid weightedAux)).trans_eq
  unfold triangleGreenAllowance fee
  rw [tagged_add]
  rw [show ClockCell.taggedReading grid.cells (fun time => Fraction.abs (curl time) * defect) =
      ClockCell.taggedReading grid.cells (fun time => Fraction.abs (curl time)) * defect by
        calc
          _ = ClockCell.taggedReading grid.cells (fun time => defect * Fraction.abs (curl time)) :=
            ClockCell.taggedReading_congr _ (fun _ _ => by ring1)
          _ = _ := (tagged_mul _ _ _).trans (Fraction.Field.mul_comm _ _)]

end Purelib.Geometry.Surfaces.Implicit.Graph.FirstAxisConnection
