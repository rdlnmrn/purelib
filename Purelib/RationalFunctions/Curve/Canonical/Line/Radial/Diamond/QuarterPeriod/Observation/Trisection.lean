module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Observation
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Integration.Partition.Interval.Chain.Map
import Purelib.Integration.Partition.Interval.Reading.Clock
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Tactic.Ring

/-! # Trisect the quadrance-three quarter by rational clocks

Three increasing fractional-linear clocks carry the original unit span
to consecutive parts of the same original diamond segment. Each pulls the
weighted quarter kernel back to the very same rational integrand.
-/

namespace Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature

open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_sub_comm_direct abs_of_nonnegative)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The three fractional-linear parameter clocks, in their original traversal order. -/
private def matrices : Fin 3 → Matrix Rational :=
  Fin.cases ⟨1, 0, 1, 3⟩ (Fin.cases ⟨1, 1, 0, 4⟩ (Fin.cases ⟨1/2, 3/2, -1, 3⟩ Fin.elim0))

/-- The original numerator of a fractional-linear clock. -/
private def numerator (matrix : Matrix Rational) (time : Rational) : Rational := matrix.a * time + matrix.b

/-- The original denominator of a fractional-linear clock. -/
private def denominator (matrix : Matrix Rational) (time : Rational) : Rational := matrix.c * time + matrix.d

/-- A point on one of the three original parameter clocks. -/
private def clock (piece : Fin 3) (time : Rational) : Rational :=
  numerator (matrices piece) time / denominator (matrices piece) time

/-- The pointwise speed of the same original fractional-linear clock. -/
private def speed (piece : Fin 3) (time : Rational) : Rational :=
  (matrices piece).determinant / denominator (matrices piece) time ^ 2

/-- The actual three clock determinants are positive and bounded by four. -/
private theorem determinant_bounds (piece : Fin 3) :
    0 < (matrices piece).determinant ∧ (matrices piece).determinant ≤ 4 := by
  rcases Purelib.Data.Fin.Cases.three piece with rfl | rfl | rfl <;> decide +kernel

/-- Each original denominator stays above two throughout the original unit segment. -/
private theorem denominator_floor (piece : Fin 3) {time : Rational} (inside : span.Contains time) :
    2 ≤ denominator (matrices piece) time := by
  rcases Purelib.Data.Fin.Cases.three piece with rfl | rfl | rfl
  · have bound := Arithmetic.add_le_add_direct inside.1 (by decide +kernel : (3 : Rational) ≤ 3)
    exact (show (2 : Rational) ≤ 0 + 3 by decide +kernel).trans (bound.trans_eq (by
      change time + 3 = 1 * time + 3
      ring1))
  · have same : denominator (matrices 1) time = 4 := by
      change 0 * time + 4 = 4
      ring1
    rw [same]
    decide +kernel
  · have bound := Arithmetic.sub_le_sub_left_direct inside.2 (3 : Rational)
    exact (show (2 : Rational) = 3 - 1 by decide +kernel).le.trans (bound.trans_eq (by
      change 3 - time = (-1) * time + 3
      ring1))

/-- The three denominator slopes have absolute value at most one. -/
private theorem slope_bound (piece : Fin 3) : Fraction.abs (matrices piece).c ≤ 1 := by
  rcases Purelib.Data.Fin.Cases.three piece with rfl | rfl | rfl <;> decide +kernel

/-- The positive clock denominators pay the exact original fractional-linear secant. -/
private theorem clock_sub (piece : Fin 3) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    clock piece last - clock piece first =
      (matrices piece).determinant * (last - first) /
        (denominator (matrices piece) last * denominator (matrices piece) first) := by
  have firstPos := (by decide +kernel : (0 : Rational) < 2).trans_le (denominator_floor piece firstInside)
  have lastPos := (by decide +kernel : (0 : Rational) < 2).trans_le (denominator_floor piece lastInside)
  unfold clock
  rw [Fraction.Field.div_sub_div_direct _ _ _ _ lastPos.ne' firstPos.ne']
  apply congrArg (fun value : Rational => value /
    (denominator (matrices piece) last * denominator (matrices piece) first))
  unfold numerator denominator Matrix.determinant
  ring1

/-- The clock moves forward no faster than the original interval coordinate. -/
private theorem clock_step (piece : Fin 3) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) (ordered : first ≤ last) :
    0 ≤ clock piece last - clock piece first ∧ clock piece last - clock piece first ≤ last - first := by
  let d := denominator (matrices piece) last * denominator (matrices piece) first
  let h := last - first
  have bounds := determinant_bounds piece
  have firstFloor := denominator_floor piece firstInside
  have lastFloor := denominator_floor piece lastInside
  have twoNonneg : (0 : Rational) ≤ 2 := by decide +kernel
  have floor := (show (4 : Rational) = 2 * 2 by decide +kernel).le.trans
    (Arithmetic.mul_le_mul_direct lastFloor firstFloor twoNonneg (twoNonneg.trans lastFloor))
  have dPos : 0 < d := (by decide +kernel : (0 : Rational) < 4).trans_le floor
  have hNonneg : 0 ≤ h := Arithmetic.sub_nonneg_direct ordered
  rw [clock_sub piece firstInside lastInside]
  exact ⟨Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct bounds.1.le hNonneg) dPos.le,
    (Field.div_le_iff_pos dPos).mpr
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct (bounds.2.trans floor) hNonneg).trans_eq (by ring1))⟩

/-- Every clock maps its original closed source into the original quarter span. -/
private theorem clock_inside (piece : Fin 3) {time : Rational} (inside : span.Contains time) :
    span.Contains (clock piece time) := by
  have start : span.Contains (0 : Rational) := by decide +kernel
  have finish : span.Contains (1 : Rational) := by decide +kernel
  have first := Arithmetic.le_of_sub_nonneg_direct (clock_step piece start inside inside.1).1
  have last := Arithmetic.le_of_sub_nonneg_direct (clock_step piece inside finish inside.2).1
  have lower : 0 ≤ clock piece 0 := by
    rcases Purelib.Data.Fin.Cases.three piece with rfl | rfl | rfl <;> decide +kernel
  have upper : clock piece 1 ≤ 1 := by
    rcases Purelib.Data.Fin.Cases.three piece with rfl | rfl | rfl <;> decide +kernel
  exact ⟨lower.trans first, last.trans upper⟩

/-- Each clock carries the quadrance-three kernel to the same unweighted subintegrand. -/
private theorem clock_kernel (piece : Fin 3) {time : Rational} (inside : span.Contains time) :
    speed piece time * kernel 3 (clock piece time) = 1 / (3 + time ^ 2) := by
  let matrix := matrices piece
  let d := denominator matrix time
  let a := numerator matrix time
  let u := clock piece time
  let q := norm 3 u
  have det := (determinant_bounds piece).1
  have dPos : 0 < d := (by decide +kernel : (0 : Rational) < 2).trans_le (denominator_floor piece inside)
  have qPos : 0 < q := norm_pos (by decide +kernel) u
  have unit : 0 < 3 + time ^ 2 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct time)
  have read : u * d = a := Fraction.Field.div_mul_cancel_of_ne a d dPos.ne'
  have normal : q * d ^ 2 = (d - a) ^ 2 + 3 * a ^ 2 := by
    change ((1 - u) ^ 2 + 3 * u ^ 2) * d ^ 2 = _
    calc
      _ = (d - u * d) ^ 2 + 3 * (u * d) ^ 2 := by ring1
      _ = _ := by rw [read]
  have scaled : (d - a) ^ 2 + 3 * a ^ 2 = matrix.determinant * (3 + time ^ 2) := by
    rcases Purelib.Data.Fin.Cases.three piece with rfl | rfl | rfl
    · change ((1 * time + 3) - (1 * time + 0)) ^ 2 + 3 * (1 * time + 0) ^ 2 =
        3 * (3 + time ^ 2)
      ring1
    · change ((0 * time + 4) - (1 * time + 1)) ^ 2 + 3 * (1 * time + 1) ^ 2 =
        4 * (3 + time ^ 2)
      ring1
    · let linear : Rational := (1 / 2) * time + 3 / 2
      let guard : Rational := (-1) * time + 3
      change (guard - linear) ^ 2 + 3 * linear ^ 2 = ((1 / 2) * 3 - (3 / 2) * (-1)) * (3 + time ^ 2)
      have scaledLinear : 2 * linear = time + 3 := by
        unfold linear
        calc
          _ = ((1 / 2 : Rational) * 2) * time + ((3 / 2 : Rational) * 2) := by ring1
          _ = _ := by
            rw [show (1 / 2 : Rational) * 2 = 1 by decide +kernel,
              show (3 / 2 : Rational) * 2 = 3 by decide +kernel, Fraction.Field.one_mul]
      have scaledGuard : 2 * guard = 6 - 2 * time := by unfold guard; ring1
      rw [show (1 / 2 : Rational) * 3 - (3 / 2) * (-1) = 3 by decide +kernel]
      apply Fraction.Field.mul_right_cancel_of_ne (by decide +kernel : (4 : Rational) ≠ 0)
      calc
        _ = (2 * guard - 2 * linear) ^ 2 + 3 * (2 * linear) ^ 2 := by ring1
        _ = _ := by rw [scaledGuard, scaledLinear]; ring1
  change (matrix.determinant / d ^ 2) * q⁻¹ = _
  have qinv : q⁻¹ = 1 / q :=
    ((Fraction.Field.div_eq_mul_inv_direct 1 q).trans (Fraction.Field.one_mul _)).symm
  rw [qinv, Fraction.Field.div_mul_div_direct, Fraction.Field.mul_one_direct]
  apply Fraction.Field.div_eq_div_of_cross_mul
    (Fraction.Field.mul_ne_zero_direct (Fraction.Field.pow_ne_zero_direct _ dPos.ne' _) qPos.ne') unit.ne'
  rw [Fraction.Field.mul_comm (d ^ 2), normal, scaled, Fraction.Field.one_mul]

/-- The whole clock increment minus its original first-order increment has a quadratic defect. -/
private theorem clock_remainder (piece : Fin 3) {first last : Rational}
    (firstInside : span.Contains first) (lastInside : span.Contains last) :
    Fraction.abs (clock piece last - clock piece first - speed piece first * (last - first)) ≤ (last - first) ^ 2 := by
  let matrix := matrices piece
  let a := denominator matrix first
  let b := denominator matrix last
  let h := last - first
  have aFloor := denominator_floor piece firstInside
  have bFloor := denominator_floor piece lastInside
  have aPos : 0 < a := (by decide +kernel : (0 : Rational) < 2).trans_le aFloor
  have bPos : 0 < b := (by decide +kernel : (0 : Rational) < 2).trans_le bFloor
  let u := a⁻¹
  let v := b⁻¹
  have ainv : a * u = 1 := Fraction.Field.mul_inv_cancel _ aPos.ne'
  have binv : b * v = 1 := Fraction.Field.mul_inv_cancel _ bPos.ne'
  have gap : a - b = -(matrix.c * h) := by
    unfold a b denominator h
    ring1
  have reciprocal : v - u = -(matrix.c * h) * (u * v) := by
    rw [← gap]
    calc
      _ = (a * u) * v - (b * v) * u := by
        rw [ainv, binv, Fraction.Field.one_mul, Fraction.Field.one_mul]
      _ = _ := by ring1
  rw [clock_sub piece firstInside lastInside]
  change Fraction.abs (matrix.determinant * h / (b * a) - matrix.determinant / a ^ 2 * h) ≤ h ^ 2
  rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct,
    Fraction.Field.inv_mul_direct, Fraction.Field.inv_pow_direct]
  change Fraction.abs (matrix.determinant * h * (v * u) - matrix.determinant * u ^ 2 * h) ≤ h ^ 2
  rw [show matrix.determinant * h * (v * u) - matrix.determinant * u ^ 2 * h =
    matrix.determinant * h * u * (v - u) by ring1, reciprocal]
  rw [show matrix.determinant * h * u * (-(matrix.c * h) * (u * v)) =
    h ^ 2 * (-(matrix.determinant * matrix.c) * (u ^ 2 * v)) by ring1, abs_mul_direct,
    abs_of_nonnegative (Arithmetic.sq_nonneg_direct h), abs_mul_direct, Bounds.Abs.abs_neg_direct, abs_mul_direct]
  have uNonnegative : 0 ≤ u := (Field.inv_pos_direct aPos).le
  have vNonnegative : 0 ≤ v := (Field.inv_pos_direct bPos).le
  rw [abs_of_nonnegative (determinant_bounds piece).1.le,
    abs_of_nonnegative (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct u) vNonnegative)]
  have halfInv : (2 : Rational)⁻¹ = 1 / 2 := by decide +kernel
  have uLe := (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 2) aFloor).trans_eq halfInv
  have vLe := (Field.inv_le_inv_of_pos_direct (by decide +kernel : (0 : Rational) < 2) bFloor).trans_eq halfInv
  have uv := Arithmetic.mul_le_mul_direct (Arithmetic.pow_le_pow_direct uNonnegative uLe 2) vLe vNonnegative
    (Arithmetic.sq_nonneg_direct (1/2 : Rational))
  have det := Arithmetic.mul_le_mul_direct (determinant_bounds piece).2 (slope_bound piece)
    (Arithmetic.abs_nonneg_direct _) (by decide +kernel : (0 : Rational) ≤ 4)
  have cap := Arithmetic.mul_le_mul_direct det uv
    (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct u) vNonnegative)
    (by decide +kernel : (0 : Rational) ≤ 4 * 1)
  have one : (4 : Rational) * 1 * ((1/2 : Rational) ^ 2 * (1/2)) ≤ 1 := by decide +kernel
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (cap.trans one) (Arithmetic.sq_nonneg_direct h)).trans_eq
    (Fraction.Field.mul_one_direct _)

/-- Sample the original rational integrand for one third of the quadrance-three quarter. -/
public def thirdRead (grid : Quadrature) : Rational :=
  Cell.taggedReading grid.cells (fun time => 1 / (3 + time ^ 2))

/-- Read the one-third quarter comparison on the actual retained lower tags. -/
public theorem thirdRead_eq (grid : Quadrature) :
    grid.thirdRead = Cell.taggedReading grid.cells (fun time => 1 / (3 + time ^ 2)) := by unfold thirdRead; rfl

/-- Read the exact image intervals of one original clock, retaining every dyadic source endpoint. -/
private def mapped (grid : Quadrature) (piece : Fin 3) : List Cell :=
  grid.cells.map fun cell => ⟨clock piece cell.start, clock piece cell.finish⟩

/-- Every actual mapped interval stays in the original quarter and has the original width as an upper bound. -/
private theorem mapped_bounds (grid : Quadrature) (piece : Fin 3) {cell : Cell} (belongs : cell ∈ mapped grid piece) :
    (0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1) ∧
      cell.signedLength ≤ (1 / 2 : Rational) ^ grid.depth := by
  obtain ⟨original, member, rfl⟩ := Map.mem_map.mp belongs
  have inside := grid.contained member
  have step := clock_step piece inside.1 inside.2 (grid.ordered original member)
  exact ⟨⟨(clock_inside piece inside.1).1, Arithmetic.le_of_sub_nonneg_direct step.1,
    (clock_inside piece inside.2).2⟩, step.2.trans_eq (grid.signedLength member)⟩

/-- One actual mapped word and its original source reading differ by a second-order clock payment. -/
private theorem third_mapped_error (grid : Quadrature) (piece : Fin 3) :
    Fraction.abs (grid.thirdRead - Cell.taggedReading (mapped grid piece) (kernel 3)) ≤
      2 * (1 / 2 : Rational) ^ grid.depth := by
  have paid := Cell.taggedReading_clock_error span grid.depth (clock piece) (speed piece)
    (fun time => 1 / (3 + time ^ 2)) (kernel 3) 0 1 2 (by decide +kernel)
    (fun time inside => by
      rw [clock_kernel piece inside, show (1 : Rational) / (3 + time ^ 2) - 1 / (3 + time ^ 2) = 0 by ring1]
      exact (abs_of_nonnegative (Basic.le_refl (0 : Rational))).le)
    (fun cell belongs => by
      have inside := Cell.dyadic_contained span grid.depth belongs
      exact (clock_remainder piece inside.1 inside.2).trans_eq (Fraction.Field.one_mul _).symm)
    (fun time _ => by
      rw [abs_of_nonnegative (kernel_pos (by decide +kernel : (0 : Rational) < 3) _).le]
      exact (kernel_le (lower := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) _).trans_eq
        (by decide +kernel))
  rw [← grid.cells_eq] at paid
  exact paid.trans_eq (by rw [show span.width = 1 by decide +kernel]; ring1)

/-- The original quadrance-three integrand varies uniformly on its entire original span. -/
private theorem kernel_three_variation {first last : Rational} (earlier : span.Contains first)
    (later : span.Contains last) :
    Fraction.abs (kernel 3 first - kernel 3 last) ≤ 40 * Fraction.abs (first - last) := by
  have paid := densityKernel_time_secant (lower := 1) (upper := 3) (parameter := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) earlier later
  unfold densityKernel at paid
  rw [show (3 : Rational) * kernel 3 first - 3 * kernel 3 last = (kernel 3 first - kernel 3 last) * 3 by ring1,
    abs_mul_direct, abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 3),
    show densityTimeSlope 1 3 = 120 by decide +kernel] at paid
  exact Arithmetic.le_of_mul_le_mul_right_direct (paid.trans_eq (by ring1)) (by decide +kernel)

/-- Summing a joined tagged chain is the sum of its two original subchains. -/
private theorem tagged_append (first last : List Cell) (read : Rational → Rational) :
    Cell.taggedReading (first ++ last) read = Cell.taggedReading first read + Cell.taggedReading last read := by
  unfold Cell.taggedReading
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]

/-- Three copies of the finite subintegrand approach the actual quadrance-three quarter.

The first grid feeds the three original fractional-linear clocks. The
second is the actual independent diamond grid. The overlapping chain
comparison pays their separate tag widths.
-/
public theorem read_three_sub_thirds_le (source target : Quadrature) :
    Fraction.abs (target.read 3 - 3 * source.thirdRead) ≤
      46 * (1 / 2 : Rational) ^ source.depth + 40 * (1 / 2 : Rational) ^ target.depth := by
  let joined := mapped source 0 ++ (mapped source 1 ++ mapped source 2)
  let first := Cell.taggedReading (mapped source 0) (kernel 3)
  let middle := Cell.taggedReading (mapped source 1) (kernel 3)
  let last := Cell.taggedReading (mapped source 2) (kernel 3)
  let whole := Cell.taggedReading joined (kernel 3)
  let startWidth := (1 / 2 : Rational) ^ source.depth
  let lastWidth := (1 / 2 : Rational) ^ target.depth
  have firstChain : Cell.Chain 0 (1 / 4) (mapped source 0) := by
    have actual := source.chain.map (clock 0)
    rw [show clock 0 0 = 0 by decide +kernel, show clock 0 1 = 1 / 4 by decide +kernel] at actual
    exact actual
  have middleChain : Cell.Chain (1 / 4) (1 / 2) (mapped source 1) := by
    have actual := source.chain.map (clock 1)
    rw [show clock 1 0 = 1 / 4 by decide +kernel, show clock 1 1 = 1 / 2 by decide +kernel] at actual
    exact actual
  have lastChain : Cell.Chain (1 / 2) 1 (mapped source 2) := by
    have actual := source.chain.map (clock 2)
    rw [show clock 2 0 = 1 / 2 by decide +kernel, show clock 2 1 = 1 by decide +kernel] at actual
    exact actual
  have chain : Cell.Chain 0 1 joined := firstChain.append (middleChain.append lastChain)
  have part {cell : Cell} (member : cell ∈ joined) : ∃ piece : Fin 3, cell ∈ mapped source piece := by
    rcases Membership.mem_append.mp member with a | right
    · exact ⟨0, a⟩
    · rcases Membership.mem_append.mp right with b | c
      · exact ⟨1, b⟩
      · exact ⟨2, c⟩
  have originalInside (cell : Cell) (member : cell ∈ joined) :
      0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1 := by
    obtain ⟨piece, belongs⟩ := part member
    exact (mapped_bounds source piece belongs).1
  have targetInside (cell : Cell) (member : cell ∈ target.cells) :
      0 ≤ cell.start ∧ cell.start ≤ cell.finish ∧ cell.finish ≤ 1 :=
    ⟨(target.contained member).1.1, target.ordered cell member, (target.contained member).2.2⟩
  have retag := target.chain.taggedReading_sub_le (region := ⟨0, 1⟩) chain (by decide +kernel)
    targetInside originalInside (kernel 3) (error := 40 * (lastWidth + startWidth)) (by
      intro a aMember b bMember overlap
      have original := originalInside b bMember
      let firstPoint : span.Contains a.start := (target.contained aMember).1
      let lastPoint : span.Contains b.start := ⟨original.1, original.2.1.trans original.2.2⟩
      have displace := Cell.abs_sub_start_le (target.ordered a aMember) original.2.1 overlap
      obtain ⟨piece, belongs⟩ := part bMember
      have widths := Arithmetic.add_le_add_direct (target.signedLength aMember).le
        (mapped_bounds source piece belongs).2
      exact (kernel_three_variation firstPoint lastPoint).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (displace.trans widths) (by decide +kernel)))
  change Fraction.abs (target.read 3 - whole) ≤ (1 - 0 : Rational) * (40 * (lastWidth + startWidth)) at retag
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at retag
  have combine : whole = first + (middle + last) := by
    unfold whole joined first middle last
    rw [tagged_append, tagged_append]
  have firstPaid := third_mapped_error source 0
  have middlePaid := third_mapped_error source 1
  have lastPaid := third_mapped_error source 2
  rw [abs_sub_comm_direct] at firstPaid middlePaid lastPaid
  have divided : whole - 3 * source.thirdRead =
      (first - source.thirdRead) + ((middle - source.thirdRead) + (last - source.thirdRead)) := by
    rw [combine]
    ring1
  have triple : Fraction.abs (whole - 3 * source.thirdRead) ≤ 6 * startWidth := by
    rw [divided]
    exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct firstPaid
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct middlePaid lastPaid)))).trans_eq (by ring1)
  rw [show target.read 3 - 3 * source.thirdRead =
    (target.read 3 - whole) + (whole - 3 * source.thirdRead) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct retag triple)).trans_eq (by ring1)

/-- The common parameter band for the original Euclidean and quadrance-three quarter observations. -/
private def comparisonBand : Bounds := ⟨1, 3, by decide +kernel⟩

/-- The finite trisection and parameter law give the original product normalization rate. -/
public def thirdProductRate : Rational := 516 + squareScale comparisonBand 1

/-- The rational product needed for the square-area primitive agrees with the same finite Euclidean reference.

The trisection pays the shortened angle on the same original quarter
grid. The independent parameter law pays its original normalization.
-/
public theorem third_product_error (grid : Quadrature) :
    Fraction.abs (9 * grid.read 3 * grid.thirdRead - grid.read 1 ^ 2) ≤
      thirdProductRate * (1 / 2 : Rational) ^ grid.depth := by
  let step := (1 / 2 : Rational) ^ grid.depth
  let e := grid.read 3
  let j := grid.thirdRead
  have length := grid.read_three_sub_thirds_le grid
  rw [abs_sub_comm_direct] at length
  have bounds := grid.chain.taggedReading_bounds grid.ordered (kernel 3) (lower := 0) (upper := 2)
    (fun cell _ => ⟨(kernel_pos (by decide +kernel : (0 : Rational) < 3) cell.start).le,
      (kernel_le (lower := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        cell.start).trans_eq (by decide +kernel)⟩)
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul, Fraction.Field.one_mul] at bounds
  change 0 ≤ e ∧ e ≤ 2 at bounds
  have reference := grid.parameter_square_to_one_error comparisonBand (by decide +kernel) (by decide +kernel)
    (parameter := 3) (by decide +kernel)
  rw [show (9 : Rational) * e * j - grid.read 1 ^ 2 =
    3 * e * (3 * j - e) + (3 * e ^ 2 - grid.read 1 ^ 2) by ring1]
  apply (abs_add_le_direct _ _).trans
  rw [abs_mul_direct, abs_of_nonnegative (Arithmetic.mul_nonneg_direct (by decide +kernel) bounds.1)]
  have bound := Arithmetic.mul_le_mul_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 (by decide +kernel : (0 : Rational) ≤ 3))
    length (Arithmetic.abs_nonneg_direct _) (by decide +kernel : (0 : Rational) ≤ 3 * 2)
  exact (Arithmetic.add_le_add_direct bound reference).trans_eq (by
    change 3 * 2 * (46 * step + 40 * step) + step * squareScale comparisonBand 1 =
      (516 + squareScale comparisonBand 1) * step
    ring1)

end Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
