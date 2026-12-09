module

public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Fin.Cases
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Tactic.Ring

/-! # Finite rational root names from a certified original contraction -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Fraction.Order.Arithmetic
  (abs_nonneg_direct add_le_add_direct mul_le_mul_of_nonneg_left_direct
    mul_le_mul_of_nonneg_right_direct mul_nonneg_direct pow_nonneg_direct)
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_mul_direct abs_sub_comm_direct)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original polynomial correction with certified quantitative bounds on its exact box.

A checker can obtain the bounds directly from the original step's secants
or by transporting retained bounds through an exact polynomial identity.
Both routes use the same residual program and finite correction loop.
-/
public structure MapCertificate (system : Vector3 (Sparse Rational 3)) (box : Box)
    (correction : Matrix3 Rational) where
  /-- The original correction matrix is invertible. -/
  correctionNonzero : correction.determinant ≠ 0
  /-- The common absolute-coordinate contraction rate. -/
  rate : Rational
  /-- The contraction rate is nonnegative. -/
  rate_nonneg : 0 ≤ rate
  /-- The contraction rate is strictly smaller than one. -/
  contracts : rate < 1
  /-- The original correction step stays in its exact source box. -/
  invariant : ∀ {point}, box.Contains (spatialCoordinate point) →
    box.Contains (spatialCoordinate (step system correction point))
  /-- The original correction step shrinks every common coordinate displacement bound. -/
  variation : ∀ {first last : Vector3 Rational} {distance : Rational},
    box.Contains (spatialCoordinate first) → box.Contains (spatialCoordinate last) → 0 ≤ distance →
    (∀ axis, Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis) ≤ distance) →
    ∀ axis, Fraction.abs (spatialCoordinate (step system correction last) axis -
      spatialCoordinate (step system correction first) axis) ≤ rate * distance

namespace Certificate

/-- The maximum of the three original coordinate widths. -/
public def diameter (box : Box) : Rational :=
  max (box.axis 0).width (max (box.axis 1).width (box.axis 2).width)

/-- Every original width lies below the retained box diameter in coordinate maximum distance. -/
private theorem width_le_diameter (box : Box) (axis : Fin 3) : (box.axis axis).width ≤ diameter box := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The diameter is nonnegative even when the original box has a fixed axis. -/
private theorem diameter_nonneg (box : Box) : 0 ≤ diameter box :=
  (box.axis 0).width_nonneg.trans (width_le_diameter box 0)

/-- Isolate the three original input coefficients of an output of a row matrix action. -/
private def column (matrix : Matrix3 Rational) : Fin 3 → Vector3 Rational :=
  Fin.cases ⟨matrix.tt, matrix.rt, matrix.st⟩
    (Fin.cases ⟨matrix.tr, matrix.rr, matrix.sr⟩ (Fin.cases ⟨matrix.ts, matrix.rs, matrix.ss⟩ Fin.elim0))

/-- The absolute sum of the three coefficients of one output of the matrix. -/
private def columnMagnitude (matrix : Matrix3 Rational) (axis : Fin 3) : Rational :=
  let selected := column matrix axis
  Fraction.abs selected.t + Fraction.abs selected.r + Fraction.abs selected.s

/-- The maximum absolute coefficient sum of any original matrix output. -/
private def matrixMagnitude (matrix : Matrix3 Rational) : Rational :=
  max (columnMagnitude matrix 0) (max (columnMagnitude matrix 1) (columnMagnitude matrix 2))

/-- The retained maximum bounds the coefficient sum of every output axis. -/
private theorem columnMagnitude_le (matrix : Matrix3 Rational) (axis : Fin 3) :
    columnMagnitude matrix axis ≤ matrixMagnitude matrix := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- A common bound on all output coefficients for the original correction's finite inverse. -/
public def inverseMagnitude (certificate : Certificate saved) : Rational :=
  matrixMagnitude (saved.correction.inverse certificate.correctionNonzero)

/-- The absolute-coefficient bound of the original correction. -/
public def correctionMagnitude (saved : Attempt system box) : Rational :=
  matrixMagnitude saved.correction

/-- The absolute-coefficient bound of the original correction is nonnegative. -/
public theorem correctionMagnitude_nonneg (saved : Attempt system box) : 0 ≤ correctionMagnitude saved :=
  let selected := column saved.correction 0
  (add_le_add_direct (add_le_add_direct (abs_nonneg_direct selected.t) (abs_nonneg_direct selected.r))
    (abs_nonneg_direct selected.s)).trans (columnMagnitude_le saved.correction 0)

/-- The row-matrix action reads the selected original coefficients in their stored order. -/
private theorem rowMul_coordinate (matrix : Matrix3 Rational) (point : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (matrix.rowMul point) axis =
      let selected := column matrix axis
      point.t * selected.t + point.r * selected.r + point.s * selected.s := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl

/-- A row matrix action multiplies a common input bound by its retained coefficient bound. -/
private theorem action_le (matrix : Matrix3 Rational) (point : Vector3 Rational)
    {bound : Rational} (nonnegative : 0 ≤ bound) (within : ∀ axis, Fraction.abs (spatialCoordinate point axis) ≤ bound)
    (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (matrix.rowMul point) axis) ≤ matrixMagnitude matrix * bound := by
  let selected := column matrix axis
  rw [rowMul_coordinate]
  have paid (value coefficient : Rational) (small : Fraction.abs value ≤ bound) :
      Fraction.abs (value * coefficient) ≤ bound * Fraction.abs coefficient := by
    rw [abs_mul_direct]
    exact mul_le_mul_of_nonneg_right_direct small (abs_nonneg_direct _)
  calc
    _ ≤ Fraction.abs (point.t * selected.t) + Fraction.abs (point.r * selected.r) +
        Fraction.abs (point.s * selected.s) :=
      (abs_add_le_direct _ _).trans (add_le_add_direct (abs_add_le_direct _ _) le_rfl)
    _ ≤ bound * Fraction.abs selected.t + bound * Fraction.abs selected.r + bound * Fraction.abs selected.s :=
      add_le_add_direct (add_le_add_direct (paid _ _ (within 0)) (paid _ _ (within 1))) (paid _ _ (within 2))
    _ = columnMagnitude matrix axis * bound := by dsimp only [columnMagnitude, selected]; ring1
    _ ≤ _ := mul_le_mul_of_nonneg_right_direct (columnMagnitude_le matrix axis) nonnegative

/-- Bound the actual action of the original retained correction on a supplied vector. -/
public theorem correction_apply_le (saved : Attempt system box) (point : Vector3 Rational)
    {bound : Rational} (nonnegative : 0 ≤ bound) (within : ∀ axis, Fraction.abs (spatialCoordinate point axis) ≤ bound)
    (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (saved.correction.rowMul point) axis) ≤ correctionMagnitude saved * bound :=
  action_le saved.correction point nonnegative within axis

/-- Subtracting a correction step from its input reads the exact preconditioned residual. -/
private theorem step_difference (system : Vector3 (Sparse Rational 3))
    (correction : Matrix3 Rational) (point : Vector3 Rational) :
    point.sub (step system correction point) = correction.rowMul (evaluate system point) := by
  rw [step_eq]
  apply Vector3.ext <;> dsimp only [Vector3.sub] <;> ring1

/-- Each coordinate of the original correction displacement is paid by the original residual. -/
public theorem step_gap_le (saved : Attempt system box) (point : Vector3 Rational) {budget : Rational}
    (nonnegative : 0 ≤ budget)
    (residual : ∀ axis, Fraction.abs (spatialCoordinate (evaluate system point) axis) ≤ budget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate point axis - spatialCoordinate (step system saved.correction point) axis) ≤
      correctionMagnitude saved * budget := by
  have difference : spatialCoordinate (point.sub (step system saved.correction point)) axis =
      spatialCoordinate point axis - spatialCoordinate (step system saved.correction point) axis := by
    rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl
  rw [← difference, step_difference]
  exact action_le saved.correction _ nonnegative residual axis

/-- Read one original coordinate of a vector displacement. -/
private theorem coordinate_sub (first last : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (last.sub first) axis = spatialCoordinate last axis - spatialCoordinate first axis := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> rfl

/-- The maximum of three absolute original coordinate values. -/
private def magnitude (value : Vector3 Rational) : Rational :=
  max (Fraction.abs value.t) (max (Fraction.abs value.r) (Fraction.abs value.s))

/-- Each original coordinate's absolute value lies below the common magnitude. -/
private theorem coordinate_le_magnitude (value : Vector3 Rational) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate value axis) ≤ magnitude value := by
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl
  · exact Basic.le_max_left _ _
  · exact (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
  · exact (Basic.le_max_right _ _).trans (Basic.le_max_right _ _)

/-- The coordinate maximum distance is determined by its three coordinate bounds. -/
private theorem magnitude_le (value : Vector3 Rational) {bound : Rational}
    (coordinates : ∀ axis, Fraction.abs (spatialCoordinate value axis) ≤ bound) : magnitude value ≤ bound :=
  Basic.max_le (coordinates 0) (Basic.max_le (coordinates 1) (coordinates 2))

end Certificate

namespace MapCertificate

variable {system : Vector3 (Sparse Rational 3)} {box : Box}
variable {correction : Matrix3 Rational} {saved : MapCertificate system box correction}

open Certificate (diameter width_le_diameter diameter_nonneg matrixMagnitude action_le
  step_difference coordinate_sub magnitude coordinate_le_magnitude magnitude_le)

/-- The rational point after the requested finite number of exact original corrections. -/
public def iterate (certificate : MapCertificate system box correction)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) :
    Nat → {point : Vector3 Rational // box.Contains (spatialCoordinate point)}
  | 0 => start
  | depth + 1 =>
    let previous := certificate.iterate start depth
    ⟨step system correction previous.val, certificate.invariant previous.property⟩

/-- Zero corrections keep the original point and its box certificate. -/
public theorem iterate_zero (certificate : MapCertificate system box correction)
    (seed : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) :
    certificate.iterate seed 0 = seed := (rfl)

/-- The next exact finite point is one original correction applied to the actual preceding point. -/
public theorem iterate_next (certificate : MapCertificate system box correction)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) :
    (certificate.iterate start (depth + 1)).val = step system correction (certificate.iterate start depth).val :=
  (rfl)

/-- Starting over from an original finite reading continues the same exact correction sequence. -/
public theorem iterate_add (certificate : MapCertificate system box correction)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (first last : Nat) :
    certificate.iterate start (first + last) = certificate.iterate (certificate.iterate start first) last := by
  induction last with
  | zero => rfl
  | succ last previous =>
    rw [Nat.add_succ]
    apply Subtype.ext
    exact congrArg (fun point => step system correction point.val) previous

/-- The original rate bounds the diameter of all iterates after the displayed common depth. -/
public def tailDiameter (certificate : MapCertificate system box correction) (depth : Nat) : Rational :=
  certificate.rate ^ depth * diameter box

/-- Each finite tail diameter of the original box is nonnegative. -/
public theorem tailDiameter_nonneg (certificate : MapCertificate system box correction) (depth : Nat) :
    0 ≤ certificate.tailDiameter depth :=
  mul_nonneg_direct (pow_nonneg_direct certificate.rate_nonneg _) (diameter_nonneg box)

/-- Applying the same number of checked corrections shrinks the entire original box's diameter. -/
public theorem iterate_close (certificate : MapCertificate system box correction)
    (first last : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (certificate.iterate last depth).val axis -
      spatialCoordinate (certificate.iterate first depth).val axis) ≤ tailDiameter certificate depth := by
  induction depth generalizing axis with
  | zero =>
    have distance := (box.axis axis).abs_sub_le_width (last.property axis) (first.property axis)
    unfold tailDiameter
    rw [pow_zero, show 1 * diameter box = diameter box by ring1]
    exact distance.trans (width_le_diameter box axis)
  | succ depth previous =>
    let a := certificate.iterate first depth
    let b := certificate.iterate last depth
    have nonnegative : 0 ≤ tailDiameter certificate depth :=
      mul_nonneg_direct (pow_nonneg_direct certificate.rate_nonneg _) (diameter_nonneg box)
    have next := certificate.variation a.property b.property nonnegative previous axis
    unfold tailDiameter at next ⊢
    exact next.trans_eq (by rw [pow_succ]; ring1)

/-- The same diameter also compares independently chosen starting points and any two later depths. -/
public theorem tail_close (certificate : MapCertificate system box correction)
    (first last : {point : Vector3 Rational // box.Contains (spatialCoordinate point)})
    (depth firstExtra lastExtra : Nat) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (certificate.iterate last (lastExtra + depth)).val axis -
      spatialCoordinate (certificate.iterate first (firstExtra + depth)).val axis) ≤
    tailDiameter certificate depth := by
  rw [certificate.iterate_add first firstExtra depth, certificate.iterate_add last lastExtra depth]
  exact certificate.iterate_close _ _ depth axis

/-- The inverse matrix takes the actual original corrected displacement back to the original residual. -/
public theorem residual_eq (certificate : MapCertificate system box correction) (point : Vector3 Rational) :
    evaluate system point = (correction.inverse certificate.correctionNonzero).rowMul
      (point.sub (step system correction point)) := by
  rw [step_difference, Matrix3.rowMul_mul, Matrix3.mul_inverse, Matrix3.rowMul_identity]

/-- A uniform finite error scale for the original residual of any reading. -/
public def residualScale (certificate : MapCertificate system box correction) : Rational :=
  matrixMagnitude (correction.inverse certificate.correctionNonzero) * diameter box

/-- Every actual original polynomial residual is bounded by the contraction rate at the original finite depth. -/
public theorem residual_le (certificate : MapCertificate system box correction)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system (certificate.iterate start depth).val) axis) ≤
      certificate.rate ^ depth * certificate.residualScale := by
  let previous := certificate.iterate start depth
  let next := certificate.iterate start (1 + depth)
  have next_eq : next.val = step system correction previous.val := by
    unfold next
    rw [Nat.add_comm]
    rfl
  have diff (coordinate : Fin 3) :
      spatialCoordinate (previous.val.sub next.val) coordinate =
        spatialCoordinate previous.val coordinate - spatialCoordinate next.val coordinate := by
    rcases Purelib.Data.Fin.Cases.three coordinate with rfl | rfl | rfl <;> rfl
  have width : 0 ≤ tailDiameter certificate depth :=
    mul_nonneg_direct (pow_nonneg_direct certificate.rate_nonneg _) (diameter_nonneg box)
  have delta (coordinate : Fin 3) :
      Fraction.abs (spatialCoordinate (previous.val.sub next.val) coordinate) ≤ tailDiameter certificate depth := by
    rw [diff, abs_sub_comm_direct]
    have paid := certificate.tail_close start start depth 0 1 coordinate
    rw [Nat.zero_add] at paid
    exact paid
  change Fraction.abs (spatialCoordinate (evaluate system previous.val) axis) ≤ _
  rw [certificate.residual_eq, ← next_eq]
  exact (action_le _ _ width delta axis).trans_eq (by
    dsimp only [tailDiameter, residualScale]
    ring1)

/-- Bound all original output coefficient sums of the retained correction. -/
public def correctionMagnitude (_certificate : MapCertificate system box correction) : Rational :=
  matrixMagnitude correction

/-- Two points in the certified box cannot be farther apart than their paid original residual difference.

The same verified correction bounds both points, even if their original
residuals were read by independently chosen correction sequences.
-/
public theorem abs_sub_le_of_residuals (certificate : MapCertificate system box correction)
    {first last : Vector3 Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    {budget : Rational} (nonnegative : 0 ≤ budget)
    (residuals : ∀ axis, Fraction.abs (spatialCoordinate (evaluate system last) axis -
      spatialCoordinate (evaluate system first) axis) ≤ budget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis) ≤
      certificate.correctionMagnitude * budget / (1 - certificate.rate) := by
  let delta := last.sub first
  let residual := (evaluate system last).sub (evaluate system first)
  let shift := correction.rowMul residual
  let firstImage := step system correction first
  let lastImage := step system correction last
  let norm := magnitude delta
  let cost := certificate.correctionMagnitude * budget
  have normNonnegative : 0 ≤ norm := (abs_nonneg_direct _).trans (coordinate_le_magnitude delta 0)
  have exactRead : delta = (lastImage.sub firstImage).add shift := by
    dsimp only [delta, firstImage, lastImage, shift, residual]
    rw [step_eq, step_eq, Matrix3.rowMul_vector_sub]
    apply Vector3.ext <;> dsimp only [Vector3.sub, Vector3.add] <;> ring1
  have coordinateBound (index : Fin 3) :
      Fraction.abs (spatialCoordinate delta index) ≤ certificate.rate * norm + cost := by
    have stepBound := certificate.variation firstIn lastIn normNonnegative
      (fun i => (congrArg Fraction.abs (coordinate_sub first last i)).symm.trans_le
        (coordinate_le_magnitude delta i)) index
    have pay := action_le correction residual nonnegative
      (fun i => (congrArg Fraction.abs (coordinate_sub _ _ i)).trans_le (residuals i)) index
    have oriented : spatialCoordinate delta index =
        (spatialCoordinate lastImage index - spatialCoordinate firstImage index) + spatialCoordinate shift index := by
      have component := congrArg (fun vector => spatialCoordinate vector index) exactRead
      rcases Purelib.Data.Fin.Cases.three index with rfl | rfl | rfl <;> exact component
    rw [oriented]
    exact (abs_add_le_direct _ _).trans (add_le_add_direct stepBound pay)
  have absorb : norm ≤ certificate.rate * norm + cost := magnitude_le delta coordinateBound
  have factored : norm * (1 - certificate.rate) ≤ cost := by
    have difference : norm - certificate.rate * norm ≤ cost := Arithmetic.sub_le_iff_le_add_direct.mpr
      (absorb.trans_eq (by ring1))
    exact (show norm * (1 - certificate.rate) = norm - certificate.rate * norm by ring1).trans_le difference
  have bound : norm ≤ cost / (1 - certificate.rate) :=
    (Field.le_div_iff_pos (Arithmetic.sub_pos_direct certificate.contracts)).mpr factored
  exact (congrArg Fraction.abs (coordinate_sub first last axis)).symm.trans_le
    ((coordinate_le_magnitude delta axis).trans bound)

/-- Two exact rational roots of the original system in the same certified box coincide. -/
public theorem unique (certificate : MapCertificate system box correction) {first last : Vector3 Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    (firstZero : evaluate system first = Vector3.zero) (lastZero : evaluate system last = Vector3.zero) :
    first = last := by
  have same (axis : Fin 3) : Fraction.abs (spatialCoordinate (evaluate system last) axis -
      spatialCoordinate (evaluate system first) axis) ≤ 0 := by
    rw [firstZero, lastZero]
    have zero : (spatialCoordinate (Vector3.zero : Vector3 Rational) axis - spatialCoordinate Vector3.zero axis) = 0 :=
      by ring1
    rw [zero, Purelib.Data.Rat.Bounds.Abs.abs_of_nonnegative (le_rfl : (0 : Rational) ≤ 0)]
  have coord (axis : Fin 3) : spatialCoordinate first axis = spatialCoordinate last axis := by
    have pay := certificate.abs_sub_le_of_residuals firstIn lastIn (le_rfl : (0 : Rational) ≤ 0) same axis
    rw [show certificate.correctionMagnitude * 0 / (1 - certificate.rate) = 0 by
      rw [Fraction.Field.div_eq_mul_inv_direct]; ring1] at pay
    have before : spatialCoordinate last axis - spatialCoordinate first axis ≤ 0 :=
      (Basic.le_max_left _ _).trans pay
    have after : -(spatialCoordinate last axis - spatialCoordinate first axis) ≤ 0 :=
      (Basic.le_max_right _ _).trans pay
    exact le_antisymm
      (Arithmetic.sub_le_iff_le_add_direct.mp ((show spatialCoordinate first axis - spatialCoordinate last axis =
        -(spatialCoordinate last axis - spatialCoordinate first axis) by ring1).trans_le after) |>.trans_eq (by ring1))
      (Arithmetic.sub_le_iff_le_add_direct.mp before |>.trans_eq (by ring1))
  exact Vector3.ext (coord 0) (coord 1) (coord 2)

/-- Select a sufficient finite depth for the common position and original residual requests. -/
public def requestDepth (certificate : MapCertificate system box correction) (tolerance : Rational) : Nat :=
  Data.Rat.Geometric.Depth.rateDepth certificate.rate (max (diameter box) certificate.residualScale) tolerance

/-- With the same original box, correction matrix and rate, every system selects the same depth. -/
public theorem requestDepth_eq_of_rate {other : Vector3 (Sparse Rational 3)}
    (first : MapCertificate system box correction) (last : MapCertificate other box correction)
    (same : first.rate = last.rate) (tolerance : Rational) :
    first.requestDepth tolerance = last.requestDepth tolerance := by
  unfold requestDepth residualScale
  rw [same]

/-- A positive request bounds every tail diameter after the selected finite depth. -/
public theorem tailDiameter_le_request (certificate : MapCertificate system box correction) {tolerance : Rational}
    (positive : 0 < tolerance) {depth : Nat} (later : certificate.requestDepth tolerance ≤ depth) :
    tailDiameter certificate depth ≤ tolerance := by
  have terminal := Data.Rat.Geometric.Depth.rateDepth_tail certificate.rate_nonneg certificate.contracts
    ((diameter_nonneg box).trans (Basic.le_max_left (diameter box) certificate.residualScale)) positive depth later
  exact (mul_le_mul_of_nonneg_left_direct (Basic.le_max_left _ _)
    (pow_nonneg_direct certificate.rate_nonneg depth)).trans terminal

/-- A positive request bounds all the original polynomial residuals after the same selected depth. -/
public theorem residual_le_request (certificate : MapCertificate system box correction)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) {tolerance : Rational}
    (positive : 0 < tolerance) {depth : Nat} (later : certificate.requestDepth tolerance ≤ depth) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system (certificate.iterate start depth).val) axis) ≤ tolerance := by
  have terminal := Data.Rat.Geometric.Depth.rateDepth_tail certificate.rate_nonneg certificate.contracts
    ((diameter_nonneg box).trans (Basic.le_max_left (diameter box) certificate.residualScale)) positive depth later
  exact (certificate.residual_le start depth axis).trans ((mul_le_mul_of_nonneg_left_direct
    (Basic.le_max_right _ _) (pow_nonneg_direct certificate.rate_nonneg depth)).trans terminal)

end MapCertificate

namespace Certificate

variable {system : Vector3 (Sparse Rational 3)} {box : Box} {saved : Attempt system box}

/-- Use the same original correction and its computed secant bounds in the shared finite iterator. -/
public def toMap (certificate : Certificate saved) : MapCertificate system box saved.correction :=
  ⟨certificate.correctionNonzero, saved.rate, saved.rate_nonneg, certificate.contracts,
    certificate.step_inside, saved.step_contracts⟩

/-- The rational point after the requested finite number of exact original corrections. -/
public def iterate (certificate : Certificate saved)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) :
    {point : Vector3 Rational // box.Contains (spatialCoordinate point)} :=
  certificate.toMap.iterate start depth

/-- The secant certificate uses the identical point from its invariant map at each finite depth. -/
public theorem iterate_toMap (certificate : Certificate saved)
    (seed : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) :
    certificate.toMap.iterate seed depth = certificate.iterate seed depth := (rfl)

/-- The next exact finite point is one original correction applied to the preceding point. -/
public theorem iterate_next (certificate : Certificate saved)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) :
    (certificate.iterate start (depth + 1)).val = step system saved.correction (certificate.iterate start depth).val :=
  certificate.toMap.iterate_next start depth

/-- Starting again from a finite reading continues the same exact original correction sequence. -/
public theorem iterate_add (certificate : Certificate saved)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (first last : Nat) :
    certificate.iterate start (first + last) = certificate.iterate (certificate.iterate start first) last :=
  certificate.toMap.iterate_add start first last

/-- The original rate bounds the diameter of all iterates after the displayed common depth. -/
public def tailDiameter (saved : Attempt system box) (depth : Nat) : Rational :=
  saved.rate ^ depth * diameter box

/-- Applying the same corrections shrinks the entire original box's diameter. -/
public theorem iterate_close (certificate : Certificate saved)
    (first last : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (certificate.iterate last depth).val axis -
      spatialCoordinate (certificate.iterate first depth).val axis) ≤ tailDiameter saved depth :=
  certificate.toMap.iterate_close first last depth axis

/-- The same diameter compares independent starts and any two later depths. -/
public theorem tail_close (certificate : Certificate saved)
    (first last : {point : Vector3 Rational // box.Contains (spatialCoordinate point)})
    (depth firstExtra lastExtra : Nat) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (certificate.iterate last (lastExtra + depth)).val axis -
      spatialCoordinate (certificate.iterate first (firstExtra + depth)).val axis) ≤ tailDiameter saved depth :=
  certificate.toMap.tail_close first last depth firstExtra lastExtra axis

/-- The inverse matrix takes the actual original corrected displacement back to the original residual. -/
public theorem residual_eq (certificate : Certificate saved) (point : Vector3 Rational) :
    evaluate system point = (saved.correction.inverse certificate.correctionNonzero).rowMul
      (point.sub (step system saved.correction point)) := by
  rw [step_difference, Matrix3.rowMul_mul, Matrix3.mul_inverse, Matrix3.rowMul_identity]

/-- A uniform finite error scale for the original residual of any reading. -/
public def residualScale (certificate : Certificate saved) : Rational :=
  certificate.inverseMagnitude * diameter box

/-- Every original polynomial residual meets the rate bound at the same exact original finite depth. -/
public theorem residual_le (certificate : Certificate saved)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) (depth : Nat) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system (certificate.iterate start depth).val) axis) ≤
      saved.rate ^ depth * certificate.residualScale :=
  certificate.toMap.residual_le start depth axis

/-- Pay the original distance by the actual difference of the two original residual vectors. -/
public theorem abs_sub_le_of_residuals (certificate : Certificate saved) {first last : Vector3 Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    {budget : Rational} (nonnegative : 0 ≤ budget)
    (residuals : ∀ axis, Fraction.abs (spatialCoordinate (evaluate system last) axis -
      spatialCoordinate (evaluate system first) axis) ≤ budget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate last axis - spatialCoordinate first axis) ≤
      correctionMagnitude saved * budget / (1 - saved.rate) :=
  certificate.toMap.abs_sub_le_of_residuals firstIn lastIn nonnegative residuals axis

/-- Two exact rational roots of the original system in the same certified box coincide. -/
public theorem unique (certificate : Certificate saved) {first last : Vector3 Rational}
    (firstIn : box.Contains (spatialCoordinate first)) (lastIn : box.Contains (spatialCoordinate last))
    (firstZero : evaluate system first = Vector3.zero) (lastZero : evaluate system last = Vector3.zero) :
    first = last := certificate.toMap.unique firstIn lastIn firstZero lastZero

/-- Select a sufficient finite depth for the common position and original residual requests. -/
public def requestDepth (certificate : Certificate saved) (tolerance : Rational) : Nat :=
  certificate.toMap.requestDepth tolerance

/-- The secant and its associated map select the same depth for a common request. -/
public theorem requestDepth_toMap (certificate : Certificate saved) (tolerance : Rational) :
    certificate.toMap.requestDepth tolerance = certificate.requestDepth tolerance := (rfl)

/-- A positive request bounds every tail diameter after the selected finite depth. -/
public theorem tailDiameter_le_request (certificate : Certificate saved) {tolerance : Rational}
    (positive : 0 < tolerance) {depth : Nat} (later : certificate.requestDepth tolerance ≤ depth) :
    tailDiameter saved depth ≤ tolerance :=
  certificate.toMap.tailDiameter_le_request positive later

/-- A positive request bounds all the original polynomial residuals after the same selected depth. -/
public theorem residual_le_request (certificate : Certificate saved)
    (start : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) {tolerance : Rational}
    (positive : 0 < tolerance) {depth : Nat} (later : certificate.requestDepth tolerance ≤ depth) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (evaluate system (certificate.iterate start depth).val) axis) ≤ tolerance :=
  certificate.toMap.residual_le_request start positive later axis

end Certificate

end Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction
