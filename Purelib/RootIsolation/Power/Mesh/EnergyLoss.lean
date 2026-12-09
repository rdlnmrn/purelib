module

public import Purelib.RootIsolation.Power.Mesh
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.NatCast
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # A finite energy loss request for a retained lifted cell mesh -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh

open Purelib.Data
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Algebra
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Approximation.Rational.Geometric
open Purelib.Geometry.Rational (Box)

/-- The total diameter weight of the original two triangles per sheet, times the affine coefficient factor. -/
@[expose] public def energyLossScale (box : Box) (degree : Nat.Positive.RootDegree)
    (coefficientBound : Rational) : Rational :=
  ((2 * degree.value : Nat) : Rational) * box.diagonalSq * (2 * coefficientBound + 3)

/-- Retain a unit-capped energy tolerance and the finite spatial search which pays its Taylor allowance.

The requested loss and the uniform coefficient and derivative bounds are
fixed before choosing the spatial depth, which is independent of the
reciprocal Model's observation index.
-/
@[expose] public def EnergyLossRequest (box : Box) (degree : Nat.Positive.RootDegree)
    (coefficientBound derivativeBound requested : Rational) (current : Nat) : Type :=
  (epsilon : {value : Rational // value = min 1 (requested / (1 + energyLossScale box degree coefficientBound)) ∧
    0 < value ∧ value ≤ 1}) ×
    Search.Selection (4 * derivativeBound * box.diagonalSq) current (epsilon.val ^ 2 / 2)

namespace EnergyLossRequest

/-- The count and affine coefficient scale is nonnegative under its original coefficient bound. -/
private theorem scale_nonnegative (box : Box) (degree : Nat.Positive.RootDegree) {coefficientBound : Rational}
    (nonnegative : 0 ≤ coefficientBound) : 0 ≤ energyLossScale box degree coefficientBound :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) box.diagonalSq_nonneg)
    (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) nonnegative) (by decide))

/-- Choose the exact finite depth that pays the original complete lifted-cell loss request. -/
public def build (box : Box) (degree : Nat.Positive.RootDegree)
    (coefficientBound derivativeBound requested : Rational) (current : Nat)
    (coefficientNonnegative : 0 ≤ coefficientBound) (derivativeNonnegative : 0 ≤ derivativeBound)
    (positive : 0 < requested) : EnergyLossRequest box degree coefficientBound derivativeBound requested current :=
  let epsilon := min 1 (requested / (1 + energyLossScale box degree coefficientBound))
  have denominator := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide : (0 : Rational) < 1)
    (scale_nonnegative box degree coefficientNonnegative)
  have epsilonPositive : 0 < epsilon := Basic.lt_min (by decide) (Field.div_pos_direct positive denominator)
  let selection := Search.Selection.build (4 * derivativeBound * box.diagonalSq)
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) derivativeNonnegative)
      box.diagonalSq_nonneg) current (epsilon ^ 2 / 2)
    (Field.div_pos_direct (Arithmetic.pow_pos_direct epsilonPositive 2) (by decide))
  ⟨⟨epsilon, rfl, epsilonPositive, Basic.min_le_left _ _⟩, selection⟩

variable {box : Box} {degree : Nat.Positive.RootDegree} {coefficientBound derivativeBound requested : Rational}
  {current : Nat}

/-- A later retained depth pays the uniform Taylor ceiling at its actual leaf diameter. -/
public theorem taylor_le (paid : EnergyLossRequest box degree coefficientBound derivativeBound requested current)
    {depth : Nat} (later : paid.2.stage ≤ depth) :
    4 * derivativeBound * quarterRadius box.diagonalSq depth ≤ paid.1.val ^ 2 / 2 := by
  have accurate := paid.2.later_accurate later
  rw [Rat.Fraction.Field.mul_comm (4 * derivativeBound), quarterRadius_mul,
    Rat.Fraction.Field.mul_comm box.diagonalSq]
  exact accurate.le

/-- The selected unit tolerance pays the original finite count scale. -/
public theorem lossScale_le (paid : EnergyLossRequest box degree coefficientBound derivativeBound requested current)
    (coefficientNonnegative : 0 ≤ coefficientBound) :
    paid.1.val * energyLossScale box degree coefficientBound ≤ requested := by
  let scale := energyLossScale box degree coefficientBound
  have good : 0 ≤ scale := scale_nonnegative box degree coefficientNonnegative
  have denominator : 0 < 1 + scale := Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) good
  have unit : paid.1.val ≤ requested / (1 + scale) := paid.1.property.1.trans_le (Basic.min_le_right _ _)
  have quotientNonnegative := paid.1.property.2.1.le.trans unit
  have widened : scale ≤ 1 + scale :=
    (show scale = 0 + scale by ring1).trans_le (Arithmetic.add_le_add_right_direct (by decide) scale)
  exact ((Arithmetic.mul_le_mul_of_nonneg_right_direct unit good).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct widened
      quotientNonnegative)).trans_eq
    (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ denominator.ne')

end EnergyLossRequest

variable {polynomial : Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} {cell : Purelib.Polynomial.Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Purelib.Polynomial.Clearance.Box.Region.RegionClearance polynomial cell.box}
  {degree : Nat.Positive.RootDegree} {budget : Budget cell clearance degree}

/-- The full native face count times the exact leaf squared diameter is independent of subdivision depth.

The count is the original retained count on all sheets and both oriented
halves. Its factor four per depth cancels the same leaf diameter divisor.
-/
public theorem triangleCount_mul_diameter (mesh : Mesh budget) :
    (mesh.triangles.length : Rational) * quarterRadius cell.box.diagonalSq budget.depth =
      ((2 * degree.value : Nat) : Rational) * cell.box.diagonalSq := by
  rw [mesh.triangleCount, NatCast.mul, NatCast.pow, quarterRadius]
  have positive : 0 < (4 : Rational) ^ budget.depth := Arithmetic.pow_pos_direct (by decide) _
  calc
    _ = ((2 * degree.value : Nat) : Rational) *
      ((cell.box.diagonalSq / (4 : Rational) ^ budget.depth) * (4 : Rational) ^ budget.depth) := by ring1
    _ = _ := congrArg (fun value => ((2 * degree.value : Nat) : Rational) * value)
      (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne')

/-- Sum the same uniform loss on every actual original face and recover the paid total request.

Any complement of the retained index set has no greater budget. Each
per-face estimate can use the exact leaf squared diameter at the chosen
mesh depth and the same upper bounds supplied to the request.
-/
public theorem energyLoss_sum_le (mesh : Mesh budget) {coefficientBound derivativeBound requested : Rational}
    {current : Nat} (paid : EnergyLossRequest cell.box degree coefficientBound derivativeBound requested current)
    (coefficientNonnegative : 0 ≤ coefficientBound) :
    sumFin (fun _ : Fin mesh.triangles.length =>
      paid.1.val * quarterRadius cell.box.diagonalSq budget.depth * (2 * coefficientBound + 3)) ≤ requested := by
  rw [FiniteSum.Fin.Rational.sum_constant]
  calc
    _ = paid.1.val * ((mesh.triangles.length : Rational) * quarterRadius cell.box.diagonalSq budget.depth) *
      (2 * coefficientBound + 3) := by ring1
    _ = paid.1.val * energyLossScale cell.box degree coefficientBound := by
      rw [mesh.triangleCount_mul_diameter]
      unfold energyLossScale
      ring1
    _ ≤ requested := paid.lossScale_le coefficientNonnegative

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh
