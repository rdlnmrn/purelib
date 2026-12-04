module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Polynomial.Multivariate.Rational.Bounds
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
import Purelib.Geometry.Space.Box.Tetrahedra
import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Tactic.Ring

/-! # Geometric refinement of one retained lifted face sample

Two finite depths on the exact same face at the same parameter use the
same original fiber. Its coordinate displacements carry the bracket's
geometric allowance through to the original cached polynomial jet.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_nonneg)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- A common squared coordinate allowance from an original bracket depth on the same fiber. -/
public def coordinateAllowanceSq (lifted : FaceLift prepared index weights) (depth : Nat) : Rational :=
  quarterRadius (lifted.crossing.interval.width ^ 2) depth *
    maximum (fun axis => (fiberDisplacement lifted.fiber lifted.vertices axis) ^ 2)

/-- The original geometric factor and the squared displacement maximum are nonnegative. -/
public theorem coordinateAllowanceSq_nonneg (lifted : FaceLift prepared index weights) (depth : Nat) :
    0 ≤ lifted.coordinateAllowanceSq depth :=
  Arithmetic.mul_nonneg_direct (quarterRadius_nonneg (Arithmetic.sq_nonneg_direct _) depth)
    (maximum_nonnegative _)

/-- A common bound for the squared original coordinates of the leaf containing the lift. -/
public def coordinateRadiusSq (lifted : FaceLift prepared index weights) : Rational :=
  maximum (fun axis => ((input.partition.leaves.get (divNat lifted.cell)).axis axis).squareBound)

namespace CrossingSample

variable {lifted : FaceLift prepared index weights} {firstDepth lastDepth : Nat}

/-- The actual retained point belongs to the original leaf of its exact tetrahedral fiber. -/
public theorem in_leaf (sample : lifted.CrossingSample firstDepth) :
    (input.partition.leaves.get (divNat lifted.cell)).Contains sample.point := by
  intro axis
  rw [sample.point_eq]
  exact (input.partition.leaves.get (divNat lifted.cell)).tetrahedron_contains
    (modNat lifted.cell) sample.barycentric axis

/-- The two exact lower-endpoint clocks satisfy their original squared bracket contraction. -/
public theorem clock_gap_sq_le (first : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth) :
    (last.bracket.interval.lower - first.bracket.interval.lower) ^ 2 ≤
      quarterRadius (lifted.crossing.interval.width ^ 2) firstDepth := by
  have nested := lifted.crossing.refine_latest_refines_between ordered
  rw [← first.bracket_eq, ← last.bracket_eq] at nested
  have nonnegative := Arithmetic.sub_nonneg_direct nested.1
  have small := Arithmetic.sub_le_sub_right_direct (last.bracket.interval.valid.trans nested.2)
    first.bracket.interval.lower
  have width := lifted.crossing.refine_latest_width_sq firstDepth
  rw [← first.bracket_eq] at width
  exact (Arithmetic.pow_le_pow_direct nonnegative small 2).trans_eq width

/-- Every actual between-depth coordinate gap uses exactly the same original fiber displacement. -/
public theorem point_gap_eq (first : lifted.CrossingSample firstDepth) (last : lifted.CrossingSample lastDepth)
    (axis : Fin 3) :
    last.point axis - first.point axis = (last.bracket.interval.lower - first.bracket.interval.lower) *
      fiberDisplacement lifted.fiber lifted.vertices axis := by
  rw [last.point_eq, first.point_eq, last.barycentric_eq, first.barycentric_eq]
  rw [lifted.fiber.atTime_affine, lifted.fiber.atTime_affine]
  rw [fiberDisplacement_original]
  ring1

/-- The geometric allowance bounds every squared original coordinate gap between these retained samples. -/
public theorem point_gap_sq_le (first : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth) (axis : Fin 3) :
    (last.point axis - first.point axis) ^ 2 ≤ lifted.coordinateAllowanceSq firstDepth := by
  rw [first.point_gap_eq last axis, Purelib.Data.Rat.Fraction.Field.mul_pow_direct]
  unfold coordinateAllowanceSq
  exact Arithmetic.mul_le_mul_direct (first.clock_gap_sq_le last ordered)
    (le_maximum (fun direction => (fiberDisplacement lifted.fiber lifted.vertices direction) ^ 2) axis)
    (Arithmetic.sq_nonneg_direct _)
    (quarterRadius_nonneg (Arithmetic.sq_nonneg_direct _) firstDepth)

/-- Every actual finite sample's squared coordinate lies within the same retained leaf radius. -/
public theorem point_sq_le (sample : lifted.CrossingSample firstDepth) (axis : Fin 3) :
    sample.point axis ^ 2 ≤ lifted.coordinateRadiusSq := by
  let child := input.partition.leaves.get (divNat lifted.cell)
  have inside := Purelib.Data.Rat.Interval.Bounds.sq_le_squareBound (interval := child.axis axis) (sample.in_leaf axis)
  exact inside.trans (le_maximum (fun axis => (child.axis axis).squareBound) axis)

/-- The genuine sparse polynomial coefficients pay their exact between-depth change at the original points. -/
public theorem polynomial_gap_sq_le (first : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth)
    (polynomial : Sparse Rational 3) :
    (polynomial.eval last.point - polynomial.eval first.point) ^ 2 ≤
      (Sparse.Bounds.bounds polynomial lifted.coordinateRadiusSq).slope * lifted.coordinateAllowanceSq firstDepth :=
  Sparse.Bounds.difference_sq_le polynomial lifted.coordinateRadiusSq (lifted.coordinateAllowanceSq firstDepth)
    (maximum_nonnegative _) (lifted.coordinateAllowanceSq_nonneg firstDepth) last.point first.point
    last.point_sq_le first.point_sq_le (first.point_gap_sq_le last ordered)

/-- The original first derivative cache has the same finite geometric between-depth bound. -/
public theorem firstDerivative_gap_sq_le (first : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth)
    (derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))) (axis : Fin 3) :
    let polynomial := derivatives.polynomials.get axis
    (polynomial.eval last.point - polynomial.eval first.point) ^ 2 ≤
      (Sparse.Bounds.bounds polynomial lifted.coordinateRadiusSq).slope * lifted.coordinateAllowanceSq firstDepth :=
  first.polynomial_gap_sq_le last ordered (derivatives.polynomials.get axis)

/-- The original ordered Hessian cache has the same finite geometric between-depth bound. -/
public theorem secondDerivative_gap_sq_le (first : lifted.CrossingSample firstDepth)
    (last : lifted.CrossingSample lastDepth) (ordered : firstDepth ≤ lastDepth)
    {derivatives : DerivativeRanges equation (input.partition.leaves.get (divNat lifted.cell))}
    (jet : PolynomialJet derivatives) (row column : Fin 3) :
    let polynomial := (jet.seconds.get row).get column
    (polynomial.eval last.point - polynomial.eval first.point) ^ 2 ≤
      (Sparse.Bounds.bounds polynomial lifted.coordinateRadiusSq).slope * lifted.coordinateAllowanceSq firstDepth :=
  first.polynomial_gap_sq_le last ordered ((jet.seconds.get row).get column)

end CrossingSample
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
