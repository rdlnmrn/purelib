module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Comparison
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # Restaging a directed ordinary primitive segment in its original chart -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_one)
open Purelib.Data.Gaussian.Norm.Bounds (normSq_sub_le_via normSq_sub_symm)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (add_le_add_direct mul_le_mul_of_nonneg_left_direct)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation.Region
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Algebra.FiniteSum.Fin (sumFin)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {ambient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Mesh.Coordinates mesh}
  {position : Mesh.Coordinates.FaceIndex coordinates} {outer inner : Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {query : Mesh.Coordinates.QueryAt budget mesh coordinates position outer inner outerUnit innerUnit}
  {current start : Nat}
  {retained : Mesh.Coordinates.QueryAt.BoundaryPreparation query current start}

set_option cleanup.letToHave false in
/-- Two saved refinements of the same chart have the paid directed primitive increment difference.

At every point of the original segment both polynomials compare to the same
retained sheet query and root observation. The individual model and clock
payments remain indexed by their own tolerances.
-/
public theorem restaged_increment_le {earlierStage laterStage : Nat} {earlierTolerance laterTolerance : Rational}
    (earlier : rows.BoundaryPrimitive retained earlierStage) (later : rows.BoundaryPrimitive retained laterStage)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    (earlierPaid : retained.RefinementBudget earlierTolerance) (laterPaid : retained.RefinementBudget laterTolerance)
    (earlierReady : earlierPaid.refinement.stage ≤ earlierStage) (laterReady : laterPaid.refinement.stage ≤ laterStage)
    (observation : Nat) (observeEarlier : earlierPaid.clock.stage ≤ observation)
    (observeLater : laterPaid.clock.stage ≤ observation)
    (origin finish : Canonical) (originInside : retained.aligned.domain.2.val.Contains origin)
    (finishInside : retained.aligned.domain.2.val.Contains finish) (half : Fin 2)
    (clocks : (time : Rational) → (0 ≤ time ∧ time ≤ 1) →
      {outer : Rational // 0 ≤ outer ∧ outer ≤ 1} × {inner : Rational // 0 ≤ inner ∧ inner ≤ 1})
    (nearby : (time : Rational) → (unit : 0 ≤ time ∧ time ≤ 1) →
      Mesh.Coordinates.QueryAt budget mesh coordinates (position.1, position.2.1, half)
        (clocks time unit).1.val (clocks time unit).2.val (clocks time unit).1.property (clocks time unit).2.property)
    (read : ∀ time unit, (nearby time unit).input.sample 0 = Affine.line origin (finish - origin) time) :
    normSq ((later.primitive.value.eval finish - later.primitive.value.eval origin) -
      (earlier.primitive.value.eval finish - earlier.primitive.value.eval origin)) ≤
      4 * bounds.2.2.val * (earlierTolerance + laterTolerance) * normSq (finish - origin) := by
  let interval : Interval.Bounds := ⟨0, 1, by decide⟩
  let box := retained.aligned.domain.2.val
  let point := Affine.line origin (finish - origin)
  have inside (time : Rational) (unit : interval.Contains time) : box.Contains (point time) :=
    Box.contains_line originInside finishInside unit
  have coefficient (time : Rational) (unit : interval.Contains time) :
      normSq (later.polynomial.eval (point time) - 1 * earlier.polynomial.eval (point time)) ≤
        2 * (bounds.2.2.val * laterTolerance + bounds.2.2.val * earlierTolerance) := by
    let selected := nearby time unit
    let base := selected.input.sample 0
    have baseInside : box.Contains base :=
      Eq.mpr (congrArg box.Contains (read time unit)) (inside time unit)
    let target := sumFin fun row =>
      (rows.val row).eval base * ((selected.geometric.sample observation)⁻¹) ^ (row.val + 1)
    have last := mixed_reading_error_le retained laterPaid bounds selected baseInside
      laterStage later laterReady observation observeLater
    have first := mixed_reading_error_le retained earlierPaid bounds selected baseInside
      earlierStage earlier earlierReady observation observeEarlier
    have reversed := (normSq_sub_symm target (earlier.polynomial.eval base)).trans_le first
    let gap (base : Canonical) := normSq (later.polynomial.eval base - earlier.polynomial.eval base)
    have paid : gap base ≤ _ := (normSq_sub_le_via _ target _).trans
      (mul_le_mul_of_nonneg_left_direct (add_le_add_direct last reversed) (by decide))
    have noSign : normSq (later.polynomial.eval (point time) - 1 * earlier.polynomial.eval (point time)) =
        gap (point time) :=
      congrArg (fun value => normSq (later.polynomial.eval (point time) - value)) (Gaussian.Basic.one_mul _)
    exact noSign.trans_le ((congrArg gap (read time unit)).symm.trans_le paid)
  have estimate := Primitive.Segment.Comparison.DensePrimitive.difference_increment_le
    later.primitive earlier.primitive (1 : Canonical) origin (finish - origin) normSq_one interval
    inside inside _ coefficient (first := 1) (last := 0) (by decide) (by decide)
  have finishRead : point 1 = finish := Affine.line_one _ _
  have originRead : point 0 = origin := Affine.line_zero _ _
  have left : normSq ((later.primitive.value.eval (point 1) - later.primitive.value.eval (point 0)) -
      1 * (earlier.primitive.value.eval (point 1) - earlier.primitive.value.eval (point 0))) =
      normSq ((later.primitive.value.eval finish - later.primitive.value.eval origin) -
        (earlier.primitive.value.eval finish - earlier.primitive.value.eval origin)) := by
    rw [finishRead, originRead, Gaussian.Basic.one_mul]
  have width : (1 - 0 : Rational) ^ 2 = 1 := by decide
  have paid : 2 * (2 * (bounds.2.2.val * laterTolerance + bounds.2.2.val * earlierTolerance)) *
      normSq (finish - origin) * (1 - 0) ^ 2 =
      4 * bounds.2.2.val * (earlierTolerance + laterTolerance) * normSq (finish - origin) := by
    rw [width]
    ring1
  exact left.symm.trans_le (estimate.trans_eq paid)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive
