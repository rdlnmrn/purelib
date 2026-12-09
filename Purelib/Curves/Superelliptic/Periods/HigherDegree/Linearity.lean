module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
import Purelib.Curves.Superelliptic.Differentials.BranchCharts.FixedSlope.Primitive
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.BranchDensity
public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.Primitive.MovingEndpoints
public import Purelib.Polynomial.Dense.Gaussian.Antiderivative.Linearity
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Gaussian.Norm.Sum.Indexed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Polynomial.Dense.Gaussian.PowerSum
import Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Bounds
import Purelib.Tactic.Ring

/-! # Basis linearity and depth-independent uniform primitive slopes

Establishes pointwise linearity of affine, fixed-slope branch, and infinity
density and primitive evaluations over the standard holomorphic differential
basis, and derives coefficient-independent, model-depth-independent Lipschitz
bounds for every normalized direction via Cauchy-Schwarz.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_mul normSq_nonneg)
open Purelib.Data.Gaussian.Norm.Sum.Indexed (normSq_sumFin_le_count_mul_sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Antiderivative
  (denseAntiderivative denseAntiderivative_eval_linear denseAntiderivative_eval_zero)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.PowerSum (polynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Segment.Bounds.DensePrimitive (segment_increment_le)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.Framed (FixedSlopeFrame)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

/-- Kronecker delta on natural numbers via structural `Nat.beq`, avoiding `Decidable` `propext`. -/
@[expose] public def natDelta (first last : Nat) : Canonical :=
  match Nat.beq first last with
  | true => 1
  | false => 0

/-- Standard `j`-th basis vector in `GaussianVector size`. -/
public def basisVector (size : Nat) (basis : Fin size) : GaussianVector size :=
  vectorOfFn fun i => natDelta i.val basis.val

/-- Evaluate the `j`-th basis vector at coordinate `i`. -/
public theorem basisVector_apply {size : Nat} (basis i : Fin size) :
    basisVector size basis i = natDelta i.val basis.val :=
  vectorOfFn_apply _ i

/-- Prepare row polynomials for the `j`-th standard basis differential. -/
public def basisRows {sheets : Nat} (curve : Curve sheets) (basis : Fin curve.differentialDimension) :
    curve.RowPolynomials (basisVector curve.differentialDimension basis) :=
  curve.prepareRowPolynomials (basisVector curve.differentialDimension basis)

/-- Prepare infinity reciprocal charts for the `j`-th standard basis differential. -/
public def basisRetained {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
    (charts : ComponentCoordinates products) (basis : Fin curve.differentialDimension) :
    ReciprocalPreparation charts (basisRows curve basis) 3 :=
  prepareReciprocals charts (basisRows curve basis) 3

/-- Transport a chart parameter between any two `prepareReciprocals` coefficient vectors with identical `.val`. -/
@[expose] public def transportChartParameter {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (start : Nat) {component : Fin products.components.components.length}
    (param : ChartParameter (prepareReciprocals charts firstRows start) component) :
    ChartParameter (prepareReciprocals charts lastRows start) component :=
  ⟨param.val, fun stage =>
    (prepareReciprocals_model_geometry_eq firstRows lastRows charts start 0 component).1 ▸
      param.property stage⟩

/-- Summing `f j * natDelta target.val j.val` over `Fin n` picks out `f target`. -/
private theorem sumFin_delta_eq {n : Nat} (f : Fin n → Canonical) (target : Fin n) :
    sumFin (fun j : Fin n => f j * natDelta target.val j.val) = f target := by
  induction n with
  | zero => exact target.elim0
  | succ n ih =>
    rw [sumFin_succ]
    match target with
    | ⟨0, _⟩ =>
      have head : f ⟨0, Nat.zero_lt_succ n⟩ * natDelta 0 0 = f ⟨0, Nat.zero_lt_succ n⟩ :=
        Gaussian.Basic.mul_one _
      have tailZero : sumFin (fun j : Fin n => f j.succ * natDelta 0 j.succ.val) = 0 :=
        (sumFin_congr fun j => Gaussian.Basic.mul_zero (f j.succ)).trans sumFin_zero
      exact (congrArg₂ (· + ·) head tailZero).trans (Gaussian.Basic.add_zero _)
    | ⟨k + 1, hk⟩ =>
      have headZero : f ⟨0, Nat.zero_lt_succ n⟩ * natDelta (k + 1) 0 = 0 :=
        Gaussian.Basic.mul_zero _
      have tailEq :
          sumFin (fun j : Fin n => f j.succ * natDelta (k + 1) j.succ.val) =
          f ⟨k + 1, hk⟩ :=
        ih (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      exact (congrArg₂ (· + ·) headZero tailEq).trans (Gaussian.Basic.zero_add _)

/-- Every denominator row polynomial evaluates linearly over the standard holomorphic basis. -/
public theorem rowPolynomial_eval_linear {sheets : Nat} {curve : Curve sheets}
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (denominator : Fin (sheets - 1)) (point : Canonical) :
    (rows.val denominator).eval point =
      sumFin (fun basis : Fin curve.differentialDimension =>
        coefficients basis * ((basisRows curve basis).val denominator).eval point) := by
  have lhs := (congrArg (fun p : CoefficientPolynomial => p.eval point) (rows.property denominator)).trans
    (curve.rowPolynomial_eval coefficients denominator point)
  have rhs (basis : Fin curve.differentialDimension) :
      ((basisRows curve basis).val denominator).eval point =
        sumFin (fun idx =>
          natDelta (Differential.ofFamily curve denominator idx).index.val basis.val *
            point ^ idx.val) := by
    have h1 := (congrArg (fun p : CoefficientPolynomial => p.eval point)
      ((basisRows curve basis).property denominator)).trans
      (curve.rowPolynomial_eval (basisVector curve.differentialDimension basis) denominator point)
    exact h1.trans (sumFin_congr fun idx =>
      congrArg (· * point ^ idx.val)
        (basisVector_apply basis (Differential.ofFamily curve denominator idx).index))
  calc
    (rows.val denominator).eval point
      = sumFin (fun idx => coefficients (Differential.ofFamily curve denominator idx).index * point ^ idx.val) := lhs
    _ = sumFin (fun idx =>
          sumFin (fun basis =>
            coefficients basis *
              (natDelta (Differential.ofFamily curve denominator idx).index.val basis.val *
                point ^ idx.val))) := by
        apply sumFin_congr; intro idx
        have pick := sumFin_delta_eq (fun basis => coefficients basis)
          (Differential.ofFamily curve denominator idx).index
        rw [← pick, ← sumFin_mul_right]
        exact sumFin_congr fun basis => by ring1
    _ = sumFin (fun basis =>
          sumFin (fun idx =>
            coefficients basis *
              (natDelta (Differential.ofFamily curve denominator idx).index.val basis.val *
                point ^ idx.val))) := sumFin_swap _
    _ = sumFin (fun basis =>
          coefficients basis * ((basisRows curve basis).val denominator).eval point) := by
        apply sumFin_congr; intro basis
        rw [rhs basis, ← sumFin_mul_left]

/-- Every infinity weighted row polynomial evaluates linearly over the standard holomorphic basis. -/
public theorem infinityRow_eval_linear {sheets : Nat} {curve : Curve sheets}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    (weighted : rows.InfinityRows)
    (basisWeighted : ∀ basis, (basisRows curve basis).InfinityRows)
    (denominator : Fin (sheets - 1)) (point : Canonical) :
    (weighted.val denominator).eval point =
      sumFin (fun basis : Fin curve.differentialDimension =>
        coefficients basis * ((basisWeighted basis).val denominator).eval point) := by
  have lhs := weighted.eval denominator point
  have rhs (basis : Fin curve.differentialDimension) := (basisWeighted basis).eval denominator point
  calc
    (weighted.val denominator).eval point
      = sumFin (fun idx : Fin (curve.differentialCount (denominator.val + 1)) =>
          coefficients (Differential.ofFamily curve denominator idx).index *
            (-(curve.infinityBasePower : Canonical) *
              point ^ (Differential.ofFamily curve denominator idx).infinityOrder)) := lhs
    _ = sumFin (fun idx : Fin (curve.differentialCount (denominator.val + 1)) =>
          sumFin (fun basis =>
            coefficients basis *
              (natDelta (Differential.ofFamily curve denominator idx).index.val basis.val *
                (-(curve.infinityBasePower : Canonical) *
                  point ^ (Differential.ofFamily curve denominator idx).infinityOrder)))) := by
        apply sumFin_congr; intro idx
        have pick := sumFin_delta_eq (fun basis => coefficients basis)
          (Differential.ofFamily curve denominator idx).index
        rw [← pick, ← sumFin_mul_right]
        exact sumFin_congr fun basis => by ring1
    _ = sumFin (fun basis =>
          sumFin (fun idx : Fin (curve.differentialCount (denominator.val + 1)) =>
            coefficients basis *
              (natDelta (Differential.ofFamily curve denominator idx).index.val basis.val *
                (-(curve.infinityBasePower : Canonical) *
                  point ^ (Differential.ofFamily curve denominator idx).infinityOrder)))) := sumFin_swap _
    _ = sumFin (fun basis =>
          coefficients basis * ((basisWeighted basis).val denominator).eval point) := by
        apply sumFin_congr; intro basis
        rw [rhs basis, ← sumFin_mul_left]
        exact sumFin_congr fun idx =>
          congrArg (fun c => coefficients basis * (c *
            (-(curve.infinityBasePower : Canonical) *
              point ^ (Differential.ofFamily curve denominator idx).infinityOrder)))
            (basisVector_apply basis (Differential.ofFamily curve denominator idx).index).symm

/-- Power-sum density polynomials evaluate linearly whenever each row family evaluates linearly. -/
public theorem powerSum_eval_linear {rowCount dim : Nat} (coeffs : Fin dim → Canonical)
    (rows : Data.Vector CoefficientPolynomial rowCount)
    (basisRowsVec : Fin dim → Data.Vector CoefficientPolynomial rowCount)
    (rowLinear : ∀ row point, (rows row).eval point = sumFin (fun j => coeffs j * (basisRowsVec j row).eval point))
    (inverse : CoefficientPolynomial) (point : Canonical) :
    (polynomial rows inverse).eval point =
      sumFin (fun j => coeffs j * (polynomial (basisRowsVec j) inverse).eval point) := by
  rw [Polynomial.Dense.Gaussian.PowerSum.eval]
  calc
    sumFin (fun row : Fin rowCount => (rows row).eval point * (inverse.eval point) ^ (row.val + 1))
      = sumFin (fun row : Fin rowCount =>
          sumFin (fun j => coeffs j * ((basisRowsVec j row).eval point * (inverse.eval point) ^ (row.val + 1)))) := by
        apply sumFin_congr; intro row
        rw [rowLinear row point, ← sumFin_mul_right]
        exact sumFin_congr fun j => by ring1
    _ = sumFin (fun j =>
          sumFin (fun row : Fin rowCount =>
            coeffs j * ((basisRowsVec j row).eval point * (inverse.eval point) ^ (row.val + 1)))) := sumFin_swap _
    _ = sumFin (fun j => coeffs j * (polynomial (basisRowsVec j) inverse).eval point) := by
        apply sumFin_congr; intro j
        rw [Polynomial.Dense.Gaussian.PowerSum.eval, ← sumFin_mul_left]

/-- Fixed-slope branch density polynomials evaluate linearly over the standard holomorphic basis. -/
public theorem polynomialDensity_eval_linear {sheets : Nat} {curve : Curve sheets}
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    {ambient : Box} {track : RootIsolation.Track.Basic.WindingOneTrack curve.polynomial ambient}
    {separation : Polynomial.Dense.Gaussian.Derivative.Separation.Basic.Certificate curve.polynomial ambient}
    {neighborhood : RootIsolation.Track.Inverse.Neighborhood track separation}
    {zeroInside : neighborhood.fibre.box.Contains 0}
    {center : RootIsolation.Owner.Local.Fibre.Neighborhood.Coordinate neighborhood.fibre 0 zeroInside}
    (anchor : RootIsolation.Track.Inverse.Neighborhood.FixedSlopeAnchor center)
    (positive : 0 < sheets) (inverseDepth reciprocalDepth : Nat) (point : Canonical) :
    (rows.polynomialDensity anchor positive inverseDepth reciprocalDepth).eval point =
      sumFin (fun basis : Fin curve.differentialDimension =>
        coefficients basis *
          ((basisRows curve basis).polynomialDensity anchor positive inverseDepth reciprocalDepth).eval point) := by
  let targets := Polynomial.Power.Gaussian.rootPolynomial 0 ⟨sheets, positive⟩
  let model := anchor.approximation targets inverseDepth
  let factor := (anchor.inverseDerivative model reciprocalDepth).eval point
  have expand (c : GaussianVector curve.differentialDimension) (r : curve.RowPolynomials c) :
      (r.polynomialDensity anchor positive inverseDepth reciprocalDepth).eval point =
        (sheets : Canonical) *
          (sumFin (fun row : Fin (sheets - 1) =>
            (r.val row).eval (model.eval point) * point ^ (sheets - 1 - (row.val + 1))) * factor) := by
    have h1 := Curve.RowPolynomials.polynomialDensity_eval r anchor positive inverseDepth reciprocalDepth point
    have h2 := curve.clearedPolynomial_eval c r (model.eval point) point
    have h3 :
        sumFin (fun row : Fin (sheets - 1) =>
          (curve.rowPolynomial c row).eval (model.eval point) * point ^ (sheets - 1 - (row.val + 1))) =
        sumFin (fun row : Fin (sheets - 1) =>
          (r.val row).eval (model.eval point) * point ^ (sheets - 1 - (row.val + 1))) :=
      sumFin_congr fun row =>
        congrArg (· * point ^ (sheets - 1 - (row.val + 1)))
          (congrArg (fun p : CoefficientPolynomial => p.eval (model.eval point)) (r.row_eq row)).symm
    exact h1.trans (congrArg (fun s => (sheets : Canonical) * (s * factor)) (h2.trans h3))
  rw [expand coefficients rows]
  calc
    (sheets : Canonical) *
        (sumFin (fun row : Fin (sheets - 1) =>
          (rows.val row).eval (model.eval point) * point ^ (sheets - 1 - (row.val + 1))) * factor)
      = sumFin (fun row : Fin (sheets - 1) =>
          sumFin (fun basis =>
            coefficients basis *
              ((sheets : Canonical) *
                (((basisRows curve basis).val row).eval (model.eval point) *
                  point ^ (sheets - 1 - (row.val + 1)) * factor)))) := by
        rw [← sumFin_mul_right, ← sumFin_mul_left]
        apply sumFin_congr; intro row
        rw [rowPolynomial_eval_linear rows row (model.eval point), ← sumFin_mul_right, ← sumFin_mul_right,
          ← sumFin_mul_left]
        exact sumFin_congr fun basis => by ring1
    _ = sumFin (fun basis =>
          sumFin (fun row : Fin (sheets - 1) =>
            coefficients basis *
              ((sheets : Canonical) *
                (((basisRows curve basis).val row).eval (model.eval point) *
                  point ^ (sheets - 1 - (row.val + 1)) * factor)))) := sumFin_swap _
    _ = sumFin (fun basis =>
          coefficients basis *
            ((basisRows curve basis).polynomialDensity anchor positive inverseDepth reciprocalDepth).eval point) := by
        apply sumFin_congr; intro basis
        rw [expand _ (basisRows curve basis), ← sumFin_mul_right, ← sumFin_mul_left, ← sumFin_mul_left]

/-- Cauchy-Schwarz density bound from per-basis density ceilings for any normalized direction. -/
public theorem normalized_linear_density_bound {dim : Nat} {coeffs : GaussianVector dim}
    (bounded : ∀ basis : Fin dim, normSq (coeffs basis) ≤ 2)
    (value : Canonical) (basisValues : Fin dim → Canonical) (basisCeilings : Fin dim → Rational)
    (linear : value = sumFin (fun j => coeffs j * basisValues j))
    (eachBound : ∀ j, normSq (basisValues j) ≤ basisCeilings j) :
    normSq value ≤ 2 * (dim : Rational) * sumFin basisCeilings := by
  have termLe (j : Fin dim) : normSq (coeffs j * basisValues j) ≤ 2 * basisCeilings j := by
    rw [normSq_mul]
    have bNonneg : 0 ≤ normSq (basisValues j) := normSq_nonneg _
    exact Arithmetic.mul_le_mul_direct (bounded j) (eachBound j) bNonneg (by decide)
  have cs := normSq_sumFin_le_count_mul_sumFin (fun j => coeffs j * basisValues j)
    (fun j => 2 * basisCeilings j) termLe
  rw [sumFin_mul_left] at cs
  exact (congrArg normSq linear).trans_le (cs.trans_eq (by ring1))

/-- Depth-independent, normalized-direction-independent Lipschitz slope on one fixed-slope branch cap. -/
public def uniformCapSlope {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    (branch : Fin curve.polynomial.natDegree) : Rational :=
  let support := (frame.get branch).support
  4 * (curve.differentialDimension : Rational) *
    sumFin (fun basis => support.densityValueCeiling (basisRows curve basis))

/-- Every branch's depth-independent uniform cap slope is nonnegative. -/
public theorem uniformCapSlope_nonnegative {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    (branch : Fin curve.polynomial.natDegree) : 0 ≤ uniformCapSlope frame branch := by
  let support := (frame.get branch).support
  have sumNonneg : 0 ≤ sumFin (fun basis => support.densityValueCeiling (basisRows curve basis)) :=
    (sumFin_zero (n := curve.differentialDimension) (K := Rational)).symm.trans_le
      (sumFin_le fun basis => support.densityValueCeiling_nonnegative (basisRows curve basis))
  exact Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) (Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)))
    sumNonneg

/-- Every normalized direction at any finite cap model depth obeys the depth-independent cap Lipschitz slope. -/
public theorem fixedSlope_increment_le_uniformCapSlope {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    (branch : Fin curve.polynomial.natDegree)
    {coefficients : GaussianVector curve.differentialDimension}
    (bounded : ∀ basis, normSq (coefficients basis) ≤ 2)
    (rows : curve.RowPolynomials coefficients) (depth : Nat)
    {first last : Canonical}
    (firstIn : (frame.get branch).support.cap.box.Contains first)
    (lastIn : (frame.get branch).support.cap.box.Contains last) :
    let support := (frame.get branch).support
    let primitive := DensePrimitive.ofPolynomial
      (rows.polynomialDensity support.anchor support.cap.neighborhoods.sheetsPositive (2 * depth) depth)
      support.cap.box
    normSq (primitive.value.eval last - primitive.value.eval first) ≤
      uniformCapSlope frame branch * normSq (last - first) := by
  intro support primitive
  let densityBound := 2 * (curve.differentialDimension : Rational) *
    sumFin (fun basis => support.densityValueCeiling (basisRows curve basis))
  let interval : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  have lineIn (t : Rational) (ht : interval.Contains t) :
      support.cap.box.Contains (Affine.line first (last - first) t) :=
    Box.contains_line firstIn lastIn ht
  have seg := segment_increment_le primitive first (last - first) interval lineIn densityBound
    (fun t ht => normalized_linear_density_bound bounded _
      (fun basis => ((basisRows curve basis).polynomialDensity support.anchor
        support.cap.neighborhoods.sheetsPositive (2 * depth) depth).eval (Affine.line first (last - first) t))
      (fun basis => support.densityValueCeiling (basisRows curve basis))
      (polynomialDensity_eval_linear rows support.anchor support.cap.neighborhoods.sheetsPositive
        (2 * depth) depth (Affine.line first (last - first) t))
      (fun basis => support.density_value_le (basisRows curve basis) (lineIn t ht) depth))
    (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero] at seg
  exact seg.trans_eq (by dsimp only [uniformCapSlope, densityBound]; ring1)

/-- Depth-independent, normalized-direction-independent Lipschitz slope across all infinity charts. -/
public def uniformDiskSlope {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
    (charts : ComponentCoordinates products) : Rational :=
  maximum fun component : Fin products.components.components.length =>
    4 * (curve.differentialDimension : Rational) *
      sumFin (fun basis : Fin curve.differentialDimension =>
        let retained := basisRetained charts basis
        retained.movingCoefficientBound component (retained.prepareMixed component 0))

/-- The depth-independent uniform infinity-disk slope is nonnegative. -/
public theorem uniformDiskSlope_nonnegative {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products) :
    0 ≤ uniformDiskSlope charts :=
  maximum_nonnegative _

/-- Every normalized direction at any infinity model stage obeys the depth-independent disk Lipschitz slope. -/
public theorem disk_increment_le_uniformDiskSlope {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {coefficients : GaussianVector curve.differentialDimension}
    (bounded : ∀ basis, normSq (coefficients basis) ≤ 2)
    (rows : curve.RowPolynomials coefficients)
    (component : Fin products.components.components.length) (modelStage : Nat)
    {first last : Canonical}
    (firstIn : ((prepareReciprocals charts rows 3).seed component).domain.Contains first)
    (lastIn : ((prepareReciprocals charts rows 3).seed component).domain.Contains last) :
    let retained := prepareReciprocals charts rows 3
    let mixed := retained.prepareMixed component modelStage
    normSq (mixed.primitive.value.eval last - mixed.primitive.value.eval first) ≤
      uniformDiskSlope charts * normSq (last - first) := by
  intro retained mixed
  let box := (retained.seed component).domain
  let densityBound := 2 * (curve.differentialDimension : Rational) *
    sumFin (fun basis : Fin curve.differentialDimension =>
      let bRet := basisRetained charts basis
      bRet.movingCoefficientBound component (bRet.prepareMixed component 0))
  let interval : Purelib.Data.Rat.Interval.Bounds := ⟨0, 1, by decide⟩
  have lineIn (t : Rational) (ht : interval.Contains t) :
      box.Contains (Affine.line first (last - first) t) :=
    Box.contains_line firstIn lastIn ht
  have seg := segment_increment_le mixed.primitive first (last - first) interval lineIn densityBound
    (fun t ht => by
      let z := Affine.line first (last - first) t
      have zIn : box.Contains z := lineIn t ht
      have invEq (basis : Fin curve.differentialDimension) :
          (mixed.model.value : CoefficientPolynomial) =
            ((basisRetained charts basis).prepareMixed component modelStage).model.value := by
        have h1 : mixed.model.value =
            ((retained.seed component).model.refinePower retained.constants.inverse
              retained.constants.inverse_eq modelStage).value :=
          congrArg (fun m => m.value) mixed.1.property
        have h2 : ((basisRetained charts basis).prepareMixed component modelStage).model.value =
            (((basisRetained charts basis).seed component).model.refinePower
              (basisRetained charts basis).constants.inverse
              (basisRetained charts basis).constants.inverse_eq modelStage).value :=
          congrArg (fun m => m.value) ((basisRetained charts basis).prepareMixed component modelStage).1.property
        exact h1.trans ((prepareReciprocals_model_geometry_eq rows (basisRows curve basis) charts 3
          modelStage component).2.trans h2.symm)
      have polyLinear : mixed.polynomial.eval z =
          sumFin (fun basis => coefficients basis *
            ((basisRetained charts basis).prepareMixed component modelStage).polynomial.eval z) := by
        have hMain : mixed.polynomial = polynomial retained.weighted.val mixed.model.value := mixed.polynomial_eq
        rw [hMain]
        have hPS := powerSum_eval_linear coefficients retained.weighted.val
          (fun basis => (basisRetained charts basis).weighted.val)
          (fun row pt => infinityRow_eval_linear retained.weighted (fun b => (basisRetained charts b).weighted) row pt)
          mixed.model.value z
        refine hPS.trans (sumFin_congr fun basis => ?_)
        have bMain := ((basisRetained charts basis).prepareMixed component modelStage).polynomial_eq
        rw [bMain, invEq basis]
      refine normalized_linear_density_bound bounded _ _ _ polyLinear (fun basis => ?_)
      have bIn : ((basisRetained charts basis).seed component).domain.Contains z :=
        (prepareReciprocals_model_geometry_eq rows (basisRows curve basis) charts 3 0 component).1 ▸ zIn
      exact (basisRetained charts basis).mixed_coefficient_le_movingBound component
        ((basisRetained charts basis).prepareMixed component 0)
        ((basisRetained charts basis).prepareMixed component modelStage) bIn)
    (first := 1) (last := 0) (by decide) (by decide)
  rw [Affine.line_one, Affine.line_zero] at seg
  have slopeLe : 2 * densityBound ≤ uniformDiskSlope charts := by
    have hEq : 2 * densityBound =
        4 * (curve.differentialDimension : Rational) *
          sumFin (fun basis : Fin curve.differentialDimension =>
            let bRet := basisRetained charts basis
            bRet.movingCoefficientBound component (bRet.prepareMixed component 0)) := by
      dsimp only [densityBound]; ring1
    exact hEq.le.trans (le_maximum _ component)
  have rhsEq : 2 * densityBound * normSq (last - first) * (1 - 0) ^ 2 = (2 * densityBound) * normSq (last - first) := by
    ring1
  exact seg.trans (rhsEq.le.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct slopeLe (normSq_nonneg _)))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
