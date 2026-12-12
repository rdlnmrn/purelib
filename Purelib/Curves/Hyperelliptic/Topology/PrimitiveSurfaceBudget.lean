module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Algebra.NatCast
import Purelib.Algebra.Field.ExplicitField
import Purelib.LinearAlgebra.Gaussian.CoefficientNorm
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Integration.Energy.AffineTriangle
import Purelib.Polynomial.Geometry.EvaluationLower

public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
import Purelib.Data.Gaussian.Basic
import Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.Integration.PrimitiveBasis
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Roots.SquareRoot.Continuation.CertifiedSquareRoot
import Mathlib.Order.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Fraction.Order

@[expose] public section

/-!
# Nested accuracy selection for primitive surface meshes

Choose a coefficient-independent surface tolerance. The cached preflight
Taylor ceiling fixes the spatial depth independently of the inverse-root
index. The final per-face allowance pays the actual `2 * 4^depth` triangles;
neither selection needs to inspect the refined primitive coefficients.
-/

namespace Purelib.Curves.Hyperelliptic.Topology

namespace PrimitiveSurfaceBudget

open Purelib.Data.Rat in
/-- The rational coordinate carrier of the retained surface error budgets. -/
private abbrev Coordinate := Fraction.Rational

end PrimitiveSurfaceBudget

open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy
    (TriangleProductBudget)
open _root_.Purelib.Curves.Hyperelliptic.Integration (PrimitiveBasis)
open _root_.Purelib.Curves.Hyperelliptic.Integration.PrimitiveBasis (PrimitiveBasisPreflight Coefficients)
open Purelib.Curves.Hyperelliptic.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Approximation.InverseRootPolynomial
    (Coordinate Gaussian Polynomial Box half correction
  residualStep correction_residual residualStep_contracts Model)

open Purelib.Data.Gaussian.Basic.Canonical

namespace PrimitiveSurfaceBudget

open Purelib.Data.Rat in
/-- A positive tolerance at most one that pays the original coefficient-and-diameter target.

The retained inequality bounds twice the diameter times the coefficient factor times the exact tolerance by the
requested positive target. -/
structure SurfaceTolerance (coefficientScale diameter target : Fraction.Rational) where
  /-- The retained positive geometric tolerance for the original surface target. -/ epsilon : Fraction.Rational
  /-- The exact retained tolerance is strictly positive. -/ positive : 0 < epsilon
  /-- The retained tolerance is at most one. -/ le_one : epsilon ≤ 1
  /-- The original coefficient-and-diameter scale times this tolerance is below the target. -/ accurate : 2 * diameter *
    (2 * coefficientScale + 3) * epsilon < target

constructive_injectivity SurfaceTolerance

end PrimitiveSurfaceBudget

namespace PrimitiveSurfaceBudget.SurfaceTolerance

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- Find a geometric quarter tolerance paying the original finite surface target.

The explicit search uses the exact coefficient and diameter scale plus one, retaining positivity, the unit bound and the
strict target payment. -/
def build (coefficientScale diameter target : Fraction.Rational)
    (coefficientNonnegative : 0 ≤ coefficientScale) (diameterNonnegative : 0 ≤ diameter) (targetPositive : 0 < target) :
    SurfaceTolerance coefficientScale diameter target := by
  let scale := 2 * diameter * (2 * coefficientScale + 3)
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) diameterNonnegative)
    (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) coefficientNonnegative) (by decide))
  have denominatorPositive : 0 < scale + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct scaleNonnegative
    (by decide)
  let threshold := target / (scale + 1)
  have thresholdPositive : 0 < threshold := Field.div_pos_direct targetPositive denominatorPositive
  let index := Geometric.Search.firstQuarterBelow 1 0 threshold
  let epsilon := quarterRadius 1 index
  have positive : 0 < epsilon := quarterRadius_pos (by decide) index
  have accurate : epsilon < threshold := Geometric.Search.firstQuarterBelow_accurate 1 (by decide) 0 threshold
    thresholdPositive
  have paid : epsilon * (scale + 1) < target := (Field.lt_div_iff_pos denominatorPositive).mp accurate
  exact
    { epsilon := epsilon
      positive := positive
      le_one := quarterRadius_le_scale (by decide) index
      accurate := by
        calc
          scale * epsilon ≤ (scale + 1) * epsilon :=
            Arithmetic.mul_le_mul_of_nonneg_right_direct (by
              calc
                scale = scale + 0 := by ring1
                _ ≤ scale + 1 := Arithmetic.add_le_add_direct (Basic.le_refl scale) (by
                  decide)) positive.le
          _ = epsilon * (scale + 1) := by ring1
          _ < target := paid }

end PrimitiveSurfaceBudget.SurfaceTolerance

section

open Purelib.Approximation.Rational
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Readings

/-- Retained geometric subdivision depth, leaf diameter, triangle product budgets and face budget. -/
structure PrimitiveSurfaceFaceData (coefficientScale epsilon : Fraction.Rational) where
  /-- The retained geometric subdivision depth. -/
  depth : Nat
  /-- The cached original diameter after its geometric quarter refinement. -/
  leafDiameter : Fraction.Rational
  /-- The uniform product budgets indexed by the exact original coefficient, tolerance and leaf diameter. -/
  products : TriangleProductBudget (coefficientScale * leafDiameter) (coefficientScale * leafDiameter)
    (2 * epsilon ^ 2 * leafDiameter) (2 * epsilon ^ 2 * leafDiameter)
  /-- The cached sum of the original uniform face product budgets. -/
  faceBudget : Fraction.Rational

/-- Positivity, preflight-scale retention and reading-accuracy laws for a primitive surface budget. -/
structure PrimitiveSurfaceBasisLaws {polynomial : Polynomial} {siteCount count : Nat}
    {patch : ContinuedNeighborhood polynomial siteCount} (preflight : PrimitiveBasisPreflight patch count)
    (diameter target : Fraction.Rational)
    (tolerance : _root_.Purelib.Curves.Hyperelliptic.Topology.PrimitiveSurfaceBudget.SurfaceTolerance
      preflight.coefficientScale diameter target)
    (index : Nat) (basis : PrimitiveBasis patch index count) : Prop where
  /-- The original squared-diameter allowance is nonnegative. -/
  diameter_nonnegative : 0 ≤ diameter
  /-- The requested original surface target is strictly positive. -/
  target_positive : 0 < target
  /-- The basis retains the exact original preflight coefficient scale. -/
  coefficientScale_eq : basis.coefficientScale = preflight.coefficientScale
  /-- The basis retains the exact original preflight reading scale. -/
  readingScale_eq : basis.readingScale = preflight.readingScale
  /-- The basis retains the exact original preflight Taylor scale. -/
  taylorScale_eq : basis.taylorScale = preflight.taylorScale
  /-- The retained reading allowance is at most the exact tolerance squared. -/
  reading_small : quarterRadius basis.readingScale index ≤ tolerance.epsilon ^ 2

/-- Leaf-diameter, Taylor-accuracy and uniform face-budget payment laws for a primitive surface budget. -/
structure PrimitiveSurfaceFaceLaws (coefficientScale taylorScale diameter epsilon : Fraction.Rational)
    (face : PrimitiveSurfaceFaceData coefficientScale epsilon) : Prop where
  /-- The leaf diameter is exactly the original diameter's quarter radius at the retained depth. -/
  leafDiameter_eq : face.leafDiameter = quarterRadius diameter face.depth
  /-- The retained Taylor scale times that exact leaf diameter is at most tolerance squared. -/
  taylor_small : taylorScale * face.leafDiameter ≤ epsilon ^ 2
  /-- The face budget is exactly its first, second and mixed retained product sum. -/
  faceBudget_eq : face.faceBudget = face.products.first + face.products.second + face.products.mixed
  /-- The original face budget is paid by the retained tolerance, leaf diameter and coefficient factor. -/
  faceBudget_le : face.faceBudget ≤ epsilon * face.leafDiameter * (2 * coefficientScale + 3)

/-- A retained primitive basis with paid reading accuracy, subdivision depth and uniform face budgets.

The original preflight fixes coefficient, reading and Taylor scales. Separate searches retain the reading index and leaf
diameter, with certificates paying both errors and the original total surface target. -/
structure PrimitiveSurfaceBudget {polynomial : Polynomial} {siteCount count : Nat}
    {patch : ContinuedNeighborhood polynomial siteCount} (preflight : PrimitiveBasisPreflight patch count)
    (diameter target : Fraction.Rational) where
  /-- The retained tolerance indexed by the original preflight coefficient scale, diameter and target. -/
  tolerance :
    _root_.Purelib.Curves.Hyperelliptic.Topology.PrimitiveSurfaceBudget.SurfaceTolerance preflight.coefficientScale
      diameter target
  /-- The retained primitive reading refinement index. -/
  index : Nat
  /-- The exact primitive basis at this original patch and retained reading index. -/
  basis : PrimitiveBasis patch index count
  /-- Retained geometric subdivision depth, leaf diameter, triangle product budgets and face budget. -/
  face : PrimitiveSurfaceFaceData preflight.coefficientScale tolerance.epsilon
  /-- Positivity, preflight-scale retention and reading-accuracy laws. -/
  basisLaws : PrimitiveSurfaceBasisLaws preflight diameter target tolerance index basis
  /-- Leaf-diameter, Taylor-accuracy and uniform face-budget payment laws. -/
  faceLaws : PrimitiveSurfaceFaceLaws preflight.coefficientScale basis.taylorScale diameter tolerance.epsilon face

constructive_injectivity PrimitiveSurfaceBudget

end

namespace PrimitiveSurfaceBudget

variable {polynomial : Polynomial} {siteCount count : Nat} {patch : ContinuedNeighborhood polynomial siteCount}
  {preflight : PrimitiveBasisPreflight patch count} {diameter target : Data.Rat.Fraction.Rational}

section

open Purelib.Approximation.Rational
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Readings

/-- The retained geometric subdivision depth. -/
abbrev depth (budget : PrimitiveSurfaceBudget preflight diameter target) : Nat :=
  budget.face.depth

/-- The cached original diameter after its geometric quarter refinement. -/
abbrev leafDiameter (budget : PrimitiveSurfaceBudget preflight diameter target) : Fraction.Rational :=
  budget.face.leafDiameter

/-- The uniform product budgets indexed by the exact original coefficient, tolerance and leaf diameter. -/
abbrev products (budget : PrimitiveSurfaceBudget preflight diameter target) :
    TriangleProductBudget (preflight.coefficientScale * budget.leafDiameter)
      (preflight.coefficientScale * budget.leafDiameter)
      (2 * budget.tolerance.epsilon ^ 2 * budget.leafDiameter)
      (2 * budget.tolerance.epsilon ^ 2 * budget.leafDiameter) :=
  budget.face.products

/-- The cached sum of the original uniform face product budgets. -/
abbrev faceBudget (budget : PrimitiveSurfaceBudget preflight diameter target) : Fraction.Rational :=
  budget.face.faceBudget

/-- The original squared-diameter allowance is nonnegative. -/
theorem diameter_nonnegative (budget : PrimitiveSurfaceBudget preflight diameter target) : 0 ≤ diameter :=
  budget.basisLaws.diameter_nonnegative

/-- The requested original surface target is strictly positive. -/
theorem target_positive (budget : PrimitiveSurfaceBudget preflight diameter target) : 0 < target :=
  budget.basisLaws.target_positive

/-- The basis retains the exact original preflight coefficient scale. -/
theorem coefficientScale_eq (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.basis.coefficientScale = preflight.coefficientScale :=
  budget.basisLaws.coefficientScale_eq

/-- The basis retains the exact original preflight reading scale. -/
theorem readingScale_eq (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.basis.readingScale = preflight.readingScale :=
  budget.basisLaws.readingScale_eq

/-- The basis retains the exact original preflight Taylor scale. -/
theorem taylorScale_eq (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.basis.taylorScale = preflight.taylorScale :=
  budget.basisLaws.taylorScale_eq

/-- The retained reading allowance is at most the exact tolerance squared. -/
theorem reading_small (budget : PrimitiveSurfaceBudget preflight diameter target) :
    quarterRadius budget.basis.readingScale budget.index ≤ budget.tolerance.epsilon ^ 2 :=
  budget.basisLaws.reading_small

/-- The leaf diameter is exactly the original diameter's quarter radius at the retained depth. -/
theorem leafDiameter_eq (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.leafDiameter = quarterRadius diameter budget.depth :=
  budget.faceLaws.leafDiameter_eq

/-- The retained Taylor scale times that exact leaf diameter is at most tolerance squared. -/
theorem taylor_small (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.basis.taylorScale * budget.leafDiameter ≤ budget.tolerance.epsilon ^ 2 :=
  budget.faceLaws.taylor_small

/-- The face budget is exactly its first, second and mixed retained product sum. -/
theorem faceBudget_eq (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.faceBudget = budget.products.first + budget.products.second + budget.products.mixed :=
  budget.faceLaws.faceBudget_eq

/-- The original face budget is paid by the retained tolerance, leaf diameter and coefficient factor. -/
theorem faceBudget_le (budget : PrimitiveSurfaceBudget preflight diameter target) :
    budget.faceBudget ≤ budget.tolerance.epsilon * budget.leafDiameter * (2 * preflight.coefficientScale + 3) :=
  budget.faceLaws.faceBudget_le

end

open Purelib.Algebra in
open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- Multiplying a geometric quarter radius by a scale equals the quarter radius of the scaled original diameter. -/
private theorem quarterRadius_mul (scale diameter : Fraction.Rational) (depth : Nat) :
    scale * quarterRadius diameter depth = quarterRadius (scale * diameter) depth := by
  simp only [quarterRadius, Field.ExplicitField.div_eq_mul_inv]
  ring1

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- Acquire the original primitive basis and uniform surface budget by explicit finite geometric searches.

The positive target fixes one tolerance; independent reading and Taylor searches produce a retained index and depth.
Product and face budgets use those exact cached scales and leaf diameter. -/
def acquire (preflight : PrimitiveBasisPreflight patch count) (diameter target : Fraction.Rational)
    (diameterNonnegative : 0 ≤ diameter) (targetPositive : 0 < target) :
    PrimitiveSurfaceBudget preflight diameter target :=
  let tolerance := SurfaceTolerance.build preflight.coefficientScale diameter target
    preflight.coefficientScale_nonnegative diameterNonnegative targetPositive
  have squaredPositive := Arithmetic.pow_pos_direct tolerance.positive 2
  let index := Geometric.Search.firstQuarterBelow preflight.readingScale 0 (tolerance.epsilon ^ 2)
  let depth := Geometric.Search.firstQuarterBelow (preflight.taylorScale * diameter) 0 (tolerance.epsilon ^ 2)
  let basis := PrimitiveBasis.ofPreflight preflight index
  let leafDiameter := quarterRadius diameter depth
  let products := TriangleProductBudget.uniform preflight.coefficientScale tolerance.epsilon leafDiameter
    preflight.coefficientScale_nonnegative tolerance.positive.le tolerance.le_one (quarterRadius_nonneg
      diameterNonnegative depth)
  { tolerance := tolerance
    index := index
    basis := basis
    face :=
      { depth := depth
        leafDiameter := leafDiameter
        products := products
        faceBudget := products.first + products.second + products.mixed }
    basisLaws :=
      { diameter_nonnegative := diameterNonnegative
        target_positive := targetPositive
        coefficientScale_eq := rfl
        readingScale_eq := rfl
        taylorScale_eq := rfl
        reading_small := (Geometric.Search.firstQuarterBelow_accurate preflight.readingScale
          preflight.readingScale_nonnegative 0 _ squaredPositive).le }
    faceLaws :=
      { leafDiameter_eq := rfl
        taylor_small := by
          rw [quarterRadius_mul]
          exact (Geometric.Search.firstQuarterBelow_accurate _
            (Arithmetic.mul_nonneg_direct basis.taylorScale_nonnegative diameterNonnegative) 0 _
              squaredPositive).le
        faceBudget_eq := rfl
        faceBudget_le := by apply le_of_eq; dsimp only [products, TriangleProductBudget.uniform]; ring1 } }

section
open Purelib.Approximation.Rational
/-- Advance the original retained basis index while preserving its tolerance, depth and exact face budgets.

A later index only decreases the reading allowance; the original preflight scales and Taylor certificate keep the same
geometric subdivision and product data. -/
def refineIndex (budget : PrimitiveSurfaceBudget preflight diameter target) (index : Nat)
    (later : budget.index ≤ index) : PrimitiveSurfaceBudget preflight diameter target where
  tolerance := budget.tolerance
  index := index
  basis := PrimitiveBasis.ofPreflight preflight index
  face := budget.face
  basisLaws :=
    { diameter_nonnegative := budget.diameter_nonnegative
      target_positive := budget.target_positive
      coefficientScale_eq := rfl
      readingScale_eq := rfl
      taylorScale_eq := rfl
      reading_small := by
        rw [PrimitiveBasis.ofPreflight_readingScale, ← budget.readingScale_eq]
        exact (quarterRadius_antitone budget.basis.readingScale_nonnegative later).trans
          budget.reading_small }
  faceLaws :=
    { leafDiameter_eq := budget.leafDiameter_eq
      taylor_small := by
        rw [PrimitiveBasis.ofPreflight_taylorScale, ← budget.taylorScale_eq]
        exact budget.taylor_small
      faceBudget_eq := budget.faceBudget_eq
      faceBudget_le := budget.faceBudget_le }

/-- The retained geometric leaf diameter is nonnegative. -/
theorem leafDiameter_nonnegative (budget : PrimitiveSurfaceBudget preflight diameter target) : 0 ≤ budget.leafDiameter
  := by
  rw [budget.leafDiameter_eq]
  exact quarterRadius_nonneg budget.diameter_nonnegative budget.depth

end

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
open Purelib.Algebra in
/-- The dyadic face count cancels the quarter-radius denominator.

At depth `depth`, multiplying the diameter's quarter-radius scale by twice
four raised to that depth gives twice the original diameter. -/
theorem face_count_cancel (diameter : Fraction.Rational) (depth : Nat) :
    ((2 * 4 ^ depth : Nat) : Fraction.Rational) * quarterRadius diameter depth = 2 * diameter := by
  simp only [NatCast.mul, NatCast.pow, Nat.cast_ofNat, quarterRadius]
  calc
    _ = 2 * ((diameter / (4 : Fraction.Rational) ^ depth) * (4 : Fraction.Rational) ^ depth) := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _
      (Arithmetic.pow_pos_direct (by decide) depth).ne']

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- The original subdivision face count times its retained uniform face budget is below the requested target. -/
theorem total_faceBudget_lt (budget : PrimitiveSurfaceBudget preflight diameter target) :
    ((2 * 4 ^ budget.depth : Nat) : Fraction.Rational) * budget.faceBudget < target := by
  have initial := Arithmetic.mul_le_mul_of_nonneg_left_direct budget.faceBudget_le
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (2 * 4 ^ budget.depth)))
  rw [budget.leafDiameter_eq] at initial
  apply initial.trans_lt
  calc
    _ = budget.tolerance.epsilon * (2 * preflight.coefficientScale + 3) *
        (((2 * 4 ^ budget.depth : Nat) : Fraction.Rational) * quarterRadius diameter budget.depth) := by
          ring1
    _ = budget.tolerance.epsilon * (2 * preflight.coefficientScale + 3) * (2 * diameter) := by rw [face_count_cancel]
    _ = 2 * diameter * (2 * preflight.coefficientScale + 3) * budget.tolerance.epsilon := by ring1
    _ < target := budget.tolerance.accurate

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
/-- An edge within the retained leaf diameter satisfies the original uniform increment-error scale. -/
theorem incrementScale_le (budget : PrimitiveSurfaceBudget preflight diameter target)
    {first second : Gaussian} (distanceLe : normSq (second - first) ≤ budget.leafDiameter) :
    budget.basis.incrementScale first second ≤ 2 * budget.tolerance.epsilon ^ 2 * budget.leafDiameter := by
  have distanceNonnegative := normSq_nonneg (second - first)
  have taylorFirst := (Arithmetic.mul_le_mul_of_nonneg_left_direct distanceLe
    budget.basis.taylorScale_nonnegative).trans
    budget.taylor_small
  have taylor := (Arithmetic.mul_le_mul_of_nonneg_right_direct taylorFirst distanceNonnegative).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct distanceLe (Arithmetic.sq_nonneg_direct
      _))
  have reading := (Arithmetic.mul_le_mul_of_nonneg_right_direct budget.reading_small
    distanceNonnegative).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct distanceLe (Arithmetic.sq_nonneg_direct
      _))
  calc
    _ = (budget.basis.taylorScale * normSq (second - first)) * normSq (second - first) +
        quarterRadius budget.basis.readingScale budget.index * normSq (second - first) := by
          unfold PrimitiveBasis.incrementScale; ring1
    _ ≤ _ := (add_le_add taylor reading).trans_eq (by ring1)

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Integration.Energy in
open Purelib.Polynomial in
open Purelib.Curves.Hyperelliptic.Readings in
/-- Certify one original leaf triangle using the retained uniform surface product budgets.

All points lie in the same continued patch, both edge movements fit the retained leaf diameter, and the root witness is
explicitly possible at the original reading index. -/
def triangleCertificate (budget : PrimitiveSurfaceBudget preflight diameter target) (coefficients : Coefficients count)
    {first second third : Gaussian}
    (firstInside : patch.box.Contains first) (secondInside : patch.box.Contains second) (thirdInside :
      patch.box.Contains third)
    (secondDistance : normSq (second - first) ≤ budget.leafDiameter) (thirdDistance : normSq (third - first) ≤
      budget.leafDiameter)
    (sample : ContinuedNeighborhood.Point patch first) {root : Gaussian}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState budget.index) root) :
    AffineTriangle.AffineTriangleErrorCertificate ((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval
      first / root)
      first second third (budget.basis.value coefficients first) (budget.basis.value coefficients second)
        (budget.basis.value coefficients third) := by
  have normNonnegative := PrimitiveBasis.coefficientNorm_nonnegative coefficients
  have coefficientLe := budget.basis.operational_coefficient_bound coefficients firstInside sample (sample.readingState
    budget.index) possible
  rw [budget.coefficientScale_eq] at coefficientLe
  have affineLe {point : Gaussian} (distanceLe : normSq (point - first) ≤ budget.leafDiameter) :
      normSq (AffineTriangle.affinePrimitiveIncrement ((Geometry.EvaluationLower.coefficientPolynomial
        coefficients).eval first / root) first point) ≤
        PreparedObservationCoercivity.coefficientNormSq coefficients * (preflight.coefficientScale *
          budget.leafDiameter) := by
    unfold AffineTriangle.affinePrimitiveIncrement
    rw [← mul_sub, normSq_mul]
    have first := Arithmetic.mul_le_mul_of_nonneg_right_direct coefficientLe
      (normSq_nonneg (point - first))
    have second := Arithmetic.mul_le_mul_of_nonneg_left_direct distanceLe
      (Arithmetic.mul_nonneg_direct normNonnegative preflight.coefficientScale_nonnegative)
    exact (first.trans second).trans_eq (by ring1)
  have errorLe {point : Gaussian} (inside : patch.box.Contains point) (distanceLe : normSq (point - first) ≤
    budget.leafDiameter) :
      normSq (AffineTriangle.affinePrimitiveIncrementError
        ((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval first / root) first point
        (budget.basis.value coefficients first) (budget.basis.value coefficients point)) ≤
      PreparedObservationCoercivity.coefficientNormSq coefficients * (2 * budget.tolerance.epsilon ^ 2 *
        budget.leafDiameter) := by
    have identity : AffineTriangle.affinePrimitiveIncrementError
        ((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval first / root) first point
        (budget.basis.value coefficients first) (budget.basis.value coefficients point) =
      budget.basis.value coefficients point - budget.basis.value coefficients first -
        ((Geometry.EvaluationLower.coefficientPolynomial coefficients).eval first / root) * (point - first) := by
      unfold AffineTriangle.affinePrimitiveIncrementError AffineTriangle.affinePrimitiveIncrement
      ring1
    rw [identity]
    exact (budget.basis.operational_increment_bound coefficients firstInside inside sample possible).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (budget.incrementScale_le distanceLe) normNonnegative)
  exact budget.products.certificate _ normNonnegative _ first second third _ _ _
    (affineLe secondDistance) (affineLe thirdDistance) (errorLe secondInside secondDistance) (errorLe thirdInside
      thirdDistance)

open Purelib.Curves.Hyperelliptic.Readings in
/-- The retained leaf-triangle certificate total is coefficient squared norm times the exact original face budget. -/
theorem triangleCertificate_total (budget : PrimitiveSurfaceBudget preflight diameter target) (coefficients :
  Coefficients count)
    {first second third : Gaussian}
    (firstInside : patch.box.Contains first) (secondInside : patch.box.Contains second) (thirdInside :
      patch.box.Contains third)
    (secondDistance : normSq (second - first) ≤ budget.leafDiameter) (thirdDistance : normSq (third - first) ≤
      budget.leafDiameter)
    (sample : ContinuedNeighborhood.Point patch first) {root : Gaussian}
    (possible : sample.certificate.value.name.process.Possible (sample.readingState budget.index) root) :
    (budget.triangleCertificate coefficients firstInside secondInside thirdInside secondDistance thirdDistance sample
      possible).totalBudget =
      PreparedObservationCoercivity.coefficientNormSq coefficients * budget.faceBudget := by
  change PreparedObservationCoercivity.coefficientNormSq coefficients * budget.products.first +
    PreparedObservationCoercivity.coefficientNormSq coefficients * budget.products.second +
    PreparedObservationCoercivity.coefficientNormSq coefficients * budget.products.mixed = _
  rw [budget.faceBudget_eq]
  ring1

end PrimitiveSurfaceBudget

end Purelib.Curves.Hyperelliptic.Topology
