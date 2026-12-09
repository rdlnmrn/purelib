module

public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Corners
import Purelib.Polynomial.Clearance.Box.Region
import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Nat.Order

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Division-safe tails of original whole-face query outputs

A same-point query's original power residual pays one finite request
against its actual nonzero polynomial value. The clipped radicand
quadrance then bounds every later sample of the same saved output.
No inverse, root, query, sample or replacement sheet is constructed.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates} {outer inner : Fraction.Rational}
  {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- The original power residual at a retained same-point polynomial value and supplied original output. -/
private theorem residual_at (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (output : GeometricApproximation) (output_eq : output = query.geometric) (radicand : Canonical)
    (radicand_eq : radicand = polynomial.eval (query.input.sample 0)) (stage : Nat) :
    normSq (output.sample stage ^ degree.value - radicand) ≤ quarterRadius 1 stage := by
  have sampleEq := congrArg (fun stream : GeometricApproximation => stream.sample stage) output_eq
  have inputEq : query.input.sample stage = query.input.sample 0 :=
    (query.input_sample stage).trans (query.input_sample 0).symm
  have valueEq : radicand = polynomial.eval (query.input.sample stage) :=
    radicand_eq.trans (congrArg polynomial.eval inputEq).symm
  exact (congrArg₂ (fun first last : Canonical => normSq (first ^ degree.value - last))
    sampleEq valueEq).trans_le (query.power_residual stage)

set_option genInjectivity false in
/-- The retained quarter-radicand request, its paid stage, clipped positive floor and same-output tail.

All numerical quantities are actual stored values. The final field is the
original ApartTail of the supplied program; this structure introduces no
root owner or nominal apartness certificate family.
-/
structure ValuePreparation (output : GeometricApproximation) (radicand : Canonical) (current : Nat) : Type where
  /-- The cached positive quarter-radicand target and its defining identity. -/
  targetData : {value : Fraction.Rational // value = normSq radicand / 4 ∧ 0 < value}
  /-- The same original finite search receipt, without repeating its search or fuel calculation. -/
  request : Search.Selection 1 current targetData.val
  /-- The clipped positive lower quadrance and its defining identity. -/
  lowerData : {value : Fraction.Rational // value = min 1 targetData.val ∧ 0 < value}
  /-- The original ApartTail of the supplied output program and its stage/floor equalities. -/
  apartTailData : {tail : GeometricApproximation.ApartTail output //
    tail.1 = request.stage ∧ tail.2.lowerSq = lowerData.val}

/-- Pay the actual saved radicand's quarter-quadrance and certify the same original query output tail.

The source is the supplied original QueryAt and its supplied saved output
value. Exact scalar readbacks identify the same polynomial value at every
query stage. The original power-residual lower law provides the clipped
positive floor; the constructor performs no sampling or root preparation.
-/
def prepareValue (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (output : GeometricApproximation) (output_eq : output = query.geometric) (radicand : Canonical)
    (radicand_eq : radicand = polynomial.eval (query.input.sample 0)) (nonzero : radicand ≠ 0)
    (current : Nat) : ValuePreparation output radicand current := by
  let target := normSq radicand / 4
  have targetPositive : 0 < target := Fraction.Order.Field.div_pos_direct
    (Gaussian.Norm.Basic.normSq_pos nonzero) (by decide)
  let request := Search.Selection.build 1 (by decide) current target targetPositive
  let lower := min 1 target
  have lowerPositive : 0 < lower := Fraction.Order.Basic.lt_min (by decide) targetPositive
  have bounded : ∀ index, lower ≤ normSq (output.sample (max request.stage index)) := by
    intro index
    have residual := residual_at query output output_eq radicand radicand_eq (max request.stage index)
    have paid := request.later_accurate (Data.Nat.Order.le_max_left request.stage index)
    exact Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive
      (residual.trans paid.le)
  let tail := GeometricApproximation.ApartTail.ofLower output request.stage lower lowerPositive bounded
  exact ⟨⟨target, rfl, targetPositive⟩, request, ⟨lower, rfl, lowerPositive⟩, ⟨tail, rfl, rfl⟩⟩

namespace ValuePreparation

variable {output : GeometricApproximation} {radicand : Canonical} {current : Nat}

/-- Read the same cached quarter-radicand target. -/
@[expose] def target (prepared : ValuePreparation output radicand current) : Fraction.Rational :=
  prepared.targetData.val

/-- The stored request target is one quarter of the same actual radicand's quadrance. -/
theorem target_eq (prepared : ValuePreparation output radicand current) :
    prepared.target = normSq radicand / 4 := prepared.targetData.property.1

/-- Read the same clipped positive lower quadrance. -/
@[expose] def lower (prepared : ValuePreparation output radicand current) : Fraction.Rational :=
  prepared.lowerData.val

/-- The stored lower quadrance is the same original clipped quarter-radicand bound. -/
theorem lower_eq (prepared : ValuePreparation output radicand current) :
    prepared.lower = min 1 prepared.target := prepared.lowerData.property.1

/-- The stored clipped quadrance is strictly positive. -/
theorem lower_positive (prepared : ValuePreparation output radicand current) : 0 < prepared.lower :=
  prepared.lowerData.property.2

/-- Read the original ApartTail of the same supplied output program. -/
@[expose] def apartTail (prepared : ValuePreparation output radicand current) :
    GeometricApproximation.ApartTail output := prepared.apartTailData.val

/-- The original output tail starts at the same paid finite residual stage. -/
theorem apartTail_floor (prepared : ValuePreparation output radicand current) :
    prepared.apartTail.1 = prepared.request.stage := prepared.apartTailData.property.1

/-- The same output tail retains the full clipped quarter-radicand floor. -/
theorem apartTail_lowerSq (prepared : ValuePreparation output radicand current) :
    prepared.apartTail.2.lowerSq = prepared.lower := prepared.apartTailData.property.2

end ValuePreparation

/-- One original closed-region quarter-bound request and its cached clipped positive lower quadrance.

The region is the SAME actual RegionClearance, not a selected point's
polynomial value. This exact view stores two scalars and the original
Search.Selection; no root, query or alternate apartness owner is added.
-/
@[expose] def UniformPayment {regionBox : Box} (region : Clearance.Box.Region.RegionClearance polynomial regionBox)
    (current : Nat) : Type :=
  (target : {value : Fraction.Rational // value = region.bound / 4 ∧ 0 < value}) ×
  (_lower : {value : Fraction.Rational // value = min 1 target.val ∧ 0 < value}) ×
    Search.Selection 1 current target.val

/-- Pay the original region's positive lower bound once for every original query in its retained leaves.

The actual region VALUE supplies its retained bound. The two scalar
caches are bound before one original finite search. This constructor does
not evaluate the curve, sample an output or construct an inverse query.
-/
def prepareUniformPayment {regionBox : Box} (region : Clearance.Box.Region.RegionClearance polynomial regionBox)
    (current : Nat) : UniformPayment region current := by
  let target := region.bound / 4
  have targetPositive : 0 < target := Fraction.Order.Field.div_pos_direct region.positive (by decide)
  let lower := min 1 target
  have lowerPositive : 0 < lower := Fraction.Order.Basic.lt_min (by decide) targetPositive
  let selection := Search.Selection.build 1 (by decide) current target targetPositive
  exact ⟨⟨target, rfl, targetPositive⟩, ⟨lower, rfl, lowerPositive⟩, selection⟩

namespace UniformPayment

variable {regionBox : Box} {region : Clearance.Box.Region.RegionClearance polynomial regionBox} {current : Nat}

/-- Read the same original region quarter-bound target. -/
@[expose] def target (payment : UniformPayment region current) : Fraction.Rational := payment.1.val

/-- The retained target is one quarter of the same original region's bound. -/
theorem target_eq (payment : UniformPayment region current) : payment.target = region.bound / 4 :=
  payment.1.property.1

/-- Read the identical cached clipped positive quadrance. -/
@[expose] def lower (payment : UniformPayment region current) : Fraction.Rational := payment.2.1.val

/-- The retained lower quadrance is the clipped quarter of that same original closed-region bound. -/
theorem lower_eq (payment : UniformPayment region current) : payment.lower = min 1 (region.bound / 4) :=
  payment.2.1.property.1.trans (congrArg (min 1) payment.target_eq)

/-- The original region's retained clipped quadrance is strictly positive. -/
theorem lower_positive (payment : UniformPayment region current) : 0 < payment.lower := payment.2.1.property.2

/-- Read the same original finite quarter-radius selection, without another search. -/
@[expose] def selection (payment : UniformPayment region current) : Search.Selection 1 current payment.target :=
  payment.2.2

/-- Every later original whole-face query reading satisfies the same point-independent denominator lower bound.

The supplied query belongs to the SAME original budget/clearance. Its
original leaf containment and power residual pay the original clipped
power lower law. No separate point nonzero, selected sheet, root owner or
sample observation is supplied or constructed.
-/
theorem query_lower (payment : UniformPayment clearance current)
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (stage : Nat) (later : payment.selection.stage ≤ stage) :
    payment.lower ≤ normSq (query.geometric.sample stage) := by
  have inside := budget.leaf_contains (coordinates.leaf mesh position.1).1.property (query.input_inside stage)
  have radicand := clearance.lower (query.input.sample stage) inside
  have target := payment.target_eq.trans_le
    (Fraction.Order.Field.divide_mono radicand (by decide : (0 : Fraction.Rational) < 4))
  have residual := (query.power_residual stage).trans ((payment.selection.later_accurate later).le.trans target)
  have original := Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive residual
  have clipped := (Fraction.Order.Basic.min_le_min (Fraction.Order.Basic.le_refl (1 : Fraction.Rational))
    (Fraction.Order.Field.divide_mono radicand (by decide : (0 : Fraction.Rational) < 4)))
  exact (payment.lower_eq.trans_le clipped).trans original

/-- Certify the same supplied query output using the already paid common original region request.

The output is an actual VALUE with its same-query readback. The returned
object is the ORIGINAL ApartTail at the SAME paid floor and cached lower
quadrance. Its proof covers every later index; no query sample or inverse
program is executed to construct this certificate.
-/
def apartTail (payment : UniformPayment clearance current)
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (output : GeometricApproximation) (output_eq : output = query.geometric) :
    GeometricApproximation.ApartTail output :=
  GeometricApproximation.ApartTail.ofLower output payment.selection.stage payment.lower payment.lower_positive (by
    intro index
    have lower := payment.query_lower query (max payment.selection.stage index)
      (Data.Nat.Order.le_max_left payment.selection.stage index)
    exact lower.trans_eq (congrArg (fun value : GeometricApproximation =>
      normSq (value.sample (max payment.selection.stage index))) output_eq).symm)

/-- Uniform certification retains the original paid residual stage. -/
theorem apartTail_floor (payment : UniformPayment clearance current)
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (output : GeometricApproximation) (output_eq : output = query.geometric) :
    (payment.apartTail query output output_eq).1 = payment.selection.stage := by
  rfl

/-- Uniform certification retains the identical cached positive lower quadrance. -/
theorem apartTail_lowerSq (payment : UniformPayment clearance current)
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit)
    (output : GeometricApproximation) (output_eq : output = query.geometric) :
    (payment.apartTail query output output_eq).2.lowerSq = payment.lower := by
  rfl

end UniformPayment

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
