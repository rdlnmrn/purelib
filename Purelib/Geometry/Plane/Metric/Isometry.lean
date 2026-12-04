module

import Purelib.Geometry.Plane.Metric.Pullback
public import Purelib.Geometry.Plane.Metric.Direction
public import Purelib.Geometry.Plane.Metric.Turning
public import Purelib.Geometry.Rational.Plane.Turn.Direction.Parameter
public import Purelib.Geometry.Plane.Sector.Dissection
public import Purelib.Algebra.Quadratic.Pair.Parameter
public import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.PositiveMul
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checked oriented isometries of original Gram charts

The original source form, target form and invertible coordinate matrix remain
type indices. Preparation caches the matrix determinant and target pullback
once, then checks orientation and the actual metric matrix. Success retains
those caches; failures prove the violated orientation or metric condition.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)

set_option genInjectivity false in
/-- An oriented metric-preserving coordinate map indexed by its two original forms and original invertible matrix.

The factor and pulled-back metric are exact caches of that retained matrix
and target form. The source matrix is checked against the same pullback;
the record contains no copied source or target metric owner.
-/
structure Isometry (source target : Gram Rational) (map : Matrix2.Invertible Rational) where
  /-- The retained signed determinant factor of the original map. -/
  factor : Rational
  /-- The retained factor is the determinant of that same matrix. -/
  factor_eq : factor = map.matrix.determinant
  /-- This original coordinate map preserves orientation. -/
  positive : 0 < factor
  /-- The cached target metric pulled back along the original map. -/
  pullback : Gram Rational
  /-- The cache is computed from that same target and matrix. -/
  pullback_eq : pullback = target.pullback map.matrix
  /-- The original source matrix equals the actual cached pullback matrix. -/
  matrix_eq : source.matrix = pullback.matrix

constructive_injectivity Isometry

namespace Isometry

variable {source target : Gram Rational} {map : Matrix2.Invertible Rational}

/-- Certify a supplied original identity matrix as an isometry of the same retained form. -/
@[expose] def identity (form : Gram Rational) (map : Matrix2.Invertible Rational)
    (matrix_eq : map.matrix = Matrix2.identity) : Isometry form form map :=
  let pullback := form.pullback map.matrix
  { factor := 1
    factor_eq := by rewrite [matrix_eq]; decide
    positive := by decide
    pullback := pullback
    pullback_eq := rfl
    matrix_eq := by
      change form.matrix = (form.pullback map.matrix).matrix
      rewrite [matrix_eq]
      apply Matrix2.ext <;> dsimp only [Gram.pullback, Gram.ofMatrix, Matrix2.mul, Matrix2.transpose,
        Matrix2.identity] <;> ring1 }

/-- Construct the isometry certificate using the supplied exact determinant and pullback caches. -/
@[expose] def ofPullback (factor : Rational) (factor_eq : factor = map.matrix.determinant)
    (positive : 0 < factor) (pullback : Gram Rational) (pullback_eq : pullback = target.pullback map.matrix)
    (matrix_eq : source.matrix = pullback.matrix) : Isometry source target map :=
  ⟨factor, factor_eq, positive, pullback, pullback_eq, matrix_eq⟩

/-- Compute the original determinant and target pullback once for an already checked oriented coordinate matrix. -/
@[expose] def ofMatrix (positive : 0 < map.matrix.determinant)
    (matrix_eq : source.matrix = (target.pullback map.matrix).matrix) : Isometry source target map :=
  let factor := map.matrix.determinant
  let pullback := target.pullback map.matrix
  ofPullback factor rfl positive pullback rfl matrix_eq

/-- The isometry's actual coordinate map preserves the original source pairing in its original target metric. -/
theorem pairing (isometry : Isometry source target map) (left right : Point Rational) :
    target.pairing (transform map.matrix left) (transform map.matrix right) = source.pairing left right := by
  calc
    _ = (target.pullback map.matrix).pairing left right := (target.pullback_pairing map.matrix left right).symm
    _ = isometry.pullback.pairing left right :=
      congrArg (fun form : Gram Rational => form.pairing left right) isometry.pullback_eq.symm
    _ = source.pairing left right := congrArg
      (fun matrix : Matrix2 Rational => matrix.a * left.x * right.x + matrix.b * left.x * right.y +
        matrix.c * left.y * right.x + matrix.d * left.y * right.y) isometry.matrix_eq.symm

/-- The original source quadrance is preserved by the retained actual coordinate map. -/
theorem quadrance (isometry : Isometry source target map) (vector : Point Rational) :
    target.quadrance (transform map.matrix vector) = source.quadrance vector :=
  isometry.pairing vector vector

/-- The actual transformed determinant uses the isometry's retained original factor. -/
theorem determinant (isometry : Isometry source target map) (left right : Point Rational) :
    positionDeterminant (transform map.matrix left) (transform map.matrix right) =
      isometry.factor * positionDeterminant left right :=
  (Point.Vector.transform_determinant map.matrix left right).trans
    (congrArg (fun factor => factor * positionDeterminant left right) isometry.factor_eq.symm)

/-- The retained oriented isometry scales the genuine turning form by its same original positive determinant cache. -/
theorem turningForm (isometry : Isometry source target map) (position tangent : Point Rational) :
    target.turningForm (transform map.matrix position) (transform map.matrix tangent) =
      isometry.factor * source.turningForm position tangent := by
  dsimp only [Gram.turningForm]
  rewrite [isometry.determinant, isometry.quadrance]
  rewrite [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct,
    Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The two original Gram determinant caches have the exact square-factor relation induced by this same map. -/
theorem parameter_eq (isometry : Isometry source target map) :
    source.determinant = isometry.factor * isometry.factor * target.determinant := by
  calc
    source.determinant = source.matrix.determinant := source.determinant_eq
    _ = isometry.pullback.matrix.determinant := congrArg Matrix2.determinant isometry.matrix_eq
    _ = isometry.pullback.determinant := isometry.pullback.determinant_eq.symm
    _ = (target.pullback map.matrix).determinant := congrArg Gram.determinant isometry.pullback_eq
    _ = map.matrix.determinant * map.matrix.determinant * target.determinant :=
      target.pullback_determinant map.matrix
    _ = _ := by
      rewrite [isometry.factor_eq]
      rfl

/-- The original chart isometry supplies its exact pair-parameter map using the same retained determinant factor. -/
@[expose] def parameterMap (isometry : Isometry source target map) :
    Pair.ParameterMap Rational source.determinant target.determinant :=
  Pair.ParameterMap.ofFactor isometry.factor isometry.positive.ne' isometry.parameter_eq

/-- Positive maps to a common parameter compose through the original chart isometry.

The original determinant factors give two positive reductions from the source
Gram determinant. Their common nonzero target parameter and positive factor
sum identify those reductions constructively.
-/
theorem parameterMap_compose_of_positive (isometry : Isometry source target map) {parameter : Rational}
    (sourceChange : Pair.ParameterMap Rational source.determinant parameter)
    (targetChange : Pair.ParameterMap Rational target.determinant parameter)
    (parameterPositive : 0 < parameter)
    (sourcePositive : 0 < sourceChange.factor) (targetPositive : 0 < targetChange.factor) :
    isometry.parameterMap.compose targetChange = sourceChange := by
  have compositePositive : 0 < (isometry.parameterMap.compose targetChange).factor :=
    Arithmetic.mul_pos_direct targetPositive isometry.positive
  exact Pair.ParameterMap.ext_of_sum_ne_zero _ _ parameterPositive.ne'
    (Arithmetic.add_pos_of_pos_of_nonneg_direct compositePositive sourcePositive.le).ne'

/-- A supplied original identity isometry has the same retained parameter's identity map. -/
theorem parameterMap_identity (form : Gram Rational) (map : Matrix2.Invertible Rational)
    (matrix_eq : map.matrix = Matrix2.identity) :
    (identity form map matrix_eq).parameterMap = Pair.ParameterMap.identity form.determinant (by decide) :=
  Pair.ParameterMap.ext rfl

/-- The actual target metric turn is the retained parameter-map image of the original source turn. -/
theorem turn (isometry : Isometry source target map) (left right : Point Rational) :
    target.turn (transform map.matrix left) (transform map.matrix right) =
      isometry.parameterMap.apply (source.turn left right) :=
  Pair.ext (isometry.pairing left right) (isometry.determinant left right)

/-- The original isometry transports normalized metric directions by its same retained pair-parameter map. -/
theorem direction (isometry : Isometry source target map) (sourcePositive : source.Positive)
    (targetPositive : target.Positive) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    target.direction targetPositive (transform map.matrix left) (transform map.matrix right)
      (Point.Vector.transform_nonzero map left leftNonzero) (Point.Vector.transform_nonzero map right rightNonzero) =
      Direction.transport isometry.parameterMap
        (source.direction sourcePositive left right leftNonzero rightNonzero) := by
  change Direction.ofPair (target.turn (transform map.matrix left) (transform map.matrix right)) _ =
    Direction.transport isometry.parameterMap (Direction.ofPair (source.turn left right) _)
  rewrite [Direction.transport_ofPair]
  apply Direction.ext
  exact congrArg Direction.normalizedPair (isometry.turn left right)

/-- An oriented chart isometry preserves and reflects membership in the actual half-open sector. -/
theorem sectorContains_iff (isometry : Isometry source target map) (initial terminal vector : Point Rational) :
    Sector.Contains (transform map.matrix initial) (transform map.matrix terminal) (transform map.matrix vector) ↔
      Sector.Contains initial terminal vector := by
  unfold Sector.Contains
  rewrite [isometry.determinant initial vector, isometry.determinant vector terminal]
  constructor
  · intro contains
    exact ⟨(PositiveMul.nonnegative_mul_iff_of_positive _ _ isometry.positive).mp contains.1,
      (PositiveMul.positive_mul_iff_of_positive _ _ isometry.positive).mp contains.2⟩
  · intro contains
    exact ⟨(PositiveMul.nonnegative_mul_iff_of_positive _ _ isometry.positive).mpr contains.1,
      (PositiveMul.positive_mul_iff_of_positive _ _ isometry.positive).mpr contains.2⟩

/-- The original metric half plane, including its initial ray, transports with the same oriented chart map. -/
theorem halfTurnContains_iff (isometry : Isometry source target map) (initial vector : Point Rational) :
    Sector.HalfTurnContains target (transform map.matrix initial) (transform map.matrix vector) ↔
      Sector.HalfTurnContains source initial vector := by
  unfold Sector.HalfTurnContains
  rewrite [isometry.determinant initial vector, isometry.pairing initial vector]
  constructor
  · intro contains
    rcases contains with positive | ⟨zero, pairing⟩
    · exact .inl ((PositiveMul.positive_mul_iff_of_positive _ _ isometry.positive).mp positive)
    · exact .inr ⟨Purelib.Algebra.Field.ExplicitField.eq_zero_of_mul_eq_zero_left isometry.positive.ne' zero, pairing⟩
  · intro contains
    rcases contains with positive | ⟨zero, pairing⟩
    · exact .inl ((PositiveMul.positive_mul_iff_of_positive _ _ isometry.positive).mpr positive)
    · refine .inr ⟨?_, pairing⟩
      rewrite [zero, mul_zero]
      rfl

/-- The retained computed inverse matrix preserves the two original metrics in the reverse direction. -/
theorem inverse_pairing (isometry : Isometry source target map)
    (inverseMap : Matrix2.Invertible Rational) (inverse_eq : inverseMap = map.inverse) (left right : Point Rational) :
    source.pairing (transform inverseMap.matrix left) (transform inverseMap.matrix right) =
      target.pairing left right := by
  cases inverse_eq
  have preserved := isometry.pairing (transform map.inverse.matrix left) (transform map.inverse.matrix right)
  rewrite [Point.Vector.transform_after_inverse map left,
    Point.Vector.transform_after_inverse map right] at preserved
  exact preserved.symm

/-- Reverse the isometry using the supplied original computed inverse matrix and its exact identity.

The builder consumes that retained inverse matrix, its reciprocal original
factor and one source-metric pullback cache. The returned certificate remains
indexed by the supplied inverse parent, with the original metrics reversed.
-/
@[expose] def inverse (isometry : Isometry source target map) (inverseMap : Matrix2.Invertible Rational)
    (inverse_eq : inverseMap = map.inverse) : Isometry target source inverseMap :=
  let factor := isometry.factor⁻¹
  let pullback := source.pullback inverseMap.matrix
  ofPullback factor (by
    have inverseDeterminant : map.inverse.matrix.determinant = map.matrix.determinant⁻¹ :=
      Matrix2.determinant_normalized_adjugate map.matrix map.determinantNonzero
    calc
      isometry.factor⁻¹ = map.matrix.determinant⁻¹ := congrArg Inv.inv isometry.factor_eq
      _ = map.inverse.matrix.determinant := inverseDeterminant.symm
      _ = inverseMap.matrix.determinant := congrArg (fun map : Matrix2.Invertible Rational => map.matrix.determinant)
        inverse_eq.symm)
    (Field.inv_pos_direct isometry.positive) pullback rfl
    (Gram.matrix_eq_of_pairing target pullback (fun left right =>
      (isometry.inverse_pairing inverseMap inverse_eq left right).symm.trans
        (source.pullback_pairing inverseMap.matrix left right).symm))

/-- Two actual chart maps preserve pairing through their retained composed original matrix. -/
theorem compose_pairing {middle : Gram Rational}
    {firstMap secondMap : Matrix2.Invertible Rational}
    (first : Isometry source middle firstMap) (second : Isometry middle target secondMap)
    (composite : Matrix2.Invertible Rational) (composite_eq : composite = Matrix2.Invertible.mul secondMap firstMap)
    (left right : Point Rational) :
    target.pairing (transform composite.matrix left) (transform composite.matrix right) =
      source.pairing left right := by
  cases composite_eq
  change target.pairing (transform (Matrix2.mul secondMap.matrix firstMap.matrix) left)
    (transform (Matrix2.mul secondMap.matrix firstMap.matrix) right) = source.pairing left right
  rewrite [Point.Vector.transform_mul, Point.Vector.transform_mul,
    second.pairing (transform firstMap.matrix left) (transform firstMap.matrix right)]
  exact first.pairing left right

/-- Compose two original chart isometries using the supplied retained product matrix and its exact identity.

The original factors multiply in the same application order. The computed
pullback cache uses the retained product matrix; no matrix product is rebuilt
inside this certificate constructor.
-/
@[expose] def compose {middle : Gram Rational} {firstMap secondMap : Matrix2.Invertible Rational}
    (first : Isometry source middle firstMap) (second : Isometry middle target secondMap)
    (composite : Matrix2.Invertible Rational) (composite_eq : composite = Matrix2.Invertible.mul secondMap firstMap) :
    Isometry source target composite :=
  let factor := second.factor * first.factor
  let pullback := target.pullback composite.matrix
  ofPullback factor (by
    have productDeterminant :
        composite.matrix.determinant = secondMap.matrix.determinant * firstMap.matrix.determinant :=
      (congrArg (fun map : Matrix2.Invertible Rational => map.matrix.determinant) composite_eq).trans
        (Matrix2.determinant_mul secondMap.matrix firstMap.matrix)
    calc
      second.factor * first.factor = secondMap.matrix.determinant * firstMap.matrix.determinant :=
        congrArg₂ (fun left right : Rational => left * right) second.factor_eq first.factor_eq
      _ = composite.matrix.determinant := productDeterminant.symm)
    (Arithmetic.mul_pos_direct second.positive first.positive) pullback rfl
    (Gram.matrix_eq_of_pairing source pullback (fun left right =>
      (compose_pairing first second composite composite_eq left right).symm.trans
        (target.pullback_pairing composite.matrix left right).symm))

/-- Reversing an actual chart isometry reverses its same retained pair-parameter map. -/
theorem parameterMap_inverse (isometry : Isometry source target map) (inverseMap : Matrix2.Invertible Rational)
    (inverse_eq : inverseMap = map.inverse) :
    (isometry.inverse inverseMap inverse_eq).parameterMap = isometry.parameterMap.inverse :=
  Pair.ParameterMap.ext rfl

/-- Composing actual chart isometries composes their original parameter maps in the same application order. -/
theorem parameterMap_compose {middle : Gram Rational} {firstMap secondMap : Matrix2.Invertible Rational}
    (first : Isometry source middle firstMap) (second : Isometry middle target secondMap)
    (composite : Matrix2.Invertible Rational) (composite_eq : composite = Matrix2.Invertible.mul secondMap firstMap) :
    (first.compose second composite composite_eq).parameterMap = first.parameterMap.compose second.parameterMap :=
  Pair.ParameterMap.ext rfl

set_option genInjectivity false in
/-- A checked original coordinate map or a proof identifying the failed orientation or metric condition. -/
inductive Preparation (source target : Gram Rational) (map : Matrix2.Invertible Rational) where
  /-- The original map preserves orientation and the actual original metrics, retaining its computed caches. -/
  | isometry (value : Isometry source target map)
  /-- The original signed determinant violates oriented chart admission. -/
  | nonpositiveDeterminant (factor : Rational) (factor_eq : factor = map.matrix.determinant) (violation : factor ≤ 0)
  /-- The oriented map's actual pullback differs from the original source metric matrix. -/
  | metricMismatch (factor : Rational) (factor_eq : factor = map.matrix.determinant) (positive : 0 < factor)
      (pullback : Gram Rational) (pullback_eq : pullback = target.pullback map.matrix)
      (violation : source.matrix ≠ pullback.matrix)

constructive_injectivity Preparation

/-- Check orientation and exact metric preservation, computing each retained map cache only once. -/
@[expose] def prepare (source target : Gram Rational) (map : Matrix2.Invertible Rational) :
    Preparation source target map :=
  let factor := map.matrix.determinant
  if positive : 0 < factor then
    let pullback := target.pullback map.matrix
    if metric : source.matrix = pullback.matrix then
      .isometry (ofPullback factor rfl positive pullback rfl metric)
    else .metricMismatch factor rfl positive pullback rfl metric
  else .nonpositiveDeterminant factor rfl (Arithmetic.le_of_not_gt_direct positive)

/-- A nonpositive retained determinant factor excludes an oriented isometry of these original inputs. -/
theorem not_isometry_of_nonpositive (factor : Rational) (factor_eq : factor = map.matrix.determinant)
    (violation : factor ≤ 0) (isometry : Isometry source target map) : False := by
  have same := isometry.factor_eq.trans factor_eq.symm
  exact isometry.positive.not_ge (same.symm ▸ violation)

/-- A mismatch of the actual pullback matrix excludes any isometry certificate for those same original inputs. -/
theorem not_isometry_of_mismatch (pullback : Gram Rational) (pullback_eq : pullback = target.pullback map.matrix)
    (violation : source.matrix ≠ pullback.matrix) (isometry : Isometry source target map) : False := by
  have same := isometry.pullback_eq.trans pullback_eq.symm
  exact violation (isometry.matrix_eq.trans (congrArg Gram.matrix same))

/-- The same original forms and invertible map determine every retained isometry cache.

Both determinant and pullback data are fixed by their defining equations.
The equality changes no coordinate map, metric owner or geometric path.
-/
theorem eq (left right : Isometry source target map) : left = right := by
  cases left with
  | mk leftFactor leftFactor_eq leftPositive leftPullback leftPullback_eq leftMatrix_eq =>
    cases right with
    | mk rightFactor rightFactor_eq rightPositive rightPullback rightPullback_eq rightMatrix_eq =>
      have factor : leftFactor = rightFactor := leftFactor_eq.trans rightFactor_eq.symm
      have pullback : leftPullback = rightPullback := leftPullback_eq.trans rightPullback_eq.symm
      cases factor
      cases pullback
      rfl

set_option genInjectivity false in
/-- A cached oriented isometry retaining its expected matrix and parameter transport. -/
structure Cached (source target : Gram Rational) (expectedMap : Matrix2.Invertible Rational)
    (expectedParameterMap : Pair.ParameterMap Rational source.determinant target.determinant) where
  /-- The retained actual invertible coordinate matrix. -/
  map : Matrix2.Invertible Rational
  /-- The cache equals the expected original matrix. -/
  map_eq : map = expectedMap
  /-- The cached matrix is an oriented isometry between the original endpoint metrics. -/
  isometry : Isometry source target map
  /-- The isometry retains the expected original parameter transport. -/
  parameterMap_eq : isometry.parameterMap = expectedParameterMap

constructive_injectivity Cached

end Isometry

end Purelib.Geometry.Plane.Metric.Gram
