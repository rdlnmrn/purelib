module

public import Purelib.Geometry.Plane.Metric.Positive
public import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Exact pullbacks of original Gram forms

The original matrix gives the retained coordinate map. Its transpose and
the original target Gram matrix construct a symmetric source Gram cache.
Pairing and determinant readbacks bind that cache to the same map, and an
invertible map preserves positive metric admission.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Algebra.Field (ExplicitField)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {K : Type*} [ExplicitField K]

/-- Pull back the original target metric along the retained coordinate matrix, caching the actual matrix product. -/
@[expose] def pullback (form : Gram K) (map : Matrix2 K) : Gram K :=
  let matrix := Matrix2.mul map.transpose (Matrix2.mul form.matrix map)
  ofMatrix matrix (by
    change map.b * (form.matrix.a * map.a + form.matrix.b * map.c) +
        map.d * (form.matrix.c * map.a + form.matrix.d * map.c) =
      map.a * (form.matrix.a * map.b + form.matrix.b * map.d) +
        map.c * (form.matrix.c * map.b + form.matrix.d * map.d)
    rewrite [form.symmetric]
    ring1)

/-- The pulled-back pairing equals the original target pairing of the two actual transformed vectors. -/
theorem pullback_pairing (form : Gram K) (map : Matrix2 K) (left right : Point K) :
    (form.pullback map).pairing left right = form.pairing (transform map left) (transform map right) := by
  unfold pullback ofMatrix pairing Matrix2.mul Matrix2.transpose transform
  ring1

/-- Pullback quadrance reads the actual transformed vector in the original target metric. -/
theorem pullback_quadrance (form : Gram K) (map : Matrix2 K) (vector : Point K) :
    (form.pullback map).quadrance vector = form.quadrance (transform map vector) :=
  form.pullback_pairing map vector vector

/-- The original map changes the cached Gram determinant by the square of its signed determinant. -/
theorem pullback_determinant (form : Gram K) (map : Matrix2 K) :
    (form.pullback map).determinant = map.determinant * map.determinant * form.determinant := by
  change (Matrix2.mul map.transpose (Matrix2.mul form.matrix map)).determinant = _
  rewrite [form.determinant_eq]
  unfold Matrix2.determinant Matrix2.mul Matrix2.transpose
  ring1

/-- Read the first variation of the original Gram pullback from the same coordinate and metric variations. -/
@[expose] def pullbackVariation (form : Gram K) (map mapVariation formVariation : Matrix2 K) : Matrix2 K :=
  Matrix2.add (Matrix2.mul mapVariation.transpose (Matrix2.mul form.matrix map))
    (Matrix2.mul map.transpose (Matrix2.add (Matrix2.mul formVariation map)
      (Matrix2.mul form.matrix mapVariation)))

/-- Read the ordered second variation of the same original Gram pullback product.

The original Gram matrix and coordinate map stay fixed as the base
readings. Their supplied first and ordered second variations give the nine
Leibniz occurrences in the same transposed matrix product.
-/
@[expose] def pullbackSecondVariation (form : Gram K) (map mapOuter mapInner mapMixed : Matrix2 K)
    (formOuter formInner formMixed : Matrix2 K) : Matrix2 K :=
  Matrix2.add
    (Matrix2.add
      (Matrix2.mul mapMixed.transpose (Matrix2.mul form.matrix map))
      (Matrix2.mul mapInner.transpose (Matrix2.add (Matrix2.mul formOuter map)
        (Matrix2.mul form.matrix mapOuter))))
    (Matrix2.add
      (Matrix2.mul mapOuter.transpose (Matrix2.add (Matrix2.mul formInner map)
        (Matrix2.mul form.matrix mapInner)))
      (Matrix2.mul map.transpose
        (Matrix2.add
          (Matrix2.add (Matrix2.mul formMixed map) (Matrix2.mul formInner mapOuter))
          (Matrix2.add (Matrix2.mul formOuter mapInner) (Matrix2.mul form.matrix mapMixed)))))

/-- Symmetric original Gram variations give a symmetric ordered second pullback variation.

Both original first variation matrices and the ordered second variation
retain their supplied symmetry certificates. The two coordinate map first
variations and the mixed variation remain unrestricted finite matrices.
-/
theorem pullbackSecondVariation_symmetric (form : Gram K) (map mapOuter mapInner mapMixed : Matrix2 K)
    (formOuter formInner formMixed : Matrix2 K)
    (outerSymmetric : formOuter.c = formOuter.b) (innerSymmetric : formInner.c = formInner.b)
    (mixedSymmetric : formMixed.c = formMixed.b) :
    (form.pullbackSecondVariation map mapOuter mapInner mapMixed formOuter formInner formMixed).c =
      (form.pullbackSecondVariation map mapOuter mapInner mapMixed formOuter formInner formMixed).b := by
  dsimp only [pullbackSecondVariation, Matrix2.add, Matrix2.mul, Matrix2.transpose]
  rewrite [form.symmetric, outerSymmetric, innerSymmetric, mixedSymmetric]
  ring1

/-- The original second Gram pullback variation is compatible with differentiated intertwining.

The original target Gram owner remains fixed. The supplied first and
ordered second metric variations have their target connection contractions.
The original map and both connection matrices satisfy their finite base
and differentiated intertwining equations, giving the source contraction.
-/
theorem pullbackSecondVariation_compatible (form : Gram K)
    (map mapOuter mapInner mapMixed formOuter formInner formMixed
      targetConnection targetDerivative sourceConnection sourceDerivative : Matrix2 K)
    (targetCompatible : formInner = Matrix2.add (Matrix2.mul targetConnection.transpose form.matrix)
      (Matrix2.mul form.matrix targetConnection))
    (targetDerivativeCompatible : formMixed = Matrix2.add
      (Matrix2.add (Matrix2.mul targetDerivative.transpose form.matrix)
        (Matrix2.mul targetConnection.transpose formOuter))
      (Matrix2.add (Matrix2.mul formOuter targetConnection) (Matrix2.mul form.matrix targetDerivative)))
    (intertwines : Matrix2.mul map sourceConnection = Matrix2.add (Matrix2.mul targetConnection map) mapInner)
    (derivativeIntertwines : Matrix2.add (Matrix2.mul map sourceDerivative) (Matrix2.mul mapOuter sourceConnection) =
      Matrix2.add (Matrix2.add (Matrix2.mul targetDerivative map) (Matrix2.mul targetConnection mapOuter)) mapMixed) :
    form.pullbackSecondVariation map mapOuter mapInner mapMixed formOuter formInner formMixed =
      let source := (form.pullback map).matrix
      let variation := form.pullbackVariation map mapOuter formOuter
      Matrix2.add
        (Matrix2.add (Matrix2.mul sourceDerivative.transpose source)
          (Matrix2.mul sourceConnection.transpose variation))
        (Matrix2.add (Matrix2.mul variation sourceConnection) (Matrix2.mul source sourceDerivative)) := by
  have grouped :
      (let source := (form.pullback map).matrix
       let variation := form.pullbackVariation map mapOuter formOuter
       Matrix2.add
         (Matrix2.add (Matrix2.mul sourceDerivative.transpose source)
           (Matrix2.mul sourceConnection.transpose variation))
         (Matrix2.add (Matrix2.mul variation sourceConnection) (Matrix2.mul source sourceDerivative))) =
      let base := Matrix2.mul map sourceConnection
      let derivative := Matrix2.add (Matrix2.mul map sourceDerivative) (Matrix2.mul mapOuter sourceConnection)
      Matrix2.add
        (Matrix2.add (Matrix2.mul derivative.transpose (Matrix2.mul form.matrix map))
          (Matrix2.mul base.transpose (Matrix2.mul formOuter map)))
        (Matrix2.add (Matrix2.mul base.transpose (Matrix2.mul form.matrix mapOuter))
          (Matrix2.add (Matrix2.mul mapOuter.transpose (Matrix2.mul form.matrix base))
            (Matrix2.add (Matrix2.mul map.transpose (Matrix2.mul formOuter base))
              (Matrix2.mul map.transpose (Matrix2.mul form.matrix derivative))))) := by
    apply Matrix2.ext <;>
      dsimp only [pullback, ofMatrix, pullbackVariation, Matrix2.add, Matrix2.mul, Matrix2.transpose] <;> ring1
  rewrite [grouped]
  dsimp only
  rewrite [intertwines, derivativeIntertwines]
  dsimp only [pullbackSecondVariation]
  rewrite [targetCompatible, targetDerivativeCompatible]
  apply Matrix2.ext <;> dsimp only [Matrix2.add, Matrix2.mul, Matrix2.transpose] <;> ring1

/-- The actual product variation of an original Gram pullback is compatible with a transformed connection matrix.

The target variation has its supplied metric contraction, and the original
Jacobian intertwines the two coordinate connection matrices with its actual
variation. These finite matrix identities determine the source contraction.
-/
theorem pullback_compatible (form : Gram K) (map variation targetConnection sourceConnection : Matrix2 K)
    (targetVariation : Matrix2 K)
    (targetCompatible : targetVariation = Matrix2.add (Matrix2.mul targetConnection.transpose form.matrix)
      (Matrix2.mul form.matrix targetConnection))
    (intertwines : Matrix2.mul map sourceConnection = Matrix2.add (Matrix2.mul targetConnection map) variation) :
    Matrix2.add (Matrix2.mul variation.transpose (Matrix2.mul form.matrix map))
      (Matrix2.mul map.transpose (Matrix2.add (Matrix2.mul targetVariation map)
        (Matrix2.mul form.matrix variation))) =
      Matrix2.add (Matrix2.mul sourceConnection.transpose (form.pullback map).matrix)
        (Matrix2.mul (form.pullback map).matrix sourceConnection) := by
  change _ = Matrix2.add
    (Matrix2.mul sourceConnection.transpose (Matrix2.mul map.transpose (Matrix2.mul form.matrix map)))
    (Matrix2.mul (Matrix2.mul map.transpose (Matrix2.mul form.matrix map)) sourceConnection)
  have first : Matrix2.mul sourceConnection.transpose (Matrix2.mul map.transpose (Matrix2.mul form.matrix map)) =
      Matrix2.mul (Matrix2.mul map sourceConnection).transpose (Matrix2.mul form.matrix map) := by
    rewrite [Matrix2.transpose_mul, Matrix2.mul_assoc]
    rfl
  have second : Matrix2.mul (Matrix2.mul map.transpose (Matrix2.mul form.matrix map)) sourceConnection =
      Matrix2.mul map.transpose (Matrix2.mul form.matrix (Matrix2.mul map sourceConnection)) := by
    rewrite [Matrix2.mul_assoc, Matrix2.mul_assoc]
    rfl
  rewrite [first, second, intertwines, targetCompatible]
  apply Matrix2.ext <;> dsimp only [Matrix2.add, Matrix2.mul, Matrix2.transpose] <;> ring1

/-- Pullback by the retained invertible matrix preserves positivity of the original rational Gram form. -/
theorem pullback_positive (form : Gram Rational) (positive : form.Positive) (map : Matrix2.Invertible Rational) :
    (form.pullback map.matrix).Positive := by
  constructor
  · have axisNonzero : (⟨1, 0⟩ : Point Rational) ≠ ⟨0, 0⟩ := by
      intro zero
      exact (by decide : (1 : Rational) ≠ 0) (congrArg Point.x zero)
    have transformed := form.quadrance_pos positive (transform map.matrix ⟨1, 0⟩)
      (Point.Vector.transform_nonzero map ⟨1, 0⟩ axisNonzero)
    have readback := form.pullback_quadrance map.matrix ⟨1, 0⟩
    have coefficient : (form.pullback map.matrix).quadrance ⟨1, 0⟩ = (form.pullback map.matrix).matrix.a := by
      unfold quadrance pairing
      ring1
    exact coefficient ▸ readback.symm ▸ transformed
  · rewrite [form.pullback_determinant]
    have square := Arithmetic.exact_rational_sq_pos map.determinantNonzero
    rewrite [pow_two] at square
    exact Arithmetic.mul_pos_direct square positive.2

/-- The original pullback product variation gives the square-Jacobian determinant product rule.

The retained target Gram and its genuine symmetric variation remain
explicit. The original map and its variation supply the signed determinant
and determinant variation; no derivative or transport conclusion is assumed.
-/
theorem pullbackVariation_determinant (form : Gram K) (map mapVariation formVariation : Matrix2 K)
    (symmetric : formVariation.c = formVariation.b) :
    let source := form.pullback map
    let variation := form.pullbackVariation map mapVariation formVariation
    variation.a * source.matrix.d + source.matrix.a * variation.d - 2 * source.matrix.b * variation.b =
      2 * map.determinant *
          (mapVariation.a * map.d + map.a * mapVariation.d -
            mapVariation.b * map.c - map.b * mapVariation.c) * form.determinant +
        map.determinant ^ 2 *
          (formVariation.a * form.matrix.d + form.matrix.a * formVariation.d -
            2 * form.matrix.b * formVariation.b) := by
  rewrite [form.determinant_eq]
  dsimp only [pullback, ofMatrix, pullbackVariation, Matrix2.add, Matrix2.mul, Matrix2.transpose,
    Matrix2.determinant, Gram.determinant]
  rewrite [form.symmetric, symmetric]
  ring1

/-- Successive pullbacks retain the same Gram form as the ordered product of their coordinate maps.

Both original matrix factors and the original metric remain unchanged.
Their genuine finite matrix product derives equality of the complete Gram
form, including its determinant cache. Singular factors are allowed.
-/
theorem pullback_mul (form : Gram K) (outer inner : Matrix2 K) :
    (form.pullback outer).pullback inner = form.pullback (Matrix2.mul outer inner) := by
  apply Gram.eq_of_matrix_eq
  change Matrix2.mul inner.transpose
      (Matrix2.mul (Matrix2.mul outer.transpose (Matrix2.mul form.matrix outer)) inner) =
    Matrix2.mul (Matrix2.mul outer inner).transpose (Matrix2.mul form.matrix (Matrix2.mul outer inner))
  rewrite [Matrix2.transpose_mul, Matrix2.mul_assoc, Matrix2.mul_assoc, Matrix2.mul_assoc]
  rfl

/-- The genuine first variation of successive Gram pullbacks reads the ordered product rule.

Both matrix variations and the original metric variation remain supplied
finite data. The two pullback terms retain the same original metric and
matrix factors; invertibility and positivity are unnecessary.
-/
theorem pullbackVariation_mul (form : Gram K) (outer inner outerVariation innerVariation metricVariation : Matrix2 K) :
    (form.pullback outer).pullbackVariation inner innerVariation
      (form.pullbackVariation outer outerVariation metricVariation) =
    form.pullbackVariation (Matrix2.mul outer inner)
      (Matrix2.add (Matrix2.mul outerVariation inner) (Matrix2.mul outer innerVariation)) metricVariation := by
  apply Matrix2.ext <;>
    dsimp only [pullbackVariation, pullback, ofMatrix, Matrix2.add, Matrix2.mul, Matrix2.transpose] <;> ring1

end Purelib.Geometry.Plane.Metric.Gram
