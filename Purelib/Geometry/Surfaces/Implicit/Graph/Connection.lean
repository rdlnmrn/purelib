module

public import Purelib.Geometry.Surfaces.Implicit.Jet
public import Purelib.Geometry.Plane.Metric.Curvature.Lowered
import Purelib.Tactic.Ring

/-! # Intrinsic curvature of the Euclidean metric of a graph

The rank-one graph metric has determinant one plus the squared height
slopes. The original third height coefficients cancel in the alternating
first-kind derivative. The remaining connection correction yields the
height Hessian determinant divided by the squared graph Gram determinant.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram Field Connection Curvature)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- The directional derivative of the Gram matrix from the height slope and its directional derivative. -/
@[expose] public def gramDerivative (first derivative : Point Rational) : Matrix Rational :=
  let mixed := derivative.x * first.y + first.x * derivative.y
  ⟨2 * first.x * derivative.x, mixed, mixed, 2 * first.y * derivative.y⟩

/-- The graph's two tangent slopes give the three entries of its original Gram matrix. -/
private theorem gram_matrix (first : Point Rational) :
    (gram first).matrix =
      ⟨1 + first.x ^ 2, first.x * first.y, first.x * first.y, 1 + first.y ^ 2⟩ := by
  rw [gram, Gram.ofCoefficients_matrix]
  apply Matrix.ext <;> dsimp only [tangentX, tangentY, Vector3.dot] <;> ring1

/-- A doubled numerator has the original value after division by two. -/
private theorem half_eq (value target : Rational) (doubled : value = 2 * target) : value / 2 = target := by
  have nonzero : (2 : Rational) ≠ 0 := by decide +kernel
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  rw [Fraction.Field.div_mul_cancel_of_ne _ _ nonzero, doubled]
  ring1

variable {metric : Field} {partials : Field.Expressions metric}
variable {expressions : Connection.Expressions metric partials} {point : Point Rational}
variable {admitted : metric.Admitted point} {data : Field.Differential metric point admitted}
variable {retained : data.expressions = partials} {connection : Connection data}
variable {differential : Connection.Differential expressions data retained connection}

/-- The first lowered coefficients of the graph metric are its first slope times the height Hessian. -/
private theorem lowered_first (first : Point Rational) (height : Matrix Rational)
    (symmetric : height.c = height.b)
    (dx : data.first.get 0 = gramDerivative first ⟨height.a, height.b⟩)
    (dy : data.first.get 1 = gramDerivative first ⟨height.b, height.d⟩) :
    connection.lowered.get 0 = Matrix.scalarScale first.x height := by
  rw [connection.lowered_eq 0]
  change (⟨(data.first.get 0).a / 2, (data.first.get 1).a / 2, (data.first.get 1).a / 2,
    (2 * (data.first.get 1).b - (data.first.get 0).d) / 2⟩ : Matrix Rational) = _
  rw [dx, dy]
  apply Matrix.ext <;> dsimp only [gramDerivative, Matrix.scalarScale]
  · apply half_eq
    ring1
  · apply half_eq
    ring1
  · rw [symmetric]
    apply half_eq
    ring1
  · apply half_eq
    ring1

/-- The other lowered coefficients use the original second slope times the same height Hessian. -/
private theorem lowered_second (first : Point Rational) (height : Matrix Rational)
    (symmetric : height.c = height.b)
    (dx : data.first.get 0 = gramDerivative first ⟨height.a, height.b⟩)
    (dy : data.first.get 1 = gramDerivative first ⟨height.b, height.d⟩) :
    connection.lowered.get 1 = Matrix.scalarScale first.y height := by
  rw [connection.lowered_eq 1]
  change (⟨(2 * (data.first.get 0).b - (data.first.get 1).a) / 2, (data.first.get 0).d / 2,
    (data.first.get 0).d / 2, (data.first.get 1).d / 2⟩ : Matrix Rational) = _
  rw [dx, dy]
  apply Matrix.ext <;> dsimp only [gramDerivative, Matrix.scalarScale]
  · apply half_eq
    ring1
  · apply half_eq
    ring1
  · rw [symmetric]
    apply half_eq
    ring1
  · apply half_eq
    ring1

/-- Intrinsic sectional curvature of the original induced graph metric is the height Hessian quotient.

The two first metric partials and the three relevant second partial entries
are the product-rule readbacks of the original height jet. The two shared
third height coefficients are supplied only to identify those metric
entries. Both cancel in the curvature formula, leaving the induced
metric and second height derivatives.
-/
public theorem intrinsic_gaussian (curvature : Curvature differential)
    (first : Point Rational) (height : Matrix Rational) (symmetric : height.c = height.b)
    (form : data.form = gram first)
    (dx : data.first.get 0 = gramDerivative first ⟨height.a, height.b⟩)
    (dy : data.first.get 1 = gramDerivative first ⟨height.b, height.d⟩)
    (xxy xyy : Rational)
    (cross : ((data.second.get 0).get 1).b =
      xxy * first.y + height.b ^ 2 + height.a * height.d + first.x * xyy)
    (xx : ((data.second.get 0).get 0).d = 2 * (height.b ^ 2 + first.y * xxy))
    (yy : ((data.second.get 1).get 1).a = 2 * (height.b ^ 2 + first.x * xyy)) :
    curvature.gaussian = height.determinant / data.form.determinant ^ 2 := by
  let area := data.form.determinant
  have originalArea : (gram first).determinant = area := (congrArg Gram.determinant form).symm
  have areaSum : area = 1 + first.x ^ 2 + first.y ^ 2 := originalArea.symm.trans (gram_determinant first)
  have originalInverse : data.inverse = (gram first).inverse :=
    data.inverse_eq.trans (congrArg Gram.inverse form)
  have originalLoweredFirst := lowered_first (connection := connection) first height symmetric dx dy
  have originalLoweredSecond := lowered_second (connection := connection) first height symmetric dx dy
  have raisedFirst : connection.coefficients.get 0 = Matrix.scalarScale (first.x / area) height := by
    rw [connection.coefficients_eq 0]
    change Matrix.add
      (Matrix.scalarScale data.inverse.a (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.b (connection.lowered.get 1)) = _
    rw [originalLoweredFirst, originalLoweredSecond, originalInverse, Gram.inverse, gram_matrix, originalArea]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1
  have raisedSecond : connection.coefficients.get 1 = Matrix.scalarScale (first.y / area) height := by
    rw [connection.coefficients_eq 1]
    change Matrix.add
      (Matrix.scalarScale data.inverse.c (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.d (connection.lowered.get 1)) = _
    rw [originalLoweredFirst, originalLoweredSecond, originalInverse, Gram.inverse, gram_matrix, originalArea]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;>
      simp only [Fraction.Field.div_eq_mul_inv_direct] <;> ring1
  have variation :
      (Connection.firstKindDerivative data 0 0).d - (Connection.firstKindDerivative data 1 0).b =
        height.determinant := by
    change (2 * ((data.second.get 0).get 1).b - ((data.second.get 0).get 0).d) / 2 -
      ((data.second.get 1).get 1).a / 2 = _
    rw [cross, xx, yy, Matrix.determinant, symmetric]
    have firstHalf :
        (2 * (xxy * first.y + height.b ^ 2 + height.a * height.d + first.x * xyy) -
          2 * (height.b ^ 2 + first.y * xxy)) / 2 =
            height.a * height.d + first.x * xyy := by
      apply half_eq
      ring1
    have secondHalf := half_eq (2 * (height.b ^ 2 + first.x * xyy)) (height.b ^ 2 + first.x * xyy) rfl
    rw [firstHalf, secondHalf]
    ring1
  have sectional : curvature.gaussian * area =
      height.determinant - (first.x ^ 2 + first.y ^ 2) * height.determinant * area⁻¹ := by
    have observed := curvature.gaussian_mul_determinant_lowered
    dsimp only at observed
    rw [variation, raisedFirst, raisedSecond, originalLoweredFirst, originalLoweredSecond] at observed
    rw [observed]
    dsimp only [Matrix.scalarScale, Matrix.determinant]
    rw [symmetric]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have nonzero := Fraction.Field.pow_ne_zero_direct area data.determinant_ne_zero 2
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = (curvature.gaussian * area) * area := by ring1
    _ = height.determinant * area - (first.x ^ 2 + first.y ^ 2) * height.determinant * (area⁻¹ * area) := by
      rw [sectional]
      ring1
    _ = height.determinant := by
      rw [Fraction.Field.inv_mul_cancel area data.determinant_ne_zero, areaSum]
      ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne height.determinant _ nonzero).symm

end Purelib.Geometry.Surfaces.Implicit.Graph
