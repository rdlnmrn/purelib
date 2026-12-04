module

public import Purelib.Geometry.Plane.Metric.Field
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Constructed Levi–Civita coefficients of varying rational metrics

The first-kind coefficients use the retained first coordinate derivatives.
Raising their index consumes the retained inverse, with no new inverse
evaluation. The resulting two symmetric coefficient matrices give the actual
torsion-free connection at the original admitted metric point.
-/

public section

namespace Purelib.Geometry.Plane.Metric

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)

namespace Connection

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}

/-- Read one coordinate connection matrix from the two original raised coefficient matrices.

The coordinate selects the original differentiation-index row. Each column
retains the original transported-vector index, including its ordered entry.
-/
@[expose] def formMatrix {K : Type*} (first second : Matrix K) (direction : Fin 2) : Matrix K :=
  if direction.val = 0 then ⟨first.a, first.b, second.a, second.b⟩
  else ⟨first.c, first.d, second.c, second.d⟩

/-- Entrywise coefficient transport preserves the original ordered coordinate connection matrix. -/
theorem map_formMatrix {K L : Type*} (map : K → L) (first second : Matrix K) (direction : Fin 2) :
    Matrix.map map (formMatrix first second direction) =
      formMatrix (Matrix.map map first) (Matrix.map map second) direction := by
  dsimp only [formMatrix]
  split <;> rfl

/-- Construct the two first-kind coefficient matrices from the retained coordinate derivative matrices.

The first index selects the lowered coefficient, and each matrix stores its
two differentiation indices. The displayed half-sums are the coordinate
Koszul formula for the original symmetric metric.
-/
@[expose] def firstKind (data : Field.Differential metric point admitted) (index : Fin 2) : Matrix Rational :=
  let dx := data.first.get 0
  let dy := data.first.get 1
  if index.val = 0 then ⟨dx.a / 2, dy.a / 2, dy.a / 2, (2 * dy.b - dx.d) / 2⟩
  else ⟨(2 * dx.b - dy.a) / 2, dx.d / 2, dx.d / 2, dy.d / 2⟩

/-- Read the coordinate derivative of the Koszul half-sums from the original retained metric second partials. -/
@[expose] def firstKindDerivative (data : Field.Differential metric point admitted)
    (direction index : Fin 2) : Matrix Rational :=
  let dx := (data.second.get direction).get 0
  let dy := (data.second.get direction).get 1
  if index.val = 0 then ⟨dx.a / 2, dy.a / 2, dy.a / 2, (2 * dy.b - dx.d) / 2⟩
  else ⟨(2 * dx.b - dy.a) / 2, dx.d / 2, dx.d / 2, dy.d / 2⟩

/-- Raise one coefficient index using the retained inverse and the two retained first-kind matrices.

Each finite index selects one row of the actual cached inverse. Both retained
first-kind matrices supply the complete lower-index coefficient matrix.
-/
@[expose] def raise (data : Field.Differential metric point admitted)
    (lowered : Data.Vector (Matrix Rational) 2) (index : Fin 2) : Matrix Rational :=
  let first := lowered.get 0
  let second := lowered.get 1
  if index.val = 0 then
    Matrix.add (Matrix.scalarScale data.inverse.a first) (Matrix.scalarScale data.inverse.b second)
  else
    Matrix.add (Matrix.scalarScale data.inverse.c first) (Matrix.scalarScale data.inverse.d second)

end Connection

set_option genInjectivity false in
/-- Retained first-kind and raised Levi–Civita coefficients of the same original differential.

The lower-index matrices are computed from the original retained derivative
readings. The raised matrices consume those exact first-kind caches and the
same retained inverse, with construction identities at every coordinate.
-/
structure Connection {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
    (data : Field.Differential metric point admitted) where
  /-- The original two first-kind coefficient matrices, stored once. -/
  lowered : Data.Vector (Matrix Rational) 2
  /-- The first-kind caches are constructed from the original retained derivatives. -/
  lowered_eq : ∀ index, lowered.get index = Connection.firstKind data index
  /-- The two raised coefficient matrices, stored once. -/
  coefficients : Data.Vector (Matrix Rational) 2
  /-- The raised caches consume the same retained inverse and first-kind matrices. -/
  coefficients_eq : ∀ index, coefficients.get index = Connection.raise data lowered index

constructive_injectivity Connection

namespace Connection

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
variable {data : Field.Differential metric point admitted}

/-- Construct and retain all Levi–Civita coefficients from the original differential caches. -/
@[expose] def ofDifferential (data : Field.Differential metric point admitted) : Connection data :=
  let lowered := vectorOfFn (firstKind data)
  let coefficients := vectorOfFn (raise data lowered)
  ⟨lowered, fun index => vectorOfFn_apply _ index,
    coefficients, fun index => vectorOfFn_apply _ index⟩

/-- Contract the original two retained connection forms with the supplied coordinate velocity. -/
@[expose] def along (connection : Connection data) (velocity : Point Rational) : Matrix Rational :=
  let first := connection.coefficients.get 0
  let second := connection.coefficients.get 1
  Matrix.add (Matrix.scalarScale velocity.x (formMatrix first second 0))
    (Matrix.scalarScale velocity.y (formMatrix first second 1))

/-- Add the actual connection action to a supplied coordinate-field derivative.

The original retained coefficient matrices determine the velocity contraction
once. The supplied field value and its original derivative keep their actual
coordinates; no replacement derivative or connection is constructed.
-/
@[expose] def covariantDerivative (connection : Connection data)
    (velocity value derivative : Point Rational) : Point Rational :=
  let form := connection.along velocity
  ⟨derivative.x + form.a * value.x + form.b * value.y,
    derivative.y + form.c * value.x + form.d * value.y⟩

/-- Compute the connection variation from the same inverse, first-kind and actual second metric partial caches. -/
@[expose] def derivativeFormula (connection : Connection data) (direction index : Fin 2) : Matrix Rational :=
  let inverseDerivative := data.inverseDerivative direction
  let first := connection.lowered.get 0
  let second := connection.lowered.get 1
  let firstDerivative := firstKindDerivative data direction 0
  let secondDerivative := firstKindDerivative data direction 1
  if index.val = 0 then
    Matrix.add
      (Matrix.add (Matrix.scalarScale inverseDerivative.a first) (Matrix.scalarScale data.inverse.a firstDerivative))
      (Matrix.add (Matrix.scalarScale inverseDerivative.b second) (Matrix.scalarScale data.inverse.b secondDerivative))
  else Matrix.add
      (Matrix.add (Matrix.scalarScale inverseDerivative.c first) (Matrix.scalarScale data.inverse.c firstDerivative))
      (Matrix.add (Matrix.scalarScale inverseDerivative.d second) (Matrix.scalarScale data.inverse.d secondDerivative))

/-- Each retained first-kind coefficient matrix is symmetric in its two differentiation indices. -/
theorem lowered_symmetric (connection : Connection data) (index : Fin 2) :
    (connection.lowered.get index).c = (connection.lowered.get index).b := by
  rewrite [connection.lowered_eq]
  dsimp only [firstKind]
  split <;> rfl

/-- The constructed connection is torsion-free in its original coordinate basis. -/
theorem torsion_free (connection : Connection data) (index : Fin 2) :
    (connection.coefficients.get index).c = (connection.coefficients.get index).b := by
  rewrite [connection.coefficients_eq]
  dsimp only [raise]
  split <;> dsimp only [Matrix.add, Matrix.scalarScale] <;>
    rewrite [connection.lowered_symmetric 0, connection.lowered_symmetric 1] <;> rfl

/-- Two original matrix linear combinations cancel through their retained scalar inverse-row identities. -/
private theorem combine (a b c d e f : Rational) (first second : Matrix Rational)
    (keep : a * c + b * e = 1) (cancel : a * d + b * f = 0) :
    Matrix.add (Matrix.scalarScale a (Matrix.add (Matrix.scalarScale c first) (Matrix.scalarScale d second)))
      (Matrix.scalarScale b (Matrix.add (Matrix.scalarScale e first) (Matrix.scalarScale f second))) = first := by
  have scalar (left right : Rational) :
      a * (c * left + d * right) + b * (e * left + f * right) = left := by
    calc
      _ = (a * c + b * e) * left + (a * d + b * f) * right := by ring1
      _ = left := by rewrite [keep, cancel]; ring1
  exact Matrix.ext (scalar first.a second.a) (scalar first.b second.b)
    (scalar first.c second.c) (scalar first.d second.d)

/-- Lowering the retained raised coefficients with the original first metric row recovers the first-kind cache. -/
theorem lower_first (connection : Connection data) :
    Matrix.add (Matrix.scalarScale data.form.matrix.a (connection.coefficients.get 0))
      (Matrix.scalarScale data.form.matrix.b (connection.coefficients.get 1)) = connection.lowered.get 0 := by
  have keep := congrArg Matrix.a data.mul_inverse
  have cancel := congrArg Matrix.b data.mul_inverse
  dsimp only [Matrix.mul, Matrix.identity] at keep cancel
  rewrite [connection.coefficients_eq 0, connection.coefficients_eq 1]
  change Matrix.add (Matrix.scalarScale data.form.matrix.a
    (Matrix.add (Matrix.scalarScale data.inverse.a (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.b (connection.lowered.get 1))))
    (Matrix.scalarScale data.form.matrix.b
      (Matrix.add (Matrix.scalarScale data.inverse.c (connection.lowered.get 0))
        (Matrix.scalarScale data.inverse.d (connection.lowered.get 1)))) = _
  exact combine _ _ _ _ _ _ _ _ keep cancel

/-- Lowering with the original second metric row recovers its retained first-kind coefficient cache. -/
theorem lower_second (connection : Connection data) :
    Matrix.add (Matrix.scalarScale data.form.matrix.c (connection.coefficients.get 0))
      (Matrix.scalarScale data.form.matrix.d (connection.coefficients.get 1)) = connection.lowered.get 1 := by
  have cancel := congrArg Matrix.c data.mul_inverse
  have keep := congrArg Matrix.d data.mul_inverse
  dsimp only [Matrix.mul, Matrix.identity] at cancel keep
  rewrite [connection.coefficients_eq 0, connection.coefficients_eq 1]
  change Matrix.add (Matrix.scalarScale data.form.matrix.c
    (Matrix.add (Matrix.scalarScale data.inverse.a (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.b (connection.lowered.get 1))))
    (Matrix.scalarScale data.form.matrix.d
      (Matrix.add (Matrix.scalarScale data.inverse.c (connection.lowered.get 0))
        (Matrix.scalarScale data.inverse.d (connection.lowered.get 1)))) = _
  have shifted := combine data.form.matrix.c data.form.matrix.d data.inverse.b data.inverse.a
    data.inverse.d data.inverse.c (connection.lowered.get 1) (connection.lowered.get 0) keep cancel
  apply Eq.trans (show _ =
    Matrix.add (Matrix.scalarScale data.form.matrix.c
      (Matrix.add (Matrix.scalarScale data.inverse.b (connection.lowered.get 1))
        (Matrix.scalarScale data.inverse.a (connection.lowered.get 0))))
      (Matrix.scalarScale data.form.matrix.d
        (Matrix.add (Matrix.scalarScale data.inverse.d (connection.lowered.get 1))
          (Matrix.scalarScale data.inverse.c (connection.lowered.get 0)))) from by
            apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1)
  exact shifted

/-- All independent coordinate equations for compatibility with the original symmetric metric.

The three original coefficient derivatives in each coordinate equal the two
connection contractions in that coordinate. Symmetry supplies the other two
matrix entries, so these six equations cover the whole metric tensor.
-/
@[expose] def Compatible (connection : Connection data) : Prop :=
  let g := data.form.matrix
  let dx := data.first.get 0
  let dy := data.first.get 1
  let first := connection.coefficients.get 0
  let second := connection.coefficients.get 1
  dx.a = 2 * (g.a * first.a + g.b * second.a) ∧
    dx.b = (g.b * first.a + g.d * second.a) + (g.a * first.b + g.b * second.b) ∧
      dx.d = 2 * (g.b * first.b + g.d * second.b) ∧
        dy.a = 2 * (g.a * first.b + g.b * second.b) ∧
          dy.b = (g.b * first.b + g.d * second.b) + (g.a * first.d + g.b * second.d) ∧
            dy.d = 2 * (g.b * first.d + g.d * second.d)

/-- The constructed Levi–Civita connection satisfies every original metric-compatibility equation.

The admitted metric's inverse identities recover the retained first-kind
coefficients. Their coordinate half-sum identities give all six independent
symmetric metric-derivative equations at the original point.
-/
theorem metric_compatibility (connection : Connection data) : connection.Compatible := by
  have firstA := congrArg Matrix.a connection.lower_first
  have firstB := congrArg Matrix.b connection.lower_first
  have firstD := congrArg Matrix.d connection.lower_first
  have secondA := congrArg Matrix.a connection.lower_second
  have secondB := congrArg Matrix.b connection.lower_second
  have secondD := congrArg Matrix.d connection.lower_second
  dsimp only [Matrix.add, Matrix.scalarScale] at firstA firstB firstD secondA secondB secondD
  rewrite [data.form.symmetric] at secondA secondB secondD
  have firstValues : connection.lowered.get 0 =
      ⟨(data.first.get 0).a / 2, (data.first.get 1).a / 2,
        (data.first.get 1).a / 2, (2 * (data.first.get 1).b - (data.first.get 0).d) / 2⟩ :=
    connection.lowered_eq 0
  have secondValues : connection.lowered.get 1 =
      ⟨(2 * (data.first.get 0).b - (data.first.get 1).a) / 2,
        (data.first.get 0).d / 2, (data.first.get 0).d / 2, (data.first.get 1).d / 2⟩ :=
    connection.lowered_eq 1
  unfold Compatible
  constructor
  · rewrite [firstA, firstValues]
    exact (Fraction.Compatibility.twice_half _).symm
  · constructor
    · rewrite [secondA, firstB, firstValues, secondValues]
      exact (Fraction.Compatibility.complementary_halves _ _).symm
    · constructor
      · rewrite [secondB, secondValues]
        exact (Fraction.Compatibility.twice_half _).symm
      · constructor
        · rewrite [firstB, firstValues]
          exact (Fraction.Compatibility.twice_half _).symm
        · constructor
          · rewrite [secondB, firstD, firstValues, secondValues]
            change _ = (data.first.get 0).d / 2 +
              (2 * (data.first.get 1).b - (data.first.get 0).d) / 2
            rewrite [add_comm]
            exact (Fraction.Compatibility.complementary_halves _ _).symm
          · rewrite [secondD, secondValues]
            exact (Fraction.Compatibility.twice_half _).symm

/-- Each original metric partial contracts the same constructed coordinate Levi–Civita form. -/
theorem form_metric_compatibility (connection : Connection data) (formIndex : Fin 2) :
    data.first.get formIndex = Matrix.add
      (Matrix.mul (formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) formIndex).transpose
        data.form.matrix)
      (Matrix.mul data.form.matrix (formMatrix (connection.coefficients.get 0)
        (connection.coefficients.get 1) formIndex)) := by
  have compatibility := connection.metric_compatibility
  dsimp only [Connection.Compatible] at compatibility
  by_cases firstIndex : formIndex.val = 0
  · have index : formIndex = 0 := Fin.ext firstIndex
    rewrite [index]
    dsimp only [Connection.formMatrix]
    simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl)]
    dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
    rewrite [data.form.symmetric]
    apply Matrix.ext
    · exact compatibility.1.trans (by ring1)
    · exact compatibility.2.1.trans (by ring1)
    · exact (data.first_symmetric 0).trans (compatibility.2.1.trans (by ring1))
    · exact compatibility.2.2.1.trans (by ring1)
  · have value : formIndex.val = 1 := by omega0
    have index : formIndex = 1 := Fin.ext value
    rewrite [index]
    dsimp only [Connection.formMatrix]
    simp only [ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    dsimp only [Matrix.add, Matrix.mul, Matrix.transpose]
    rewrite [data.form.symmetric, connection.torsion_free 0, connection.torsion_free 1]
    apply Matrix.ext
    · exact compatibility.2.2.2.1.trans (by ring1)
    · exact compatibility.2.2.2.2.1.trans (by ring1)
    · exact (data.first_symmetric 1).trans (compatibility.2.2.2.2.1.trans (by ring1))
    · exact compatibility.2.2.2.2.2.trans (by ring1)

/-- A retained rational scalar whose double is the supplied value equals that value's actual half. -/
private theorem half_from_twice (value numerator : Rational) (double : numerator = 2 * value) :
    value = numerator / 2 := by
  apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  calc
    _ = 2 * value := by ring1
    _ = numerator := double.symm
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne numerator 2 (by decide)).symm

/-- Cancel the same nonzero rational factor two from a retained scalar equality. -/
private theorem cancel_twice (left right : Rational) (equality : 2 * left = 2 * right) : left = right := by
  apply Fraction.Field.mul_right_cancel_of_ne (show (2 : Rational) ≠ 0 by decide)
  exact (by ring1 : left * 2 = 2 * left).trans (equality.trans (by ring1))

/-- Torsion-free coordinate form pairs with identical original metric contractions are identical.

The two pairs remain original input matrices. Their common contractions
recover the same lowered entries, and the same admitted metric's retained
inverse cancels the original Gram matrix without recomputing an inverse.
-/
theorem forms_eq_of_contractions (data : Field.Differential metric point admitted)
    (first second otherFirst otherSecond : Matrix Rational)
    (torsionFirst : first.b = second.a) (torsionSecond : first.d = second.c)
    (otherTorsionFirst : otherFirst.b = otherSecond.a) (otherTorsionSecond : otherFirst.d = otherSecond.c)
    (firstContraction : Matrix.add (Matrix.mul first.transpose data.form.matrix) (Matrix.mul data.form.matrix first) =
      Matrix.add (Matrix.mul otherFirst.transpose data.form.matrix) (Matrix.mul data.form.matrix otherFirst))
    (secondContraction :
      Matrix.add (Matrix.mul second.transpose data.form.matrix) (Matrix.mul data.form.matrix second) =
      Matrix.add (Matrix.mul otherSecond.transpose data.form.matrix) (Matrix.mul data.form.matrix otherSecond)) :
    first = otherFirst ∧ second = otherSecond := by
  have dxA := congrArg Matrix.a firstContraction
  have dxB := congrArg Matrix.b firstContraction
  have dxD := congrArg Matrix.d firstContraction
  have dyA := congrArg Matrix.a secondContraction
  have dyB := congrArg Matrix.b secondContraction
  have dyD := congrArg Matrix.d secondContraction
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at dxA dxB dxD dyA dyB dyD
  rewrite [data.form.symmetric] at dxA dxD dyA dyD
  have firstA : data.form.matrix.a * first.a + data.form.matrix.b * first.c =
      data.form.matrix.a * otherFirst.a + data.form.matrix.b * otherFirst.c := by
    apply cancel_twice
    calc
      _ = first.a * data.form.matrix.a + first.c * data.form.matrix.b +
        (data.form.matrix.a * first.a + data.form.matrix.b * first.c) := by ring1
      _ = _ := dxA
      _ = _ := by ring1
  have firstB : data.form.matrix.a * first.b + data.form.matrix.b * first.d =
      data.form.matrix.a * otherFirst.b + data.form.matrix.b * otherFirst.d := by
    apply cancel_twice
    calc
      _ = second.a * data.form.matrix.a + second.c * data.form.matrix.b +
        (data.form.matrix.a * second.a + data.form.matrix.b * second.c) := by
          rewrite [torsionFirst, torsionSecond]
          ring1
      _ = _ := dyA
      _ = _ := by rewrite [otherTorsionFirst, otherTorsionSecond]; ring1
  have firstC : data.form.matrix.b * first.a + data.form.matrix.d * first.c =
      data.form.matrix.b * otherFirst.a + data.form.matrix.d * otherFirst.c := by
    apply cancel_twice
    calc
      _ = 2 * (first.a * data.form.matrix.b + first.c * data.form.matrix.d +
          (data.form.matrix.a * first.b + data.form.matrix.b * first.d)) -
        (second.a * data.form.matrix.a + second.c * data.form.matrix.b +
          (data.form.matrix.a * second.a + data.form.matrix.b * second.c)) := by
        rewrite [torsionFirst, torsionSecond]
        ring1
      _ = 2 * (otherFirst.a * data.form.matrix.b + otherFirst.c * data.form.matrix.d +
          (data.form.matrix.a * otherFirst.b + data.form.matrix.b * otherFirst.d)) -
        (otherSecond.a * data.form.matrix.a + otherSecond.c * data.form.matrix.b +
          (data.form.matrix.a * otherSecond.a + data.form.matrix.b * otherSecond.c)) :=
        congrArg₂ (fun left right : Rational => 2 * left - right) dxB dyA
      _ = _ := by rewrite [otherTorsionFirst, otherTorsionSecond]; ring1
  have firstD : data.form.matrix.b * first.b + data.form.matrix.d * first.d =
      data.form.matrix.b * otherFirst.b + data.form.matrix.d * otherFirst.d := by
    apply cancel_twice
    calc
      _ = first.b * data.form.matrix.b + first.d * data.form.matrix.d +
        (data.form.matrix.b * first.b + data.form.matrix.d * first.d) := by ring1
      _ = _ := dxD
      _ = _ := by ring1
  have secondA : data.form.matrix.a * second.a + data.form.matrix.b * second.c =
      data.form.matrix.a * otherSecond.a + data.form.matrix.b * otherSecond.c := by
    apply cancel_twice
    calc
      _ = second.a * data.form.matrix.a + second.c * data.form.matrix.b +
        (data.form.matrix.a * second.a + data.form.matrix.b * second.c) := by ring1
      _ = _ := dyA
      _ = _ := by ring1
  have secondB : data.form.matrix.a * second.b + data.form.matrix.b * second.d =
      data.form.matrix.a * otherSecond.b + data.form.matrix.b * otherSecond.d := by
    apply cancel_twice
    calc
      _ = 2 * (second.a * data.form.matrix.b + second.c * data.form.matrix.d +
          (data.form.matrix.a * second.b + data.form.matrix.b * second.d)) -
        (first.b * data.form.matrix.b + first.d * data.form.matrix.d +
          (data.form.matrix.b * first.b + data.form.matrix.d * first.d)) := by
        rewrite [torsionFirst, torsionSecond]
        ring1
      _ = 2 * (otherSecond.a * data.form.matrix.b + otherSecond.c * data.form.matrix.d +
          (data.form.matrix.a * otherSecond.b + data.form.matrix.b * otherSecond.d)) -
        (otherFirst.b * data.form.matrix.b + otherFirst.d * data.form.matrix.d +
          (data.form.matrix.b * otherFirst.b + data.form.matrix.d * otherFirst.d)) :=
        congrArg₂ (fun left right : Rational => 2 * left - right) dyB dxD
      _ = _ := by rewrite [otherTorsionFirst, otherTorsionSecond]; ring1
  have secondC : data.form.matrix.b * second.a + data.form.matrix.d * second.c =
      data.form.matrix.b * otherSecond.a + data.form.matrix.d * otherSecond.c := by
    rewrite [← torsionFirst, ← torsionSecond, ← otherTorsionFirst, ← otherTorsionSecond]
    exact firstD
  have secondD : data.form.matrix.b * second.b + data.form.matrix.d * second.d =
      data.form.matrix.b * otherSecond.b + data.form.matrix.d * otherSecond.d := by
    apply cancel_twice
    calc
      _ = second.b * data.form.matrix.b + second.d * data.form.matrix.d +
        (data.form.matrix.b * second.b + data.form.matrix.d * second.d) := by ring1
      _ = _ := dyD
      _ = _ := by ring1
  have loweredFirst : Matrix.mul data.form.matrix first = Matrix.mul data.form.matrix otherFirst := by
    rewrite [show data.form.matrix = ⟨data.form.matrix.a, data.form.matrix.b,
      data.form.matrix.b, data.form.matrix.d⟩ by
      apply Matrix.ext <;> first | rfl | exact data.form.symmetric]
    exact Matrix.ext firstA firstB firstC firstD
  have loweredSecond : Matrix.mul data.form.matrix second = Matrix.mul data.form.matrix otherSecond := by
    rewrite [show data.form.matrix = ⟨data.form.matrix.a, data.form.matrix.b,
      data.form.matrix.b, data.form.matrix.d⟩ by
      apply Matrix.ext <;> first | rfl | exact data.form.symmetric]
    exact Matrix.ext secondA secondB secondC secondD
  have cancelFirst := congrArg (Matrix.mul data.inverse) loweredFirst
  have cancelSecond := congrArg (Matrix.mul data.inverse) loweredSecond
  rewrite [← Matrix.mul_assoc, ← Matrix.mul_assoc, data.inverse_mul,
    Matrix.identity_mul, Matrix.identity_mul] at cancelFirst cancelSecond
  exact ⟨cancelFirst, cancelSecond⟩

/-- Torsion-free metric-compatible coordinate forms are the same constructed Levi–Civita forms.

Both compatibility equations use the original retained metric and first
partial matrices. The original inverse cache recovers the candidate raised
coefficients from their uniquely determined Koszul first-kind contractions.
-/
theorem forms_eq_of_compatible (connection : Connection data) (first second : Matrix Rational)
    (torsionFirst : first.b = second.a) (torsionSecond : first.d = second.c)
    (compatibleFirst : data.first.get 0 = Matrix.add
      (Matrix.mul first.transpose data.form.matrix) (Matrix.mul data.form.matrix first))
    (compatibleSecond : data.first.get 1 = Matrix.add
      (Matrix.mul second.transpose data.form.matrix) (Matrix.mul data.form.matrix second)) :
    formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) 0 = first ∧
      formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) 1 = second := by
  let firstCoefficients : Matrix Rational := ⟨first.a, first.b, second.a, second.b⟩
  let secondCoefficients : Matrix Rational := ⟨first.c, first.d, second.c, second.d⟩
  have dxA := congrArg Matrix.a compatibleFirst
  have dxB := congrArg Matrix.b compatibleFirst
  have dxD := congrArg Matrix.d compatibleFirst
  have dyA := congrArg Matrix.a compatibleSecond
  have dyB := congrArg Matrix.b compatibleSecond
  have dyD := congrArg Matrix.d compatibleSecond
  dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] at dxA dxB dxD dyA dyB dyD
  rewrite [data.form.symmetric] at dxA dxD dyA dyD
  have lowerFirst : Matrix.add (Matrix.scalarScale data.form.matrix.a firstCoefficients)
      (Matrix.scalarScale data.form.matrix.b secondCoefficients) = firstKind data 0 := by
    dsimp only [Matrix.add, Matrix.scalarScale, firstCoefficients, secondCoefficients]
    apply Matrix.ext
    · exact half_from_twice _ _ (dxA.trans (by ring1))
    · exact half_from_twice _ _ (dyA.trans (by rewrite [← torsionFirst, ← torsionSecond]; ring1))
    · change data.form.matrix.a * second.a + data.form.matrix.b * second.c = (data.first.get 1).a / 2
      exact half_from_twice _ _ (dyA.trans (by ring1))
    · change data.form.matrix.a * second.b + data.form.matrix.b * second.d =
        (2 * (data.first.get 1).b - (data.first.get 0).d) / 2
      apply half_from_twice
      rewrite [dyB, dxD, ← torsionFirst, ← torsionSecond]
      ring1
  have lowerSecond : Matrix.add (Matrix.scalarScale data.form.matrix.c firstCoefficients)
      (Matrix.scalarScale data.form.matrix.d secondCoefficients) = firstKind data 1 := by
    rewrite [data.form.symmetric]
    dsimp only [Matrix.add, Matrix.scalarScale, firstCoefficients, secondCoefficients]
    apply Matrix.ext
    · change data.form.matrix.b * first.a + data.form.matrix.d * first.c =
        (2 * (data.first.get 0).b - (data.first.get 1).a) / 2
      apply half_from_twice
      rewrite [dxB, dyA, ← torsionFirst, ← torsionSecond]
      ring1
    · exact half_from_twice _ _ (dxD.trans (by ring1))
    · change data.form.matrix.b * second.a + data.form.matrix.d * second.c = (data.first.get 0).d / 2
      rewrite [← torsionFirst, ← torsionSecond]
      exact half_from_twice _ _ (dxD.trans (by ring1))
    · exact half_from_twice _ _ (dyD.trans (by ring1))
  have keepFirst := congrArg Matrix.a data.inverse_mul
  have cancelFirst := congrArg Matrix.b data.inverse_mul
  have cancelSecond := congrArg Matrix.c data.inverse_mul
  have keepSecond := congrArg Matrix.d data.inverse_mul
  dsimp only [Matrix.mul, Matrix.identity] at keepFirst cancelFirst cancelSecond keepSecond
  have raisedFirst : connection.coefficients.get 0 = firstCoefficients := by
    rewrite [connection.coefficients_eq]
    change Matrix.add (Matrix.scalarScale data.inverse.a (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.b (connection.lowered.get 1)) = _
    rewrite [connection.lowered_eq, connection.lowered_eq, ← lowerFirst, ← lowerSecond]
    exact combine _ _ _ _ _ _ _ _ keepFirst cancelFirst
  have raisedSecond : connection.coefficients.get 1 = secondCoefficients := by
    rewrite [connection.coefficients_eq]
    change Matrix.add (Matrix.scalarScale data.inverse.c (connection.lowered.get 0))
      (Matrix.scalarScale data.inverse.d (connection.lowered.get 1)) = _
    rewrite [connection.lowered_eq, connection.lowered_eq, ← lowerFirst, ← lowerSecond]
    calc
      _ = Matrix.add
          (Matrix.scalarScale data.inverse.c (Matrix.add
            (Matrix.scalarScale data.form.matrix.b secondCoefficients)
            (Matrix.scalarScale data.form.matrix.a firstCoefficients)))
          (Matrix.scalarScale data.inverse.d (Matrix.add
            (Matrix.scalarScale data.form.matrix.d secondCoefficients)
            (Matrix.scalarScale data.form.matrix.c firstCoefficients))) := by
        apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.scalarScale] <;> ring1
      _ = _ := combine _ _ _ _ _ _ _ _ keepSecond cancelSecond
  rewrite [raisedFirst, raisedSecond]
  exact ⟨rfl, rfl⟩

/-- The original determinant variation is twice the same retained determinant times the connection-form trace. -/
theorem determinant_derivative (connection : Connection data) (direction : Fin 2) :
    data.determinantDerivative direction = 2 * data.form.determinant *
      (formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) direction).trace := by
  have compatibility := connection.metric_compatibility
  dsimp only [Compatible] at compatibility
  by_cases firstIndex : direction.val = 0
  · have index : direction = 0 := Fin.ext firstIndex
    rewrite [index]
    dsimp only [Field.Differential.determinantDerivative, formMatrix, Matrix.trace]
    simp only [ite_eq_left (show (0 : Fin 2).val = 0 by rfl)]
    rewrite [compatibility.1, compatibility.2.1, compatibility.2.2.1, data.form.determinant_coordinate]
    ring1
  · have value : direction.val = 1 := by omega0
    have index : direction = 1 := Fin.ext value
    rewrite [index]
    dsimp only [Field.Differential.determinantDerivative, formMatrix, Matrix.trace]
    simp only [ite_eq_right (show ¬ (1 : Fin 2).val = 0 by decide)]
    rewrite [compatibility.2.2.2.1, compatibility.2.2.2.2.1, compatibility.2.2.2.2.2,
      data.form.determinant_coordinate, connection.torsion_free 0]
    ring1

/-- Zero actual retained first partials force the same original Levi–Civita forms to vanish.

The zero candidate is torsion free and compatible with the original metric
and supplied first-bank readbacks. Uniqueness consumes that original metric
inverse and the connection's own retained coefficient caches. -/
theorem forms_zero_of_first (connection : Connection data)
    (first : ∀ direction, data.first.get direction = ⟨0, 0, 0, 0⟩) (direction : Fin 2) :
    formMatrix (connection.coefficients.get 0) (connection.coefficients.get 1) direction = ⟨0, 0, 0, 0⟩ := by
  have compatible (index : Fin 2) : data.first.get index = Matrix.add
      (Matrix.mul (⟨0, 0, 0, 0⟩ : Matrix Rational).transpose data.form.matrix)
      (Matrix.mul data.form.matrix ⟨0, 0, 0, 0⟩) := by
    rewrite [first index]
    apply Matrix.ext <;> dsimp only [Matrix.add, Matrix.mul, Matrix.transpose] <;> ring1
  have same := connection.forms_eq_of_compatible ⟨0, 0, 0, 0⟩ ⟨0, 0, 0, 0⟩ rfl rfl
    (compatible 0) (compatible 1)
  have positions : direction = 0 ∨ direction = 1 :=
    (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) direction
  rcases positions with zero | one
  · cases zero
    exact same.1
  · cases one
    exact same.2

end Connection

end Purelib.Geometry.Plane.Metric

public section

namespace Purelib.Geometry.Plane.Metric.Connection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

variable {metric : Field} {point : Point Rational} {admitted : metric.Admitted point}
  {data : Field.Differential metric point admitted}

/-- Scaling the path velocity and actual field derivative scales the same connection's covariant derivative.

The scalar may be signed or zero. The metric differential, retained
connection coefficients and field value stay unchanged; no parameter
inverse or field equation is required.
-/
theorem covariantDerivative_scale (connection : Connection data) (scalar : Rational)
    (velocity value derivative : Point Rational) :
    connection.covariantDerivative ⟨scalar * velocity.x, scalar * velocity.y⟩ value
        ⟨scalar * derivative.x, scalar * derivative.y⟩ =
      ⟨scalar * (connection.covariantDerivative velocity value derivative).x,
        scalar * (connection.covariantDerivative velocity value derivative).y⟩ := by
  apply Point.ext <;>
    dsimp only [covariantDerivative, along, Matrix.add, Matrix.scalarScale] <;> ring1

/-- The same retained metric measures the signed reparameterized covariant residual with the true squared factor. -/
theorem covariantDerivative_quadrance_scale (connection : Connection data) (scalar : Rational)
    (velocity value derivative : Point Rational) :
    data.form.quadrance (connection.covariantDerivative ⟨scalar * velocity.x, scalar * velocity.y⟩ value
        ⟨scalar * derivative.x, scalar * derivative.y⟩) =
      scalar ^ 2 * data.form.quadrance (connection.covariantDerivative velocity value derivative) :=
  (congrArg data.form.quadrance (connection.covariantDerivative_scale scalar velocity value derivative)).trans
    (data.form.quadrance_scale scalar _)

end Purelib.Geometry.Plane.Metric.Connection
