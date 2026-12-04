module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Secants
public import Purelib.LinearAlgebra.Coordinates3.Matrix
public import Purelib.Geometry.Surfaces.Implicit.Curvature.Enclosure
import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact secant isolation of a three-coordinate polynomial system -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialSystem

open Purelib.Data.Rat
open Fraction (Rational)
open Interval (Bounds)
open Interval.Arithmetic (add sub mul add_contains sub_contains mul_contains)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

local notation "Polynomials" => Vector3 (Sparse Rational 3)

/-- Evaluate the three original polynomial equations at their common ambient point. -/
public def evaluate (system : Polynomials) (point : Vector3 Rational) : Vector3 Rational :=
  let env := spatialCoordinate point
  ⟨system.t.eval env, system.r.eval env, system.s.eval env⟩

/-- Read the original equations in order as their three coordinates. -/
public theorem evaluate_eq (system : Polynomials) (point : Vector3 Rational) :
    evaluate system point = ⟨system.t.eval (spatialCoordinate point), system.r.eval (spatialCoordinate point),
      system.s.eval (spatialCoordinate point)⟩ := (rfl)

/-- The original Jacobian, with its three partial derivatives in each equation column. -/
public def jacobian (system : Polynomials) (point : Vector3 Rational) : Matrix3 Rational :=
  let env := spatialCoordinate point
  let row := fun axis => ((system.t.coordinateDerivative axis).eval env,
    (system.r.coordinateDerivative axis).eval env, (system.s.coordinateDerivative axis).eval env)
  ⟨(row 0).1, (row 0).2.1, (row 0).2.2, (row 1).1, (row 1).2.1, (row 1).2.2,
    (row 2).1, (row 2).2.1, (row 2).2.2⟩

/-- Read the ordered Jacobian entries as actual coordinate partial evaluations. -/
public theorem jacobian_eq (system : Polynomials) (point : Vector3 Rational) :
    jacobian system point =
      let eval := fun polynomial : Sparse Rational 3 => polynomial.eval (spatialCoordinate point)
      let d := fun polynomial axis => eval (polynomial.coordinateDerivative axis)
      ⟨d system.t 0, d system.r 0, d system.s 0, d system.t 1, d system.r 1, d system.s 1,
        d system.t 2, d system.r 2, d system.s 2⟩ := (rfl)

set_option genInjectivity false in
/-- The three original finite coordinate secant banks of a polynomial system. -/
public structure Secants (system : Polynomials) (box : Box) where
  /-- The retained secants of the first equation. -/
  first : SecantRanges system.t box
  /-- The retained secants of the second equation. -/
  second : SecantRanges system.r box
  /-- The retained secants of the third equation. -/
  third : SecantRanges system.s box

namespace Secants

variable {system : Polynomials} {box : Box}

/-- Compute all three original finite secant banks on the same box. -/
public def build (system : Polynomials) (box : Box) : Secants system box :=
  ⟨SecantRanges.ofEquation system.t box, SecantRanges.ofEquation system.r box, SecantRanges.ofEquation system.s box⟩

/-- Read the ordered interval matrix of the original retained secants. -/
public def matrix (saved : Secants system box) : Matrix3 Bounds :=
  ⟨(saved.first 0).range, (saved.second 0).range, (saved.third 0).range,
    (saved.first 1).range, (saved.second 1).range, (saved.third 1).range,
    (saved.first 2).range, (saved.second 2).range, (saved.third 2).range⟩

/-- The same two products bound the signed minor of an original matrix. -/
private def minor (a b c d : Bounds) : Bounds :=
  sub (mul a b) (mul c d)

private theorem minor_contains {a b c d : Bounds} {x y z w : Rational}
    (ha : a.Contains x) (hb : b.Contains y) (hc : c.Contains z) (hd : d.Contains w) :
    (minor a b c d).Contains (x * y - z * w) :=
  sub_contains (mul_contains a b ha hb) (mul_contains c d hc hd)

/-- Enclose the determinant by the original signed Laplace combination of the matrix intervals. -/
public def matrixDeterminantRange (m : Matrix3 Bounds) : Bounds :=
  add (sub (mul m.tt (minor m.rr m.ss m.rs m.sr)) (mul m.tr (minor m.rt m.ss m.rs m.st)))
    (mul m.ts (minor m.rt m.sr m.rr m.st))

/-- The interval determinant contains the determinant of every admitted exact matrix. -/
public theorem matrixDeterminant_mem {ranges : Matrix3 Bounds} {value : Matrix3 Rational}
    (inside : ContainsMatrix ranges value) : (matrixDeterminantRange ranges).Contains value.determinant := by
  obtain ⟨tt, tr, ts, rt, rr, rs, st, sr, ss⟩ := inside
  exact add_contains _ _ (sub_contains (mul_contains _ _ tt (minor_contains rr ss rs sr))
    (mul_contains _ _ tr (minor_contains rt ss rs st))) (mul_contains _ _ ts (minor_contains rt sr rr st))

/-- Enclose the determinant of every matrix in the original secant ranges. -/
public def determinantRange (saved : Secants system box) : Bounds :=
  matrixDeterminantRange saved.matrix

/-- Every exact matrix admitted by the original secants has enclosed determinant. -/
private theorem determinant_mem {saved : Secants system box} {value : Matrix3 Rational}
    (inside : ContainsMatrix saved.matrix value) : saved.determinantRange.Contains value.determinant :=
  matrixDeterminant_mem inside

/-- The original secant matrix contains every entry of the actual original Jacobian. -/
public theorem jacobian_contains (saved : Secants system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) : ContainsMatrix saved.matrix (jacobian system point) :=
  ⟨(saved.first 0).derivative_contains inside, (saved.second 0).derivative_contains inside,
    (saved.third 0).derivative_contains inside, (saved.first 1).derivative_contains inside,
    (saved.second 1).derivative_contains inside, (saved.third 1).derivative_contains inside,
    (saved.first 2).derivative_contains inside, (saved.second 2).derivative_contains inside,
    (saved.third 2).derivative_contains inside⟩

/-- The enclosure includes the determinant of the actual original Jacobian everywhere in the box. -/
public theorem jacobian_mem (saved : Secants system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    saved.determinantRange.Contains (jacobian system point).determinant :=
  saved.determinant_mem (saved.jacobian_contains inside)

/-- An original nonzero matrix determinant rules out a nonzero displacement in its kernel. -/
private theorem eq_zero_of_rowMul {matrix : Matrix3 Rational} {direction : Vector3 Rational}
    (nonzero : matrix.determinant ≠ 0) (vanishes : matrix.rowMul direction = Vector3.zero) :
    direction = Vector3.zero := by
  have zero : matrix.adjugate.rowMul (Vector3.zero : Vector3 Rational) = Vector3.zero := by
    apply Vector3.ext <;> dsimp only [Matrix3.rowMul, Vector3.zero] <;> ring1
  have adjusted := congrArg matrix.adjugate.rowMul vanishes
  rw [Matrix3.rowMul_mul, Matrix3.mul_adjugate, Matrix3.rowMul_scale, Matrix3.rowMul_identity, zero] at adjusted
  have scalar (coordinate : Vector3 Rational → Rational)
      (read : ∀ scalar vector, coordinate (Vector3.scale scalar vector) = scalar * coordinate vector)
      (zero : coordinate (Vector3.zero : Vector3 Rational) = 0) :
      coordinate direction = coordinate Vector3.zero := by
    have equal := congrArg coordinate adjusted
    rw [read, zero, ← Fraction.Field.mul_zero_direct matrix.determinant] at equal
    exact (Fraction.mul_left_cancel_of_nonzero nonzero equal).trans zero.symm
  exact Vector3.ext (scalar Vector3.t (fun _ _ => rfl) rfl) (scalar Vector3.r (fun _ _ => rfl) rfl)
    (scalar Vector3.s (fun _ _ => rfl) rfl)

/-- A strict determinant sign certifies injectivity of the exact original system on this box.

The secant factor for each equation may differ. The matrix formed by their
original coordinate factors still lies in the same determinant enclosure.
-/
public theorem injective_on (saved : Secants system box) (sign : StrictSign saved.determinantRange)
    {first last : Vector3 Rational} (firstIn : box.Contains (spatialCoordinate first))
    (lastIn : box.Contains (spatialCoordinate last)) (same : evaluate system first = evaluate system last) :
    first = last := by
  obtain ⟨a, inA, readA⟩ := saved.first.coordinateFactors firstIn lastIn
  obtain ⟨b, inB, readB⟩ := saved.second.coordinateFactors firstIn lastIn
  obtain ⟨c, inC, readC⟩ := saved.third.coordinateFactors firstIn lastIn
  let factors : Matrix3 Rational := ⟨a 0, b 0, c 0, a 1, b 1, c 1, a 2, b 2, c 2⟩
  have inside : ContainsMatrix saved.matrix factors :=
    ⟨inA 0, inB 0, inC 0, inA 1, inB 1, inC 1, inA 2, inB 2, inC 2⟩
  have difference : factors.rowMul (last.sub first) = Vector3.zero := by
    unfold evaluate at same
    have aZero := (congrArg Vector3.t same).symm
    have bZero := (congrArg Vector3.r same).symm
    have cZero := (congrArg Vector3.s same).symm
    apply Vector3.ext
    · exact readA.symm.trans ((congrArg (fun value => value - system.t.eval (spatialCoordinate first)) aZero).trans
        (by change _ = (0 : Rational); ring1))
    · exact readB.symm.trans ((congrArg (fun value => value - system.r.eval (spatialCoordinate first)) bZero).trans
        (by change _ = (0 : Rational); ring1))
    · exact readC.symm.trans ((congrArg (fun value => value - system.s.eval (spatialCoordinate first)) cZero).trans
        (by change _ = (0 : Rational); ring1))
  have position := eq_zero_of_rowMul (sign.ne_zero (saved.determinant_mem inside)) difference
  have scalar (first last : Rational) (zero : last - first = 0) : first = last := by
    have addition := congrArg (fun value : Rational => value + first) zero
    rw [show last - first + first = last by ring1, show 0 + first = first by ring1] at addition
    exact addition.symm
  exact Vector3.ext (scalar _ _ (congrArg Vector3.t position)) (scalar _ _ (congrArg Vector3.r position))
    (scalar _ _ (congrArg Vector3.s position))

end Secants

end Purelib.Geometry.Surfaces.Implicit.PolynomialSystem
