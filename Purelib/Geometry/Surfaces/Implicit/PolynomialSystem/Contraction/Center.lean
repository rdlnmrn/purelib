module

public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction
public import Purelib.Data.Rat.Interval.Bisection

/-! # Rational midpoint proposals for polynomial contractions -/

namespace Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (midpoint lower_le_midpoint midpoint_le_upper)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

local notation "Polynomials" => Vector3 (Sparse Rational 3)

/-- The coordinatewise rational midpoint, retained as a seed in the actual original box. -/
public def centerSeed (box : Box) : {point : Vector3 Rational // box.Contains (spatialCoordinate point)} :=
  let middle (axis : Fin 3) := midpoint (box.axis axis)
  ⟨⟨middle 0, middle 1, middle 2⟩, fun axis =>
    (spatialCoordinate_assembled middle axis).symm ▸
      ⟨lower_le_midpoint (box.axis axis), midpoint_le_upper (box.axis axis)⟩⟩

/-- Each seed coordinate is the rational midpoint of that exact original interval. -/
public theorem centerSeed_coordinate (box : Box) (axis : Fin 3) :
    spatialCoordinate (centerSeed box).val axis = midpoint (box.axis axis) :=
  spatialCoordinate_assembled (fun coordinate => midpoint (box.axis coordinate)) axis

set_option genInjectivity false in
/-- A correction proposed using the original system's Jacobian at the exact rational box center.

The same observed Jacobian either has zero determinant at that point or
provides the correction for an ordinary contraction attempt on the
original box. An invertible center Jacobian still requires the usual
contraction and invariance checks.
-/
public inductive CenterProposal (system : Polynomials) (box : Box) where
  /-- The original midpoint Jacobian has zero determinant. -/
  | singular (matrix : Matrix3 Rational) (read : matrix = jacobian system (centerSeed box).val)
      (zero : matrix.determinant = 0)
  /-- The inverse of the original midpoint Jacobian supplies the ordinary checked-attempt inputs. -/
  | proposed (matrix : Matrix3 Rational) (read : matrix = jacobian system (centerSeed box).val)
      (nonzero : matrix.determinant ≠ 0) (attempt : Attempt system box)
      (original : attempt = Attempt.build system box (matrix.inverse nonzero) (centerSeed box))

namespace CenterProposal

/-- Evaluate the actual midpoint Jacobian once and propose its rational inverse whenever defined. -/
public def build (system : Polynomials) (box : Box) : CenterProposal system box :=
  let seed := centerSeed box
  let matrix := jacobian system seed.val
  if zero : matrix.determinant = 0 then
    .singular matrix rfl zero
  else
    .proposed matrix rfl zero (Attempt.build system box (matrix.inverse zero) seed) rfl

/-- Supply the actual centered attempt to an existing checker that accepts optional proposals. -/
public def attempt? {system : Polynomials} {box : Box} :
    CenterProposal system box → Option (Attempt system box)
  | .singular _ _ _ => none
  | .proposed _ _ _ attempt _ => some attempt

end CenterProposal

end Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Contraction
