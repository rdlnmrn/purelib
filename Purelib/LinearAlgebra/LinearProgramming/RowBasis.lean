module

public import Purelib.LinearAlgebra.LinearProgramming.PhaseTwo

/-! Installing an original objective on a feasible row basis with retained original-row multipliers. -/

public section

namespace Purelib.LinearAlgebra.LinearProgramming

open Purelib.Data.Rat.Fraction
open Purelib.Algebra.FiniteSum.Fin

variable {m n r : Nat}

/-- Equation equivalence and the multipliers explaining each retained equation in original coordinates. -/
structure RowRepresentation (p : Program r n) (matrix : Fin m → Fin n → Rational)
    (rhs : Fin m → Rational) (weights : Fin m → Fin r → Rational) : Prop where
  /-- The original equations and the retained equations have the same solutions. -/
  equations : ∀ x, (∀ k, dot (p.matrix k) x = p.rhs k) ↔ (∀ i, dot (matrix i) x = rhs i)
  /-- The coefficient rows are the displayed combinations of the original rows. -/
  read_matrix : ∀ i j, matrix i j = dot (weights i) (fun k => p.matrix k j)
  /-- The same combinations give their right-hand sides. -/
  read_rhs : ∀ i, rhs i = dot (weights i) p.rhs

set_option genInjectivity false in
/-- A feasible row system with a displayed basic column in each row and its original equation multipliers. -/
structure RowBasis (p : Program r n) (m : Nat) where
  /-- The column held by each row. -/
  basis : Fin m → Fin n
  /-- The retained coefficient rows after row operations. -/
  matrix : Fin m → Fin n → Rational
  /-- The retained right-hand sides. -/
  rhs : Fin m → Rational
  /-- The multipliers of the original equations producing each current row. -/
  weights : Fin m → Fin r → Rational
  /-- All basic columns are unit columns. -/
  unit : ∀ i k, matrix i (basis k) = if i = k then 1 else 0
  /-- Equation equivalence and original-row readback. -/
  represents : RowRepresentation p matrix rhs weights
  /-- The basic point is feasible. -/
  nonnegative : ∀ i, 0 ≤ rhs i

namespace RowBasis

variable {p : Program r n} (R : RowBasis p m)

/-- Compute reduced costs and the objective using the costs of the retained basic columns.
The same coefficients applied to the original-row multipliers recover the original dual coordinates. -/
@[expose] def dictionary : Dictionary p m :=
  let c := fun i => p.cost (R.basis i)
  let y := fun k => dot c (fun i => R.weights i k)
  let T : Tableau m n r :=
    { basis := R.basis, matrix := R.matrix, rhs := R.rhs, rowMultiplier := R.weights, dualMultiplier := y
      reducedCost := fun j => p.cost j - dot c (fun i => R.matrix i j)
      objective := dot c R.rhs }
  { tableau := T, feasible := R.nonnegative
    canonical := {
      column := R.unit
      cost := fun j => by
        change p.cost (R.basis j) - dot c (fun i => R.matrix i (R.basis j)) = 0
        have unit : dot c (fun i => R.matrix i (R.basis j)) = c j :=
          (sumFin_congr fun i => congrArg (fun a => c i * a) (R.unit i j)).trans (dot_unit_right c j)
        rw [unit]
        exact sub_self _ }
    represents := {
      equations := R.represents.equations, matrix := R.represents.read_matrix, rhs := R.represents.read_rhs
      reduced := fun j => by
        change _ - dot c (fun i => R.matrix i j) = _ - dot y (fun k => p.matrix k j)
        apply congrArg (fun a => p.cost j - a)
        exact (sumFin_congr fun i => congrArg (fun a => c i * a) (R.represents.read_matrix i j)).trans
          (dot_transpose R.weights c (fun k => p.matrix k j)).symm
      objective := by
        change dot c R.rhs = dot y p.rhs
        exact (sumFin_congr fun i => congrArg (fun a => c i * a) (R.represents.read_rhs i)).trans
          (dot_transpose R.weights c p.rhs).symm } }

/-- Start from an original program already supplied with feasible right-hand sides and a unit-column basis. -/
@[expose] def identity (p : Program r n) (basis : Fin r → Fin n)
    (unit : ∀ i k, p.matrix i (basis k) = if i = k then 1 else 0)
    (nonnegative : ∀ i, 0 ≤ p.rhs i) : RowBasis p r :=
  { basis, matrix := p.matrix, rhs := p.rhs, weights := fun i k => if k = i then 1 else 0
    unit, nonnegative
    represents := { equations := fun _ => Iff.rfl
                    read_matrix := fun i j => (dot_unit_left i (fun k => p.matrix k j)).symm
                    read_rhs := fun i => (dot_unit_left i p.rhs).symm } }

end RowBasis

end Purelib.LinearAlgebra.LinearProgramming
