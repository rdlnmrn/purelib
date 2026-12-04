module

public import Purelib.Polynomial.Multivariate.Sparse.Ring
public import Purelib.Data.Vector.Scan
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Materialized powers of the original sparse polynomial

One structural scan stores every bounded original power, multiplying the
preceding retained coefficient table by the same original polynomial once.
Indexed readbacks identify the original finite power procedure exactly.
-/

public section

namespace Purelib.Polynomial.Multivariate.Sparse

open Purelib.Data
open Purelib.Data.Vector.Basic (vectorOfFn)

variable {R : Type} [CommRing R] [DecidableEq R] {arity : Nat}

set_option genInjectivity false in
/-- Bounded powers retain the actual original sparse polynomial and one materialized recurrence table.

The supplied degree bounds the stored indices. The table is the original
finite scan of repeated multiplication, rather than a function that computes
the same power again whenever a later coefficient occurrence requests it.
-/
structure Powers (polynomial : Sparse R arity) (degree : Nat) where
  /-- The original zero-through-degree powers are stored as one structural spine. -/
  values : Data.Vector (Sparse R arity) (degree + 1)
  /-- The stored spine is the actual original repeated-multiplication scan. -/
  values_eq : values = Vector.Scan.scan (fun value (_ : Unit) => value * polynomial) 1
    (vectorOfFn (fun _ : Fin degree => ()))

constructive_injectivity Powers

namespace Powers

variable {polynomial : Sparse R arity} {degree : Nat}

/-- Adopt the actual original repeated-multiplication table with its exact finite scan equation. -/
@[expose] def ofValues (polynomial : Sparse R arity) (degree : Nat)
    (values : Data.Vector (Sparse R arity) (degree + 1))
    (values_eq : values = Vector.Scan.scan (fun value (_ : Unit) => value * polynomial) 1
      (vectorOfFn (fun _ : Fin degree => ()))) : Powers polynomial degree :=
  ⟨values, values_eq⟩

/-- Compute every bounded original power once from its retained predecessor. -/
@[expose] def ofPolynomial (polynomial : Sparse R arity) (degree : Nat) : Powers polynomial degree :=
  let steps := vectorOfFn (fun _ : Fin degree => ())
  let values := Vector.Scan.scan (fun value (_ : Unit) => value * polynomial) 1 steps
  ofValues polynomial degree values rfl

/-- The actual materialized scan reads the same original ring power at every bounded index. -/
private theorem scan_power (polynomial : Sparse R arity) (degree : Nat) (index : Fin (degree + 1)) :
    (Vector.Scan.scan (fun value (_ : Unit) => value * polynomial) 1
      (vectorOfFn (fun _ : Fin degree => ()))).get index = polynomial ^ index.val := by
  let steps := vectorOfFn (fun _ : Fin degree => ())
  let table := Vector.Scan.scan (fun value (_ : Unit) => value * polynomial) 1 steps
  have every : ∀ position : Nat, (bounded : position < degree + 1) →
      table.get ⟨position, bounded⟩ = polynomial ^ position := by
    intro position
    induction position with
    | zero =>
        intro bounded
        have actual := Vector.Scan.scan_zero (fun value (_ : Unit) => value * polynomial) steps 1
        exact actual.trans (pow_zero polynomial).symm
    | succ position ih =>
        intro bounded
        have below : position < degree := Nat.lt_of_succ_lt_succ bounded
        have previous : position < degree + 1 := Nat.lt_trans below (Nat.lt_succ_self degree)
        have actual := Vector.Scan.scan_step (fun value (_ : Unit) => value * polynomial) steps 1 ⟨position, below⟩
        change table.get ⟨position + 1, bounded⟩ = table.get ⟨position, previous⟩ * polynomial at actual
        exact actual.trans ((congrArg (fun value => value * polynomial) (ih previous)).trans
          (pow_succ polynomial position).symm)
  exact every index.val index.isLt

/-- Every stored power reads the exact original sparse finite power procedure, with the same base and exponent. -/
theorem get_eq (powers : Powers polynomial degree) (index : Fin (degree + 1)) :
    powers.values.get index = Sparse.pow polynomial index.val := by
  rewrite [powers.values_eq]
  exact (scan_power polynomial degree index).trans (Sparse.pow_eq polynomial index.val)

end Powers

end Purelib.Polynomial.Multivariate.Sparse
