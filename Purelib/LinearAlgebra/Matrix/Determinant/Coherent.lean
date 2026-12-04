module

public import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
public import Purelib.LinearAlgebra.Matrix.Determinant.Laplace
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Field
meta import Purelib.Elab.ConstructiveInjectivity

/-! Laplace determinants of coherent Gaussian channels and their geometric realizations. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Determinant.Coherent

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

set_option genInjectivity false in
/-- A coherent channel with an operationally equivalent geometric sample program. -/
structure Reading where
  /-- The original coherent channel. -/
  channel : CoherentNamed
  /-- The geometric sample program. -/
  source : GeometricApproximation
  /-- The original channel and the sample program agree operationally. -/
  agreement : Equivalence.NamedEquivalent channel.name source.toApproximation.toNamed

constructive_injectivity Reading

namespace Reading

/-- Construct the exact reading of one Gaussian value. -/
@[expose] def exact (value : Canonical) : Reading :=
  ⟨CoherentNamed.Coherence.exact value, GeometricApproximation.exact value,
    exact_agreesWith value _ (fun _ => rfl)⟩

/-- Add two readings using their original channels and geometric programs. -/
@[expose] def add (left right : Reading) : Reading :=
  ⟨CoherentNamed.add left.channel right.channel, left.source.add right.source,
    add_agreesWith left.channel right.channel left.source right.source _ left.agreement right.agreement
      (fun index => GeometricApproximation.add_sample _ _ index)⟩

/-- Multiply two readings using their original channels and geometric programs. -/
@[expose] def mul (left right : Reading) : Reading :=
  ⟨CoherentNamed.mul left.channel right.channel, left.source.mul right.source,
    mul_agreesWith left.channel right.channel left.source right.source _ left.agreement right.agreement
      (fun index => GeometricApproximation.mul_sample _ _ index)⟩

/-- Negate a reading using its original channel and geometric program. -/
@[expose] def neg (value : Reading) : Reading :=
  ⟨CoherentNamed.neg value.channel, value.source.neg,
    neg_agreesWith value.channel value.source _ value.agreement
      (fun index => GeometricApproximation.neg_sample _ index)⟩

/-- A sum-fold sample equals the scalar sum-fold of the same ordered samples. -/
theorem fold_sample (index : Nat) : ∀ (values : List Reading) (initial : Reading),
    (values.foldl add initial).source.sample index =
      (values.map fun value => value.source.sample index).foldl (fun a b => a + b)
        (initial.source.sample index)
  | [], _ => rfl
  | value :: values, initial => by
      change (values.foldl add (add initial value)).source.sample index = _
      rw [fold_sample, show (add initial value).source.sample index =
        initial.source.sample index + value.source.sample index from
          GeometricApproximation.add_sample _ _ index]
      rfl

end Reading

/-- Compute the first-column Laplace determinant from the supplied original readings.

The recursion retains the original row indices, deleted-row indices, signed
products and left-to-right sum order in both the channel and sample program. -/
def determinant : (n : Nat) → (Fin n → Fin n → Reading) → Reading
  | 0, _ => Reading.exact 1
  | n + 1, entries =>
      (List.ofFn fun row : Fin (n + 1) =>
        ((Reading.exact ((-1 : Canonical) ^ (row : Nat))).mul (entries row 0)).mul
          (determinant n fun minorRow column => entries (Purelib.Data.Fin.skipIndex row minorRow) column.succ))
        |>.foldl Reading.add (Reading.exact 0)

/-- Every determinant sample is the original scalar Laplace determinant of the same entry samples. -/
theorem determinant_sample : ∀ (n : Nat) (entries : Fin n → Fin n → Reading) (index : Nat),
    (determinant n entries).source.sample index =
      Laplace.scalarDeterminant n (matrixOfFn fun row column => (entries row column).source.sample index)
  | 0, _, _ => rfl
  | n + 1, entries, index => by
      have minorEq (row : Fin (n + 1)) :
          Laplace.scalarDeterminant n
              (matrixOfFn fun minorRow column =>
                (entries (Purelib.Data.Fin.skipIndex row minorRow) column.succ).source.sample index) =
            Laplace.scalarDeterminant n (Minor.scalarFirstColumnMinor
              (matrixOfFn fun row column => (entries row column).source.sample index) row) := by
        apply Laplace.scalarDeterminant_congr
        intro minorRow column
        rw [matrixOfFn_apply, Minor.scalarFirstColumnMinor, matrixOfFn_apply, matrixOfFn_apply]
      rw [determinant, Reading.fold_sample,
        show (Reading.exact 0).source.sample index = 0 from rfl,
        Purelib.Data.List.OfFn.Basic.map_ofFn, Laplace.scalarDeterminant]
      apply congrArg (fun values : List Canonical => values.foldl (fun a b => a + b) 0)
      apply Purelib.Data.List.OfFn.Basic.ofFn_congr
      intro row
      change ((Reading.exact ((-1 : Canonical) ^ (row : Nat))).mul (entries row 0)).source.sample index *
        (determinant n fun minorRow column =>
          entries (Purelib.Data.Fin.skipIndex row minorRow) column.succ).source.sample index = _
      rw [show ((Reading.exact ((-1 : Canonical) ^ (row : Nat))).mul (entries row 0)).source.sample index =
        (-1 : Canonical) ^ (row : Nat) * (entries row 0).source.sample index from by
          rw [show (Reading.mul _ _).source.sample index = _ from GeometricApproximation.mul_sample _ _ index,
            show (Reading.exact _).source.sample index = _ from GeometricApproximation.exact_sample _ index],
        determinant_sample, minorEq row, matrixOfFn_apply]

end Purelib.LinearAlgebra.Matrix.Determinant.Coherent
