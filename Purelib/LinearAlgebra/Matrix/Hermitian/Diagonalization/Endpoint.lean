module

public import Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization.Shift
meta import Purelib.Elab.ConstructiveInjectivity

/-! Endpoint preparation from the original Hermitian matrix. -/

public section

namespace Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization

open Purelib.Data
open Gaussian.Basic (Canonical)
open Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix

set_option genInjectivity false in
/-- A clear endpoint retains its original inverse and computed squared radius. -/
structure EndpointClear {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonalization : Diagonalization matrix) where
  /-- The original matrix inverse and its retained diagonal caches. -/
  inverse : ClearInverse diagonalization
  /-- The squared radius computed from that same inverse. -/
  radiusSq : Rational
  /-- The retained radius is the computed original-inverse radius. -/
  radiusSq_eq : radiusSq = inverse.shiftRadiusSq

constructive_injectivity EndpointClear

/-- The retained endpoint radius is positive, including in dimension zero. -/
theorem EndpointClear.radiusSq_pos {n : Nat} {matrix : SquareMatrix Canonical n}
    {diagonalization : Diagonalization matrix} (clear : EndpointClear diagonalization) :
    0 < clear.radiusSq := by
  rw [clear.radiusSq_eq]
  exact clear.inverse.shiftRadiusSq_pos

/-- Compute the shifted inverse using the retained endpoint inverse and radius. -/
@[expose] def EndpointClear.shiftInverse {n : Nat} {matrix : SquareMatrix Canonical n}
    {diagonalization : Diagonalization matrix} (clear : EndpointClear diagonalization)
    (hermitian : IsHermitian matrix) (value : Rational)
    (small : Gaussian.Norm.Basic.normSq (⟨value, 0⟩ : Canonical) ≤ clear.radiusSq) :
    ClearInverse (Diagonalization.build (shifted matrix (⟨value, 0⟩ : Canonical))
      (shifted_real_hermitian hermitian value)) :=
  clear.inverse.shiftInverse hermitian value (by rw [clear.radiusSq_eq] at small; exact small)

set_option genInjectivity false in
/-- An endpoint scan retains its original singular coordinate or its clear gap data. -/
inductive EndpointOutcome {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonalization : Diagonalization matrix) where
  /-- This coordinate yields a nonzero original-matrix kernel vector. -/
  | singular (index : Fin n) (zero : diagonalization.diagonal index index = 0)
  /-- The same original diagonalization supplies an inverse and positive radius. -/
  | clear (data : EndpointClear diagonalization)

constructive_injectivity EndpointOutcome

/-- Prepare an endpoint outcome using the original inverse-or-kernel scan. -/
@[expose] def prepareEndpointOutcome {n : Nat} {matrix : SquareMatrix Canonical n}
    (diagonalization : Diagonalization matrix) : EndpointOutcome diagonalization :=
  match diagonalization.prepareInverse with
  | .singular index zero => .singular index zero
  | .invertible inverse => .clear ⟨inverse, inverse.shiftRadiusSq, rfl⟩

set_option genInjectivity false in
/-- Preparation retains the computed diagonalization of the same Hermitian matrix. -/
structure EndpointPreparation {n : Nat} (matrix : SquareMatrix Canonical n)
    (hermitian : IsHermitian matrix) where
  /-- The original matrix's actual computed diagonalization. -/
  diagonalization : Diagonalization matrix
  /-- This is the diagonalization built from the supplied Hermitian evidence. -/
  diagonalization_eq : diagonalization = Diagonalization.build matrix hermitian
  /-- The original diagonal scan and its gap or singular result. -/
  outcome : EndpointOutcome diagonalization
  /-- The outcome is computed from the retained diagonalization. -/
  outcome_eq : outcome = prepareEndpointOutcome diagonalization

constructive_injectivity EndpointPreparation

/-- Diagonalize the original Hermitian matrix once and prepare its endpoint result. -/
@[expose] def prepareEndpoint {n : Nat} (matrix : SquareMatrix Canonical n)
    (hermitian : IsHermitian matrix) : EndpointPreparation matrix hermitian :=
  let diagonalization := Diagonalization.build matrix hermitian
  { diagonalization := diagonalization
    diagonalization_eq := rfl
    outcome := prepareEndpointOutcome diagonalization
    outcome_eq := rfl }

end Purelib.LinearAlgebra.Matrix.Hermitian.Diagonalization
