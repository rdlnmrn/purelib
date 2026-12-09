module

public import Purelib.Curves.Superelliptic.Infinity.Boundary
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
public import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Positions of retained boundary endpoint tables

A physical table reads the original matching at its retained native row.
The endpoint tuple can vary only its bounded physical occurrence index.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace Fibre

/-- The original matching type of a supplied fibre and parameter branch. -/
@[expose] public def MatchingAt {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) : saved.payment.Parameters raw.1.val raw.1.property.2 requested →
      Type _ :=
  (fun {family : saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _}
    (_original : Sigma family) => family) raw.2

/-- The supplied branch's exact physical table at the original face occurrence. -/
@[expose] public def TableAt {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) (source : Fin saved.sources.positions.length)
    (member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates)
    (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
    (matched : MatchingAt raw parameters) : Type _ :=
  FibreAt.Table (⟨parameters, matched⟩ :
    OuterRadius.FibreAt saved.payment raw.1.val raw.1.property.2 requested)
    (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
    (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member

/-- Read the original component/native position at one retained table's physical inverse label.

The actual parameter branch supplies its same saved matching. The higher
branch reads that matching's original position vector; the reciprocal
branch embeds its actual inverse component label using the genuine
base-power-one proof. Neither branch prepares or replaces any table.
-/
@[expose] public def tablePosition {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) (source : Fin saved.sources.positions.length)
    {member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member)
    (sheet : Fin sheets) : Position prepared.components.decomposition :=
  PSum.casesOn (motive := fun parameters =>
      (matched : MatchingAt raw parameters) →
      TableAt raw source member parameters matched →
        Position prepared.components.decomposition) raw.2.1
    (fun reciprocal =>
      PSigma.casesOn (motive := fun reciprocal =>
          (matched : MatchingAt raw (PSum.inl reciprocal)) →
          TableAt raw source member (PSum.inl reciprocal) matched →
            Position prepared.components.decomposition) reciprocal
        (fun one _inputs _matched actualTable =>
          ComponentPoint.reciprocalPosition (prepared := prepared) one
            (actualTable.bijection.backward sheet)))
    (fun higherParameters =>
      PSigma.casesOn (motive := fun higherParameters =>
          (matched : MatchingAt raw (PSum.inr higherParameters)) →
          TableAt raw source member (PSum.inr higherParameters) matched →
            Position prepared.components.decomposition) higherParameters
        (fun two rootInputs =>
          Sigma.casesOn (motive := fun rootInputs =>
              (matched : MatchingAt raw (PSum.inr ⟨two, rootInputs⟩)) →
              TableAt raw source member (PSum.inr ⟨two, rootInputs⟩) matched →
                Position prepared.components.decomposition) rootInputs
            (fun _roots _inputs matched actualTable =>
              matched.matching.positions.get (actualTable.bijection.backward sheet))))
    raw.2.2 table

end Fibre

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
