module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables

/-!
# Physical sheet readback for retained boundary tables

The supplied endpoint table's forward matching reads a physical sheet at
the original infinity position.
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

/-- Read the physical sheet of an original infinity position through the same saved table's forward map.

The higher branch reads the original decomposition label; the reciprocal
branch reads its genuine component label. The supplied table and raw
matching remain the same retained values, with no new classification.
-/
@[expose] public def tableSheet {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) (source : Fin saved.sources.positions.length)
    {member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates}
    (table : FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member)
    (position : Position prepared.components.decomposition) : Fin sheets :=
  PSum.casesOn (motive := fun parameters =>
      (matched : MatchingAt raw parameters) →
      TableAt raw source member parameters matched →
        Fin sheets) raw.2.1
    (fun reciprocal =>
      PSigma.casesOn (motive := fun reciprocal =>
          (matched : MatchingAt raw (PSum.inl reciprocal)) →
          TableAt raw source member (PSum.inl reciprocal) matched →
            Fin sheets) reciprocal
        (fun _one _inputs _matched actualTable =>
          actualTable.bijection.forward position.1))
    (fun higherParameters =>
      PSigma.casesOn (motive := fun higherParameters =>
          (matched : MatchingAt raw (PSum.inr higherParameters)) →
          TableAt raw source member (PSum.inr higherParameters) matched →
            Fin sheets) higherParameters
        (fun two rootInputs =>
          Sigma.casesOn (motive := fun rootInputs =>
              (matched : MatchingAt raw (PSum.inr ⟨two, rootInputs⟩)) →
              TableAt raw source member (PSum.inr ⟨two, rootInputs⟩) matched →
                Fin sheets) rootInputs
            (fun _roots _inputs _matched actualTable =>
              actualTable.bijection.forward (prepared.components.decomposition.read position))))
    raw.2.2 table

end Fibre

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
