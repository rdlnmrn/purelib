module

import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming.Chords
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Preparation
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport.Reserve
import Purelib.Data.Vector.Dependent

/-! # Repay every retained native signed source word at one common observation stage -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open ComponentSampling.PaidVertices (NativeMovement nativeMovementTolerance prepareNativeMovementReserve)
open Purelib.Data.Rat.Fraction (Rational)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

namespace SourcePayments

variable {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

set_option cleanup.letToHave false in
/-- The original native repayment at one retained source and its propagated input sheet. -/
@[expose] public def SourceMovement
    (payments : SourcePayments saved initial requested)
    (source : Fin saved.sources.positions.length) (seed : Fin sheets) (reserve : Rational) : Type :=
  let word := (atIncoming payments payments.incoming seed source).values
  NativeMovement saved.radius payments.branch word
    (nativeMovementTolerance saved.radius payments.branch word reserve)

/-- The observation stage already stored in the same source movement payment. -/
@[expose] public def SourceMovement.floor {payments : SourcePayments saved initial requested}
    {source : Fin saved.sources.positions.length} {seed : Fin sheets} {reserve : Rational}
    (held : SourceMovement payments source seed reserve) : Nat :=
  held.val

/-- The movement requests retained over the complete original signed source and incoming sheet banks. -/
@[expose] public def NativeMovementBank
    (payments : SourcePayments saved initial requested) (reserve : Rational) : Type _ :=
  DependentVector (fun source : Fin saved.sources.positions.length =>
    DependentVector (fun seed : Fin sheets => SourceMovement payments source seed reserve))

set_option cleanup.letToHave false in
/-- Repay the original cached native comparisons of one propagated signed word. -/
public def prepareSourceMovement (held : SourcePayments.WithChords saved initial requested)
    (source : Fin saved.sources.positions.length) (seed : Fin sheets) (reserve : Rational)
    (positive : 0 < reserve) : SourceMovement held.1 source seed reserve :=
  let word := (atIncoming held.1 held.1.incoming seed source).values
  let chords := atIncomingChords held seed source
  prepareNativeMovementReserve saved.radius held.1.branch word chords reserve positive

end SourcePayments
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
