module

import Purelib.Curves.Superelliptic.Infinity.Radial.Comparison
public import Purelib.Curves.Superelliptic.Infinity.Radial
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine

/-! # The original signed prefix through its retained bottom-right target -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid
namespace SourcePayments.Radial

open Purelib
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data
open SourceOccurrences (ReciprocalReflection)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- The actual signed prefix through the located bottom-right target matches its retained reflected prefix.

The original bottom-right row and width pick the same signed source.
Its ordinal determines the real terminal column and every preceding
native occurrence of the prefix.
-/
public theorem bottomRight_reflectedPrefix_target (payments : SourcePayments saved initial requested)
    (radial : Radial payments) (sheet : Fin sheets) (row : saved.sources.BottomRightRow)
    (width : Nat) (sameWidth : width = 2 ^ saved.meshes.refined.depth) :
    let source := row.source width sameWidth
    let through := Fin.cast saved.sources.positions_length source
    let prefixIndex := fun index : Fin (through.val + 1) => Fin.castLE (Nat.succ_le_of_lt through.isLt) index
    let terminal := (atIncoming payments payments.incoming sheet source).qTargetIndex
    (radial.perimeter.boundaryMatching (cyclicSuccessor saved.sources.keys_positive through)).forward terminal =
      (Fin.Bijection.along id (List.ofFn fun index => radial.perimeter.targetMatching (prefixIndex index))).forward
        (anchorIndex payments sheet) := by
  let source := row.source width sameWidth
  let through := Fin.cast saved.sources.positions_length source
  let boundary := radial.perimeter.boundaryMatching (cyclicSuccessor saved.sources.keys_positive through)
  let read (index : Fin saved.sources.positions.length) :=
    boundary.forward (atIncoming payments payments.incoming sheet index).qTargetIndex
  have sourceRead : ReciprocalReflection.sourceAt through = source := Fin.ext rfl
  have compared := reflectedPrefix_target payments radial sheet through
  exact (congrArg read sourceRead).symm.trans compared

end SourcePayments.Radial
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
