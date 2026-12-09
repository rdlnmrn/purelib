module

import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.FibreGrid.Moves.Trace
import Purelib.Data.Fin.Bijection.Path
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Infinity.Radial.Comparison.Rows
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter
public import Purelib.Curves.Superelliptic.Infinity.Radial
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.QMatching.IndexSpine
import Purelib.Curves.Superelliptic.Infinity.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.VertexPayments.QMatching

/-!
# Matching the retained radial perimeter with its physical source actions

The original bank frames and dyadic target words identify the common
radial row action at each physical source. The ordered list of those
actions identifies the retained bottom perimeter at the original anchors.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation
open BoundaryPreparation.FrameSources
open SourceOccurrences (ReciprocalReflection)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

namespace SourcePayments.Radial

/-- The actual reflected prefix reaches the original signed target through its retained terminal column.

The original incoming sheet determines all native q steps. The reflected
prefix uses exactly the same bounded source ordinals and the same anchor.
The right boundary action is the actual retained successor column.
-/
public theorem reflectedPrefix_target (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (sheet : Fin sheets) (through : Fin saved.sources.keys.length) :
    let prefixIndex := fun index : Fin (through.val + 1) => Fin.castLE (Nat.succ_le_of_lt through.isLt) index
    let terminal := (atIncoming payments payments.incoming sheet (ReciprocalReflection.sourceAt through)).qTargetIndex
    (radial.perimeter.boundaryMatching
      (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive through)).forward terminal =
        (Fin.Bijection.along id (List.ofFn fun index => radial.perimeter.targetMatching (prefixIndex index))).forward
          (anchorIndex payments sheet) := by
  let prefixIndex := fun index : Fin (through.val + 1) => Fin.castLE (Nat.succ_le_of_lt through.isLt) index
  let indices := List.ofFn prefixIndex
  let native := fun index : Fin saved.sources.keys.length => payments.qMatching index
    ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet)
  let reflected := radial.perimeter.sourceMatching
  let anchor := anchorIndex payments sheet
  have rowRead := Fin.Bijection.along_congr reflected native indices
    (fun index _ label => source_matching payments radial index
      ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet) label) anchor
  have reflectedWord := List.OfFn.Basic.map_ofFn (function := prefixIndex) (transform := reflected)
  have nativeWord := List.OfFn.Basic.map_ofFn (function := prefixIndex) (transform := native)
  let read (word : List (Fin.Bijection payments.bank.degree.val.value payments.bank.degree.val.value)) :=
    (Fin.Bijection.along id word).forward anchor
  have sourceRead :
      (Fin.Bijection.along id (List.ofFn fun index => reflected (prefixIndex index))).forward anchor =
        (Fin.Bijection.along id (List.ofFn fun index => native (prefixIndex index))).forward anchor :=
    (congrArg read reflectedWord).symm.trans ((Fin.Bijection.along_map id reflected indices anchor).trans
      (rowRead.trans ((Fin.Bijection.along_map id native indices anchor).symm.trans (congrArg read nativeWord))))
  let boundary := radial.perimeter.boundaryMatching
    (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive through)
  have original := qMatching_prefix_target payments sheet through
  exact (congrArg boundary.forward (sourceRead.trans original).symm).trans
    (radial.perimeter.prefix_matching through anchor)

/-- The actual incoming physical-sheet actions have the same complete ordered q action as the reflected perimeter.

Each old source action is compared internally to the retained common
radial bottom row. The radial strip theorem then cancels its same shared
columns. The incoming physical-sheet map and all original occurrences
remain the retained ones; no phase or reference identity follows here.
-/
private theorem matching_incoming (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (sheet : Fin sheets) (label : Fin payments.bank.degree.val.value) :
    (Fin.Bijection.along id (List.ofFn fun index : Fin saved.sources.keys.length =>
      payments.qMatching index
        ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet))).forward label =
      (Fin.Bijection.along id (List.ofFn radial.perimeter.targetMatching)).forward label := by
  let old := fun index : Fin saved.sources.keys.length => payments.qMatching index
    ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet)
  let common := radial.perimeter.sourceMatching
  have scalar := Fin.Bijection.along_congr old common
    (List.ofFn (fun index : Fin saved.sources.keys.length => index))
    (fun index _ label => (source_matching payments radial index
      ((payments.incoming.values (ReciprocalReflection.sourceAt index)).forward sheet) label).symm) label
  have oldMap := Fin.Bijection.along_map id old
    (List.ofFn (fun index : Fin saved.sources.keys.length => index)) label
  have commonMap := Fin.Bijection.along_map id common
    (List.ofFn (fun index : Fin saved.sources.keys.length => index)) label
  have oldWord := List.OfFn.Basic.map_ofFn
    (function := fun index : Fin saved.sources.keys.length => index) (transform := old)
  have commonWord := List.OfFn.Basic.map_ofFn
    (function := fun index : Fin saved.sources.keys.length => index) (transform := common)
  have ordered := (congrArg (fun values : List (Fin.Bijection payments.bank.degree.val.value
      payments.bank.degree.val.value) => (Fin.Bijection.along id values).forward label) oldWord).symm.trans
    (oldMap.trans (scalar.trans
      (commonMap.symm.trans (congrArg (fun values : List (Fin.Bijection payments.bank.degree.val.value
        payments.bank.degree.val.value) => (Fin.Bijection.along id values).forward label) commonWord))))
  exact ordered.trans (radial.matching label)

/-- The reflected perimeter sends the actual initial anchor index to the original returned physical anchor.

The radial comparison consumes the same ordered saved q actions. Their
physical index spine supplies the endpoint equation through the retained
adjacent and closing table joins, preserving the original anchor family.
-/
public theorem matching_returned (payments : SourcePayments saved initial requested) (radial : Radial payments)
    (sheet : Fin sheets) :
    (Fin.Bijection.along id (List.ofFn radial.perimeter.targetMatching)).forward (anchorIndex payments sheet) =
      anchorIndex payments ((FrameSources.Prefixes.returned payments.coarse).forward sheet) :=
  (matching_incoming payments radial sheet (anchorIndex payments sheet)).symm.trans
    (qMatching_returned payments sheet)

end SourcePayments.Radial

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
