module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables
public import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Sewing.Geometry
import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.EndpointTables.Sewing.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Approximation.Gaussian.Name.Coherent

/-!
# Sewing retained boundary endpoint tables

The original matching at a common retained row identifies the boundary
positions of two sewn physical endpoints.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

namespace Fibre

/-- Two actual physical tables at one retained raw row read the same infinity position at a sewn vertex.

The original simultaneous vertex map supplies whole-root-program
comparisons to its same retained common bank. Composing through the
actual mapped-vertex equality identifies the two ordinary selections;
the same raw matching's injectivity then recovers its original label.
-/
private theorem tablePosition_eq_of_pointMap_eq {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) (first last : Fin saved.sources.positions.length)
    {firstMember : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get first).face).vertices.coordinates}
    {lastMember : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get last).face).vertices.coordinates}
    (firstTable : FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get first).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get first).face) firstMember)
    (lastTable : FibreAt.Table raw.2
      (saved.meshes.refined.mesh (saved.occurrences.get last).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get last).face) lastMember)
    (firstSheet lastSheet : Fin sheets)
    (sewn : saved.realized.identified.pointMap (saved.occurrences.get first).face raw.1.val firstMember firstSheet =
      saved.realized.identified.pointMap (saved.occurrences.get last).face raw.1.val lastMember lastSheet) :
    tablePosition raw first firstTable firstSheet = tablePosition raw last lastTable lastSheet := by
  let firstFace := (saved.occurrences.get first).face
  let lastFace := (saved.occurrences.get last).face
  let firstVertex := (saved.meshes.refined.mesh firstFace).vertices.index raw.1.val firstMember firstSheet
  let lastVertex := (saved.meshes.refined.mesh lastFace).vertices.index raw.1.val lastMember lastSheet
  let firstValues := saved.realized.vertices.2.2.get firstFace
  let lastValues := saved.realized.vertices.2.2.get lastFace
  let common := ((saved.realized.identified.cellMap_value firstFace firstVertex).transport rfl
    (congrArg (fun vertex : Fin saved.realized.vertices.count => (saved.realized.vertices.value vertex).name)
      sewn)).trans (saved.realized.identified.cellMap_value lastFace lastVertex).symm
  have firstName := congrArg CoherentNamed.name (firstValues.get_eq firstVertex)
  have lastName := congrArg CoherentNamed.name (lastValues.get_eq lastVertex)
  have physical : NamedEquivalent (firstValues.get firstVertex).name (lastValues.get lastVertex).name :=
    common.transport firstName.symm lastName.symm
  let matching : saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _ :=
    (fun {family : saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _}
      (_original : Sigma family) => family) raw.2
  let tableAt (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters) (source : Fin saved.sources.positions.length)
      (member : raw.1.val ∈ (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices.coordinates) :
      Type 2 :=
    FibreAt.Table (⟨parameters, matched⟩ :
      OuterRadius.FibreAt saved.payment raw.1.val raw.1.property.2 requested)
      (saved.meshes.refined.mesh (saved.occurrences.get source).face).vertices
      (saved.realized.vertices.2.2.get (saved.occurrences.get source).face) member
  let positioned (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
      (matched : matching parameters)
      (firstTable : tableAt parameters matched first firstMember)
      (lastTable : tableAt parameters matched last lastMember) : Prop :=
    tablePosition (⟨raw.1, parameters, matched⟩ : BoundaryGrid.Fibre saved index requested)
      first firstTable firstSheet =
    tablePosition (⟨raw.1, parameters, matched⟩ : BoundaryGrid.Fibre saved index requested)
      last lastTable lastSheet
  exact PSum.casesOn (motive := fun parameters =>
      (matched : matching parameters) →
      (firstTable : tableAt parameters matched first firstMember) →
      (lastTable : tableAt parameters matched last lastMember) →
      positioned parameters matched firstTable lastTable) raw.2.1
    (fun reciprocal =>
      PSigma.casesOn (motive := fun reciprocal =>
          (matched : matching (PSum.inl reciprocal)) →
          (firstTable : tableAt (PSum.inl reciprocal) matched first firstMember) →
          (lastTable : tableAt (PSum.inl reciprocal) matched last lastMember) →
          positioned (PSum.inl reciprocal) matched firstTable lastTable) reciprocal
        (fun one _inputs matched firstTable lastTable => by
          let firstLabel := firstTable.bijection.backward firstSheet
          let lastLabel := lastTable.bijection.backward lastSheet
          let firstImage := (firstTable.physical_images firstSheet).2
          let lastImage := (lastTable.physical_images lastSheet).2
          have labels : firstLabel = lastLabel :=
            EndpointTables.reciprocalLabels_eq matched firstLabel lastLabel firstImage physical lastImage
          have positions : ComponentPoint.reciprocalPosition (prepared := prepared) one firstLabel =
              ComponentPoint.reciprocalPosition (prepared := prepared) one lastLabel :=
            congrArg (ComponentPoint.reciprocalPosition (prepared := prepared) one) labels
          exact positions))
    (fun higherParameters =>
      PSigma.casesOn (motive := fun higherParameters =>
          (matched : matching (PSum.inr higherParameters)) →
          (firstTable : tableAt (PSum.inr higherParameters) matched first firstMember) →
          (lastTable : tableAt (PSum.inr higherParameters) matched last lastMember) →
          positioned (PSum.inr higherParameters) matched firstTable lastTable) higherParameters
        (fun two rootInputs =>
          Sigma.casesOn (motive := fun rootInputs =>
              (matched : matching (PSum.inr ⟨two, rootInputs⟩)) →
              (firstTable : tableAt (PSum.inr ⟨two, rootInputs⟩) matched first firstMember) →
              (lastTable : tableAt (PSum.inr ⟨two, rootInputs⟩) matched last lastMember) →
              positioned (PSum.inr ⟨two, rootInputs⟩) matched firstTable lastTable) rootInputs
            (fun _roots _inputs matched firstTable lastTable => by
              let firstLabel := firstTable.bijection.backward firstSheet
              let lastLabel := lastTable.bijection.backward lastSheet
              let firstImage := (firstTable.physical_images firstSheet).2
              let lastImage := (lastTable.physical_images lastSheet).2
              have labels : firstLabel = lastLabel :=
                EndpointTables.higherLabels_eq matched firstLabel lastLabel firstImage physical lastImage
              have positions : matched.matching.positions.get firstLabel =
                  matched.matching.positions.get lastLabel :=
                congrArg matched.matching.positions.get labels
              exact positions)))
    raw.2.2 firstTable lastTable

end Fibre

namespace EndpointTables

/-- Existing physical endpoint tables agree at two actually sewn consecutive original occurrences.

The scalar native-row equality transports the complete successor tuple,
not copied matching fields. The actual mapped signed-edge equality is
then read through the same original vertex map before both table inverses
are compared on that one raw cyclic-successor row.
-/
public theorem position_join
    (original : BoundaryGrid.Fibres saved requested) (first last : Fin saved.sources.positions.length)
    (sameIndex : Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive
      (Fin.cast saved.sources.positions_length first) = Fin.cast saved.sources.positions_length last)
    (firstTables : AtSource original (Fin.cast saved.sources.positions_length first) first)
    (lastTables : AtSource original (Fin.cast saved.sources.positions_length last) last)
    (firstSheet lastSheet : Fin sheets)
    (sewn : (saved.realized.identified.occurrenceEdge (saved.occurrences.get first) firstSheet).finish =
      (saved.realized.identified.occurrenceEdge (saved.occurrences.get last) lastSheet).start) :
    Fibre.tablePosition
      (original.get (Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive
        (Fin.cast saved.sources.positions_length first))) first firstTables.lastTable
      ((Mesh.EdgeBank.signedMatching (saved.occurrences.get first).entry.1
        (saved.occurrences.get first).entry.2).forward firstSheet) =
      Fibre.tablePosition (original.get (Fin.cast saved.sources.positions_length last)) last
        lastTables.firstTable lastSheet := by
  let index := Fin.cast saved.sources.positions_length first
  let next := Fin.Cyclic.Successor.cyclicSuccessor saved.sources.keys_positive index
  let firstOccurrence := saved.occurrences.get first
  let target := (Mesh.EdgeBank.signedMatching firstOccurrence.entry.1 firstOccurrence.entry.2).forward firstSheet
  let lastAt : AtSource original next last :=
    Eq.mpr (congrArg (fun position => AtSource original position last) sameIndex) lastTables
  have joined := Fibre.tablePosition_eq_of_pointMap_eq (original.get next) first last
    firstTables.lastTable lastAt.firstTable target lastSheet
      (pointMap_join original first last sameIndex firstTables lastTables firstSheet lastSheet sewn)
  exact joined.trans (sourcePosition_reindex original last lastSheet sameIndex lastTables)

end EndpointTables

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
