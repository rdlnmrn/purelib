module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision.EndpointWord

/-! The original final target and endpoint programs of a materialized paid signed word. -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib
open Purelib.Data
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}
  (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

/-- The last actual index of the retained paid target list. -/
@[expose] public def terminalTargetIndex
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    Fin (targets radius branch vertices).length :=
  let word := targets radius branch vertices
  have length : word.length = 2 ^ depth radius branch vertices :=
    (congrArg List.length (targets_dyadic radius branch vertices)).trans
      (Subdivision.dyadicTargets_length (depth radius branch vertices) .first .last)
  have positive : 0 < word.length := (Nat.pow_pos (by decide : 0 < 2)).trans_eq length.symm
  ⟨word.length - 1, Nat.sub_lt positive (by decide)⟩

/-- The last bounded paid target reads the original terminal parameter.

The same retained target list is the tail of the endpoint word for its
actual chosen depth. Only its bounded position is shifted across the
original initial endpoint.
-/
public theorem terminalTarget_endpoint
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    (targets radius branch vertices).get (terminalTargetIndex radius branch vertices) =
      Subdivision.Endpoint.last := by
  let stored := targets radius branch vertices
  let endIndex := terminalTargetIndex radius branch vertices
  let word : Subdivision.EndpointWord (depth radius branch vertices) .first .last :=
    ⟨Subdivision.Endpoint.first :: stored, congrArg (List.cons Subdivision.Endpoint.first)
      (targets_dyadic radius branch vertices)⟩
  have positive : 0 < stored.length := Nat.lt_of_le_of_lt (Nat.zero_le _) endIndex.isLt
  have shifted : endIndex.succ = word.last := by
    apply Fin.ext
    change stored.length - 1 + 1 = stored.length
    exact Nat.sub_add_cancel (Nat.succ_le_of_lt positive)
  exact (congrArg word.get shifted).trans word.get_last

/-- Compare both original names of the terminal paid target with the separately supplied endpoint.

The original terminal Point moves only through its exact clock identity.
Each operand's original signed sample program compares to the same
retained target fibre, and the base names read that exact endpoint.
-/
public def terminalTarget_images
    (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) :
    let terminal := targetPoint radius branch vertices (terminalTargetIndex radius branch vertices)
    let endpoint := vertices.endpoints.val.2
    NamedEquivalent terminal.image.1.name endpoint.image.1.name ×
      NamedEquivalent terminal.image.2.name endpoint.image.2.name := by
  let terminal := targetPoint radius branch vertices (terminalTargetIndex radius branch vertices)
  let endpoint := vertices.endpoints.val.2
  have clock := congrArg Subdivision.Endpoint.parameter (terminalTarget_endpoint radius branch vertices)
  let aligned := terminal.atParameter (other := Subdivision.Endpoint.last) clock
  have images := terminal.atParameter_image (other := Subdivision.Endpoint.last) clock
  have samePoint : aligned.point.val = endpoint.point.val :=
    aligned.point.property.1.trans endpoint.point.property.1.symm
  let first := ComponentPoint.Matching.get aligned.matched aligned.label
  let last := ComponentPoint.Matching.get endpoint.matched endpoint.label
  let baseAt := (NamedEquivalent.refl (Named.exact aligned.point.val)).transport
    (Eq.refl _) (congrArg Named.exact samePoint)
  let base := first.baseEquivalent.trans (baseAt.trans last.baseEquivalent.symm)
  let occurrence := saved.occurrences.get source
  let mesh := saved.meshes.refined.mesh occurrence.face
  let moves := saved.meshes.refined.moves occurrence.face
  let signed := occurrence.entry
  let atTarget (entry : ComponentPoint saved radius.payment source coordinates sheet requested
      Subdivision.Endpoint.last) :=
    entry.valueAgreement.trans (Entry.SignedSamples.target_equivalent _ mesh moves
      signed.1 occurrence.bank_member coordinates signed.2 sheet entry.readings)
  let value := (atTarget aligned).trans (atTarget endpoint).symm
  exact ⟨base.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) images) (Eq.refl _),
    value.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) images) (Eq.refl _)⟩

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
