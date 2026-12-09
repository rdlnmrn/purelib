module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Fields
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.AffineEntries
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Tail
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Infinity.Boundary.Grid
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples.Geometric

/-!
# Target agreement of a native boundary step

The original physical inverse identifies the retained candidate by its paid
contained tail and curve equation. The resulting paired images identify the
original native label in the common component.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

namespace ComponentPoint

/-- Compare a retained candidate with the original signed physical value and identify its native index.

The same cached entries and paid tail provide the curve equation, original
inverse uniqueness and paired-image injectivity. No input, matching,
root approximation, value program or finite request is prepared here.
-/
def prepareNativeTargetAgreement
    {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
    {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} {payment : OuterRadius retained extra}
    {source : Fin saved.sources.positions.length}
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets) (requested : Nat)
    {lastEndpoint : Subdivision.Endpoint}
    (last : ComponentPoint saved payment source coordinates sheet requested lastEndpoint)
    (component : Fin prepared.components.components.length)
    (candidatePosition lastPosition : Fin (prepared.components.component component).2.labels.length)
    (lastLabel : Matching.Label last.roots)
    (lastRaw : EntryFamily last (Matching.position last.matched lastLabel))
    (lastRawRead : EntryReadbacks last (Matching.get last.matched last.label) lastRaw)
    (lastSelected : EntryAtResult last lastLabel lastRaw ⟨component, lastPosition⟩)
    (candidateLabel : Matching.Label last.roots)
    (candidateRaw : EntryFamily last (Matching.position last.matched candidateLabel))
    (candidateSelected : EntryAtResult last candidateLabel candidateRaw ⟨component, candidatePosition⟩)
    (lastValue : GeometricApproximation) (samples_eq : lastValue = candidateRaw.samples.val)
    (preparedTail : NativeStep.ValueTail (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) lastValue) :
    {_comparison : NamedEquivalent lastValue.toApproximation.toNamed
      (Occurrence.Samples.geometric (time := lastEndpoint.parameter) (inside := lastEndpoint.inside)
        last.readings).toApproximation.toNamed //
      Roots.nativeIndex last.roots component candidatePosition =
        Roots.nativeIndex last.roots component lastPosition} := by
  let occurrence := saved.occurrences.get source
  let inverse := coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)
  let lastPhysical := Mesh.EdgeBank.Entry.Samples.original
    (bank := saved.meshes.refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside occurrence.entry.2 lastEndpoint.inside) last.readings
  let lastPhysicalOutput := Occurrence.Samples.geometric
    (time := lastEndpoint.parameter) (inside := lastEndpoint.inside) last.readings
  have lastPhysical_eq : lastPhysicalOutput = lastPhysical.geometric := Mesh.EdgeBank.Entry.Samples.geometric_eq
    (bank := saved.meshes.refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Mesh.EdgeBank.Entry.orientedTime_inside occurrence.entry.2 lastEndpoint.inside) last.readings
  let floor := preparedTail.1
  let tail := preparedTail.2.val
  have tail_eq : tail = lastValue.tail floor := preparedTail.2.property.1
  have candidateContained (stage : Nat) (later : floor ≤ stage) :
      inverse.state.box.Contains (lastValue.sample stage) := by
    have maximum : max floor stage = stage :=
      (Nat.Order.max_eq_natMax _ _).trans (Nat.max_def.trans (ite_eq_left later))
    have reading := (congrArg (fun output : GeometricApproximation => output.sample stage) tail_eq).trans
      ((lastValue.tail_sample floor stage).trans (congrArg lastValue.sample maximum))
    exact Eq.mp (congrArg inverse.state.box.Contains reading) (preparedTail.2.property.2 stage)
  have candidateEquation := NamedEquivalent.transport
    (congrArg (fun output : GeometricApproximation =>
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation output.toApproximation)
        curve.rootDegree.value).name) samples_eq.symm)
    rfl
    candidateRaw.equation
  have physicalEquation := Mesh.EdgeBank.Entry.SignedSamples.curve_equation
    (bank := saved.meshes.refined.moves occurrence.face) (member := occurrence.bank_member)
    (coordinates := coordinates) (reversed := occurrence.entry.2) (sheet := sheet)
    (time := lastEndpoint.parameter) (inside := lastEndpoint.inside) last.readings
  have radicandRead := (Matching.fibre last.matched).radicand.property.1.trans
    (congrArg curve.polynomial.eval last.point.property.1)
  let powers : NamedEquivalent
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation lastValue.toApproximation)
        curve.rootDegree.value).name
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation lastPhysicalOutput.toApproximation)
        curve.rootDegree.value).name :=
    (NamedEquivalent.transport
      rfl
      (congrArg (fun point : Canonical => (CoherentNamed.Coherence.exact point).name)
        radicandRead)
      candidateEquation).trans physicalEquation.symm
  let valueAgreement := lastPhysical.equivalent_of_powers_after
    (curve.polynomial.eval occurrence.entry.1.first) curve.rootDegree rfl lastValue floor ⟨tail, tail_eq⟩
    candidateContained ⟨lastPhysicalOutput, lastPhysical_eq⟩ powers
  let lastCompared := last.valueAgreement.transport
    (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) lastRawRead.1.symm) rfl
  let rawImages := candidateRaw.valueEquivalent.trans
    ((valueAgreement.transport
      (congrArg (fun output : GeometricApproximation => output.toApproximation.toNamed) samples_eq) rfl).trans
        lastCompared.symm)
  let selectedImages : EntryImageValues last component candidatePosition lastPosition
      candidateSelected.val lastSelected.val :=
    rawImages.transport
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) candidateSelected.property.1.symm)
      (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) lastSelected.property.1.symm)
  have indices : Roots.nativeIndex last.roots component candidatePosition =
      Roots.nativeIndex last.roots component lastPosition :=
    entry_indices_eq_of_value last component candidatePosition lastPosition
      candidateSelected.val lastSelected.val selectedImages
  exact ⟨valueAgreement, indices⟩

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
