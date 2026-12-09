module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Curves.Superelliptic.Infinity.FibreMatching.AffineSelection
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Rat.Fraction

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace BoundaryGrid.ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Read the original paired affine images at this point's stored selected infinity label. -/
@[expose] public def image (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    CoherentNamed × CoherentNamed :=
  (Matching.get entry.matched entry.label).image.val

/-- Changing only the parameter index of the same Point retains its complete pair of image values. -/
public theorem atParameter_image {other : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (same : endpoint.parameter = other.parameter) :
    (entry.atParameter same).image = entry.image := by
  cases endpoint with
  | mk parameter inside =>
    cases other with
    | mk otherParameter otherInside =>
      change parameter = otherParameter at same
      cases same
      rfl

variable {fineDepth relativeDepth : Nat} {fine : Refinement saved.meshes.cells fineDepth}
  {fineExteriors : Exteriors fine} {intervals : List Subdivision.ParameterEdge}

/-- Compare both original infinity images with one supplied signed fine-frame child query.

The retained Point uses the same original occurrence and propagated
coarse sheet as the subdivision. Its clock reads the actual fine query
parameter through the retained interval. The original fine signed sample
program supplies both targets at its saved child label.
-/
public def fineImageAgreement
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) relativeDepth sheet intervals)
    (retains : Retains saved.meshes.refined fine) (index : Fin word.edges.length)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (atTime : endpoint.parameter = word.localParameter index time)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor fineDepth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates
      (word.selected index).2 (word.incoming index) time inside) :
    let childInside := EdgeBank.Entry.orientedTime_inside (word.selected index).2 inside
    NamedEquivalent entry.image.1.name
      (EdgeBank.Entry.Samples.input (inside := childInside) fineReadings).toApproximation.toNamed ×
    NamedEquivalent entry.image.2.name
      (EdgeBank.Entry.Samples.value (inside := childInside) fineReadings).name := by
  let occurrence := saved.occurrences.get source
  let child := word.selected index
  let childInside := EdgeBank.Entry.orientedTime_inside child.2 inside
  let target : Subdivision.Endpoint := ⟨word.localParameter index time, word.localParameter_inside index inside⟩
  let point := entry.atParameter (other := target) atTime
  let input := EdgeBank.Entry.Samples.input (bank := fine.moves occurrence.face)
    (member := word.selected_member index) (inside := childInside) fineReadings
  have pointRead (stage : Nat) : input.sample stage = point.point.val :=
    (EdgeBank.Entry.Samples.input_sample (bank := fine.moves occurrence.face)
      (member := word.selected_member index) (inside := childInside) fineReadings stage).trans
      ((word.selected_point index time).trans point.point.property.1.symm)
  let selected := Matching.get point.matched point.label
  let base := selected.baseEquivalent.trans
    (Geometric.Coherent.Comparison.exact_agreesWith point.point.val input pointRead)
  let value := point.valueAgreement.trans
    (word.equivalent_at_local_time retains coordinates index time inside anchor point.readings
      fineCoordinates fineReadings)
  have images := entry.atParameter_image (other := target) atTime
  exact ⟨base.transport (congrArg (fun image : CoherentNamed × CoherentNamed => image.1.name) images) rfl,
    value.transport (congrArg (fun image : CoherentNamed × CoherentNamed => image.2.name) images) rfl⟩

end BoundaryGrid.ComponentPoint

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
