module

import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Rim
public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Images
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Native affine readings inside the radius from a signed rim child -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourceVertexPayments

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Exteriors Retains)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BranchPayments retained saved.radius}
  {bank : Fibres.ParameterBank saved requested}
  {depth extra : Nat} {fine : Refinement saved.meshes.cells depth} {fineExteriors : Exteriors fine}
  {intervals : List Subdivision.ParameterEdge}

set_option genInjectivity false in
/-- The signed native rim observation and both affine comparisons to its supplied fine sample.

The scheduled point keeps the original signed parameter at the selected
child clock. Both comparisons retain the same fine move, coordinate bank
and actual sample values, including their original reversal flag.
-/
public structure ChildRim
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) extra sheet intervals)
    (index : Fin word.edges.length) (clock : Subdivision.Endpoint)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor depth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates
      (word.selected index).2 (word.incoming index) clock.parameter clock.inside) where
  /-- The scheduled point owner at the coarse endpoint corresponding to the selected child clock. -/
  owner : ScheduledPoint payments
    ⟨word.localParameter index clock.parameter, word.localParameter_inside index clock.inside⟩
  /-- The retained component point equal to the scheduled point of the retained owner. -/
  point : {value : ComponentPoint saved saved.radius.payment source coordinates sheet requested
      ⟨word.localParameter index clock.parameter, word.localParameter_inside index clock.inside⟩ //
    value = ScheduledPoint.point payments owner}
  /-- The named equivalence comparing the base image with the fine signed input program. -/
  baseEquivalent : NamedEquivalent point.val.image.1.name
    (EdgeBank.Entry.Samples.input
      (inside := EdgeBank.Entry.orientedTime_inside (word.selected index).2 clock.inside)
      fineReadings).toApproximation.toNamed
  /-- The named equivalence comparing the value image with the fine signed output program. -/
  valueEquivalent : NamedEquivalent point.val.image.2.name
    (EdgeBank.Entry.Samples.value
      (inside := EdgeBank.Entry.orientedTime_inside (word.selected index).2 clock.inside)
      fineReadings).name

/-- Prepare the actual paired affine images at a strict interior point of the signed child's radius.

The given signed word, its one actual sample and its scheduled source
produce the rim once. The same held Point supplies the existing native
radial inverse preparation and both unmodified affine image programs.
-/
public def prepareChildRadialImages
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get source) extra sheet intervals)
    (retains : Retains saved.meshes.refined fine) (index : Fin word.edges.length) (clock : Subdivision.Endpoint)
    (anchor : word.EndpointSamples coordinates index (word.selected index).2)
    (fineCoordinates : EdgeBank.Entry.Coordinates
      (fine.mesh (saved.occurrences.get source).face) (word.selected index).1)
    (fineReadings : EdgeBank.Entry.SignedSamples
      ((saved.meshes.cells.get (saved.occurrences.get source).face).budget.withDepthFloor
        (saved.meshes.cells.get (saved.occurrences.get source).face).comparison.floor |>.withDepthFloor depth)
      (fine.mesh (saved.occurrences.get source).face) (fine.moves (saved.occurrences.get source).face)
      (word.selected index).1 (word.selected_member index) fineCoordinates
      (word.selected index).2 (word.incoming index) clock.parameter clock.inside)
    (radial : Rational) (interior : 0 < radial ∧ radial < 1) :
    (rim : ChildRim payments word index clock fineCoordinates fineReadings) ×
      rim.point.val.RadialImages radial interior :=
  let raw := prepareChildRim payments word retains index clock anchor fineCoordinates fineReadings
  let rim : ChildRim payments word index clock fineCoordinates fineReadings :=
    ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩
  ⟨rim, rim.point.val.prepareRadialImages radial interior⟩

end BoundaryGrid.SourceVertexPayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
