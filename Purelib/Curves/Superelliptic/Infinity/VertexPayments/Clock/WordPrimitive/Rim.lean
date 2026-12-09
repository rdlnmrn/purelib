module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock.WordPrimitiveChart.Readback
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.RimIncrement.Mismatch
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.Parameter
import Purelib.Data.Fin.Cyclic.Successor

/-! # Compare the original signed clock word with its installed rim side -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

open BoundaryGrid.ComponentPoint (ChartParameter)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (Endpoint)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)

namespace BoundaryGrid.SourceVertexPayments.ClockWord

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {branch : BoundaryGrid.SourceComponentSampling.BranchPayments retained saved.radius}
  {bank : BoundaryGrid.Fibres.ParameterBank saved requested}

variable (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)

set_option cleanup.letToHave false in
/-- Pay the saved reverse disk side together with the original ordinary clock-word increment.

Both current reciprocal programs are read directly from the two
retained clock positions. Their named comparisons keep each original
installed disk reading at its independently retained stage.
-/
public theorem installed_rim_word_increment_lt
    {endpoints : List Endpoint} (word : ClockWord payments endpoints)
    (firstIndex finishIndex : Fin endpoints.length)
    {original count : Nat} {component : Fin count} {rimWord : List (OrientedEdge original)}
    {disk : Disk component rimWord}
    {rim : Fin rimWord.length → ChartParameter retained payments.values.endpoints.val.1.component}
    {observationStage modelStage : Nat}
    (installed : retained.DiskRimPreparation payments.values.endpoints.val.1.component disk rim
      observationStage modelStage)
    (position : Fin rimWord.length) (ordinary : CoefficientPolynomial)
    {firstStart oldFirstStart finishStart oldFinishStart : Nat} {firstTarget finishTarget wordBound : Rational}
    (sampleStage : Nat) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let first := chartParameterAt payments word firstIndex
    let finish := chartParameterAt payments word finishIndex
    (firstPaid : Comparison first.val.toApproximation (rim position).val.toApproximation
      firstStart oldFirstStart firstTarget) →
    (finishPaid : Comparison finish.val.toApproximation (rim next).val.toApproximation
      finishStart oldFinishStart finishTarget) →
    (firstLater : firstPaid.leftIndex ≤ sampleStage) →
    (finishLater : finishPaid.leftIndex ≤ sampleStage) →
    let reciprocal := installed.2.2.1.1.val.primitive.value
    let value := signedPrimitiveReading payments word ordinary reciprocal sampleStage
    normSq (value finishIndex - value firstIndex) < wordBound →
    let corners := installed.2.2.2.val (Fin.cast disk.word_length.symm position)
    let ordinaryIncrement :=
      ordinary.eval (ordinaryAt payments word finishIndex) - ordinary.eval (ordinaryAt payments word firstIndex)
    let lipschitz := denseLipschitzBound reciprocal (retained.seed payments.values.endpoints.val.1.component).domain
    let finishError := lipschitz * (2 * (finishTarget + quarterRadius (rim next).val.errorScale observationStage))
    let firstError := lipschitz * (2 * (firstTarget + quarterRadius (rim position).val.errorScale observationStage))
    normSq ((corners 2 - corners 1) + ordinaryIncrement) < 2 * (wordBound + 2 * (finishError + firstError)) := by
  intro next first finish firstPaid finishPaid firstLater finishLater
    reciprocal value wordPaid corners ordinaryIncrement lipschitz finishError firstError
  have signed := signed_increment_eq payments word firstIndex finishIndex ordinary reciprocal sampleStage
  have observed := (congrArg normSq signed).symm.trans_lt wordPaid
  exact installed.rim_plus_increment_lt position first finish firstPaid sampleStage firstLater ordinaryIncrement
    wordBound finishPaid finishLater observed

end BoundaryGrid.SourceVertexPayments.ClockWord
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
