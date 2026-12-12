module

import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPreparedBank
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPreparedRestoration
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.WeightedResampling
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Approximation.InverseRootPolynomial

open Purelib
open Purelib.Curves
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis
open Purelib.Geometry
open Purelib.Integration
open Purelib.Curves.Hyperelliptic

public section

/-! Restored/source polygon pairs and their parent-order readbacks on the retained parent bank. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRestorationPairs.Samples.SourceRestoration

open CommonPreparedRestoration.BasisCommonParentRequest.Plan.Acquisition
open Purelib.Approximation.InverseRootPolynomial (Gaussian Coordinate)

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus}
  {differential : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve}
  {cap : ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap}
  {bounds : ReciprocalPaddedInverse.UniformBounds regular.padded}
  {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {allowance coefficientTarget : Coordinate} {coverFloor floor : Nat}
  {index minimum : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {stage energyFloor radialDepth : Nat}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The original path indexed by a retained increment-area summary.

The readback retains the summary's exact original path index and does not reconstruct or select another path. -/
@[expose] def summaryPath {path : List Gaussian} (_ : Path.IncrementArea.Summary
  path) : List Gaussian := path

/-- Pair complete restored polygons with the retained source polygons in
original parent order, including the actual incoming predecessor at each step. -/
@[expose] def pairs : {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)} →
    (anchors : UniformReciprocalCover.ParentCovers parents) → (sources :
      SourceLocations.BasisParentSourceCovers parents) →
    (bank : CommonParentBank.BasisCommonParentBank anchors sources basis
      allowance coefficientTarget coverFloor floor) →
    (plans : CommonParentPlans.Plans capSample polynomials minimum anchors
      sources bank) → (inputs : CommonParentPlans.NumericalBank index anchors
      sources) →
    (readings : CommonParentPlans.Readings anchors sources bank plans inputs
      stage) →
    (prepared : CommonParentSamples.FanPreparations energyFloor anchors
      sources bank plans inputs readings) →
    (samples : CommonParentSamples.Samples coefficients radialDepth anchors
      sources bank plans inputs readings prepared) →
    (comparisons : CommonPreparedBank.Samples.PreparedComparisons anchors
      sources bank plans inputs readings prepared samples) →
    Gaussian → List (List Gaussian × List
      Gaussian)
  | _, .nil, _, _, _, _, _, _, _, _, _ => []
  | _, .cons _ _ _ tail, sources, bank, plans, inputs, readings, prepared, samples, comparisons, previous =>
      (summaryPath
        ((Sample.PreparedComparison.restoredIntegral
        comparisons.1 previous)), comparisons.1.weighted.values.map Prod.fst) ::
        pairs
          tail sources.tail bank.2 plans.2 inputs.2 readings.2 prepared.2 samples.2 comparisons.2
          samples.1.endpoints.last.2

/-- The source sides of the original block pairs are exactly the retained source-resampling polygons at the chosen
schedule. -/
theorem right (scheduled : Nat) : {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve
  differential)} →
    (anchors : UniformReciprocalCover.ParentCovers parents) → (sources :
      SourceLocations.BasisParentSourceCovers parents) →
    (bank : CommonParentBank.BasisCommonParentBank anchors sources basis
      allowance coefficientTarget coverFloor floor) →
    (plans : CommonParentPlans.Plans capSample polynomials minimum anchors
      sources bank) → (inputs : CommonParentPlans.NumericalBank index anchors
      sources) →
    (readings : CommonParentPlans.Readings anchors sources bank plans inputs
      stage) →
    (prepared : CommonParentSamples.FanPreparations energyFloor anchors
      sources bank plans inputs readings) →
    (samples : CommonParentSamples.Samples coefficients radialDepth anchors
      sources bank plans inputs readings prepared) →
    (comparisons : CommonPreparedBank.Samples.PreparedComparisons anchors
      sources bank plans inputs readings prepared samples) →
    (previous : Gaussian) →
    (pairs anchors sources
      bank plans inputs readings prepared samples comparisons previous).map Prod.snd =
      (WeightedResampling.BasisCommonParentBank.Samples.sourceResamplingPairs
        scheduled anchors sources bank plans inputs readings prepared samples comparisons).map Prod.snd := by
  intro parents anchors
  induction anchors with
  | nil => intro sources bank plans inputs readings prepared samples comparisons previous; rfl
  | cons _ _ _ tail ih =>
      intro sources bank plans inputs readings prepared samples comparisons previous
      exact congrArg (List.cons (comparisons.1.weighted.values.map Prod.fst))
        (ih sources.tail bank.2 plans.2 inputs.2 readings.2 prepared.2 samples.2 comparisons.2
          samples.1.endpoints.last.2)

/-- The original restoration/source pairing has one block for each retained parent. -/
theorem length : {parents : List (Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential)} →
    (anchors : UniformReciprocalCover.ParentCovers parents) → (sources :
      SourceLocations.BasisParentSourceCovers parents) →
    (bank : CommonParentBank.BasisCommonParentBank anchors sources basis
      allowance coefficientTarget coverFloor floor) →
    (plans : CommonParentPlans.Plans capSample polynomials minimum anchors
      sources bank) → (inputs : CommonParentPlans.NumericalBank index anchors
      sources) →
    (readings : CommonParentPlans.Readings anchors sources bank plans inputs
      stage) →
    (prepared : CommonParentSamples.FanPreparations energyFloor anchors
      sources bank plans inputs readings) →
    (samples : CommonParentSamples.Samples coefficients radialDepth anchors
      sources bank plans inputs readings prepared) →
    (comparisons : CommonPreparedBank.Samples.PreparedComparisons anchors
      sources bank plans inputs readings prepared samples) →
    (previous : Gaussian) →
    (pairs anchors sources
      bank plans inputs readings prepared samples comparisons previous).length = parents.length := by
  intro parents anchors
  induction anchors with
  | nil => intro sources bank plans inputs readings prepared samples comparisons previous; rfl
  | cons _ _ _ tail ih =>
      intro sources bank plans inputs readings prepared samples comparisons previous
      exact congrArg Nat.succ
        (ih sources.tail bank.2 plans.2 inputs.2 readings.2 prepared.2 samples.2 comparisons.2
          samples.1.endpoints.last.2)

/-- The larger of the retained restored-total bound and original source-slope bound. -/
@[expose] def totalBound (slope : Coordinate) : Coordinate := max
  (Sample.PreparedComparison.restoredTotalBound
    (basis := basis) (allowance := allowance)) slope

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRestorationPairs.Samples.SourceRestoration
