module

public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRestoration
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentSamples

/-! Initial direct endpoint and incoming potential readback for an acquired parent bank. -/

public section

namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentConnection.Samples

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Approximation.InverseRootPolynomial (Coordinate Gaussian)
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (ParentCovers)
open Purelib.Curves.Hyperelliptic.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse (UniformBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds (BasisBounds)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentBank (BasisCommonParentBank)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans (Plans NumericalBank Readings)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentSamples (FanPreparations Samples)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisParentSourceCovers)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentRestoration.BasisCommonParentRequest.Plan

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
  {collar : Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar.Data curve}
  {cap : Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds.Data cap}
  {bounds : UniformBounds regular.padded}
  {parent : CenteredEdge curve differential} {patch : PreparedPatch parent}
  {data : Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels.Data patch count}
  {basis : BasisBounds bounds}
  {allowance coefficientTarget : Coordinate} {coverFloor floor : Nat}
  {index minimum : Nat} {box : Purelib.Geometry.Rational.Box}
  {capSample : Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives.Sample cap differential index box}
  {polynomials : RegularBasisPolynomials cap index box}
  {stage energyFloor radialDepth : Nat}
  {coefficients : Purelib.LinearAlgebra.Gaussian.Energy.GaussianVector genus}

/-- The literal restored parent paths in their original order, joined at cached direct endpoints. -/
@[expose] def restoredPaths : {parents : List (CenteredEdge curve differential)} →
    (anchors : ParentCovers parents) → (sources : BasisParentSourceCovers parents) →
    (bank : BasisCommonParentBank anchors sources basis allowance coefficientTarget coverFloor floor) →
    (plans : Plans capSample polynomials minimum anchors sources bank) →
    (inputs : NumericalBank index anchors sources) →
    (readings : Readings anchors sources bank plans inputs stage) →
    (prepared : FanPreparations energyFloor anchors sources bank plans inputs readings) →
    Samples coefficients radialDepth anchors sources bank plans inputs readings prepared →
      Gaussian → List (List Gaussian)
  | _, .nil, _, _, _, _, _, _, _, _ => []
  | _, .cons _ _ _ tail, sources, bank, plans, inputs, readings, prepared, samples, previous =>
      Acquisition.Sample.restoredPath samples.1 previous ::
        restoredPaths tail
          sources.tail bank.2 plans.2 inputs.2 readings.2 prepared.2 samples.2 samples.1.endpoints.last.2

/-- The last actual source endpoint and outgoing potential, retaining the supplied values for an empty bank. -/
@[expose] def lastValues : {parents : List (CenteredEdge curve differential)} →
    (anchors : ParentCovers parents) → (sources : BasisParentSourceCovers parents) →
    (bank : BasisCommonParentBank anchors sources basis allowance coefficientTarget coverFloor floor) →
    (plans : Plans capSample polynomials minimum anchors sources bank) →
    (inputs : NumericalBank index anchors sources) →
    (readings : Readings anchors sources bank plans inputs stage) →
    (prepared : FanPreparations energyFloor anchors sources bank plans inputs readings) →
    Samples coefficients radialDepth anchors sources bank plans inputs readings prepared →
      Gaussian → Gaussian → Gaussian × Gaussian
  | _, .nil, _, _, _, _, _, _, _, previous, potential => (previous, potential)
  | _, .cons _ _ _ tail, sources, bank, plans, inputs, readings, prepared, samples, _, _ =>
      lastValues tail
        sources.tail bank.2 plans.2 inputs.2 readings.2 prepared.2 samples.2 samples.1.endpoints.last.2
        (Acquisition.Sample.outgoingPotential samples.1)

/-- The first actual direct endpoint and incoming potential, or zero values for an empty bank. -/
@[expose] def firstValues : {parents : List (CenteredEdge curve differential)} →
    (anchors : ParentCovers parents) → (sources : BasisParentSourceCovers parents) →
    (bank : BasisCommonParentBank anchors sources basis allowance coefficientTarget coverFloor floor) →
    (plans : Plans capSample polynomials minimum anchors sources bank) →
    (inputs : NumericalBank index anchors sources) →
    (readings : Readings anchors sources bank plans inputs stage) →
    (prepared : FanPreparations energyFloor anchors sources bank plans inputs readings) →
    Samples coefficients radialDepth anchors sources bank plans inputs readings prepared →
      Gaussian × Gaussian
  | _, .nil, _, _, _, _, _, _, _ => (0, 0)
  | _, .cons _ _ _ _, _, _, _, _, _, _, samples =>
      (samples.1.endpoints.first.2, Acquisition.Sample.incomingPotential samples.1)

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentConnection.Samples
