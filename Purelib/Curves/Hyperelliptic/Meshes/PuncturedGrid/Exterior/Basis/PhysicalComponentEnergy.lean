module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentPlans
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Connection
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalRunEntries
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SourceMagnitude
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonPreparedComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Integration.Surface.PreparedSurfaceCoercivity
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CommonSourceArea
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonParentJoins
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Cut.PrimitiveBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.ParentIndices
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.EnteredPaths
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.MeshEdgeContainment
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Budget.Trace.Family
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathDecomposition
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Integration.Surface

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentComparison.CommonBasisRequest

open Purelib.Curves

open Purelib.Data

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib.Integration

open Purelib.Curves.Hyperelliptic

public section

/-! Pay the component comparison using certified physical runs on the same prepared sources. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentEnergy

open Purelib

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation
    regular domains program}

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : Preparation.CommonBasisPreparation prepared}
  {basis : Charts.Reciprocal.ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {target coefficientTarget : InverseRootPolynomial.Coordinate} {coverFloor floor index minimum stage
    energyFloor radialDepth : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

namespace CommonBasisRequest

variable {request : Preparation.CommonBasisRequest retained basis
  target coefficientTarget coverFloor floor}
  {plans : request.Plans capSample polynomials minimum} {inputs : retained.Inputs index}
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

open Purelib.Approximation.InverseRootPolynomial (Gaussian)

open Purelib.Data.Rat.Fraction.Compatibility

/-- Retain the actual physical banks and their acquired parent certificates for
assembly over the disconnected surface components. -/
structure PhysicalCertificate (sample :
  Connection.CommonBasisRequest.Sampled fans coefficients radialDepth)
    (comparisons :
      CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
      sample) (requested : InverseRootPolynomial.Coordinate) where
  /-- The common face stage of the retained physical occurrence banks. -/ faceIndex : Nat
  /-- The exact physical occurrence banks, each retaining its original geometry and budget indices. -/ banks :
    PhysicalRunEntries retained inputs coefficients
    faceIndex
  /-- The common source magnitude used to request the parent comparisons. -/ magnitude :
    InverseRootPolynomial.Coordinate
  /-- The stored magnitude is exactly the value computed from the retained source inputs. -/ magnitude_eq : magnitude =
    SourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude
    retained inputs
  /-- The acquired parent certificates comparing these exact banks to the original prepared sources. -/ runs :
    Sampled.PreparedPhysicalRows
    sample comparisons banks magnitude requested

constructive_injectivity PhysicalCertificate

/-- Compute the area of the complete ordered physical component word, including all retained parent and occurrence
joins. -/
@[expose] def PhysicalCertificate.area {sample :
  Connection.CommonBasisRequest.Sampled fans coefficients radialDepth}
    {comparisons :
      CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
      sample} {requested : InverseRootPolynomial.Coordinate}
    (certificate :
      PhysicalCertificate
      sample comparisons requested) : Gaussian :=
  Path.PairedIncrementArea.area
    (List.ofFn (fun outer => (List.ofFn
      (Sampled.physicalPaths
      certificate.banks outer)).flatten)).flatten

variable (sample : Connection.CommonBasisRequest.Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)
  {faceIndex : Nat} (banks : PhysicalRunEntries
    retained inputs coefficients faceIndex)
  {magnitude requested allowance : InverseRootPolynomial.Coordinate}
  (magnitudeEq : magnitude =
    SourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude
    retained inputs) (positive : 0 < requested)
  (runs :
    Sampled.PreparedPhysicalRows
    sample comparisons banks magnitude requested)
  (nonnegative : 0 ≤ allowance) (paid : requested ≤ 16 * allowance ^ 2)
  (trace : CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedTrace
    sample comparisons) (branch : Charts.Reciprocal.HyperellipticReciprocal.originOrder curve = 1)
  (later : request.readingStage plans ≤ stage)

include magnitudeEq positive runs nonnegative paid trace branch later

/-- Convert the proved squared physical comparison into a homogeneous energy
allowance. The source bound includes its already paid initial ribbon. -/
theorem physical_energy_upper (periodStage : Nat) :
    (Path.PairedIncrementArea.area
      (List.ofFn (fun outer => (List.ofFn
        (Sampled.physicalPaths
        banks outer)).flatten)).flatten).im / 4 ≤
      (5 * target + allowance) * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := open Algebra
        in by
  let physical := Path.PairedIncrementArea.area
    (List.ofFn (fun outer => (List.ofFn
      (Sampled.physicalPaths
      banks outer)).flatten)).flatten
  let source := CommonSourceArea.CommonBasisRequest.Sampled.sourceAreaAt
    sample comparisons periodStage
  have massNN : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      InverseRootPolynomial.Coordinate)) _
      (fun row => Gaussian.Basic.Canonical.normSq_nonneg (coefficients row)))
  have close : Gaussian.Norm.Basic.normSq (physical - source) ≤ (4 * (allowance *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients))^2 :=

      (Sampled.physical_area_requested
      sample comparisons banks magnitudeEq positive runs periodStage).trans
      ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct paid (Fraction.Order.Arithmetic.sq_nonneg_direct
        _)).trans_eq (by ring1))
  have comparison := PreparedSurfaceCoercivity.boundaryEnergy_sub_budget_le physical source
    (allowance * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)
      (Fraction.Order.Arithmetic.mul_nonneg_direct nonnegative massNN) close
  have lower :=
    CommonSourceArea.CommonBasisRequest.Sampled.source_area_lower sample
    comparisons trace branch later periodStage
  have upper : source.im / 4 ≤ 5 * target * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
    have opposite := Fraction.Order.Arithmetic.neg_le_neg_direct lower
    simpa only [Gaussian.Basic.neg_im, Fraction.Field.div_eq_mul_inv_direct, neg_mul, neg_neg, -eq_self, -iff_self]
      using opposite
  have shifted := Fraction.Order.Arithmetic.add_le_add_right_direct (comparison.trans upper) (allowance *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)
  exact (show physical.im / 4 = physical.im / 4 - allowance * Readings.PreparedObservationCoercivity.coefficientNormSq
    coefficients +
    allowance * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients by ring1).trans_le
      (shifted.trans_eq (by ring1))

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.PhysicalComponentEnergy
