module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Curves.Hyperelliptic.Family
public import Purelib.Curves.Hyperelliptic.GaussManin.Connection
public import Purelib.Curves.Legendre.Paths
public import Purelib.Curves.Legendre.Periods.Jets.Basic
public import Purelib.Curves.Legendre.Periods.Jets.Connection
public import Purelib.Curves.Legendre.Periods.Jets.Connection.Matrix
public import Purelib.Curves.Legendre.Periods.Jets.PicardFuchs
public import Purelib.Curves.Legendre.Periods.Jets.Source.Path.Connection
public import Purelib.Curves.Legendre.Periods.Jets.Variation.Relations
public import Purelib.Curves.Legendre.PicardFuchs.Clearance
public import Purelib.Curves.Legendre.PicardFuchs.Connection
public import Purelib.LinearAlgebra.Gaussian.Norm
public import Purelib.LinearAlgebra.Matrix.Basic
public import Purelib.LinearAlgebra.Matrix.Multiplication
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
/-! # Hypothesis-free Legendre Gauss–Manin connection and Picard–Fuchs package

Specializes `gaussManinConnectionTheorem` to `legendreRegularFamily` and wires
together the explicit two-row Legendre connection matrix, parameter clearance,
uniform increment-ball matrix ceiling, fraction-free connection reductions, and
automatic `ConnectionCertificate.ofJet` / `PicardFuchsCertificate.ofJet`
constructions (deriving `connection_samples_close`, `residual_samples_close`,
`operational_zero`, and finite quotient bounds without caller-supplied
inequalities).
-/

public section

namespace Purelib.Curves.Legendre.GaussManin.Connection

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Curves.Hyperelliptic.Family
open Purelib.Curves.Hyperelliptic.GaussManin.Connection
open Purelib.Curves.Legendre.Paths (Frame)
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Periods.Jets.Basic (SynchronizedPeriodJet)
open Purelib.Curves.Legendre.Periods.Jets.Connection (ConnectionCertificate connectionActionGeometric
  connectionReduction matrix matrixCeiling matrixVector_cleared matrix_le quotient_residual_le)
open Purelib.Curves.Legendre.Periods.Jets.PicardFuchs (PicardFuchsCertificate picardFuchsResidual)
open Purelib.Curves.Legendre.PicardFuchs
open Purelib.Curves.Legendre.PicardFuchs.Clearance (ParameterClearance)
open Purelib.Curves.Legendre.PicardFuchs.Connection (firstConnection_cleared secondConnection_cleared)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.Gaussian
open Purelib.LinearAlgebra.Matrix.Multiplication (matrixVector)

/-- Specialization of the arbitrary-genus `gaussManinConnectionTheorem` to `legendreRegularFamily`. -/
def legendreGaussManinConnectionTheorem : ConnectionResult legendreRegularFamily :=
  gaussManinConnectionTheorem legendreRegularFamily

set_option genInjectivity false in
/-- Complete operational Stage-4 Legendre connection and Picard–Fuchs package at a regular parameter.

Retains the intrinsic `FibreConnection` from `gaussManinConnectionTheorem`, the
explicit `2 × 2` Legendre connection matrix with cleared-denominator identity,
its uniform increment-ball matrix ceiling, and automatic builders for both
`ConnectionCertificate` and `PicardFuchsCertificate` from any admitted
`SynchronizedPeriodJet` on a frame at `parameter`.
-/
structure LegendreConnectionAt (parameter : Canonical) (nonzero : parameter ≠ 0) (notOne : parameter ≠ 1) where
  /-- Arbitrary-genus Stage-4 `FibreConnection` specialized to `legendreRegularFamily`. -/
  hyperelliptic : FibreConnection legendreRegularFamily parameter
    (legendreRegularFamily.leading_nonzero ((legendreRegularFamily_region parameter).mpr ⟨nonzero, notOne⟩))
    (legendreRegularFamily.resultant_nonzero ((legendreRegularFamily_region parameter).mpr ⟨nonzero, notOne⟩))
  /-- Explicit `2 × 2` Legendre connection matrix in the canonical basis `(dx/y, x dx/y)`. -/
  connectionMatrix : SquareMatrix Canonical 2
  /-- The retained connection matrix is literally `Jets.Connection.matrix parameter`. -/
  connectionMatrix_eq : connectionMatrix = matrix parameter
  /-- Exact fraction-free first connection row identity. -/
  firstRow_cleared : ∀ point : Canonical,
    ParameterClearance.connectionDenominator parameter * Polynomials.baseValue point =
      2 * (parameter - point) * Polynomials.curveValue parameter point +
        2 * (4 * point - 2) * Polynomials.curveValue parameter point -
          (2 * Polynomials.baseValue point) * Polynomials.spatialDerivativeValue parameter point
  /-- Exact fraction-free second connection row identity. -/
  secondRow_cleared : ∀ point : Canonical,
    ParameterClearance.connectionDenominator parameter * (point * Polynomials.baseValue point) =
      2 * (parameter - parameter * point) * Polynomials.curveValue parameter point +
        2 * (parameter * (4 * point - 2)) * Polynomials.curveValue parameter point -
        (2 * parameter * Polynomials.baseValue point) * Polynomials.spatialDerivativeValue parameter point
  /-- Automatic operational connection certificate constructed from any admitted `SynchronizedPeriodJet`. -/
  connectionCertificate : ∀ {frame : Frame parameter} (jet : SynchronizedPeriodJet frame),
    ConnectionCertificate jet
  /-- Automatic operational Picard–Fuchs certificate constructed from any admitted `SynchronizedPeriodJet`. -/
  picardFuchsCertificate : ∀ {frame : Frame parameter} (jet : SynchronizedPeriodJet frame),
    PicardFuchsCertificate jet
  /-- Operational vanishing of the Picard–Fuchs residual derived directly from the jet. -/
  picardFuchs_operational_zero : ∀ {frame : Frame parameter} (jet : SynchronizedPeriodJet frame),
    NamedEquivalent (picardFuchsResidual jet).name (CoherentNamed.Coherence.exact 0).name

constructive_injectivity LegendreConnectionAt

/-- Construct the complete Stage-4 Legendre connection and Picard–Fuchs package from regularity alone. -/
def legendreConnectionAt (parameter : Canonical) (nonzero : parameter ≠ 0) (notOne : parameter ≠ 1) :
    LegendreConnectionAt parameter nonzero notOne where
  hyperelliptic := legendreGaussManinConnectionTheorem.atPoint parameter
    ((legendreRegularFamily_region parameter).mpr ⟨nonzero, notOne⟩)
  connectionMatrix := matrix parameter
  connectionMatrix_eq := rfl
  firstRow_cleared := firstConnection_cleared parameter
  secondRow_cleared := secondConnection_cleared parameter
  connectionCertificate := fun jet => ConnectionCertificate.ofJet jet
  picardFuchsCertificate := fun jet => PicardFuchsCertificate.ofJet jet
  picardFuchs_operational_zero := fun jet => (PicardFuchsCertificate.ofJet jet).operational_zero

/-- Uniform increment-ball ceiling on the `2 × 2` Legendre connection matrix from regularity alone. -/
theorem legendreMatrix_bound_on_ball {parameter : Canonical}
    (nonzero : parameter ≠ 0) (notOne : parameter ≠ 1) (increment : Canonical)
    (admitted : normSq increment ≤
      (ParameterClearance.ofParameter parameter nonzero
        (fun h => notOne (Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero h))).incrementBound) :
    Norm.matrix (matrix (parameter + increment)) ≤
      matrixCeiling (ParameterClearance.ofParameter parameter nonzero
        (fun h => notOne (Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero h))) :=
  matrix_le (ParameterClearance.ofParameter parameter nonzero
    (fun h => notOne (Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero h))) increment admitted

/-- Clearing the exact denominator `2 λ (1 - λ)` recovers the symbolic two-row Legendre basis action,
requiring only `parameter ≠ 0` and `parameter ≠ 1` (no root frame). -/
theorem legendreMatrixVector_cleared {parameter : Canonical}
    (nonzero : parameter ≠ 0) (notOne : parameter ≠ 1)
    (values : Purelib.Data.Vector Canonical 2) (row : Fin 2) :
    ParameterClearance.connectionDenominator parameter * matrixVector (matrix parameter) values row =
      (connectionReduction parameter row).basisConstant * values 0 +
        (connectionReduction parameter row).basisLinear * values 1 :=
  matrixVector_cleared (ParameterClearance.ofParameter parameter nonzero
    (fun h => notOne (Purelib.Data.Gaussian.Basic.gaussian_eq_of_sub_eq_zero h))) values row

/-- Finite difference quotient defect bound for any pair of Legendre period jets at independent stages. -/
theorem legendreQuotient_residual_le {parameter : Canonical} {frame : Frame parameter}
    (source : SynchronizedPeriodJet frame) (increment : Canonical)
    {targetFrame : Frame (parameter + increment)} (target : SynchronizedPeriodJet targetFrame)
    (coordinate : Fin 2) (sourceIndex targetIndex : Nat) :
    let quotient :=
      (((target.value coordinate).integral.model targetIndex).integralSample -
        ((source.value coordinate).integral.model sourceIndex).integralSample) / increment
    normSq
      (ParameterClearance.connectionDenominator parameter * quotient -
        (connectionActionGeometric source coordinate).sample sourceIndex) ≤
      2 * (normSq (ParameterClearance.connectionDenominator parameter) *
        normSq (quotient - ((source.first coordinate).integral.model sourceIndex).integralSample) +
        quarterRadius 1 sourceIndex) :=
  quotient_residual_le source increment target coordinate sourceIndex targetIndex

end Purelib.Curves.Legendre.GaussManin.Connection

end
