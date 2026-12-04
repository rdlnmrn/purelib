module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparisonCurvature
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetTransportAdaptive
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Compare the two actual signed analytic curvature envelopes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.Comparison

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Bounds.Abs (abs_sq_direct)
open CurvatureReading (AtlasVertices ProjectionAttempts)
open CurvatureReading.ProjectionAttempts (AdaptiveTransport)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {next : Prepared nextInput equation}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat}
  {firstQuarter lastQuarter : QuarterPeriod.Quadrature}
  {first : CurvatureReading prepared firstSpatial firstExtra firstQuarter}
  {last : CurvatureReading next lastSpatial lastExtra lastQuarter}

variable {firstCorner firstVertex lastCorner lastVertex : Nat}
  {firstSource : ProjectionAttempts first firstCorner} {firstSamples : AtlasVertices first firstVertex}
  {lastSource : ProjectionAttempts last lastCorner} {lastSamples : AtlasVertices last lastVertex}

set_option genInjectivity false in
/-- A two-mesh curvature allowance retains the actual two signed envelope observations.

The exact combined allowance bounds the difference in the original curved totals
in full-turn units. Each envelope belongs to its own original transport.
-/
public structure CurvatureEnvelopes (firstTransport : AdaptiveTransport firstSource firstSamples)
    (lastTransport : AdaptiveTransport lastSource lastSamples) where
  /-- The actual normalized analytic envelope of the first original mesh. -/
  firstEnvelope : firstTransport.RequestEnvelope
  /-- The actual normalized analytic envelope of the second original mesh. -/
  lastEnvelope : lastTransport.RequestEnvelope
  /-- The retained total allowance in full-turn units. -/
  bound : Rational
  /-- The original two envelopes give the exact aggregate allowance. -/
  bound_eq : bound = firstEnvelope.value + lastEnvelope.value
  /-- The combined allowance bounds the two actual original curved totals. -/
  gap_le : ratAbs (first.value - last.value) ≤ bound

namespace CurvatureEnvelopes

variable {firstTransport : AdaptiveTransport firstSource firstSamples}
  {lastTransport : AdaptiveTransport lastSource lastSamples}

/-- Combine the actual retained envelopes using equality of their original mesh Euler counts. -/
public def combineOfEulerEq (equal : first.mesh.euler = last.mesh.euler)
    (firstEnvelope : firstTransport.RequestEnvelope) (lastEnvelope : lastTransport.RequestEnvelope) :
    CurvatureEnvelopes firstTransport lastTransport :=
  ⟨firstEnvelope, lastEnvelope, firstEnvelope.value + lastEnvelope.value, rfl,
    curvature_gap_le_of_euler_eq equal
      (firstTransport.abs_sub_euler_le.trans firstEnvelope.signedAllowance_le)
      (lastTransport.abs_sub_euler_le.trans lastEnvelope.signedAllowance_le)⟩

/-- Read both original envelopes once using equality of their actual original mesh Euler counts. -/
public def readOfEulerEq (equal : first.mesh.euler = last.mesh.euler)
    (firstTransport : AdaptiveTransport firstSource firstSamples)
    (lastTransport : AdaptiveTransport lastSource lastSamples) : CurvatureEnvelopes firstTransport lastTransport :=
  combineOfEulerEq equal firstTransport.readEnvelope lastTransport.readEnvelope

variable {stage : AffineCut.Stage first.mesh.owner (AffineFaceCut.oldPosition prepared _)}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}

/-- Combine the same retained analytic envelopes using the projected comparison's Euler equality. -/
public def combine (meshAgreement : Comparison bank ready last.mesh)
    (firstEnvelope : firstTransport.RequestEnvelope) (lastEnvelope : lastTransport.RequestEnvelope) :
    CurvatureEnvelopes firstTransport lastTransport :=
  combineOfEulerEq meshAgreement.euler_eq firstEnvelope lastEnvelope

/-- Read both original envelopes using the projected comparison's Euler equality. -/
public def read (meshAgreement : Comparison bank ready last.mesh)
    (firstTransport : AdaptiveTransport firstSource firstSamples)
    (lastTransport : AdaptiveTransport lastSource lastSamples) : CurvatureEnvelopes firstTransport lastTransport :=
  readOfEulerEq meshAgreement.euler_eq firstTransport lastTransport

set_option genInjectivity false in
/-- The finite comparison either pays the original request or retains the original combined allowance. -/
public inductive Outcome (saved : CurvatureEnvelopes firstTransport lastTransport) (request : Request) where
  /-- The combined bound pays the exact original squared-error request. -/
  | paid (paid : saved.bound ^ 2 < request.targetSq) (actual : (first.value - last.value) ^ 2 < request.targetSq)
  /-- The actual combined envelope exceeds or reaches the original squared-error request. -/
  | unresolved (gap : ¬ saved.bound ^ 2 < request.targetSq)

/-- Check the actual combined bound in squared full-turn units. -/
public def inspect (saved : CurvatureEnvelopes firstTransport lastTransport) (request : Request) :
    Outcome saved request :=
  if within : saved.bound ^ 2 < request.targetSq then
    .paid within (by
      have squared := pow_le_pow_direct (abs_nonneg_direct _) saved.gap_le 2
      rw [abs_sq_direct] at squared
      exact squared.trans_lt within)
  else .unresolved within

end CurvatureEnvelopes
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.Comparison
