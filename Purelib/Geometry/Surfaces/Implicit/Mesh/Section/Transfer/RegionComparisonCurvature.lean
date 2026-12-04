module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparison
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Curvature.Reading.Request
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed curvature comparison of the actual projected meshes -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.Comparison

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order.Arithmetic
open Purelib.Data.Rat.Bounds.Abs (abs_add_le_direct abs_neg_direct abs_sq_direct)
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

/-- The two original signed curvature totals differ by at most the sum of their Euler error bounds.

Each bound concerns its own retained curved reading and independently
counted original mesh. The supplied equality identifies their Euler
counts, and the error bounds combine by the rational triangle inequality.
-/
public theorem curvature_gap_le_of_euler_eq (equal : first.mesh.euler = last.mesh.euler)
    {firstAllowance lastAllowance : Rational}
    (firstBound : ratAbs (first.value - (first.mesh.euler : Rational)) ≤ firstAllowance)
    (lastBound : ratAbs (last.value - (last.mesh.euler : Rational)) ≤ lastAllowance) :
    ratAbs (first.value - last.value) ≤ firstAllowance + lastAllowance := by
  have counts := congrArg (fun count : Int => (count : Rational)) equal
  let firstError := first.value - (first.mesh.euler : Rational)
  let lastError := last.value - (last.mesh.euler : Rational)
  have split : first.value - last.value = firstError + -lastError := by
    unfold firstError lastError
    rw [counts]
    ring1
  calc
    ratAbs (first.value - last.value) = ratAbs (firstError + -lastError) :=
      congrArg ratAbs split
    _ ≤ ratAbs firstError + ratAbs (-lastError) := abs_add_le_direct _ _
    _ = ratAbs firstError + ratAbs lastError := congrArg (ratAbs firstError + ·) (abs_neg_direct _)
    _ ≤ firstAllowance + lastAllowance := add_le_add_direct firstBound lastBound

/-- A paid combined allowance bounds the difference of the actual curved totals in square full-turn units. -/
public theorem curvature_gap_sq_paid_of_euler_eq (equal : first.mesh.euler = last.mesh.euler)
    {firstAllowance lastAllowance : Rational}
    (firstBound : ratAbs (first.value - (first.mesh.euler : Rational)) ≤ firstAllowance)
    (lastBound : ratAbs (last.value - (last.mesh.euler : Rational)) ≤ lastAllowance)
    (request : Request) (paid : (firstAllowance + lastAllowance) ^ 2 < request.targetSq) :
    (first.value - last.value) ^ 2 < request.targetSq := by
  have gap := curvature_gap_le_of_euler_eq equal firstBound lastBound
  have squared := pow_le_pow_direct (abs_nonneg_direct _) gap 2
  rw [abs_sq_direct] at squared
  exact squared.trans_lt paid

variable {stage : AffineCut.Stage first.mesh.owner (AffineFaceCut.oldPosition prepared _)}
  {images : TargetImages stage next}
  {bank : TargetBank images} {ready : ∀ child, bank.Located child}

/-- The projected comparison pays the signed gap of the two original curved readings. -/
public theorem curvature_gap_le (saved : Comparison bank ready last.mesh)
    {firstAllowance lastAllowance : Rational}
    (firstBound : ratAbs (first.value - (first.mesh.euler : Rational)) ≤ firstAllowance)
    (lastBound : ratAbs (last.value - (last.mesh.euler : Rational)) ≤ lastAllowance) :
    ratAbs (first.value - last.value) ≤ firstAllowance + lastAllowance :=
  curvature_gap_le_of_euler_eq saved.euler_eq firstBound lastBound

/-- The projected comparison pays the original squared-curvature request from the two allowances. -/
public theorem curvature_gap_sq_paid (saved : Comparison bank ready last.mesh)
    {firstAllowance lastAllowance : Rational}
    (firstBound : ratAbs (first.value - (first.mesh.euler : Rational)) ≤ firstAllowance)
    (lastBound : ratAbs (last.value - (last.mesh.euler : Rational)) ≤ lastAllowance)
    (request : Request) (paid : (firstAllowance + lastAllowance) ^ 2 < request.targetSq) :
    (first.value - last.value) ^ 2 < request.targetSq :=
  curvature_gap_sq_paid_of_euler_eq saved.euler_eq firstBound lastBound request paid

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank.Comparison
