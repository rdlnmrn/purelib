module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Data.Rat.AccuracyRequest
public import Purelib.Curves.Legendre.GaussManin.Connection
public import Purelib.Curves.Legendre.GaussManin.Endpoint
public import Purelib.Curves.Legendre.GaussManin.Transport
public import Purelib.Curves.Legendre.Monodromy
public import Purelib.Curves.Legendre.Paths.SafePath
public import Purelib.Curves.Legendre.Paths.SafePath.Connection
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Rectangle.Homotopy.Request
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Allocation
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Refinement.Allocation.Comparison
public import Purelib.Curves.Legendre.Paths.SafePath.Connection.Reverse.Request
public import Purelib.Curves.Legendre.Paths.SafePath.Preparation
public import Purelib.Curves.Legendre.PicardLefschetz
public import Purelib.Data.Gaussian.Basic
public import Purelib.Data.Rat.Fraction
public import Purelib.Data.Vector.Basic
public import Purelib.LinearAlgebra.Gaussian.Norm
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic

open Purelib.Data.Rat (AccuracyRequest)
/-! # Stage 5: Legendre Gauss–Manin connection and geometric transport agreement

Unifies finite Euler connection execution along an intrinsic `SafePath`,
dyadic refinement convergence, round-trip reversal convergence, finite
rectangular homotopy invariance in `ℂ \ {0, 1}`, Stage-3 geometric period
transport, Stage-4 connection/Picard–Fuchs certificates, and Stage-2
Picard–Lefschetz monodromy agreement on the standard Legendre loops.
-/

public section

namespace Purelib.Curves.Legendre.GaussManin.Agreement

open Purelib.Curves.Legendre.GaussManin.Connection
open Purelib.Curves.Legendre.GaussManin.Endpoint
open Purelib.Curves.Legendre.GaussManin.Transport
open Purelib.Curves.Legendre.Paths
open Purelib.Curves.Legendre.Paths.SafePath
open Purelib.Curves.Legendre.PicardLefschetz
open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (zipWith)
open Purelib.LinearAlgebra.Gaussian
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Surface.CellularHomology

set_option genInjectivity false in
/-- Complete Stage-5 agreement package uniting geometric transport and Euler connection execution
on an intrinsic `SafePath` avoiding `0` and `1`.

Retains the Stage-3 geometric path preparation and operational `EndpointContinuation`,
the Stage-4 connection package at the source parameter, finite Euler connection
execution at any positive refinement, dyadic subdivision error bounds, and
quantified round-trip reversal tolerance selectors.
-/
structure SafePathAgreement {start finish : Canonical} (path : SafePath start finish)
    (startNonzero : start ≠ 0) (startNotOne : start ≠ 1) where
  /-- Stage-3 prepared path in the internally selected separating chart. -/
  prepared : path.PreparedPath path.projectionSlope
  /-- Stage-3 operational endpoint period continuation on the source and target fibres. -/
  continuation : EndpointContinuation prepared.path
  /-- Stage-4 Legendre connection and Picard–Fuchs package at the source parameter. -/
  sourceConnection : LegendreConnectionAt start startNonzero startNotOne
  /-- Derived regularity of the finish parameter (`finish ≠ 0` and `finish ≠ 1`). -/
  finish_regular : finish ≠ 0 ∧ finish ≠ 1
  /-- Stage-4 Legendre connection and Picard–Fuchs package at the target parameter. -/
  targetConnection : LegendreConnectionAt finish finish_regular.1 finish_regular.2
  /-- Finite Euler connection transport along the exact same `SafePath` at any positive refinement. -/
  eulerTransport : (refinement : Nat) → (positive : 0 < refinement) →
    (initial : Vec Canonical 2) → path.ConnectionPreparation refinement positive initial
  /-- Dyadic midpoint-subdivision Euler transport converging quantitatively to `eulerTransport`. -/
  subdividedTransport : (multiplier : Nat) → (positive : 0 < multiplier) →
    (initial : Vec Canonical 2) → path.ConnectionSubdivision initial
  /-- Quantitative error bound comparing ordinary and subdivided Euler connection transport. -/
  subdivision_error_le : ∀ {refinement : Nat} (positive : 0 < refinement)
      (multiplier : Nat) (multiplierPositive : 0 < multiplier) (initial : Vec Canonical 2),
    Norm.vector (zipWith (· - ·)
      (eulerTransport refinement positive initial).value
      (subdividedTransport multiplier multiplierPositive initial).values.2) ≤
      4 * (eulerTransport refinement positive initial).refinementScale (Norm.vector initial) 0 /
        ((min refinement multiplier : Nat) : Rational)
  /-- Round-trip reversal floor selector paying any requested `AccuracyRequest` tolerance. -/
  selectReturn : (bound : Rational) → (nonnegative : 0 ≤ bound) →
    (request : AccuracyRequest) → ReturnSelection path bound request
  /-- Forward followed by reversed Euler connection transport recovers the initial vector within tolerance. -/
  roundTrip_lt : ∀ {bound : Rational} (nonnegative : 0 ≤ bound) (request : AccuracyRequest)
      {forwardRefinement backwardRefinement : Nat}
      (forwardPositive : 0 < forwardRefinement) (backwardPositive : 0 < backwardRefinement)
      {initial : Vec Canonical 2},
    Norm.vector initial ≤ bound →
    (selectReturn bound nonnegative request).refinement ≤ forwardRefinement →
    (selectReturn bound nonnegative request).refinement ≤ backwardRefinement →
    Norm.vector (zipWith (· - ·) initial
      (path.reverse.prepareConnection backwardRefinement backwardPositive
        (eulerTransport forwardRefinement forwardPositive initial).value).value) < request.tolerance

constructive_injectivity SafePathAgreement

/-- Construct the complete Stage-5 `SafePathAgreement` internally from an intrinsic `SafePath`. -/
def safePathAgreement {start finish : Canonical} (path : SafePath start finish)
    (startNonzero : start ≠ 0) (startNotOne : start ≠ 1) :
    SafePathAgreement path startNonzero startNotOne :=
  let geometric := transportSafePath path startNonzero startNotOne
  let finishReg := safePath_finish_regular path startNonzero startNotOne
  { prepared := geometric.1
    continuation := geometric.2
    sourceConnection := legendreConnectionAt start startNonzero startNotOne
    finish_regular := finishReg
    targetConnection := legendreConnectionAt finish finishReg.1 finishReg.2
    eulerTransport := fun refinement positive initial =>
      path.prepareConnection refinement positive initial
    subdividedTransport := fun multiplier positive initial =>
      path.prepareConnectionSubdivision multiplier positive initial
    subdivision_error_le := fun positive multiplier multiplierPositive initial =>
      ConnectionSubdivision.prepareConnectionSubdivision_ordinary_value_le
        (path.prepareConnection _ positive initial) multiplier multiplierPositive
    selectReturn := fun bound nonnegative request =>
      path.selectReturnRefinement bound nonnegative request
    roundTrip_lt := fun {bound} nonnegative request {forwardRefinement} {backwardRefinement}
        forwardPositive backwardPositive {initial} bounded fFloor bFloor =>
      (path.selectReturnRefinement bound nonnegative request).ordinary_return_lt
        (path.prepareConnection forwardRefinement forwardPositive initial)
        (path.reverse.prepareConnection backwardRefinement backwardPositive
          (path.prepareConnection forwardRefinement forwardPositive initial).value)
        bounded fFloor bFloor }

/-- Construct the complete Stage-5 `SafePathAgreement` for any nonempty `SafePath.cons`,
deriving start regularity automatically from the leading segment's safety certificate. -/
def safePathAgreementOfCons {start middle finish : Canonical}
    (segment : AxisSegment start middle) (safe : AxisSegment.Safe segment)
    (tail : SafePath middle finish) :
    SafePathAgreement (SafePath.cons segment safe tail)
      (safePath_cons_start_regular segment safe).1
      (safePath_cons_start_regular segment safe).2 :=
  safePathAgreement (SafePath.cons segment safe tail)
    (safePath_cons_start_regular segment safe).1
    (safePath_cons_start_regular segment safe).2

/-- Finite rectangular homotopy invariance for Stage-5 Legendre Euler connection transport:
any finite sequence of regular rectangular replacements in `ℂ \ {0, 1}` yields an explicit
refinement floor above which both path executions agree within any requested `AccuracyRequest`. -/
def rectangularHomotopy_agreement {count : Nat} {start finish : Canonical}
    {first last : SafePath start finish}
    {orientations : Fin count → Connection.Rectangle.Orientation}
    (homotopy : RectangularHomotopy count first last orientations)
    (bound : Rational) (nonnegative : 0 ≤ bound) (request : AccuracyRequest) :
    {floor : Nat // 0 < floor ∧ ∀ (initial : Vec Canonical 2), Norm.vector initial ≤ bound →
      ∀ refinement (positive : 0 < refinement), floor ≤ refinement →
        Norm.vector (zipWith (· - ·) (first.prepareConnection refinement positive initial).value
          (last.prepareConnection refinement positive initial).value) < request.tolerance} :=
  homotopy.selectRefinementOfBound bound nonnegative request

/-- Standard-loop Picard–Lefschetz agreement: on the standard Legendre loops at any frame,
Stage-3 homology transport and Stage-2 `legendrePicardLefschetzTheorem 0` & `1` coincide exactly. -/
theorem standardLoops_monodromy_agreement {parameter : Canonical} {frame : Frame parameter}
    (loops : Monodromy.StandardLoops frame) (cycle : GenusOne.Basic.Homology) :
    Homology.actWord loops.zeroPath.word cycle =
      (legendrePicardLefschetzTheorem 0).monodromy cycle ∧
    Homology.actWord loops.onePath.word cycle =
      (legendrePicardLefschetzTheorem 1).monodromy cycle :=
  standardLoops_agrees_with_picardLefschetz loops cycle

end Purelib.Curves.Legendre.GaussManin.Agreement

end
