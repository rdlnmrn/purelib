module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayCurvatureOutcome
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.GraphTransport

/-! # Signed native graph comparisons across one checked whole-mesh overlay -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open CurvatureReading (GraphCheck)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {firstSpatial firstClock lastSpatial lastClock : Nat} {quarter : QuarterPeriod.Quadrature}
  {firstReading : CurvatureReading first firstSpatial firstClock quarter}
  {lastReading : CurvatureReading last lastSpatial lastClock quarter}
  {nativeRequest : Request}

/-- Pay two exact graph banks using the retained original native overlay comparison.

The native comparison owns the two original spatial grids and the
checked common triangulation. The graph banks retain their original
signed chart observations, including any unresolved original tag.
-/
public def Outcome.payGraphCurvature (overlay : Outcome firstReading.mesh lastReading.mesh center .coverage)
    (native : overlay.CurvatureResult firstReading lastReading nativeRequest)
    (before : firstReading.GraphCheck) (after : lastReading.GraphCheck) (request : Request) :
    GraphCheck.PairPayment before after
      ((Outcome.paidCurvature firstReading lastReading overlay native).map Subtype.val) request :=
  before.payPair after ((Outcome.paidCurvature firstReading lastReading overlay native).map Subtype.val) request

/-- Check independent graph choices on both actual native banks and compare their signed totals.

The already computed native comparison and its boundary geometry are
reused. The paired result retains the complete original graph attempts,
including any outside coordinates, failed secants and unresolved faces.
-/
public def Outcome.inspectGraphCurvature (overlay : Outcome firstReading.mesh lastReading.mesh center .coverage)
    (native : overlay.CurvatureResult firstReading lastReading nativeRequest)
    (sourceChart targetChart : (Fin 3 → Rational) → Box × Fin 3) (request : Request)
    (parallel : Bool := false) :
    (before : firstReading.GraphCheck) × (after : lastReading.GraphCheck) ×
      GraphCheck.PairPayment before after
        ((Outcome.paidCurvature firstReading lastReading overlay native).map Subtype.val) request :=
  let before := firstReading.inspectGraph sourceChart parallel
  let after := lastReading.inspectGraph targetChart parallel
  ⟨before, after, overlay.payGraphCurvature native before after request⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
