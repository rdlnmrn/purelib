module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area.Grid.Adaptive
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetTransportAdaptive
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureReading.TargetLeafClipEnclosure

/-! # Prepare the original signed atlas from three bounded adaptive midpoint scans -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading

open AtlasClipping (projectiveSquare)
open GaussMap.Census.Named (AtlasGrid)
open ProjectionAttempts (AdaptiveTransport InverseCover)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {ambient : Space.Box} {input : SectionInput ambient} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {spatialDepth extraDepth : Nat} {quarter : QuarterPeriod.Quadrature}

set_option genInjectivity false in
/-- The original adaptive comparison retains all rejected inverse attempts and the same forward source.

Each chart uses the same mesh samples and actual target square. The
transport consumes the cover of each retained inspection, so its
omissions and accepted counts refer to those exact attempted rectangles.
-/
public structure AdaptiveMidpointTransport (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth vertexDepth targetDepth work : Nat) (inverseTolerance : Rational)
    (matchHeightIndex checkIndependentCount : Bool) where
  /-- The retained original mesh vertex observations, shared across all three charts. -/
  samples : AtlasVertices original vertexDepth
  /-- The original three bounded scans, including rejected parents and budget stops. -/
  inverse : DependentVector fun axis : Fin 3 =>
    AtlasGrid.AdaptiveInspection equation input.partition original.mesh.orders (fun vertex => samples.val vertex)
      axis inverseTolerance matchHeightIndex checkIndependentCount targetDepth work projectiveSquare
  /-- The original forward radial projection attempts on the same signed reading. -/
  source : ProjectionAttempts original cornerDepth
  /-- The paid comparison's actual original source and inverse inputs. -/
  transport : AdaptiveTransport source samples
  /-- Each compared cover is read from the same original retained inverse inspection. -/
  covers_eq : ∀ axis, transport.covers.get axis = (inverse.get axis).scan.cover

/-- Prepare each original chart with the supplied depth cap and per-chart work limit.

The checker itself chooses the original cell midpoint and applies its
same-cell height retry. Neither source nor inverse preparation visits a
complete target level.
-/
public def prepareAdaptiveMidpointTransport (original : CurvatureReading prepared spatialDepth extraDepth quarter)
    (cornerDepth vertexDepth targetDepth work : Nat) (inverseTolerance : Rational)
    (early : spatialDepth + spatialDepth ≤ extraDepth) (late : spatialDepth + spatialDepth ≤ cornerDepth)
    (matchHeightIndex : Bool := false) (checkIndependentCount : Bool := false) :
    AdaptiveMidpointTransport original cornerDepth vertexDepth targetDepth work inverseTolerance matchHeightIndex
      checkIndependentCount := by
  let samples := AtlasVertices.build original vertexDepth
  let inverse := DependentVector.ofFn fun axis : Fin 3 =>
    AtlasGrid.inspectAdaptive equation input.partition original.mesh.orders (fun vertex => samples.val vertex)
      axis inverseTolerance matchHeightIndex checkIndependentCount targetDepth work projectiveSquare
  let covers : InverseCover samples := DependentVector.ofFn fun axis => (inverse.get axis).scan.cover
  let source := ProjectionAttempts.inspectParallel original cornerDepth ((Nat.le_add_right _ _).trans early)
  let transport := AdaptiveTransport.build source samples covers early late
  exact ⟨samples, inverse, source, transport, fun axis =>
    (AdaptiveTransport.build_cover source samples covers early late axis).trans
      (DependentVector.ofFn_get (fun axis => (inverse.get axis).scan.cover) axis)⟩

/-- Decide the finite squared request on the exact original adaptive comparison. -/
public def AdaptiveMidpointTransport.check {original : CurvatureReading prepared spatialDepth extraDepth quarter}
    {cornerDepth vertexDepth targetDepth work : Nat} {inverseTolerance : Rational}
    {matchHeightIndex checkIndependentCount : Bool}
    (saved : AdaptiveMidpointTransport original cornerDepth vertexDepth targetDepth work inverseTolerance
      matchHeightIndex checkIndependentCount) (request : Request) :
    saved.transport.RequestInspection request :=
  (saved.transport.checkUsingEnvelope request).result

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CurvatureReading
