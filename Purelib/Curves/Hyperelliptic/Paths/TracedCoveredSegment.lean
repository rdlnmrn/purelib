module
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods
import Purelib.Roots.SquareRoot.UniformPrimitiveMesh
import Purelib.Roots.Continuation.PreparedTraceBudget
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuation
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionAutomaticModels
import Purelib.Roots.OwnerTracePath
public import Purelib.Roots.Continuation.PreparedSubdivisionTrace

public import Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh

open Purelib.Polynomial
open Purelib.Roots
open Purelib.Roots.Continuation

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone)

open Purelib.Data

public section

/-! Primitive coverage and root tracing share one retained prepared subdivision. -/
namespace Purelib.Curves.Hyperelliptic.Paths

namespace TracedCoveredSegment

open Purelib.Data in
/-- The canonical Gaussian rational scalar type. -/
private abbrev Gaussian := Gaussian.Basic.Canonical
open Purelib.Geometry in
/-- A rational rectangular box. -/
private abbrev Box := Rational.Box
open Purelib.Data in
/-- The exact rational coordinate type. -/
private abbrev Coordinate := Rat.Fraction.Rational

end TracedCoveredSegment

open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Integration.Observation.UniformPreparedMesh (CoveredSegment Owner)
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (Mesh firstEndpoint lastEndpoint)
open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods (Bounds)
open _root_.Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget)

variable {genus : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {ambient : Geometry.Rational.Box} {start finish : Gaussian.Basic.Canonical}
  {segment : Polynomial.Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish} {within :
    segment.WithinAmbient}
  {owner : Owner (curve.polynomial.eval
    (segment.pointAt firstEndpoint.parameter))} {sheet : Fin 2} {count : Nat}

open Purelib.Curves in
open Purelib.Polynomial in
/-- Retain primitive coverage and root tracing on one prepared subdivision.

The coverage keeps the original source owner and sheet, and the trace budget certifies that its exact subdivision
requests fit. -/
structure TracedCoveredSegment
    (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish) (within : segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval (segment.pointAt
      firstEndpoint.parameter)))
    (differential : Differential genus) (sheet : Fin 2) (count : Nat) where
  /-- The retained covered segment with its original source owner, differential and sheet. -/ covered :
    CoveredSegment segment within owner differential sheet
    count
  /-- The root-tracing budget for the original segment endpoints. -/ budget : PreparedTraceBudget segment firstEndpoint
    lastEndpoint
  /-- The actual retained subdivision requests satisfy the root-tracing budget. -/ fits : budget.RequestsFit
    firstEndpoint covered.subdivision.requests

constructive_injectivity TracedCoveredSegment

namespace TracedCoveredSegment

section

-- Keep rational fast paths folded in this indexed segment construction.
attribute [local irreducible] Purelib.Data.Rat.Fraction.add Purelib.Data.Rat.Fraction.mul

open Purelib.Curves.Hyperelliptic in
open Purelib.Curves in
open Purelib.Approximation in
open Purelib.Data in
open Purelib.Polynomial in
/-- Construct a covered and traced segment at one sufficient dyadic depth.

The depth meets the primitive cover, root safety and tracing floors, while one checked subdivision supplies both the
primitive models and the certified trace requests. -/
@[expose] def build (segment : Geometry.ClearPath.ClearSegment curve.polynomial ambient start finish) (within :
  segment.WithinAmbient)
    (owner : Owner (curve.polynomial.eval (segment.pointAt
      firstEndpoint.parameter)))
    (differential : Differential genus) (sheet : Fin 2) (count : Nat) :
    TracedCoveredSegment segment within owner differential sheet count := by
  let bounds := Bounds.build segment
  let cover := Mesh.build bounds
  let budget := PreparedTraceBudget.build segment firstEndpoint lastEndpoint
  let diameter := min bounds.rootDiameter budget.rootDiameter
  have positive : 0 < diameter := Rat.Fraction.Order.Basic.lt_min bounds.rootDiameter_positive
    budget.rootDiameter_positive
  let safeDepth := PreparedSheetContinuation.Subdivision.sufficientDyadicDepth segment firstEndpoint
    lastEndpoint diameter
  let depth := max cover.depth (max safeDepth budget.depth)
  let mesh : Mesh bounds :=
    ⟨depth, 2 ^ depth, rfl,
      (quarterRadius_antitone
        (Gaussian.Basic.Canonical.normSq_nonneg (finish - start)) (Nat.Order.le_max_left _ _)).trans_lt cover.small⟩
  have enough : safeDepth ≤ depth := (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _)
  have tracedEnough : budget.depth ≤ depth := (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)
  have safe := PreparedSheetContinuation.Subdivision.dyadicMeshSafe_of_sufficientDepth_le segment
    firstEndpoint lastEndpoint owner depth diameter positive (by decide) enough
  let subdivision := PreparedSheetContinuation.Subdivision.checkedDyadic segment within firstEndpoint
    lastEndpoint owner
    depth diameter positive safe
  have success := PreparedSheetContinuation.Subdivision.tryDyadic_eq_some_checkedDyadic segment within
    firstEndpoint lastEndpoint owner depth diameter positive safe
  have meshEq : subdivision.parameterEdges = mesh.edges :=
    PreparedSheetContinuation.Subdivision.tryDyadic_parameterEdges segment within firstEndpoint lastEndpoint
      owner
      depth diameter positive success
  have endpointEq := PreparedSheetContinuation.Subdivision.tryDyadic_endpoint segment within firstEndpoint
    lastEndpoint owner
    depth diameter positive success
  let covered := CoveredSegment.ofSubdivision bounds mesh
    subdivision meshEq endpointEq
    (Integration.PreparedSubdivisionAutomaticModels.canonicalCenterStates curve differential sheet subdivision) count
  refine ⟨covered, budget, ?_⟩
  change budget.RequestsFit firstEndpoint subdivision.requests
  rw [PreparedSheetContinuation.Subdivision.tryDyadic_requests segment within firstEndpoint lastEndpoint owner
    depth diameter positive success]
  apply budget.dyadicRequests_fit_of_variation (by decide) depth diameter positive
    (Rat.Fraction.Order.Basic.min_le_right _ _)
  have variationNonnegative : 0 ≤ budget.variation := by
    rw [budget.variation_eq]
    exact ClearSheetContinuation.variationBound_nonneg segment _ _
  apply (quarterRadius_antitone variationNonnegative tracedEnough).trans
  rw [← budget.leafVariation_eq]
  exact budget.leafSmall.le.trans (Rat.Fraction.Order.Basic.min_le_right _ _)

end

open Purelib.Curves.Hyperelliptic
/-- The owner path traced along the exact requests of the retained covered subdivision. -/
@[expose] def ownerPath (traced : TracedCoveredSegment segment within owner differential sheet count) :
    OwnerTracePath.OwnerPath curve.polynomial (segment.pointAt firstEndpoint.parameter) owner
      (segment.pointAt traced.covered.subdivision.endpoint.parameter) traced.covered.subdivision.terminalOwner :=
  PreparedSubdivisionTrace.PreparedTraceBudget.ownerPath traced.budget traced.covered.subdivision traced.fits

/-- The owner path uses exactly the trace vertices of the retained subdivision requests. -/
theorem vertices_eq (traced : TracedCoveredSegment segment within owner differential sheet count) :
    traced.ownerPath.vertices = PreparedSubdivisionTrace.PreparedTraceBudget.traceVertices segment firstEndpoint
      traced.covered.subdivision.requests :=
  PreparedSubdivisionTrace.PreparedTraceBudget.ownerPath_vertices traced.budget traced.covered.subdivision
    traced.fits

end TracedCoveredSegment
end Purelib.Curves.Hyperelliptic.Paths
