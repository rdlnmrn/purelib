module
public import Purelib.Curves.Hyperelliptic.Differentials.Basic

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Roots.PreparedSheetContinuationCore
import Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods
public import Purelib.Roots.SquareRoot.UniformPrimitiveMesh
import Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels
import Purelib.Roots.Continuation.PreparedTraceBudget
import Purelib.Polynomial.ClearSheetContinuation
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.ClearPath
import Purelib.Roots.PreparedSheetContinuation

import Purelib.Roots.SquareRoot.Preparation.Terminal
public import Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Roots.SquareRoot.Continuation.SquareRootContinuationChain
import Purelib.Data.Rat.Fraction.Field
import Mathlib.Order.Basic

open Purelib.Polynomial

open Purelib.Roots.Continuation

open Purelib.Data.Rat.Geometric.QuarterRadius

public section

/-!
# Primitive coverage and root traces on one retained prepared path

Choose a preferred mesh paying both the uniform primitive radius and the
root-trace budget, with a proved-safe fallback for the actual owner checker.
The accepted preparation and terminal owner are retained together. Coverage
is indexed by that stored preparation, not by a separately generated path.
-/

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedTraceBudget

open _root_.Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget)
open Purelib.Data.Rat in
/-- The exact rational coordinate carrier. -/
private abbrev Coordinate := Fraction.Rational
open Purelib.Data.Gaussian in
/-- The exact rational Gaussian carrier. -/
private abbrev Gaussian := Basic.Canonical
/-- The original rational Gaussian box carrier. -/
private abbrev Box := Geometry.Rational.Box
open Purelib.Polynomial.Dense.Gaussian in
/-- The dense Gaussian polynomial carrier. -/
private abbrev GaussianPolynomial := Basic.CanonicalCoefficients.CoefficientPolynomial

open Purelib.Roots.PreparedSheetContinuation (Endpoint)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels (zeroEndpoint oneEndpoint)

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Increase the retained trace depth while preserving its original variation, clearance and movement budget.

The leaf variation is recomputed at the new depth; geometric antitonicity transfers the existing strict smallness
certificate. -/
@[expose] def atDepth {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} {start finish :
  Basic.Canonical}
    {segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish} {left right : Endpoint}
    (budget : PreparedTraceBudget segment left right) (depth : Nat) (later : budget.depth ≤ depth) :
    PreparedTraceBudget segment left right :=
  { budget with
    depth := depth
    leafVariation := quarterRadius budget.variation depth
    leafLaws :=
      { leafVariation_eq := rfl
        leafSmall := by
          have nonnegative : 0 ≤ budget.variation := by
            rw [budget.variation_eq]
            exact ClearSheetContinuation.variationBound_nonneg segment _ _
          have small := budget.leafSmall
          rw [budget.leafVariation_eq] at small
          exact (quarterRadius_antitone nonnegative later).trans_lt small } }

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedTraceBudget

namespace Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels

open Paths.PreparedClearPathModels (zeroEndpoint oneEndpoint ownerAtStart PreparedPath CompleteSegment
  Owner)
open Purelib.Curves.Hyperelliptic.Paths.PreparedClearPathModels.PreparedPath (AllEdgesProper
  dyadicEdges_strictParameterEdges)

open Purelib.Curves.Hyperelliptic.Integration.UniformPrimitiveNeighborhoods (Bounds)
open Purelib.Roots.SquareRoot.UniformPrimitiveMesh (Mesh)
open _root_.Purelib.Curves.Hyperelliptic.Paths (PreparedTraceBudget)
open Purelib.Roots.OwnerTracePath (OwnerPath)
open Purelib.Roots.SquareRoot.Preparation.Terminal (AcquiredDyadic)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathTrace (TracedPath TracedSegment)
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- A common subdivision budget for a primitive cover and its original root trace.

The safe mesh and trace retain an exact common depth. A separate preferred mesh carries the movement certificate used by
the finite acquisition attempt. -/
structure PrimitiveTraceBudget {polynomial :
  Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} {start finish :
  Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) where
  /-- The uniform primitive bounds for the original cleared segment. -/ bounds : Bounds segment
  /-- The retained safe primitive mesh for those exact bounds. -/ mesh : Mesh bounds
  /-- The retained root trace budget on the original unit parameter interval. -/ trace : PreparedTraceBudget segment
    zeroEndpoint oneEndpoint
  /-- The safe primitive mesh and trace have exactly the same depth. -/ depth_eq : trace.depth = mesh.depth
  /-- The primitive mesh proposed before using the certified safe fallback. -/ preferred : Mesh bounds
  /-- The preferred depth satisfies the retained trace movement budget. -/ preferred_movement :
    quarterRadius trace.variation preferred.depth ≤ trace.movementBudget

constructive_injectivity PrimitiveTraceBudget

namespace PrimitiveTraceBudget

open Purelib.Approximation.Rational in
open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Build compatible primitive and trace budgets for the original cleared segment.

The safe depth is the maximum of the original two depths. The preferred mesh instead uses the geometric movement search,
retaining each original bound and exact dyadic edge count. -/
@[expose] def build {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient
  : Box} {start finish : Basic.Canonical}
    (segment : Geometry.ClearPath.ClearSegment polynomial ambient start finish) : PrimitiveTraceBudget segment :=
  let bounds := Bounds.build segment
  let mesh := Mesh.build bounds
  let trace := PreparedTraceBudget.build segment zeroEndpoint oneEndpoint
  let movementDepth := Geometric.Search.firstQuarterBelow trace.variation 0 trace.movementBudget
  let preferredDepth := max mesh.depth movementDepth
  let depth := max mesh.depth trace.depth
  { bounds := bounds
    mesh :=
      { depth := depth
        edgeCount := 2 ^ depth
        edgeCount_eq := rfl
        small := (quarterRadius_antitone
          (Basic.Canonical.normSq_nonneg (finish - start)) (Data.Nat.Order.le_max_left _ _)).trans_lt mesh.small
            }
    trace := PreparedTraceBudget.atDepth trace depth (Data.Nat.Order.le_max_right _
      _)
    depth_eq := rfl
    preferred :=
      { depth := preferredDepth
        edgeCount := 2 ^ preferredDepth
        edgeCount_eq := rfl
        small := (quarterRadius_antitone
          (Basic.Canonical.normSq_nonneg (finish - start)) (Data.Nat.Order.le_max_left _ _)).trans_lt mesh.small
            }
    preferred_movement := by
      have nonnegative : 0 ≤ trace.variation := by
        rw [trace.variation_eq]
        exact ClearSheetContinuation.variationBound_nonneg segment _ _
      exact ((quarterRadius_antitone nonnegative (Data.Nat.Order.le_max_right
        mesh.depth movementDepth)).trans_lt
        (Geometric.Search.firstQuarterBelow_accurate trace.variation nonnegative 0 trace.movementBudget
          trace.movementBudget_positive)).le }

end PrimitiveTraceBudget

namespace PreparedPath

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Primitive neighborhood meshes attached to the exact segments of an original prepared path.

Every nonempty step retains its bounds, mesh and exact equation identifying the prepared subdivision edges, followed by
the cover of the original tail. -/
inductive PrimitiveCover {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} :
    {start finish : Basic.Canonical} → {path : Geometry.ClearPath polynomial ambient start finish} →
      {owner : Owner (polynomial.eval start)} → PreparedPath path owner → Type
  /-- The empty cover retains the exact original point and root owner. -/ | nil (point : Basic.Canonical) (owner : Owner
    (polynomial.eval point)) : PrimitiveCover (.nil point owner)
  /-- Retain the original segment bounds, exact mesh-edge equation and covered tail. -/ | cons {start middle finish :
    Basic.Canonical} {head : Geometry.ClearPath.ClearSegment polynomial ambient start middle}
      {tail : Geometry.ClearPath polynomial ambient middle finish} {owner : Owner (polynomial.eval start)}
      {within : head.WithinAmbient} {first : CompleteSegment head within owner}
      {rest : PreparedPath tail first.finishOwner}
      (bounds : Bounds head) (mesh : Mesh bounds)
      (mesh_eq : first.subdivision.parameterEdges = mesh.edges)
      (remaining : PrimitiveCover rest) : PrimitiveCover (.cons head tail owner within first rest)

constructive_injectivity PrimitiveCover

namespace PrimitiveCover

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
open Purelib.Curves.Hyperelliptic.Paths in
/-- Transport a primitive cover along equality of its original starting owner. -/
@[expose] def castOwner {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box} {start finish :
  Basic.Canonical}
    {path : Geometry.ClearPath polynomial ambient start finish} {first second : Owner (polynomial.eval
      start)}
    (equal : first = second) {prepared : PreparedPath path first} (cover : PrimitiveCover prepared) :
    PrimitiveCover (PreparedPathTrace.PreparedPath.castOwner equal prepared) := by
  cases equal
  exact cover

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Read the same head bounds, certified mesh and literal remaining cover from an original nonempty cover. -/
def headTail {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
    {ambient : Box} {start middle finish : Basic.Canonical}
    {head : Geometry.ClearPath.ClearSegment polynomial ambient start middle}
    {tail : Geometry.ClearPath polynomial ambient middle finish}
    {owner : Owner (polynomial.eval start)} {within : head.WithinAmbient}
    {first : CompleteSegment head within owner} {rest : PreparedPath tail first.finishOwner}
    (cover : PrimitiveCover (.cons head tail owner within first rest)) :
    (bounds : Bounds head) ×
      {mesh : Mesh bounds // first.subdivision.parameterEdges = mesh.edges} × PrimitiveCover rest :=
  match cover with
  | .cons bounds mesh meshEq remaining => ⟨bounds, ⟨mesh, meshEq⟩, remaining⟩

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- Every original prepared edge in a primitive-covered path has strictly ordered parameters. -/
theorem proper {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient :
  Box} :
    ∀ {start finish : Basic.Canonical} {path : Geometry.ClearPath polynomial ambient start finish}
      {owner : Owner (polynomial.eval start)} {prepared : PreparedPath path owner},
      PrimitiveCover prepared → AllEdgesProper prepared
  | _, _, _, _, _, .nil _ _ => trivial
  | _, _, _, _, _, .cons _ mesh meshEq remaining => by
      refine ⟨?_, remaining.proper⟩
      rw [meshEq]
      exact dyadicEdges_strictParameterEdges mesh.depth zeroEndpoint oneEndpoint (by decide)

end PrimitiveCover

end PreparedPath

open Purelib.Data.Gaussian in
open Purelib.Geometry.Rational in
open Purelib.Polynomial in
open Purelib.Polynomial.Dense.Gaussian in
/-- An original traced path together with primitive meshes covering its exact retained preparation.

The cover is indexed by the stored prepared path, preserving all segment owners, subdivisions and ordered endpoints. -/
structure CoveredTracedPath {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial}
  {ambient : Box}
    {start finish : Basic.Canonical} (path : Geometry.ClearPath polynomial ambient start finish)
    (owner : Owner (polynomial.eval start)) where
  /-- The original prepared path and its retained owner trace. -/ traced : TracedPath path owner
  /-- The primitive cover indexed by the exact stored preparation. -/ cover : PreparedPath.PrimitiveCover
    traced.prepared

constructive_injectivity CoveredTracedPath

namespace CoveredTracedPath

section

open Purelib.Data.Gaussian
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots

section

-- Keep the common budget folded while assembling its dependent trace and cover.
attribute [local irreducible] PrimitiveTraceBudget.build

set_option cleanup.letToHave false in
/-- Prepare one original clear segment and retain the supplied tail at its exact cached finish owner.

The original common budget selects one dyadic preparation. Its retained
requests, owner and primitive mesh are consumed by the head trace, while
the supplied continuation receives that identical finish owner once.
-/
@[expose] def cons {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    {start middle finish : Basic.Canonical} (head : Geometry.ClearPath.ClearSegment polynomial ambient start middle)
    (tail : Geometry.ClearPath polynomial ambient middle finish)
    (within : (Geometry.ClearPath.cons head tail).WithinAmbient) (owner : Owner (polynomial.eval start))
    (tailAt : (inherited : Owner (polynomial.eval middle)) → CoveredTracedPath tail inherited) :
    CoveredTracedPath (.cons head tail) owner := by
  let budget := PrimitiveTraceBudget.build head
  let acquired := AcquiredDyadic.acquire head within.head owner
    budget.trace.rootDiameter budget.trace.rootDiameter_positive
    budget.preferred.depth budget.trace.depth (budget.trace.meshSafe (ownerAtStart head owner) (by decide))
  let first := acquired.val.prepared
  have fits : budget.trace.RequestsFit zeroEndpoint first.subdivision.requests := by
    rw [PreparedSheetContinuation.Subdivision.tryDyadic_requests head within.head
      zeroEndpoint oneEndpoint (ownerAtStart head owner) acquired.val.depth budget.trace.rootDiameter
      budget.trace.rootDiameter_positive acquired.val.success]
    rcases acquired.property with preferred | safe
    · rw [preferred]
      exact budget.trace.dyadicRequests_fit_of_variation (by decide) _ _ _ le_rfl budget.preferred_movement
    · rw [safe]
      exact budget.trace.dyadicRequests_fit (by decide)
  let mesh : Mesh budget.bounds :=
    { depth := acquired.val.depth
      edgeCount := 2 ^ acquired.val.depth
      edgeCount_eq := rfl
      small := by
        rcases acquired.property with preferred | safe
        · rw [preferred]
          exact budget.preferred.small
        · rw [safe, budget.depth_eq]
          exact budget.mesh.small }
  let firstTrace := TracedSegment.ofPrepared budget.trace first fits acquired.val.requests acquired.val.requests_eq
    acquired.val.finishOwner acquired.val.finishOwner_eq
  let rest := tailAt firstTrace.finishOwner
  let traced := TracedPath.cons firstTrace rest.traced
  have meshEq : first.subdivision.parameterEdges = mesh.edges := by
    rw [PreparedSheetContinuation.Subdivision.tryDyadic_parameterEdges head within.head
      zeroEndpoint oneEndpoint (ownerAtStart head owner) acquired.val.depth budget.trace.rootDiameter
      budget.trace.rootDiameter_positive acquired.val.success]
    rfl
  exact ⟨traced, .cons budget.bounds mesh meshEq (rest.cover.castOwner firstTrace.finishOwner_eq)⟩

end

/-- Acquire a traced path with primitive covers along its original cleared segments.

Each step tries the preferred mesh with a certified safe fallback, reuses the acquired requests and finish owner, and
transports the recursively retained tail cover along that exact owner equality. -/
@[expose] def build {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box} :
    ∀ {start finish : Basic.Canonical} (path : Geometry.ClearPath polynomial ambient start finish)
      (_within : path.WithinAmbient) (owner : Owner (polynomial.eval start)), CoveredTracedPath path owner
  | _, _, .nil point, _, owner =>
      ⟨TracedPath.build (.nil point) (.nil point) owner, .nil point owner⟩
  | _, _, .cons head tail, within, owner =>
      cons head tail within owner (fun inherited => build tail within.tail inherited)

section

-- Keep the same retained budget folded while checking the enclosure proof.
attribute [local irreducible] PrimitiveTraceBudget.build

/-- The original covered-segment constructor retains the supplied path-vertex enclosure in its actual trace.

All actual prepared request endpoints and repeated handoffs remain in the
same enclosure. The supplied continuation's statement concerns its exact
retained tail at each possible original inherited owner.
-/
theorem cons_inBox {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    {start middle finish : Basic.Canonical} (head : Geometry.ClearPath.ClearSegment polynomial ambient start middle)
    (tail : Geometry.ClearPath polynomial ambient middle finish)
    (within : (Geometry.ClearPath.cons head tail).WithinAmbient) (owner : Owner (polynomial.eval start))
    (tailAt : (inherited : Owner (polynomial.eval middle)) → CoveredTracedPath tail inherited)
    (enclosure : Box) (inside : Geometry.ClearPath.InBox enclosure (.cons head tail))
    (remaining : ∀ inherited, TracedPath.InBox enclosure (tailAt inherited).traced) :
    TracedPath.InBox enclosure (cons head tail within owner tailAt).traced := by
  let budget := PrimitiveTraceBudget.build head
  let acquired := AcquiredDyadic.acquire head within.head owner
    budget.trace.rootDiameter budget.trace.rootDiameter_positive
    budget.preferred.depth budget.trace.depth (budget.trace.meshSafe (ownerAtStart head owner) (by decide))
  delta cons
  dsimp only
  refine TracedPath.cons_inBox _ _ enclosure ?_ ?_
  · intro value retained
    exact TracedSegment.ofPrepared_inBox _ _ _ _ _ _ _ enclosure inside.1 inside.2.start value retained
  · exact remaining acquired.val.finishOwner

end

/-- Every vertex produced by the actual covered-path constructor stays in a box containing its original path vertices.

The proof follows the retained prepared segments and their exact owner
handoffs. It consumes the same computed requests and deferred trace inputs;
no new preparation, owner, subdivision or primitive cover is constructed.
-/
theorem build_inBox {polynomial : Basic.CanonicalCoefficients.CoefficientPolynomial} {ambient : Box}
    (enclosure : Box) :
    ∀ {start finish : Basic.Canonical} (path : Geometry.ClearPath polynomial ambient start finish)
      (within : path.WithinAmbient) (owner : Owner (polynomial.eval start)),
      Geometry.ClearPath.InBox enclosure path → TracedPath.InBox enclosure (build path within owner).traced
  | _, _, .nil _, _, _, _ => by
      intro point member
      change _ ∈ [] at member
      cases member
  | _, _, .cons head tail, within, owner, inside => by
      unfold build
      exact cons_inBox head tail within owner _ enclosure inside
        (fun inherited => build_inBox enclosure tail within.tail inherited inside.2)

end

end CoveredTracedPath

end Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels
