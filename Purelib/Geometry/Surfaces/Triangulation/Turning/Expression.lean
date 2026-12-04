module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Refinement
import Purelib.Topology.Polygon.Stokes
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Original signed geometric corner expressions

Expressions retain one original metric face bank and refer to its
actual original corner occurrences. Different face parameters are preserved;
an expression does not multiply unlike quadratic pairs. Half-turn units and
signed composition describe local defects independently of any Euler total.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Data renaming Vector → VectorData

section

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount}

set_option genInjectivity false in
/-- A signed finite expression retains its original metric face bank and actual corner owners.

Half turns are the explicit geometric unit convention. Original corners retain
their face and cyclic position; signed reversal preserves those same occurrences. -/
inductive Expression (realization : FaceBank owner inputs) where
  /-- The empty signed geometric contribution. -/
  | zero
  /-- A signed integer number of opposite-ray half-plane units. -/
  | half (count : Int)
  /-- The actual retained metric sector at this original corner occurrence. -/
  | corner (occurrence : Surface.Triangulation.Corner owner)
  /-- Compose the two displayed signed geometric expressions in their retained order. -/
  | add (left right : Expression realization)
  /-- Reverse the displayed signed expression without changing its original owners. -/
  | negate (value : Expression realization)

constructive_injectivity Expression

namespace Expression

variable {realization : FaceBank owner inputs}

/-- The same original vertex link contributes two half-plane units inside or one at the boundary. -/
@[expose] def unitWeight (vertex : Fin vertexCount) : Int := if (orders vertex).closed then 2 else 1

/-- Sum the same displayed signed expressions in their original finite list order. -/
@[expose] def sum : List (Expression realization) → Expression realization
  | [] => .zero
  | head :: tail => .add head (sum tail)

/-- Retain the actual original corner list as a finite ordered geometric sector sum. -/
@[expose] def corners (occurrences : List (Surface.Triangulation.Corner owner)) : Expression realization :=
  sum (occurrences.map Expression.corner)

/-- Replace each original corner by its actual ordered target corner fiber, preserving all signed expression operations.

This operation retains the original face bank, target face bank and displayed occurrence
lookup. A geometric refinement certificate is required by the corresponding
balance rule; the expression operation alone asserts no angle equality.
-/
@[expose] def refine {targetVertexCount targetFaceCount : Nat}
    {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount}
    {targetInputs : VectorData FaceData targetFaceCount}
    (target : FaceBank targetOwner targetInputs)
    (fiber : Surface.Triangulation.Corner owner → List (Surface.Triangulation.Corner targetOwner)) :
    Expression realization → Expression target
  | .zero => .zero
  | .half count => .half count
  | .corner occurrence => corners (fiber occurrence)
  | .add left right => .add (refine target fiber left) (refine target fiber right)
  | .negate value => .negate (refine target fiber value)

/-- An interior vertex's defect is one full turn minus its actual retained incident corner sectors. -/
@[expose] def interiorDefect (vertex : Fin vertexCount) : Expression realization :=
  .add (.half 2) (.negate (corners (orders vertex).corners))

/-- A boundary vertex's straight-edge turning is one half turn minus its actual incident corner sectors. -/
@[expose] def boundaryTurning (vertex : Fin vertexCount) : Expression realization :=
  .add (.half 1) (.negate (corners (orders vertex).corners))

/-- Read the original checked link convention to select the same vertex's interior defect or boundary turning. -/
@[expose] def vertexContribution (vertex : Fin vertexCount) : Expression realization :=
  if (orders vertex).closed then interiorDefect (orders := orders) vertex else boundaryTurning (orders := orders) vertex

/-- The actual selected vertex contribution retains its original unit count and the same negative corner sectors. -/
theorem vertexContribution_eq (vertex : Fin vertexCount) :
    vertexContribution (realization := realization) (orders := orders) vertex =
      .add (.half (unitWeight (orders := orders) vertex)) (.negate (corners (orders vertex).corners)) := by
  unfold vertexContribution unitWeight
  cases (orders vertex).closed <;> rfl

/-- The total signed geometric contribution sums the actual original vertices independently of the Euler count. -/
@[expose] def totalContribution : Expression realization :=
  sum ((List.ofFn fun vertex : Fin vertexCount => vertex).map
    (vertexContribution (realization := realization) (orders := orders)))

/-- A signed number of full turns uses twice that many explicitly declared half-plane units. -/
@[expose] def fullTurns (count : Int) : Expression realization := .half (2 * count)

end Expression

end

set_option genInjectivity false in
/-- A finite geometric balance derivation retains original expressions and actual allowed sector operations.

The triangle rule adopts the same cached original positive face and its actual
derived corner dissection. It is not a triangle-sum premise on surface input.
Geometric refinement retains a source derivation and the actual cut trees
and target chart projections. Both face-bank owners are indices, allowing
repeated moves to preserve their original derivations. The other rules
reorder signed occurrences, cancel reversal and normalize half-plane units;
no quotient carrier is constructed. -/
inductive Balance : {vertexCount faceCount : Nat} →
    {owner : Stokes.Triangulation vertexCount faceCount} →
    {inputs : VectorData FaceData faceCount} →
    (realization : FaceBank owner inputs) → Expression realization → Expression realization → Type 1
  /-- Preserve the same original geometric expression. -/
  | refl {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (value) : Balance realization value value
  /-- Reverse a retained finite geometric derivation. -/
  | symm {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      {left right} (derivation : Balance realization left right) :
      Balance realization right left
  /-- Compose two retained derivations through their same original intermediate expression. -/
  | trans {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      {left middle right} (first : Balance realization left middle)
      (second : Balance realization middle right) :
      Balance realization left right
  /-- Apply two retained geometric derivations inside the same signed composition. -/
  | add {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      {left left' right right'} (first : Balance realization left left')
      (second : Balance realization right right') :
      Balance realization (.add left right) (.add left' right')
  /-- Apply a retained derivation to the signed reversal of the same original expression. -/
  | negate {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      {left right} (derivation : Balance realization left right) :
      Balance realization (.negate left) (.negate right)
  /-- Regroup the same three signed occurrences. -/
  | associate {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (first middle last) :
      Balance realization (.add (.add first middle) last) (.add first (.add middle last))
  /-- Reorder two displayed signed expressions without changing their original occurrences. -/
  | commute {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (left right) : Balance realization (.add left right) (.add right left)
  /-- Remove the empty original contribution from the left. -/
  | zero_left {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (value) : Balance realization (.add .zero value) value
  /-- Cancel a signed expression with its same retained reversal. -/
  | cancel {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (value) : Balance realization (.add value (.negate value)) .zero
  /-- Signed reversal distributes over the same retained pair of contributions. -/
  | negate_add {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (left right) :
      Balance realization (.negate (.add left right)) (.add (.negate left) (.negate right))
  /-- Signed reversal preserves the empty original contribution. -/
  | negate_zero {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      : Balance realization (.negate .zero) .zero
  /-- Signed reversal negates the same declared half-plane unit count. -/
  | negate_half {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (count : Int) : Balance realization (.negate (.half count)) (.half (-count))
  /-- Normalize two displayed signed half-plane unit counts by integer addition. -/
  | half_add {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (first second : Int) : Balance realization (.add (.half first) (.half second)) (.half (first + second))
  /-- Normalize zero half-plane units to the empty contribution. -/
  | half_zero {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      : Balance realization (.half 0) .zero
  /-- A retained occurrence permutation reorders the same actual finite signed expression list. -/
  | reorder {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (left right : List (Expression realization)) (ordering : List.Perm left right) :
      Balance realization (Expression.sum left) (Expression.sum right)
  /-- The same cached original positive face's actual three corner sectors form its derived opposite-ray half plane. -/
  | triangle {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      (index : Fin faceCount) (face : Face owner index (inputs index))
      (retained : face = realization.get index) :
      Balance realization
        (.add (.add (.corner ⟨index, 0⟩) (.corner ⟨index, 1⟩)) (.corner ⟨index, 2⟩)) (.half 1)
  /-- Retain a source derivation through actual original-sector cuts and their cached target-corner isometries. -/
  | refine {vertexCount faceCount owner inputs}
      {realization : @FaceBank vertexCount faceCount owner inputs}
      {targetVertexCount targetFaceCount : Nat}
      {targetOwner : Stokes.Triangulation targetVertexCount targetFaceCount}
      {targetGluing : Surface.Triangulation.Gluing targetOwner}
      {targetOrders : VectorData (Surface.Triangulation.LinkOrder targetOwner) targetVertexCount}
      {targetSurface : Surface.Triangulation.Manifold targetGluing targetOrders}
      {targetInputs : VectorData FaceData targetFaceCount} {target : Realization targetSurface targetInputs}
      (geometry : Refinement realization target) {left right : Expression realization}
      (derivation : Balance realization left right) :
      Balance target.bank (left.refine target.bank geometry.fiber) (right.refine target.bank geometry.fiber)

constructive_injectivity Balance

namespace Balance

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount} {realization : FaceBank owner inputs}

/-- Remove an empty original contribution from the right by actual reordering and cancellation of the empty term. -/
@[expose] def zero_right (value : Expression realization) : Balance realization (.add value .zero) value :=
  .trans (.commute value .zero) (.zero_left value)

/-- Derive the half-plane unit identity from the same actual retained face caches. -/
@[expose] def ofFace (index : Fin faceCount) :
    Balance realization
      (.add (.add (.corner ⟨index, 0⟩) (.corner ⟨index, 1⟩)) (.corner ⟨index, 2⟩)) (.half 1) :=
  .triangle index (realization.get index) rfl

end Balance

end Purelib.Geometry.Surfaces.Triangulation.Turning
