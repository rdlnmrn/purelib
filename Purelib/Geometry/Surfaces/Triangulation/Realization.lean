module

import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Surfaces.Triangulation.Face.Sector
public import Purelib.Topology.Surface.Triangulation.Preparation
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Fin.Check
import Purelib.Topology.Polygon.Stokes
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Checked intrinsic metric realizations of original surfaces

Every original face's preparation outcome is retained in an index-dependent
cache. The successful bank reads those same cached faces. Internal-edge
quadrances are compared at the two actual original corner occurrences given
by the checked topology. Mixed Gram parameters remain distinct throughout.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Topology
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation renaming Corner → OwnerCorner
open Purelib.Geometry.Triangles
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- A retained original face bank stores each actual preparation outcome and its success certificate. -/
structure FaceBank (owner : Stokes.Triangulation vertexCount faceCount) (inputs : VectorData FaceData faceCount) where
  /-- Every actual original face outcome is materialized once at its original bounded face index. -/
  outcomes : DependentVector (fun index => Face.Preparation owner index (inputs index))
  /-- The retained outcomes are the exact procedure results on those same original face inputs. -/
  outcome_eq : ∀ index, outcomes.get index = Face.prepare owner index (inputs index)
  /-- Every retained original face outcome is successful. -/
  accepted : ∀ index, (outcomes.get index).Accepted

constructive_injectivity FaceBank

namespace FaceBank

variable {inputs : VectorData FaceData faceCount}

/-- Read the actual original prepared face from that same retained successful outcome. -/
@[expose] def get (bank : FaceBank owner inputs) (index : Fin faceCount) : Face owner index (inputs index) :=
  (bank.outcomes.get index).value (bank.accepted index)

/-- A retained successful face cache reads the same original face identified by its procedure equation. -/
theorem get_of_prepared (bank : FaceBank owner inputs) (index : Fin faceCount)
    (prepared : Face owner index (inputs index)) (same : Face.prepare owner index (inputs index) = .face prepared) :
    bank.get index = prepared :=
  Face.Preparation.value_of_face _ _ prepared ((bank.outcome_eq index).trans same)

/-- Materialize the same original face outcomes once from pointwise checked admission certificates.

The supplied checks concern the original procedure on every original input.
Stored lookup consumes these exact outcomes; no successful face is rebuilt. -/
@[expose] def ofConditions (owner : Stokes.Triangulation vertexCount faceCount) (inputs : VectorData FaceData faceCount)
    (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted) : FaceBank owner inputs :=
  let outcomes := DependentVector.ofFn (fun index => Face.prepare owner index (inputs index))
  let equations := DependentVector.ofFn_get (fun index => Face.prepare owner index (inputs index))
  { outcomes, outcome_eq := equations
    accepted := fun index => by rewrite [equations index]; exact admitted index }

set_option genInjectivity false in
/-- Face-bank preparation retains all computed original outcomes and the first failed original face when present. -/
inductive Preparation (owner : Stokes.Triangulation vertexCount faceCount)
    (inputs : VectorData FaceData faceCount) where
  /-- Every actual original face outcome succeeds and remains retained in the same bank. -/
  | bank (value : FaceBank owner inputs)
  /-- The same original outcome cache identifies the actual first unsuccessful original face. -/
  | face (outcomes : DependentVector (fun index => Face.Preparation owner index (inputs index)))
      (outcome_eq : ∀ index, outcomes.get index = Face.prepare owner index (inputs index))
      (index : Fin faceCount) (violation : ¬ (outcomes.get index).Accepted)

constructive_injectivity Preparation

namespace Preparation

/-- The retained original face-bank outcome identifies an actual failed original face. -/
@[expose] def Rejected : Preparation owner inputs → Prop
  | .bank _ => False
  | _ => True

end Preparation

/-- Compute each original face outcome once, then check success against that exact retained dependent cache. -/
@[expose] def prepare (owner : Stokes.Triangulation vertexCount faceCount) (inputs : VectorData FaceData faceCount) :
    Preparation owner inputs :=
  let outcomes := DependentVector.ofFn (fun index => Face.prepare owner index (inputs index))
  let equations := DependentVector.ofFn_get (fun index => Face.prepare owner index (inputs index))
  match Purelib.Data.Fin.Check.check (fun index => (outcomes.get index).Accepted) with
  | .valid accepted => .bank ⟨outcomes, equations, accepted⟩
  | .invalid index violation => .face outcomes equations index violation

/-- Pointwise admitted faces give the same retained successful bank as the original executable checker. -/
theorem prepare_of_conditions (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted) :
    prepare owner inputs = .bank (ofConditions owner inputs admitted) := by
  unfold prepare
  dsimp only
  split
  · rfl
  · rename_i index violation checking
    exact False.elim (violation (by
      rewrite [DependentVector.ofFn_get]
      exact admitted index))

end FaceBank

variable {gluing : Surface.Triangulation.Gluing owner}
  {orders : VectorData (Surface.Triangulation.LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount}

namespace Realization

/-- Read the retained actual edge quadrance at one original face-corner occurrence. -/
@[expose] def edgeQuadrance (bank : FaceBank owner inputs) (corner : Surface.Triangulation.Corner owner) : Rational :=
  (bank.get corner.face).quadrances corner.position

/-- The two retained actual metric quadrances agree across this original internal edge cell. -/
@[expose] def MatchedEdge (surface : Surface.Triangulation.Manifold gluing orders) (bank : FaceBank owner inputs)
    (index : Fin owner.internalEdges.length) : Prop :=
  edgeQuadrance bank (surface.incidence.corner (.interior index false)) =
    edgeQuadrance bank (surface.incidence.corner (.interior index true))

/-- Decide seam quadrance equality from the actual retained original face-edge caches. -/
instance matchedEdgeDecidable (surface : Surface.Triangulation.Manifold gluing orders) (bank : FaceBank owner inputs)
    (index : Fin owner.internalEdges.length) : Decidable (MatchedEdge surface bank index) :=
  inferInstanceAs (Decidable (edgeQuadrance bank (surface.incidence.corner (.interior index false)) =
    edgeQuadrance bank (surface.incidence.corner (.interior index true))))

end Realization

set_option genInjectivity false in
/-- The original surface has positive metric faces and equal retained quadrances at each actual paired cell. -/
structure Realization (surface : Surface.Triangulation.Manifold gluing orders)
    (inputs : VectorData FaceData faceCount) where
  /-- The actual original metric face preparation cache is retained for every original face. -/
  bank : FaceBank owner inputs
  /-- The retained original internal-cell occurrence pairing has matching actual metric edge quadrances. -/
  matched : ∀ index, Realization.MatchedEdge surface bank index

constructive_injectivity Realization

namespace Realization

variable {surface : Surface.Triangulation.Manifold gluing orders}

/-- Adopt the same retained original face bank and its actual original seam equality certificates. -/
@[expose] def ofBank (bank : FaceBank owner inputs) (matched : ∀ index, MatchedEdge surface bank index) :
    Realization surface inputs := ⟨bank, matched⟩

/-- Read the original cached positive metric face by its unchanged original bounded face index. -/
@[expose] def face (realization : Realization surface inputs) (index : Fin faceCount) :
    Face owner index (inputs index) :=
  realization.bank.get index

/-- Read each original mesh occurrence's same cached face sector with its original Gram owner.

This reducible family retains the complete realization as its parent. It
only selects the original face and cyclic corner cache; no preparation,
metric matching or sector construction is performed.
-/
abbrev sectors {surface : Surface.Triangulation.Manifold gluing orders}
    {inputs : VectorData FaceData faceCount}
    (value : Realization surface inputs) (occurrence : OwnerCorner owner) :
    Metric.Sector (inputs occurrence.face).form :=
  (value.face occurrence.face).sector occurrence.position

set_option genInjectivity false in
/-- Metric realization preparation retains success, an original failed face cache, or an actual paired-cell mismatch. -/
inductive Preparation (surface : Surface.Triangulation.Manifold gluing orders)
    (inputs : VectorData FaceData faceCount) where
  /-- Every original metric face and actual internal-cell quadrance match is retained. -/
  | realization (value : Realization surface inputs)
  /-- The original face-bank diagnostic and all computed face outcomes remain retained. -/
  | faces (result : FaceBank.Preparation owner inputs) (violation : result.Rejected)
  /-- This original internal cell has unequal quadrances in its two retained original metric face caches. -/
  | mismatch (bank : FaceBank owner inputs) (index : Fin owner.internalEdges.length)
      (violation : ¬ MatchedEdge surface bank index)

constructive_injectivity Preparation

namespace Preparation

/-- The retained original realization outcome contains every accepted face and seam certificate. -/
@[expose] def Accepted : Preparation surface inputs → Prop
  | .realization _ => True
  | _ => False

/-- Read the actual stored original metric realization from its same successful preparation outcome. -/
@[expose] def value (result : Preparation surface inputs) (accepted : result.Accepted) : Realization surface inputs :=
  match result with
  | .realization prepared => prepared
  | .faces _ _ => False.elim accepted
  | .mismatch _ _ _ => False.elim accepted

end Preparation

/-- Prepare original metric faces and check the retained quadrances of each paired original internal cell. -/
@[expose] def prepare (surface : Surface.Triangulation.Manifold gluing orders)
    (inputs : VectorData FaceData faceCount) :
    Preparation surface inputs :=
  match FaceBank.prepare owner inputs with
  | .bank bank =>
      match Purelib.Data.Fin.Check.check (MatchedEdge surface bank) with
      | .valid matched => .realization ⟨bank, matched⟩
      | .invalid index violation => .mismatch bank index violation
  | result@(.face _ _ _ _) => .faces result (by subst result; exact True.intro)

/-- Pointwise face admission and actual retained seam equalities determine the original successful procedure result. -/
theorem prepare_of_conditions (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted)
    (matched : ∀ index, MatchedEdge surface (FaceBank.ofConditions owner inputs admitted) index) :
    prepare surface inputs = .realization (ofBank (FaceBank.ofConditions owner inputs admitted) matched) := by
  unfold prepare
  rewrite [FaceBank.prepare_of_conditions admitted]
  dsimp only
  split
  · rfl
  · rename_i index violation checking
    exact False.elim (violation (matched index))

end Realization

end Purelib.Geometry.Surfaces.Triangulation
