module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Realization
import Purelib.Data.List.Permutation

/-! # Preparation of an original occurrence surface

The finite checks retain the original gluing, submitted vertex orders and
intrinsic face inputs. A successful result uses those same checks and caches
to construct the ordinary refined manifold and metric realization.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation
  (Gluing LinkOrder Manifold OccurrenceIncidence OccurrencePreparation prepareOccurrence)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement (childCount targetGluing orderVector)
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount}

set_option genInjectivity false in
/-- The checked links on a list, or the first original vertex and its failed check. -/
inductive LinkList (incidence : OccurrenceIncidence gluing)
    (orders : VectorData (LinkOrder owner) vertexCount) (vertices : List (Fin vertexCount)) where
  /-- All listed original vertex links were checked. -/
  | links (all : ∀ vertex ∈ vertices, incidence.VertexLink vertex (orders vertex))
  /-- The original vertex and its rejected link result. -/
  | rejected (vertex : Fin vertexCount) (result : incidence.LinkPreparation vertex (orders vertex))
      (violation : ¬ result.Accepted)

/-- Check each displayed original vertex exactly once, retaining its failed result. -/
@[expose] def prepareLinks (incidence : OccurrenceIncidence gluing)
    (orders : VectorData (LinkOrder owner) vertexCount) :
    (vertices : List (Fin vertexCount)) → LinkList incidence orders vertices
  | [] => .links (fun _ impossible => by nomatch impossible)
  | vertex :: rest =>
    match incidence.prepareLink vertex (orders vertex) with
    | .link current =>
      match prepareLinks incidence orders rest with
      | .rejected failed result violation => .rejected failed result violation
      | .links tail => .links (fun next member => by
          cases member with
          | head => exact current
          | tail _ member => exact tail next member)
    | result@(.empty _) => .rejected vertex result (by subst result; exact id)
    | result@(.duplicate _) => .rejected vertex result (by subst result; exact id)
    | result@(.wrongVertex _ _) => .rejected vertex result (by subst result; exact id)
    | result@(.missing _ _) => .rejected vertex result (by subst result; exact id)
    | result@(.adjacency _ _) => .rejected vertex result (by subst result; exact id)
    | result@(.endpoints _) => .rejected vertex result (by subst result; exact id)

set_option genInjectivity false in
/-- Original checked occurrence data and the subdivisions derived from its actual face bank. -/
structure Surface (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount)
    (inputs : VectorData FaceData faceCount) where
  /-- The original checked gluing. -/
  incidence : OccurrenceIncidence gluing
  /-- Each submitted original link. -/
  links : ∀ vertex, incidence.VertexLink vertex (orders vertex)
  /-- The original face bank and original cell matching. -/
  matching : Matching incidence inputs
  /-- Cached local subdivisions of that original bank. -/
  locals : Refinement.Locals matching.bank

namespace Surface

/-- The ordinary refined manifold uses the retained original incidence and links. -/
theorem manifold (surface : Surface gluing orders inputs) :
    Manifold (targetGluing surface.incidence) (orderVector surface.incidence orders) :=
  Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.manifold surface.incidence orders surface.links

/-- Read the original face of a refined child in the original occurrence order. -/
@[expose] def parentFace (_surface : Surface gluing orders inputs) (index : Fin (childCount owner)) :
    Fin faceCount :=
  Purelib.Topology.Surface.Triangulation.OccurrenceRefinement.parentFace index

/-- The refined realization consumes the retained original bank and local subdivisions. -/
@[expose] def realization (surface : Surface gluing orders inputs) :=
  Refinement.realization surface.incidence orders surface.links surface.matching surface.locals

end Surface

set_option genInjectivity false in
/-- A complete original surface or the exact first failed original check. -/
inductive SurfacePreparation (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount)
    (inputs : VectorData FaceData faceCount) where
  /-- The checked original data and its refined realization inputs. -/
  | surface (value : Surface gluing orders inputs)
  /-- The original gluing checker failed. -/
  | incidence (result : OccurrencePreparation gluing) (violation : ¬ result.Accepted)
  /-- The submitted link for this original vertex failed. -/
  | link (incidence : OccurrenceIncidence gluing) (vertex : Fin vertexCount)
      (result : incidence.LinkPreparation vertex (orders vertex)) (violation : ¬ result.Accepted)
  /-- The original metric checker retained a failed face or mismatch. -/
  | metric (incidence : OccurrenceIncidence gluing)
      (links : ∀ vertex, incidence.VertexLink vertex (orders vertex))
      (result : Preparation incidence inputs) (violation : ¬ result.Accepted)

namespace SurfacePreparation

/-- The complete original occurrence surface was prepared successfully. -/
@[expose] def Accepted : SurfacePreparation gluing orders inputs → Prop
  | .surface _ => True
  | _ => False

/-- Recover the original checks and caches from a successful preparation. -/
@[expose] def value (result : SurfacePreparation gluing orders inputs) (accepted : result.Accepted) :
    Surface gluing orders inputs :=
  match result with
  | .surface value => value
  | .incidence _ _ => False.elim accepted
  | .link _ _ _ _ => False.elim accepted
  | .metric _ _ _ _ => False.elim accepted

end SurfacePreparation

/-- Check the original gluing, each submitted link, and the intrinsic face bank once. -/
@[expose] def prepareSurface (gluing : Gluing owner) (orders : VectorData (LinkOrder owner) vertexCount)
    (inputs : VectorData FaceData faceCount) : SurfacePreparation gluing orders inputs :=
  match prepareOccurrence gluing with
  | .incidence incidence =>
    let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
    match prepareLinks incidence orders vertices with
    | .rejected vertex result violation => .link incidence vertex result violation
    | .links all =>
      let links := fun vertex => all vertex
        (Purelib.Data.List.Permutation.ofFn_mem (fun vertex : Fin vertexCount => vertex) vertex)
      match prepare incidence inputs with
      | .matching matching => .surface ⟨incidence, links, matching, Refinement.locals matching.bank⟩
      | result@(.faces _ _) => .metric incidence links result (by subst result; exact id)
      | result@(.mismatch _ _ _) => .metric incidence links result (by subst result; exact id)
  | result@(.cornerInverse _ _) => .incidence result (by subst result; exact id)
  | result@(.slotInverse _ _) => .incidence result (by subst result; exact id)
  | result@(.endpoints _ _) => .incidence result (by subst result; exact id)

/-- Original incidence, links and admitted matching faces determine the prepared surface.

The returned surface retains the original face bank and subdivisions computed
from that bank. The conditions concern the individual original face checks and
the two original occurrences of every internal cell.
-/
theorem prepareSurface_of_conditions (incidence : OccurrenceIncidence gluing)
    (links : ∀ vertex, incidence.VertexLink vertex (orders vertex))
    (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted)
    (matched : ∀ index, MatchedEdge incidence (FaceBank.ofConditions owner inputs admitted) index) :
    prepareSurface gluing orders inputs =
      .surface ⟨incidence, links, ⟨FaceBank.ofConditions owner inputs admitted, matched⟩,
        Refinement.locals (FaceBank.ofConditions owner inputs admitted)⟩ := by
  unfold prepareSurface
  cases h : prepareOccurrence gluing with
  | cornerInverse index bad => exact False.elim (bad (incidence.cornerInverse index))
  | slotInverse index bad => exact False.elim (bad (incidence.slotInverse index))
  | endpoints index bad => exact False.elim (bad (incidence.endpoints index))
  | incidence checked =>
    have same : checked = incidence := Subsingleton.elim _ _
    subst checked
    cases hlinks : prepareLinks incidence orders (List.ofFn (fun vertex : Fin vertexCount => vertex)) with
    | rejected vertex result violation =>
      apply False.elim
      apply violation
      cases result with
      | link value => exact True.intro
      | empty bad => exact False.elim ((links vertex).nonempty bad)
      | duplicate bad => exact False.elim (bad (links vertex).unique)
      | wrongVertex index bad => exact False.elim (bad ((links vertex).atVertex index))
      | missing index bad => exact False.elim (bad ((links vertex).covered index))
      | adjacency index bad => exact False.elim (bad ((links vertex).adjacent index))
      | endpoints bad => exact False.elim (bad (links vertex).endpoints)
    | links all =>
      dsimp only
      rewrite [hlinks]
      dsimp only
      rewrite [prepare_of_conditions incidence admitted matched]
      rfl

/-- Original admitted incidence, links and matched faces make surface preparation succeed. -/
theorem prepareSurface_accepted (incidence : OccurrenceIncidence gluing)
    (links : ∀ vertex, incidence.VertexLink vertex (orders vertex))
    (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted)
    (matched : ∀ index, MatchedEdge incidence (FaceBank.ofConditions owner inputs admitted) index) :
    (prepareSurface gluing orders inputs).Accepted := by
  rewrite [prepareSurface_of_conditions incidence links admitted matched]
  exact True.intro

/-- The value read from the successful check is the surface on the supplied original data.

The equality includes the actual returned incidence, the original face bank,
and the local refinements computed from that bank.
-/
theorem prepareSurface_value (incidence : OccurrenceIncidence gluing)
    (links : ∀ vertex, incidence.VertexLink vertex (orders vertex))
    (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted)
    (matched : ∀ index, MatchedEdge incidence (FaceBank.ofConditions owner inputs admitted) index)
    (accepted : (prepareSurface gluing orders inputs).Accepted) :
    (prepareSurface gluing orders inputs).value accepted =
      ⟨incidence, links, ⟨FaceBank.ofConditions owner inputs admitted, matched⟩,
        Refinement.locals (FaceBank.ofConditions owner inputs admitted)⟩ := by
  generalize h : prepareSurface gluing orders inputs = result at accepted ⊢
  have same := (prepareSurface_of_conditions incidence links admitted matched).symm.trans h
  cases same
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Occurrence
