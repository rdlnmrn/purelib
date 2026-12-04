module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Topology.Surface.Triangulation.Occurrence
import Purelib.Data.Fin.Check
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Metric matching at original edge occurrences

The checked original occurrence tables select both slots of each internal
edge cell, without requiring distinct labels on a face. Matching reads the
quadrances retained by the original face bank.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence)
open Purelib.Data renaming Vector → VectorData

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {inputs : VectorData FaceData faceCount}

/-- The two actual occurrences of an original internal cell have equal cached quadrance. -/
@[expose] def MatchedEdge (incidence : OccurrenceIncidence gluing) (bank : FaceBank owner inputs)
    (index : Fin owner.internalEdges.length) : Prop :=
  Realization.edgeQuadrance bank (incidence.corner (.interior index false)) =
    Realization.edgeQuadrance bank (incidence.corner (.interior index true))

/-- Decide equality of the two retained original occurrence readings. -/
instance matchedEdgeDecidable (incidence : OccurrenceIncidence gluing) (bank : FaceBank owner inputs)
    (index : Fin owner.internalEdges.length) : Decidable (MatchedEdge incidence bank index) :=
  inferInstanceAs (Decidable (Realization.edgeQuadrance bank (incidence.corner (.interior index false)) =
    Realization.edgeQuadrance bank (incidence.corner (.interior index true))))

set_option genInjectivity false in
/-- A metric bank and all original internal-cell matching certificates. -/
structure Matching (incidence : OccurrenceIncidence gluing) (inputs : VectorData FaceData faceCount) where
  /-- The original retained face outcomes. -/
  bank : FaceBank owner inputs
  /-- Every original internal cell has equal cached occurrence quadrances. -/
  matched : ∀ index, MatchedEdge incidence bank index

constructive_injectivity Matching

set_option genInjectivity false in
/-- The original face preparation or the first unequal original internal-cell occurrence pair. -/
inductive Preparation (incidence : OccurrenceIncidence gluing) (inputs : VectorData FaceData faceCount) where
  /-- All original faces and internal cells have passed. -/
  | matching (value : Matching incidence inputs)
  /-- The original face-bank procedure retained an unsuccessful face. -/
  | faces (result : FaceBank.Preparation owner inputs) (violation : result.Rejected)
  /-- The original cell position has unequal quadrances in the retained bank. -/
  | mismatch (bank : FaceBank owner inputs) (index : Fin owner.internalEdges.length)
      (violation : ¬ MatchedEdge incidence bank index)

constructive_injectivity Preparation

namespace Preparation

/-- The original occurrence metric check succeeded. -/
@[expose] def Accepted {incidence : OccurrenceIncidence gluing} : Preparation incidence inputs → Prop
  | .matching _ => True
  | _ => False

/-- Extract the matching and its exact retained face bank from a successful check. -/
@[expose] def value {incidence : OccurrenceIncidence gluing} (result : Preparation incidence inputs)
    (accepted : result.Accepted) : Matching incidence inputs :=
  match result with
  | .matching value => value
  | .faces _ _ => False.elim accepted
  | .mismatch _ _ _ => False.elim accepted

end Preparation

/-- Prepare the original face outcomes once and check every original internal-cell pair. -/
@[expose] def prepare (incidence : OccurrenceIncidence gluing) (inputs : VectorData FaceData faceCount) :
    Preparation incidence inputs :=
  match FaceBank.prepare owner inputs with
  | .bank bank =>
      match Purelib.Data.Fin.Check.check (MatchedEdge incidence bank) with
      | .valid matched => .matching ⟨bank, matched⟩
      | .invalid index violation => .mismatch bank index violation
  | result@(.face _ _ _ _) => .faces result (by subst result; exact True.intro)

/-- Successful face preparations and matching readings determine the actual checked result. -/
theorem prepare_of_conditions (incidence : OccurrenceIncidence gluing)
    (admitted : ∀ index, (Face.prepare owner index (inputs index)).Accepted)
    (matched : ∀ index, MatchedEdge incidence (FaceBank.ofConditions owner inputs admitted) index) :
    prepare incidence inputs = .matching ⟨FaceBank.ofConditions owner inputs admitted, matched⟩ := by
  unfold prepare
  rewrite [FaceBank.prepare_of_conditions admitted]
  dsimp only
  split
  · rfl
  · rename_i index violation checking
    exact False.elim (violation (matched index))

end Purelib.Geometry.Surfaces.Triangulation.Occurrence
