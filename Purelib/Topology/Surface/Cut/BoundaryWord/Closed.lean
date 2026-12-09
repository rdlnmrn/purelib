module

public import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.ContractedWord
import Purelib.Data.List.Map

/-! # Complete paired words of closed cut boundaries -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open ProjectedEdgePairing (boundaryWord)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}

/-- The same complete edge pairing and its cyclic word, with no physical boundary sides. -/
abbrev ClosedCutWord (labels : Fin source → Fin target) (edges : List (OrientedEdge source)) :=
  (pairing : {value : ProjectedEdgePairing labels edges // value.boundary = []}) ×
    {word : CutBoundaryWord labels edges // word = boundaryWord pairing.val}

namespace ClosedCutWord

/-- Read the retained complete pairing. -/
abbrev pairing (retained : ClosedCutWord labels edges) := retained.1.val

/-- Read the same original cyclic word. -/
abbrev word (retained : ClosedCutWord labels edges) := retained.2.val

/-- Restore the closed cut's cyclic order using its existing complete side pairing. -/
def ofPairing (pairing : {value : ProjectedEdgePairing labels edges // value.boundary = []}) :
    ClosedCutWord labels edges :=
  ⟨pairing, ⟨boundaryWord pairing.val, rfl⟩⟩

/-- The original word belongs to the same saved pairing. -/
theorem word_eq (retained : ClosedCutWord labels edges) :
    retained.word = boundaryWord retained.pairing := retained.2.property

/-- The original closed cut has no one-sided generator slots. -/
theorem oneSided_false (retained : ClosedCutWord labels edges) :
    ∀ index, retained.word.alphabet.oneSided index = false := by
  have allPaired : ∀ index, (boundaryWord retained.pairing).alphabet.oneSided index = false := by
    intro index
    cases side : (boundaryWord retained.pairing).alphabet.oneSided index with
    | false => rfl
    | true =>
      have member := ContractedWord.CutAlphabet.ofLists_oneSided retained.pairing.boundary
        retained.pairing.pairs index side
      let edge := (boundaryWord retained.pairing).alphabet.generators index
      have impossible : edge ∈ ([] : List (OrientedEdge source)) :=
        (congrArg (fun physical => edge ∈ physical) retained.1.property).mp member
      exact (List.not_mem_nil impossible).elim
  exact (congrArg (fun word : CutBoundaryWord labels edges =>
    ∀ index, word.alphabet.oneSided index = false) retained.word_eq).mpr allPaired

/-- Exactly one letter is retained for each ordered cut side. -/
theorem letters_length (retained : ClosedCutWord labels edges) :
    retained.word.letters.length = edges.length := by
  have letters := (congrArg List.length retained.word.letters_eq).trans
    (Map.length_map CutWordEntry.letter retained.word.alphabet.entries)
  have sides := (Map.length_map CutWordEntry.edge retained.word.alphabet.entries).symm.trans
    (congrArg List.length retained.word.alphabet.edges_eq)
  exact letters.trans sides

end ClosedCutWord
end Purelib.Topology.Surface.Cut.BoundaryWord

end
