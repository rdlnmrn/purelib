module

public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed
public import Purelib.Topology.Surface.Word.PairedWord
import Purelib.Topology.Surface.Word.NormalForm
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Data.List.Filter
import Purelib.Topology.Surface.Word.SignedWord

/-! # Normal form of the same retained complete closed cut word -/

public section

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

open Purelib.Data.List
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Word.NormalForm (WordNormalForm)
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord (pairedLetters)
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord.IntegralPairing (wordSignature wordNormalForm)
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}

/-- Closed-cut normalization uses the whole ordered word, since every slot is paired. -/
theorem pairedLetters_eq (retained : ClosedCutWord labels edges) :
    pairedLetters retained.word = retained.word.letters := by
  let keep (letter : SignedGenerator retained.word.alphabet.count) := !retained.word.alphabet.oneSided letter.index
  have preserved (letters : List (SignedGenerator retained.word.alphabet.count)) :
      letters.filter keep = letters := by
    induction letters with
    | nil => rfl
    | cons head tail previous =>
      have accepted : keep head = true :=
        congrArg (fun side : Bool => !side) (retained.oneSided_false head.index)
      have same := Filter.filter_cons_of_pos (predicate := keep) (head := head) (tail := tail) accepted
      exact same.trans (congrArg (List.cons head) previous)
  exact preserved retained.word.letters

/-- The original integral pairing and its native normal form on the same saved word. -/
abbrev Normalization (retained : ClosedCutWord labels edges) :=
  (integral : IntegralPairing.CutBoundaryWord retained.word) ×
    WordNormalForm (pairedLetters retained.word) (wordSignature integral)

/-- Normalize the stored paired word using its original integral pairing once. -/
def normalize (retained : ClosedCutWord labels edges) : retained.Normalization :=
  let integral := IntegralPairing.CutBoundaryWord.build retained.word
  ⟨integral, wordNormalForm integral⟩

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

end
