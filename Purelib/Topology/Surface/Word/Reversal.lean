module
import Purelib.Data.List.Membership

public import Purelib.Topology.Surface.Word.Vertices
public import Purelib.Topology.Surface.Word.Selection
public import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Data.List.Nodup
import Purelib.Data.List.Permutation
import Purelib.Topology.Surface.Word.VertexRotation

/-!
# Reversal of original finite signed paths

Reversal keeps every original bounded generator and reverses its traversal.
The same original vertex-edge bank supplies the reversed endpoint path.
-/

public section

namespace Purelib.Topology.Surface.Word.SignedWord

open Purelib.Data.List

/-- Reverse the traversal of the same original bounded generator occurrence. -/
@[expose] def SignedGenerator.inverse {count : Nat} (letter : SignedGenerator count) : SignedGenerator count :=
  ⟨letter.index, !letter.reversed⟩

/-- Reversing one original occurrence twice retains both its original index and traversal. -/
theorem SignedGenerator.inverse_inverse {count : Nat} (letter : SignedGenerator count) :
    letter.inverse.inverse = letter := by
  cases letter with
  | mk index reversed => cases reversed <;> rfl

/-- Reverse the exact original occurrence order and the traversal of each retained signed generator. -/
@[expose] def reverse {count : Nat} (word : List (SignedGenerator count)) : List (SignedGenerator count) :=
  (List.reverse word).map SignedGenerator.inverse

/-- Reversing an original head places its opposite occurrence after the same reversed original tail. -/
theorem reverse_cons {count : Nat} (letter : SignedGenerator count) (word : List (SignedGenerator count)) :
    reverse (letter :: word) = reverse word ++ [letter.inverse] :=
  (congrArg (List.map SignedGenerator.inverse) (Reverse.reverse_cons letter word)).trans
    (Map.map_append SignedGenerator.inverse (List.reverse word) [letter])

/-- Reversing concatenated original words keeps both original blocks in their opposite order. -/
theorem reverse_append {count : Nat} (left right : List (SignedGenerator count)) :
    reverse (left ++ right) = reverse right ++ reverse left :=
  (congrArg (List.map SignedGenerator.inverse) (Reverse.reverse_append left right)).trans
    (Map.map_append SignedGenerator.inverse (List.reverse right) (List.reverse left))

/-- Reversing an original signed word twice retains its exact original occurrence sequence. -/
theorem reverse_reverse {count : Nat} (word : List (SignedGenerator count)) : reverse (reverse word) = word := by
  induction word with
  | nil => rfl
  | cons letter word retained =>
      rewrite [reverse_cons, reverse_append, retained]
      change letter.inverse.inverse :: word = letter :: word
      exact congrArg (fun head => head :: word) letter.inverse_inverse

/-- A reversed signed occurrence is present precisely when its opposite original occurrence was present. -/
theorem mem_reverse {count : Nat} (letter : SignedGenerator count) (word : List (SignedGenerator count)) :
    letter ∈ reverse word ↔ letter.inverse ∈ word := by
  constructor
  · intro member
    obtain ⟨original, originalMember, same⟩ := Map.mem_map.mp member
    have aligned := (congrArg SignedGenerator.inverse same).symm.trans original.inverse_inverse
    exact aligned ▸ (Reverse.mem_reverse word).mp originalMember
  · intro member
    exact Map.mem_map.mpr ⟨letter.inverse, (Reverse.mem_reverse word).mpr member, letter.inverse_inverse⟩

/-- Reversing a duplicate-free original signed boundary preserves every occurrence exactly once. -/
theorem reverse_nodup {count : Nat} {word : List (SignedGenerator count)} (unique : word.Nodup) :
    (reverse word).Nodup :=
  Nodup.nodup_map_of_injective (fun first last same =>
    first.inverse_inverse.symm.trans ((congrArg SignedGenerator.inverse same).trans last.inverse_inverse))
      (Nodup.reverse unique)

end Purelib.Topology.Surface.Word.SignedWord

namespace Purelib.Topology.Surface.Word.Vertices

open Purelib.Topology.Chain
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing.PolygonSewing
open Purelib.Topology.Surface.Word.SignedWord (SignedGenerator)

/-- The opposite signed occurrence reads the reverse of its same original retained generator edge. -/
theorem SignedGenerator.vertexEdge_inverse {count size : Nat} (edges : Fin count → Stokes.OrientedEdge size)
    (letter : SignedWord.SignedGenerator count) :
    vertexEdge edges letter.inverse = (vertexEdge edges letter).reverse := by
  cases letter with
  | mk index reversed => cases reversed <;> rfl

/-- A nonempty original signed path starts at the actual first retained generator endpoint. -/
theorem WordVertexPath.head_start {count size : Nat} {edges : Fin count → Stokes.OrientedEdge size}
    {letter : SignedGenerator count} {tail : List (SignedGenerator count)} {first last : Fin size}
    (path : Path edges (letter :: tail) first last) :
    first = (Vertices.SignedGenerator.vertexEdge edges letter).start := by
  cases path
  rfl

/-- Remove a nonempty original path's first occurrence at its actual retained endpoint. -/
theorem WordVertexPath.tail {count size : Nat} {edges : Fin count → Stokes.OrientedEdge size}
    {letter : SignedGenerator count} {tail : List (SignedGenerator count)} {first last : Fin size}
    (path : Path edges (letter :: tail) first last) :
    Path edges tail (Vertices.SignedGenerator.vertexEdge edges letter).finish last := by
  cases path with
  | cons retained => exact retained

/-- A singleton original signed path finishes at the same retained generator's actual endpoint. -/
theorem WordVertexPath.single_finish {count size : Nat} {edges : Fin count → Stokes.OrientedEdge size}
    {letter : SignedGenerator count} {first last : Fin size} (path : Path edges [letter] first last) :
    last = (Vertices.SignedGenerator.vertexEdge edges letter).finish := (WordVertexPath.endpoint_eq path).symm

/-- The original reversed signed word follows the same original edges from the final endpoint back to the first. -/
theorem WordVertexPath.reverse {count size : Nat} {edges : Fin count → Stokes.OrientedEdge size}
    {word : List (SignedGenerator count)} {first last : Fin size} (path : Path edges word first last) :
    Path edges (SignedWord.reverse word) last first := by
  induction path with
  | nil vertex => exact .nil vertex
  | @cons letter tail last path retained =>
      have single := WordVertexPath.single edges letter.inverse
      rewrite [SignedGenerator.vertexEdge_inverse] at single
      have joined := PathBoundary.PathEndpoints.append retained single
      exact WordVertexPath.castWord (SignedWord.reverse_cons letter tail).symm joined

end Purelib.Topology.Surface.Word.Vertices

namespace Purelib.Topology.Surface.Word.Selection.SignedGenerator.Occurrence

open Purelib.Topology.Surface.Word
open Purelib.Data.List
open Purelib.Topology.Polygon

/-- Reverse an actual selected occurrence, retaining its reversed original suffix and prefix. -/
@[expose] def reverse {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word) :
    Occurrence needle.inverse (SignedWord.reverse word) where
  before := SignedWord.reverse located.after
  after := SignedWord.reverse located.before
  equation := by
    calc
      SignedWord.reverse word = SignedWord.reverse (located.before ++ needle :: located.after) :=
        congrArg SignedWord.reverse located.equation
      _ = (SignedWord.reverse located.after ++ [needle.inverse]) ++ SignedWord.reverse located.before := by
        rewrite [SignedWord.reverse_append, SignedWord.reverse_cons]
        rfl
      _ = _ := List.append_assoc _ _ _

/-- Rotate an actual selected occurrence to the end, retaining its original suffix before its original prefix. -/
@[expose] def rotationLast {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word) :
    WordRotation word ((located.after ++ located.before) ++ [needle]) where
  first := located.before ++ [needle]
  last := located.after
  source_eq := located.equation.trans (List.append_assoc located.before [needle] located.after).symm
  target_eq := List.append_assoc _ _ _

/-- Removing the selected original occurrence retains exactly the other original signed letters. -/
theorem rest_mem {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (unique : word.Nodup) (letter : SignedWord.SignedGenerator count) :
    letter ∈ located.after ++ located.before ↔ letter ∈ word ∧ letter ≠ needle := by
  have perm := Permutation.append_swap located.before (needle :: located.after) []
  rewrite [List.append_nil, List.append_nil] at perm
  have originalUnique : (located.before ++ needle :: located.after).Nodup := located.equation ▸ unique
  have rotatedUnique : (needle :: (located.after ++ located.before)).Nodup :=
    Permutation.nodup perm originalUnique
  have correspondence := VertexRotation.WordRotation.mem_iff located.rotation letter
  constructor
  · intro member
    exact ⟨correspondence.mp (List.Mem.tail needle member), fun same =>
      (List.pairwise_cons.mp rotatedUnique).1 letter member same.symm⟩
  · intro member
    rcases Membership.mem_cons.mp (correspondence.mpr member.1) with same | retained
    · exact False.elim (member.2 same)
    · exact retained

/-- The retained cyclic complement of a selected original boundary occurrence has no duplicate signed letters. -/
theorem rest_nodup {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (unique : word.Nodup) : (located.after ++ located.before).Nodup := by
  have perm := Permutation.append_swap located.before (needle :: located.after) []
  rewrite [List.append_nil, List.append_nil] at perm
  have originalUnique : (located.before ++ needle :: located.after).Nodup := located.equation ▸ unique
  exact (List.pairwise_cons.mp (Permutation.nodup perm originalUnique)).2

/-- Every occurrence in a selected original prefix remains in its unchanged original word. -/
theorem before_mem {count : Nat} {needle letter : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (member : letter ∈ located.before) : letter ∈ word :=
  located.equation.symm ▸ Membership.mem_append.mpr (.inl member)

/-- Every occurrence in a selected original suffix remains in its unchanged original word. -/
theorem after_mem {count : Nat} {needle letter : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (member : letter ∈ located.after) : letter ∈ word :=
  located.equation.symm ▸ Membership.mem_append.mpr (.inr (List.Mem.tail needle member))

/-- Deleting the selected occurrence retains exactly the other letters, in the original unrotated context. -/
theorem deleted_mem {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (unique : word.Nodup) (letter : SignedWord.SignedGenerator count) :
    letter ∈ located.before ++ located.after ↔ letter ∈ word ∧ letter ≠ needle := by
  have swapped : letter ∈ located.before ++ located.after ↔ letter ∈ located.after ++ located.before := by
    constructor
    · intro member
      exact Membership.mem_append.mpr ((Membership.mem_append.mp member).symm)
    · intro member
      exact Membership.mem_append.mpr ((Membership.mem_append.mp member).symm)
  exact swapped.trans (located.rest_mem unique letter)

/-- Replacing the selected occurrence reads either its retained original context or the actual replacement block. -/
theorem replace_mem {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (replacement : List (SignedWord.SignedGenerator count)) (letter : SignedWord.SignedGenerator count) :
    letter ∈ located.before ++ (replacement ++ located.after) ↔
      letter ∈ located.before ++ located.after ∨ letter ∈ replacement := by
  constructor
  · intro member
    rcases Membership.mem_append.mp member with before | remaining
    · exact .inl (Membership.mem_append.mpr (.inl before))
    · rcases Membership.mem_append.mp remaining with inside | after
      · exact .inr inside
      · exact .inl (Membership.mem_append.mpr (.inr after))
  · intro member
    rcases member with context | inside
    · rcases Membership.mem_append.mp context with before | after
      · exact Membership.mem_append.mpr (.inl before)
      · exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr after)))
    · exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl inside)))

/-- Replacing one original occurrence by a disjoint duplicate-free block preserves exact occurrence uniqueness. -/
theorem replace_nodup {count : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    (unique : word.Nodup) {replacement : List (SignedWord.SignedGenerator count)}
    (replacementUnique : replacement.Nodup) (fresh : ∀ letter ∈ replacement, letter ∉ word) :
    (located.before ++ (replacement ++ located.after)).Nodup := by
  have originalUnique : (located.before ++ needle :: located.after).Nodup := located.equation ▸ unique
  have parts := Permutation.nodup_append_parts originalUnique
  have afterUnique := (List.pairwise_cons.mp parts.2.1).2
  have second := Nodup.nodup_append replacementUnique afterUnique (fun first member last lastMember same =>
    fresh first member (same ▸ located.after_mem lastMember))
  apply Nodup.nodup_append parts.1 second
  intro first firstMember last lastMember same
  rcases Membership.mem_append.mp lastMember with inside | after
  · exact fresh last inside (same ▸ located.before_mem firstMember)
  · exact parts.2.2 first firstMember last (List.Mem.tail needle after) same

/-- The original selected boundary split retains its actual entering and exiting endpoint paths. -/
theorem paths {count size : Nat} {needle : SignedWord.SignedGenerator count}
    {word : List (SignedWord.SignedGenerator count)} (located : Occurrence needle word)
    {edges : Fin count → Stokes.OrientedEdge size} {first last : Fin size}
    (path : Vertices.WordVertexPath.Path edges word first last) :
    Vertices.WordVertexPath.Path edges located.before first (Vertices.SignedGenerator.vertexEdge edges needle).start ∧
      Vertices.WordVertexPath.Path edges located.after
        (Vertices.SignedGenerator.vertexEdge edges needle).finish last := by
  have parts := Vertices.WordVertexPath.split located.before (needle :: located.after)
    (Vertices.WordVertexPath.castWord located.equation path)
  exact ⟨parts.1.castFinish (Vertices.WordVertexPath.head_start parts.2), Vertices.WordVertexPath.tail parts.2⟩

end Purelib.Topology.Surface.Word.Selection.SignedGenerator.Occurrence

namespace Purelib.Topology.Surface.Word.Selection.WordBlock

open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.Vertices
open Purelib.Data.List

variable {count : Nat} {block word : List (SignedWord.SignedGenerator count)}

/-- Rotate to the actual retained block, keeping the same original suffix followed by its original prefix. -/
@[expose] def rotation (located : WordBlock block word) :
    WordRotation word (block ++ (located.after ++ located.before)) :=
  ⟨located.before, block ++ located.after, located.equation, (List.append_assoc _ _ _).symm⟩

/-- Every retained block occurrence belongs to the same original word. -/
theorem member (located : WordBlock block word) {letter : SignedWord.SignedGenerator count}
    (inside : letter ∈ block) : letter ∈ word :=
  located.equation.symm ▸ Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl inside)))

/-- The retained context excludes precisely the removed block when original occurrences are unique. -/
theorem deleted_mem (located : WordBlock block word) (unique : word.Nodup)
    (letter : SignedWord.SignedGenerator count) :
    letter ∈ located.before ++ located.after ↔ letter ∈ word ∧ letter ∉ block := by
  have parts := Permutation.nodup_append_parts (located.equation ▸ unique)
  have tailParts := Permutation.nodup_append_parts parts.2.1
  constructor
  · intro context
    rcases Membership.mem_append.mp context with before | after
    · exact ⟨located.equation.symm ▸ Membership.mem_append.mpr (.inl before), fun inside =>
        parts.2.2 letter before letter (Membership.mem_append.mpr (.inl inside)) rfl⟩
    · exact ⟨located.equation.symm ▸ Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr after))),
        fun inside => tailParts.2.2 letter inside letter after rfl⟩
  · intro retained
    have original := located.equation ▸ retained.1
    rcases Membership.mem_append.mp original with before | tail
    · exact Membership.mem_append.mpr (.inl before)
    · rcases Membership.mem_append.mp tail with inside | after
      · exact False.elim (retained.2 inside)
      · exact Membership.mem_append.mpr (.inr after)

/-- Splicing a replacement block retains exactly its original context and the supplied replacement occurrences. -/
theorem replace_mem (located : WordBlock block word) (replacement : List (SignedWord.SignedGenerator count))
    (letter : SignedWord.SignedGenerator count) :
    letter ∈ located.before ++ (replacement ++ located.after) ↔
      letter ∈ located.before ++ located.after ∨ letter ∈ replacement := by
  constructor
  · intro member
    rcases Membership.mem_append.mp member with before | tail
    · exact .inl (Membership.mem_append.mpr (.inl before))
    · rcases Membership.mem_append.mp tail with inside | after
      · exact .inr inside
      · exact .inl (Membership.mem_append.mpr (.inr after))
  · intro member
    rcases member with context | inside
    · rcases Membership.mem_append.mp context with before | after
      · exact Membership.mem_append.mpr (.inl before)
      · exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr after)))
    · exact Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inl inside)))

/-- A disjoint duplicate-free replacement preserves each original retained occurrence exactly once. -/
theorem replace_nodup (located : WordBlock block word) (unique : word.Nodup)
    {replacement : List (SignedWord.SignedGenerator count)} (replacementUnique : replacement.Nodup)
    (fresh : ∀ letter ∈ replacement, letter ∉ word) :
    (located.before ++ (replacement ++ located.after)).Nodup := by
  have parts := Permutation.nodup_append_parts (located.equation ▸ unique)
  have tailParts := Permutation.nodup_append_parts parts.2.1
  apply Nodup.nodup_append parts.1 (Nodup.nodup_append replacementUnique tailParts.2.1 ?_)
  · intro first before last tail same
    rcases Membership.mem_append.mp tail with added | after
    · exact fresh last added (same ▸ (located.equation.symm ▸ Membership.mem_append.mpr (.inl before)))
    · exact parts.2.2 first before last (Membership.mem_append.mpr (.inr after)) same
  · intro first added last after same
    exact fresh first added (same ▸ (located.equation.symm ▸
      Membership.mem_append.mpr (.inr (Membership.mem_append.mpr (.inr after)))))

/-- An original retained contiguous block is duplicate-free when its original word is duplicate-free. -/
theorem nodup (located : WordBlock block word) (unique : word.Nodup) : block.Nodup :=
  (Permutation.nodup_append_parts (Permutation.nodup_append_parts (located.equation ▸ unique)).2.1).1

end Purelib.Topology.Surface.Word.Selection.WordBlock
