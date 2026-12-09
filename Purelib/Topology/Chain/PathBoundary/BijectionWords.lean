module

public import Purelib.Data.Fin.Bijection.Path
public import Purelib.Data.Fin.Bijection.Decomposition.Complete
public import Purelib.Data.Vector.Basic
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Family.Sums
import Purelib.Data.Fin.Bijection.Iteration
import Purelib.Data.List.Permutation.Blocks
import Purelib.Data.List.Permutation
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.Reverse

/-! A retained prefix table propagates the original finite labels along
an ordered word. Complete finite block permutations retain every source
occurrence and sheet when its words are grouped by actual return orbits. -/

public section

namespace Purelib.Data.Fin.Bijection

open Purelib.Data
open Purelib.Data.List

universe u v w z

variable {count sourceCount : Nat} {Item : Type u}

/-- Reversing both the retained word order and every step gives its original inverse action. -/
theorem along_reverse (step : Item → Bijection count count) (items : List Item) (label : Fin count) :
    (along (fun item => (step item).reverse) items.reverse).forward label =
      (along step items).backward label := by
  induction items generalizing label with
  | nil => rfl
  | cons head tail previous =>
      rewrite [Reverse.reverse_cons, along_append]
      exact congrArg (step head).backward (previous label)

/-- The actual strict-prefix action table on one retained ordered word.

The structural vector is numerical data. Its readback keeps each original
bounded occurrence and the original initial bijection, without equality
of functions or a replacement finite carrier.
-/
@[expose] def Prefixes (step : Item → Bijection count count) (initial : Bijection count count)
    (items : List Item) : Type :=
  {values : Data.Vector (Bijection count count) items.length // ∀ index label,
    (values index).forward label = (along step (items.take index.val)).forward (initial.forward label)}

/-- Store the original accumulator before composing each retained next step. -/
private def prefixValues (step : Item → Bijection count count) (initial : Bijection count count) :
    (items : List Item) → Data.Vector (Bijection count count) items.length
  | [] => .nil
  | head :: tail => .cons initial (prefixValues step ((step head).comp initial) tail)

/-- The stored accumulator is the same original strict-prefix action at every occurrence. -/
private theorem prefixValues_forward (step : Item → Bijection count count) (initial : Bijection count count)
    (items : List Item) (index : Fin items.length) (label : Fin count) :
    (prefixValues step initial items index).forward label =
      (along step (items.take index.val)).forward (initial.forward label) := by
  induction items generalizing initial with
  | nil => exact Fin.elim0 index
  | cons head tail previous =>
      rcases index with ⟨index, bound⟩
      cases index with
      | zero => rfl
      | succ index => exact previous ((step head).comp initial) ⟨index, Nat.lt_of_succ_lt_succ bound⟩

/-- Materialize the same ordered strict-prefix action table once. -/
def prefixes (step : Item → Bijection count count) (initial : Bijection count count) (items : List Item) :
    Prefixes step initial items :=
  let values := prefixValues step initial items
  ⟨values, prefixValues_forward step initial items⟩

namespace Prefixes

variable {step : Item → Bijection count count} {initial : Bijection count count} {items : List Item}

/-- Read the same actual stored prefix vector without folding the steps again. -/
@[expose] def values (table : Prefixes step initial items) : Data.Vector (Bijection count count) items.length :=
  table.val

/-- Each stored incoming label is the actual original strict-prefix action. -/
theorem forward (table : Prefixes step initial items) (index : Fin items.length) (label : Fin count) :
    (table.values index).forward label =
      (along step (items.take index.val)).forward (initial.forward label) := table.property index label

end Prefixes

/-- Reading all original consecutive occurrences equals reading the same ordered equal-width blocks.

The supplied source-index operation retains its actual finite carrier.
Only its scalar row-major coordinate is used. The original family decoder
enumerates every occurrence once, including empty rows and empty widths.
-/
private theorem rectangular_blocks {Value : Type v} (width rows sources : Nat) (size : sources = width * rows)
    (sourceIndex : Fin rows → Fin width → Fin sources)
    (sourceIndex_val : ∀ row child, (sourceIndex row child).val = width * row.val + child.val)
    (read : Fin sources → Value) :
    List.ofFn read = (List.ofFn fun row => List.ofFn fun child => read (sourceIndex row child)).flatten := by
  let sizes := fun _ : Nat => width
  have extent : Fin.Family.total rows sizes = sources :=
    ((Fin.Family.total_const rows width).trans (Nat.mul_comm rows width)).trans size.symm
  have decoded (index : Fin (Fin.Family.total rows sizes)) :
      sourceIndex (Fin.Family.decode rows sizes index).1 (Fin.Family.decode rows sizes index).2 =
        Fin.cast extent index := by
    apply Fin.ext
    exact (sourceIndex_val _ _).trans
      ((Fin.Family.encode_const width rows _ _).symm.trans
        (congrArg Fin.val (Fin.Family.encode_decode rows sizes index)))
  have same : List.ofFn (fun index : Fin (Fin.Family.total rows sizes) =>
      read (sourceIndex (Fin.Family.decode rows sizes index).1 (Fin.Family.decode rows sizes index).2)) =
      List.ofFn read := by
    apply OfFn.Basic.ofFn_congr_size extent
    intro first last equal
    exact congrArg read ((decoded first).trans (Fin.ext equal))
  exact same.symm.trans (Fin.Family.ofFn_decode rows sizes (fun row child => read (sourceIndex row child)))

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Prefix-labelled retained blocks follow the same original corner joins and complete action. -/
private theorem blocks_endpoints {Corner : Type v} {Point : Type w} {Vertex : Type z} {Edge : Type}
    (point : Corner → Point) (read : Corner → Fin count → Vertex)
    (firstCorner lastCorner : Item → Corner) (step : Item → Bijection count count)
    (block : Item → Fin count → List Edge) (edgeStart edgeFinish : Edge → Vertex)
    (same : ∀ first last, point first = point last → ∀ sheet, read first sheet = read last sheet)
    (paths : ∀ item sheet, PathEndpoints edgeStart edgeFinish (block item sheet)
      (read (firstCorner item) sheet) (read (lastCorner item) ((step item).forward sheet))) :
    ∀ (items : List Item) (first last : Corner),
      PathEndpoints (fun item => point (firstCorner item)) (fun item => point (lastCorner item))
        items (point first) (point last) → ∀ sheet,
      PathEndpoints edgeStart edgeFinish
        (List.ofFn fun index : Fin items.length =>
          block (items[index.val]'index.isLt) ((along step (items.take index.val)).forward sheet)).flatten
        (read first sheet) (read last ((along step items).forward sheet)) := by
  intro items
  induction items with
  | nil =>
      intro first last path sheet
      exact (PathEndpoints.nil (read first sheet)).castFinish (same first last path.nil_eq sheet)
  | cons head tail previous =>
      intro first last path sheet
      have after := previous (lastCorner head) last path.cons_tail ((step head).forward sheet)
      have joined := (paths head sheet).append after
      have start := same (firstCorner head) first path.cons_start.symm sheet
      have shape :
          (List.ofFn fun index : Fin (head :: tail).length =>
            block ((head :: tail)[index.val]'index.isLt)
              ((along step ((head :: tail).take index.val)).forward sheet)).flatten =
          block head sheet ++
            (List.ofFn fun index : Fin tail.length =>
              block (tail[index.val]'index.isLt)
                ((along step (tail.take index.val)).forward ((step head).forward sheet))).flatten := by
        rewrite [OfFn.Basic.ofFn_succ, List.flatten_cons]
        rfl
      exact Eq.mpr (congrArg (fun word => PathEndpoints edgeStart edgeFinish word
        (read first sheet) (read last ((along step (head :: tail)).forward sheet))) shape)
          (joined.castStart start)

/-- A nonempty original indexed path starts at its actual first indexed edge. -/
private theorem indexed_start {Vertex : Type v} {Edge : Type w} (edgeStart edgeFinish : Edge → Vertex) :
    ∀ {rows : Nat} (positive : 0 < rows) (edgeAt : Fin rows → Edge) {first last : Vertex},
      PathEndpoints edgeStart edgeFinish (List.ofFn edgeAt) first last →
        first = edgeStart (edgeAt ⟨0, positive⟩)
  | 0, positive, _, _, _, _ => (Nat.lt_irrefl 0 positive).elim
  | rows + 1, _, edgeAt, first, last, path => by
      have shape := OfFn.Basic.ofFn_succ (function := edgeAt)
      exact (Eq.mp (congrArg (fun word => PathEndpoints edgeStart edgeFinish word first last) shape) path).cons_start

/-- A closed original indexed corner word lifts to a path from its actual first corner to its returned sheet.

The retained block at each original row is read at the action of its
strict prefix. Equal original corner coordinates identify the same output
vertex at one fixed sheet. The complete return action remains explicit.
-/
theorem indexed_blocks_endpoints {rows : Nat} {Corner : Type v} {Point : Type w} {Vertex : Type z}
    {Edge : Type} (positive : 0 < rows)
    (point : Corner → Point) (read : Corner → Fin count → Vertex)
    (firstCorner lastCorner : Fin rows → Corner) (step : Fin rows → Bijection count count)
    (block : Fin rows → Fin count → List Edge) (edgeStart edgeFinish : Edge → Vertex)
    (same : ∀ first last, point first = point last → ∀ sheet, read first sheet = read last sheet)
    (paths : ∀ row sheet, PathEndpoints edgeStart edgeFinish (block row sheet)
      (read (firstCorner row) sheet) (read (lastCorner row) ((step row).forward sheet)))
    (base : Point)
    (path : PathEndpoints (fun row => point (firstCorner row)) (fun row => point (lastCorner row))
      (List.ofFn fun row : Fin rows => row) base base) (sheet : Fin count) :
    PathEndpoints edgeStart edgeFinish
      (List.ofFn fun row : Fin rows => block row
        ((along step ((List.ofFn fun index : Fin rows => index).take row.val)).forward sheet)).flatten
      (read (firstCorner ⟨0, positive⟩) sheet)
      (read (firstCorner ⟨0, positive⟩)
        ((along step (List.ofFn fun row : Fin rows => row)).forward sheet)) := by
  let indices := List.ofFn fun row : Fin rows => row
  have first : base = point (firstCorner ⟨0, positive⟩) :=
    indexed_start (fun row => point (firstCorner row)) (fun row => point (lastCorner row))
      positive (fun row : Fin rows => row) path
  have actual := blocks_endpoints point read firstCorner lastCorner step block edgeStart edgeFinish
    same paths indices (firstCorner ⟨0, positive⟩) (firstCorner ⟨0, positive⟩)
      ((path.castStart first).castFinish first) sheet
  have table :
      (List.ofFn fun index : Fin indices.length => block (indices[index.val]'index.isLt)
        ((along step (indices.take index.val)).forward sheet)).flatten =
      (List.ofFn fun row : Fin rows => block row
        ((along step (indices.take row.val)).forward sheet)).flatten := by
    apply congrArg List.flatten
    apply OfFn.Basic.ofFn_congr_size OfFn.Basic.length_ofFn
    intro index row equal
    have entry := OfFn.Basic.getElem_ofFn (fun row : Fin rows => row) row
      (row.isLt.trans_eq OfFn.Basic.length_ofFn.symm)
    have indexRead : indices[index.val]'index.isLt = row :=
      (getElem_congr (Eq.refl indices) equal index.isLt).trans entry
    exact congrArg₂ block indexRead
      (congrArg (fun position => (along step (indices.take position)).forward sheet) equal)
  exact Eq.mp (congrArg (fun word => PathEndpoints edgeStart edgeFinish word
    (read (firstCorner ⟨0, positive⟩) sheet)
    (read (firstCorner ⟨0, positive⟩) ((along step indices).forward sheet))) table) actual

/-- The displayed number of original return steps concatenates the same supplied sheet words. -/
private theorem iterate_endpoints {Vertex : Type v} {Edge : Type w}
    (matching : Bijection count count) (read : Fin count → Vertex) (word : Fin count → List Edge)
    (edgeStart edgeFinish : Edge → Vertex)
    (paths : ∀ sheet, PathEndpoints edgeStart edgeFinish (word sheet) (read sheet)
      (read (matching.forward sheet))) : ∀ steps sheet,
    PathEndpoints edgeStart edgeFinish
      ((List.ofFn fun index : Fin steps => iterateForward matching index.val sheet).flatMap word)
      (read sheet) (read (iterateForward matching steps sheet)) := by
  intro steps
  induction steps with
  | zero => intro sheet; exact .nil _
  | succ steps previous =>
      intro sheet
      have after := previous (matching.forward sheet)
      have joined := (paths sheet).append after
      have tail : List.ofFn (fun index : Fin steps => iterateForward matching index.succ.val sheet) =
          List.ofFn (fun index : Fin steps => iterateForward matching index.val (matching.forward sheet)) :=
        OfFn.Basic.ofFn_congr fun index =>
          (Iteration.iterateForward_commutes_forward matching index.val sheet).symm
      have shape :
          (List.ofFn fun index : Fin (steps + 1) => iterateForward matching index.val sheet).flatMap word =
          word sheet ++
            (List.ofFn fun index : Fin steps =>
              iterateForward matching index.val (matching.forward sheet)).flatMap word :=
        (congrArg (fun labels => labels.flatMap word) OfFn.Basic.ofFn_succ).trans
          (congrArg (fun labels => word sheet ++ labels.flatMap word) tail)
      have finish := congrArg read (Iteration.iterateForward_commutes_forward matching steps sheet)
      exact Eq.mpr (congrArg (fun edges => PathEndpoints edgeStart edgeFinish edges (read sheet)
        (read (iterateForward matching (steps + 1) sheet))) shape) (joined.castFinish finish)

/-- Every actual retained return component concatenates its supplied sheet paths into one closed path.

The original ordered orbit labels and original positive return equality
are used directly. No single-cycle property, cardinality identification
or replacement enumeration is assumed, even for a one-label component.
-/
theorem orbit_endpoints {Vertex : Type v} {Edge : Type w}
    (matching : Bijection count count) (read : Fin count → Vertex) (word : Fin count → List Edge)
    (edgeStart edgeFinish : Edge → Vertex)
    (paths : ∀ sheet, PathEndpoints edgeStart edgeFinish (word sheet) (read sheet)
      (read (matching.forward sheet))) {base : Fin count} (orbit : matching.Orbit base) :
    PathEndpoints edgeStart edgeFinish (orbit.labels.flatMap word) (read base) (read base) := by
  have actual := (iterate_endpoints matching read word edgeStart edgeFinish paths orbit.labels.length base).castFinish
    (congrArg read orbit.returns)
  exact Eq.mpr (congrArg (fun labels => PathEndpoints edgeStart edgeFinish (labels.flatMap word)
    (read base) (read base)) orbit.labels_eq) actual

/-- The forward enumeration of one retained finite bijection permutes to its original complete label spine. -/
theorem forward_permutation (matching : Bijection count count) :
    List.Perm (List.ofFn matching.forward) (List.ofFn fun label : Fin count => label) := by
  apply Permutation.of_nodup_mem_iff
    (OfFn.Nodup.nodup_ofFn_of_injective matching.forward_injective)
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
  intro label
  constructor
  · intro _member
    exact OfFn.Basic.mem_ofFn.mpr ⟨label, rfl⟩
  · intro _member
    exact OfFn.Basic.mem_ofFn.mpr ⟨matching.backward label, matching.forward_backward label⟩

/-- Read one ordered word using only its supplied original payload reader and retained incoming bijections. -/
@[expose] def word {Value : Type} (read : Fin sourceCount → Fin count → Value)
    (incoming : Data.Vector (Bijection count count) sourceCount) (sheet : Fin count) : List Value :=
  List.ofFn fun source => read source ((incoming source).forward sheet)

/-- A same retained incoming-label word splits into its original equal-width source blocks.

The original source-index operation is retained with its scalar row-major
readback. Each block reads the same supplied incoming bijections and
payloads; no prefix table, label or word value is recomputed.
-/
theorem word_blocks {Value : Type} (width rows sources : Nat) (size : sources = width * rows)
    (sourceIndex : Fin rows → Fin width → Fin sources)
    (sourceIndex_val : ∀ row child, (sourceIndex row child).val = width * row.val + child.val)
    (read : Fin sources → Fin count → Value)
    (incoming : Data.Vector (Bijection count count) sources) (sheet : Fin count) :
    word read incoming sheet =
      (List.ofFn fun row => List.ofFn fun child =>
        read (sourceIndex row child) ((incoming (sourceIndex row child)).forward sheet)).flatten :=
  rectangular_blocks width rows sources size sourceIndex sourceIndex_val
    (fun source => read source ((incoming source).forward sheet))

/-- The original finite row enumeration equals its flat-map over the same bounded index spine. -/
private theorem flatten_ofFn {Value : Type} (rows : Fin sourceCount → List Value) :
    (List.ofFn rows).flatten = (List.ofFn fun source : Fin sourceCount => source).flatMap rows := by
  have mapped : (List.ofFn fun source : Fin sourceCount => source).map rows = List.ofFn rows :=
    OfFn.Basic.map_ofFn
  exact (congrArg List.flatten mapped).symm.trans (Flatten.flatMap_eq _ _).symm

/-- Complete source-major families reorder to words carrying their actual retained prefix labels.

The supplied payload may repeat. Each source first permutes all of its
labels through its same incoming bijection, then complete table blocks
exchange the two original finite loops. No occurrence is discarded.
-/
theorem word_reordering {Value : Type} (read : Fin sourceCount → Fin count → Value)
    (incoming : Data.Vector (Bijection count count) sourceCount) :
    List.Perm (List.ofFn (fun source => List.ofFn (read source))).flatten
      ((List.ofFn fun sheet : Fin count => sheet).flatMap (word read incoming)) := by
  let sources := List.ofFn fun source : Fin sourceCount => source
  let sheets := List.ofFn fun sheet : Fin count => sheet
  have rowPerm (source : Fin sourceCount) :
      List.Perm (List.ofFn (read source))
        (List.ofFn fun sheet => read source ((incoming source).forward sheet)) := by
    have original := Permutation.map (read source) (forward_permutation (incoming source))
    have left := OfFn.Basic.map_ofFn (function := (incoming source).forward) (transform := read source)
    have right := OfFn.Basic.map_ofFn (function := fun sheet : Fin count => sheet) (transform := read source)
    exact Permutation.symm (Eq.mp (congrArg₂ List.Perm left right) original)
  have blockPerm := Permutation.flatMap_congr
    (fun source => List.ofFn (read source))
    (fun source => List.ofFn fun sheet => read source ((incoming source).forward sheet))
    sources (fun source _member => rowPerm source)
  have loops := Permutation.flatMap_comm sources sheets
    (fun source sheet => read source ((incoming source).forward sheet))
  have rows : sources.flatMap (fun source => List.ofFn fun sheet =>
      read source ((incoming source).forward sheet)) =
      sources.flatMap (fun source => sheets.map fun sheet =>
        read source ((incoming source).forward sheet)) := by
    apply Flatten.flatMap_congr_direct
    intro source _member
    exact (OfFn.Basic.map_ofFn (function := fun sheet : Fin count => sheet)
      (transform := fun sheet => read source ((incoming source).forward sheet))).symm
  have columns : (sheets.flatMap fun sheet =>
      sources.map (fun source => read source ((incoming source).forward sheet))) =
      sheets.flatMap (word read incoming) := by
    apply Flatten.flatMap_congr_direct
    intro sheet _member
    exact OfFn.Basic.map_ofFn
  have sourceRead := flatten_ofFn (fun source => List.ofFn (read source))
  exact (Eq.mpr (congrArg (fun values => List.Perm values
    (sources.flatMap fun source => List.ofFn fun sheet => read source ((incoming source).forward sheet)))
      sourceRead) blockPerm).trans
        ((Eq.mpr (congrArg (fun values => List.Perm values
          (sheets.flatMap fun sheet => sources.map fun source =>
            read source ((incoming source).forward sheet))) rows) loops).trans
              (Eq.mp (congrArg (List.Perm (sheets.flatMap fun sheet =>
                sources.map fun source => read source ((incoming source).forward sheet))) columns)
                  (Permutation.refl _)))

/-- Actual cached sheet words reorder into the same saved return decomposition with full multiplicity.

The supplied structural word table is read directly. Its defining scalar
readbacks identify the original prefix words, while the decomposition's
retained label permutation groups all original sheets exactly once.
-/
theorem component_reordering {Value : Type} (read : Fin sourceCount → Fin count → Value)
    (incoming : Data.Vector (Bijection count count) sourceCount)
    {matching : Bijection count count} (decomposition : matching.CompleteDecomposition)
    (paths : Data.Vector (List Value) count) (paths_eq : ∀ sheet, paths sheet = word read incoming sheet) :
    List.Perm (List.ofFn (fun source => List.ofFn (read source))).flatten
      (decomposition.components.flatMap fun component => component.2.labels.flatMap fun sheet => paths sheet) := by
  let sheets := List.ofFn fun sheet : Fin count => sheet
  let readPath := fun sheet : Fin count => paths sheet
  have cached : sheets.flatMap (word read incoming) = sheets.flatMap readPath := by
    apply Flatten.flatMap_congr_direct
    intro sheet _member
    exact (paths_eq sheet).symm
  have labelPerm := Permutation.flatMap readPath decomposition.labels_permutation
  have grouped : decomposition.labels.flatMap readPath = decomposition.components.flatMap
      (fun component => component.2.labels.flatMap readPath) :=
    (congrArg (fun labels : List (Fin count) => labels.flatMap readPath) decomposition.labels_eq).trans
      (Flatten.flatMap_assoc_direct (fun component => component.2.labels) readPath decomposition.components)
  have original := word_reordering read incoming
  have cachedPerm : List.Perm (List.ofFn (fun source => List.ofFn (read source))).flatten
      (sheets.flatMap readPath) := Eq.mp (congrArg (List.Perm _) cached) original
  exact cachedPerm.trans (Eq.mp (congrArg (List.Perm (sheets.flatMap readPath)) grouped)
    (Permutation.symm labelPerm))

end Purelib.Data.Fin.Bijection
