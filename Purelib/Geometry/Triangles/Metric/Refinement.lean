module

public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Flatten

public import Purelib.Geometry.Triangles.Metric.Insertion
public import Purelib.Geometry.Triangles.Metric.EdgeSplit
public import Purelib.Geometry.Plane.Sector.Splitting
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.List.Append
import Purelib.Data.List.Membership
import Purelib.Data.List.Pairwise
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Actual local refinements of retained triangle sectors

The sector view retains each original corner together with its original
coordinate indices. A refinement starts with the cached original triangle
dissection and cuts one displayed corner at a time along an actual internal
ray. Its list records the exact original corner caches in their replacement
order. The finite certificate contains geometric cuts, not a requested
balance or lifted-turn equality.
-/

public section

namespace Purelib.Geometry.Triangles.Metric

open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List

set_option genInjectivity false in
/-- A corner view retains the original metric corner and its three original coordinate indices.

This nominal view retains the original Corner owner with its three original
coordinate points without copying its vectors, normalized direction or
orientation certificates.
-/
structure Sector (form : Gram Rational) where
  /-- The original corner vertex coordinate. -/
  base : Point Rational
  /-- The original first ray endpoint coordinate. -/
  first : Point Rational
  /-- The original last ray endpoint coordinate. -/
  last : Point Rational
  /-- The retained original metric corner record at those coordinates. -/
  corner : Corner form base first last

namespace Sector

/-- Retain the same original corner with its original coordinate indices in the local sector list. -/
@[expose] def ofCorner {form : Gram Rational} {base first last : Point Rational}
    (corner : Corner form base first last) : Sector form := ⟨base, first, last, corner⟩

/-- Read the canonical positive lift from the same original corner cache in its retained Gram form. -/
@[expose] def lifted {form : Gram Rational} (positive : form.Positive) (sector : Sector form) :
    Lifted form.determinant := sector.corner.lifted positive

end Sector

namespace Corner

/-- The two actual cut corners partition the same original half-open sector at every tested vector. -/
theorem split_partition {form : Gram Rational} {base first last middle : Point Rational}
    (original : Corner form base first last) (before : Corner form base first middle)
    (after : Corner form base middle last) (vector : Point Rational) :
    Plane.Sector.Contains original.left original.right vector ↔
      Plane.Sector.Contains before.left before.right vector ∨ Plane.Sector.Contains after.left after.right vector := by
  rewrite [original.left_eq, original.right_eq, before.left_eq, before.right_eq, after.left_eq, after.right_eq]
  have firstOrientation := before.oriented
  rewrite [before.turn_readback] at firstOrientation
  have lastOrientation := after.oriented
  rewrite [after.turn_readback] at lastOrientation
  have originalOrientation := original.oriented
  rewrite [original.turn_readback] at originalOrientation
  exact Plane.Sector.split _ _ _ vector firstOrientation lastOrientation originalOrientation

/-- The two retained cut corners are disjoint with the same included and excluded internal-seam convention. -/
theorem split_disjoint {form : Gram Rational} {base first last middle : Point Rational}
    (before : Corner form base first middle) (after : Corner form base middle last) (vector : Point Rational) :
    ¬ (Plane.Sector.Contains before.left before.right vector ∧
      Plane.Sector.Contains after.left after.right vector) := by
  rewrite [before.left_eq, before.right_eq, after.left_eq, after.right_eq]
  exact Plane.Sector.split_disjoint _ _ _ vector

end Corner

namespace Sector

variable {form : Gram Rational}

/-- Membership reads the same two actual cached rays of the original sector view. -/
@[expose] def Contains (sector : Sector form) (vector : Point Rational) : Prop :=
  Plane.Sector.Contains sector.corner.left sector.corner.right vector

/-- Two original sector views are disjoint at every tested vector, with their retained half-open convention. -/
@[expose] def Disjoint (first last : Sector form) : Prop :=
  ∀ vector, ¬ (first.Contains vector ∧ last.Contains vector)

set_option genInjectivity false in
/-- An actual cut tree retains one original corner and every positively oriented internal ray below it.

Unlike the triangle dissection refinement, this certificate preserves the
ancestry of one original corner. Its ordered leaves supply pointwise sector
correspondence for arbitrary signed expressions and repeated local moves.
-/
inductive Refinement : (original : Sector form) → List (Sector form) → Type
  /-- Retain the same original corner cache as the sole uncut leaf. -/
  | original (sector : Sector form) : Refinement sector [sector]
  /-- Cut the displayed actual original corner and refine its two retained child sectors in order. -/
  | cut {base first last middle : Point Rational} (corner : Corner form base first last)
      (initial : Corner form base first middle) (terminal : Corner form base middle last)
      {before after : List (Sector form)}
      (firstCut : Refinement (ofCorner initial) before) (lastCut : Refinement (ofCorner terminal) after) :
      Refinement (ofCorner corner) (before ++ after)

constructive_injectivity Refinement

namespace Refinement

/-- Every retained corner cut tree has a nonempty ordered leaf list. -/
theorem length_positive {original : Sector form} {sectors : List (Sector form)}
    (value : Refinement original sectors) : 0 < sectors.length := by
  induction value with
  | original => exact Nat.zero_lt_succ 0
  | cut corner initial terminal firstCut lastCut firstPositive lastPositive =>
      rewrite [Append.length_append]
      omega0

/-- The actual ordered leaves exhaust exactly the original half-open corner at every tested vector. -/
theorem contains {original : Sector form} {sectors : List (Sector form)}
    (value : Refinement original sectors) (vector : Point Rational) :
    original.Contains vector ↔ ∃ sector ∈ sectors, sector.Contains vector := by
  induction value with
  | original sector =>
      constructor
      · intro member
        exact ⟨sector, List.Mem.head [], member⟩
      · intro ⟨other, member, inside⟩
        cases member with
        | head => exact inside
        | tail _ impossible => nomatch impossible
  | cut corner initial terminal firstCut lastCut firstContains lastContains =>
      constructor
      · intro inside
        rcases (Corner.split_partition corner initial terminal vector).mp inside with before | after
        · rcases firstContains.mp before with ⟨sector, member, inside⟩
          exact ⟨sector, Membership.mem_append.mpr (.inl member), inside⟩
        · rcases lastContains.mp after with ⟨sector, member, inside⟩
          exact ⟨sector, Membership.mem_append.mpr (.inr member), inside⟩
      · intro ⟨sector, member, inside⟩
        apply (Corner.split_partition corner initial terminal vector).mpr
        rcases Membership.mem_append.mp member with before | after
        · exact .inl (firstContains.mpr ⟨sector, before, inside⟩)
        · exact .inr (lastContains.mpr ⟨sector, after, inside⟩)

/-- Every pair of different leaf occurrences has disjoint actual half-open sectors. -/
theorem pairwise_disjoint {original : Sector form} {sectors : List (Sector form)}
    (value : Refinement original sectors) : sectors.Pairwise Disjoint := by
  induction value with
  | original sector => exact Pairwise.pairwise_singleton Disjoint sector
  | cut corner initial terminal firstCut lastCut firstDisjoint lastDisjoint =>
      apply Pairwise.pairwise_append firstDisjoint lastDisjoint
      intro before beforeMember after afterMember vector inside
      have firstInside := (firstCut.contains vector).mpr ⟨before, beforeMember, inside.1⟩
      have lastInside := (lastCut.contains vector).mpr ⟨after, afterMember, inside.2⟩
      exact Corner.split_disjoint initial terminal vector ⟨firstInside, lastInside⟩

/-- Evaluation of the actual cut tree preserves the original corner's complete lifted turn and all carries. -/
theorem lifted_sum (positive : form.Positive) {original : Sector form} {sectors : List (Sector form)}
    (value : Refinement original sectors) :
    Lifted.sum positive.2 (Sector.lifted positive) sectors = original.lifted positive := by
  induction value with
  | original sector => exact Lifted.sum_singleton positive.2 _ sector
  | cut corner initial terminal firstCut lastCut firstSum lastSum =>
      rewrite [Lifted.sum_append, firstSum, lastSum]
      exact Corner.lifted_split positive corner initial terminal

/-- Retain one actual internal-ray cut with its two unchanged child caches. -/
@[expose] def split {base first last middle : Point Rational} (corner : Corner form base first last)
    (initial : Corner form base first middle) (terminal : Corner form base middle last) :
    Refinement (ofCorner corner) [ofCorner initial, ofCorner terminal] :=
  .cut corner initial terminal (.original _) (.original _)

end Refinement

end Sector

namespace Dissection

variable {form : Gram Rational} {a b c : Point Rational}

/-- Select the same original cached corner sector at a dissection's bounded cyclic position. -/
@[expose] def sector (original : Dissection form a b c) (position : Fin 3) : Sector form :=
  if position.val = 0 then Sector.ofCorner original.first
  else if position.val = 1 then Sector.ofCorner original.second
  else Sector.ofCorner original.third

set_option genInjectivity false in
/-- A finite geometric refinement retains its original triangle dissection and every actual internal-ray cut.

The original partition is the only unit step. A cut replaces one displayed
original corner cache by its two actual positive subcorners, preserving the
unmodified prefix and suffix. The original source dissection stays an index.
-/
inductive Refinement (original : Dissection form a b c) : List (Sector form) → Type
  /-- Start from the same original triangle's derived half-plane dissection and three original corner caches. -/
  | original : Refinement original [Sector.ofCorner original.first, Sector.ofCorner original.second,
      Sector.ofCorner original.third]
  /-- Cut one actual displayed sector along its retained positively oriented internal ray. -/
  | cut {base first last middle : Point Rational} (before after : List (Sector form))
      (corner : Corner form base first last) (initial : Corner form base first middle)
      (terminal : Corner form base middle last)
      (previous : Refinement original (before ++ Sector.ofCorner corner :: after)) :
      Refinement original (before ++ Sector.ofCorner initial :: Sector.ofCorner terminal :: after)

constructive_injectivity Refinement

namespace Refinement

/-- Every retained refinement contains at least the three original triangle sectors. -/
theorem length_ge_three {original : Dissection form a b c} {sectors : List (Sector form)}
    (value : Refinement original sectors) : 3 ≤ sectors.length := by
  induction value with
  | original => exact Nat.le_refl 3
  | cut before after corner initial terminal previous retained =>
      rewrite [Append.length_append] at retained
      rewrite [Append.length_append]
      change 3 ≤ before.length + (after.length + 1 + 1)
      change 3 ≤ before.length + (after.length + 1) at retained
      omega0

/-- The finite local geometric refinement preserves the original half-plane unit under its actual lifted evaluation.

Each cut uses the same original corner rays and their derived branch carry.
The finite proof changes only its displayed occurrence, retaining the exact
original prefix and suffix and the cached source dissection.
-/
theorem lifted_sum (positive : form.Positive) {original : Dissection form a b c} {sectors : List (Sector form)}
    (value : Refinement original sectors) :
    Lifted.sum positive.2 (Sector.lifted positive) sectors = Lifted.halfTurn positive.2 := by
  induction value with
  | original =>
      dsimp only [Lifted.sum, Sector.lifted, Sector.ofCorner]
      rewrite [Lifted.compose_zero, ← Lifted.compose_assoc]
      exact original.liftedSum_eq_halfTurn positive
  | cut before after corner initial terminal previous retained =>
      have cut := Corner.lifted_split positive corner initial terminal
      have middle : Lifted.sum positive.2 (Sector.lifted positive)
          (Sector.ofCorner initial :: Sector.ofCorner terminal :: after) =
          Lifted.sum positive.2 (Sector.lifted positive) (Sector.ofCorner corner :: after) := by
        dsimp only [Lifted.sum, Sector.lifted, Sector.ofCorner]
        rewrite [← Lifted.compose_assoc, cut]
        rfl
      have localSum : Lifted.sum positive.2 (Sector.lifted positive)
          (before ++ Sector.ofCorner initial :: Sector.ofCorner terminal :: after) =
          Lifted.sum positive.2 (Sector.lifted positive) (before ++ Sector.ofCorner corner :: after) := by
        rewrite [Lifted.sum_append, Lifted.sum_append]
        exact congrArg (Lifted.compose (Lifted.sum positive.2 (Sector.lifted positive) before)) middle
      exact localSum.trans retained

/-- The three actual insertion cuts retain all six old-vertex child sectors in original corner order. -/
@[expose] def ofInsertion {original : Dissection form a b c} {interior : InteriorPoint a b c}
    (value : Insertion original interior) : Refinement original
      [Sector.ofCorner value.first.first, Sector.ofCorner value.third.second,
        Sector.ofCorner value.second.first, Sector.ofCorner value.first.second,
        Sector.ofCorner value.third.first, Sector.ofCorner value.second.second] :=
  .cut [Sector.ofCorner value.first.first, Sector.ofCorner value.third.second,
      Sector.ofCorner value.second.first, Sector.ofCorner value.first.second] []
    original.third value.third.first value.second.second
    (.cut [Sector.ofCorner value.first.first, Sector.ofCorner value.third.second] [Sector.ofCorner original.third]
      original.second value.second.first value.first.second
      (.cut [] [Sector.ofCorner original.second, Sector.ofCorner original.third]
        original.first value.first.first value.third.second .original))

/-- Cut the opposite sector and retain both original endpoint sectors for their positive ray transports. -/
@[expose] def ofEdgeSplit {original : Dissection form a b c} {edge : Point.SegmentPoint a b}
    (value : EdgeSplit original edge) : Refinement original
      [Sector.ofCorner original.first, Sector.ofCorner original.second,
        Sector.ofCorner value.first.third, Sector.ofCorner value.second.third] :=
  .cut [Sector.ofCorner original.first, Sector.ofCorner original.second] [] original.third
    value.first.third value.second.third .original

end Refinement

end Dissection

end Purelib.Geometry.Triangles.Metric

public section

namespace Purelib.Geometry.Triangles.Metric.Sector.Refinement

open Purelib.Data.List
open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Data.Rat.Fraction (Rational)

variable {form : Gram Rational}

/-- Each original bounded leaf supplies its retained finite subdivision and the same actual cut tree. -/
abbrev Subdivisions (leaves : List (Sector form)) :=
  (index : Fin leaves.length) → (pieces : List (Sector form)) × Refinement (leaves[index.val]'index.isLt) pieces

namespace Subdivisions

/-- Store every original bounded leaf's actual subdivision once in the existing dependent vector container. -/
abbrev Cached (leaves : List (Sector form)) := DependentVector fun index : Fin leaves.length =>
  (pieces : List (Sector form)) × Refinement (leaves[index.val]'index.isLt) pieces

/-- Read the original left leaf entries at their same concatenation positions without rebuilding any subdivision. -/
def left {before after : List (Sector form)} (entries : Subdivisions (before ++ after)) : Subdivisions before :=
  fun index =>
    let bound := (Append.length_append before after).symm ▸
      Nat.lt_of_lt_of_le index.isLt (Nat.le_add_right before.length after.length)
    let stored := entries ⟨index.val, bound⟩
    ⟨stored.1, Eq.mp (congrArg (fun root => Refinement root stored.1)
      (Append.getElem_append_left before after index.val index.isLt bound)) stored.2⟩

/-- Read the original right leaf entries at their exact retained offset without evaluating a source factory. -/
def right {before after : List (Sector form)} (entries : Subdivisions (before ++ after)) : Subdivisions after :=
  fun index =>
    let bound := (Append.length_append before after).symm ▸
      Nat.add_lt_add_left index.isLt before.length
    let stored := entries ⟨before.length + index.val, bound⟩
    ⟨stored.1, Eq.mp (congrArg (fun root => Refinement root stored.1)
      (Append.getElem_append_right before after index.val index.isLt bound)) stored.2⟩

/-- Changing only a subdivision's proved original root retains its complete supplied value. -/
private theorem cast_heq {source target : Sector form} (same : source = target)
    (stored : (pieces : List (Sector form)) × Refinement source pieces) :
    HEq (⟨stored.1, Eq.mp (congrArg (fun root => Refinement root stored.1) same) stored.2⟩ :
      (pieces : List (Sector form)) × Refinement target pieces) stored := by
  cases same
  rfl

/-- A left restriction reads the same complete original bounded subdivision through its exact natural coordinate. -/
theorem left_original {before after : List (Sector form)} (entries : Subdivisions (before ++ after))
    (index : Fin before.length) (combined : Fin (before ++ after).length)
    (coordinate : combined.val = index.val) : HEq (entries.left index) (entries combined) := by
  dsimp only [left]
  let bound := (Append.length_append before after).symm ▸
    Nat.lt_of_lt_of_le index.isLt (Nat.le_add_right before.length after.length)
  have same := Append.getElem_append_left before after index.val index.isLt bound
  have sameIndex : (⟨index.val, bound⟩ : Fin (before ++ after).length) = combined := Fin.ext coordinate.symm
  have storedSame : HEq (entries ⟨index.val, bound⟩) (entries combined) := by
    cases sameIndex
    rfl
  exact (cast_heq same (entries ⟨index.val, bound⟩)).trans storedSame

/-- A right restriction retains the same complete original subdivision at its original left-prefix offset. -/
theorem right_original {before after : List (Sector form)} (entries : Subdivisions (before ++ after))
    (index : Fin after.length) (combined : Fin (before ++ after).length)
    (coordinate : combined.val = before.length + index.val) : HEq (entries.right index) (entries combined) := by
  dsimp only [right]
  let bound := (Append.length_append before after).symm ▸ Nat.add_lt_add_left index.isLt before.length
  have same := Append.getElem_append_right before after index.val index.isLt bound
  have sameIndex : (⟨before.length + index.val, bound⟩ : Fin (before ++ after).length) = combined :=
    Fin.ext coordinate.symm
  have storedSame : HEq (entries ⟨before.length + index.val, bound⟩) (entries combined) := by
    cases sameIndex
    rfl
  exact (cast_heq same (entries ⟨before.length + index.val, bound⟩)).trans storedSame

/-- The displayed subdivision lists split at the same original left-list occurrence count. -/
theorem pieces_append {before after : List (Sector form)} (entries : Subdivisions (before ++ after)) :
    List.ofFn (fun index => (entries index).1) =
      List.ofFn (fun index => (entries.left index).1) ++ List.ofFn (fun index => (entries.right index).1) := by
  let materialized := fun index : Fin (before.length + after.length) =>
    (entries (Fin.cast (Append.length_append before after).symm index)).1
  have adopted := OfFn.Basic.ofFn_congr_size (Append.length_append before after)
    (fun index => (entries index).1) materialized
    (fun first last same => congrArg (fun index => (entries index).1) (Fin.ext same))
  have leftOriginal : List.ofFn (fun index : Fin before.length =>
      materialized (index.castLE (Nat.le_add_right before.length after.length))) =
      List.ofFn (fun index => (entries.left index).1) := by
    apply OfFn.Basic.ofFn_congr
    intro index
    change (entries _).1 = (entries _).1
    apply congrArg (fun index => (entries index).1)
    apply Fin.ext
    rfl
  have rightOriginal : List.ofFn (fun index : Fin after.length => materialized (index.natAdd before.length)) =
      List.ofFn (fun index => (entries.right index).1) := by
    apply OfFn.Basic.ofFn_congr
    intro index
    change (entries _).1 = (entries _).1
    apply congrArg (fun index => (entries index).1)
    apply Fin.ext
    rfl
  exact adopted.trans ((OfFn.Basic.ofFn_add (function := materialized)).trans
    (congrArg₂ List.append leftOriginal rightOriginal))

end Subdivisions

/-- Graft actual supplied leaf subdivisions through the same original corner cut tree.

Every old cut retains its original three corner caches and child order.
The bounded callbacks read supplied subdivision values once at the old
leaves. The result constructs only the new cut spine and its leaf list;
no original corner, metric, isometry or subdivision factory is replayed.
-/
def graft : {original : Sector form} → {leaves : List (Sector form)} →
    (tree : Refinement original leaves) → Subdivisions leaves →
      (pieces : List (Sector form)) × Refinement original pieces
  | _, _, .original sector, entries => entries 0
  | _, _, .cut corner initial terminal before after, entries =>
    let first := graft before entries.left
    let last := graft after entries.right
    ⟨first.1 ++ last.1, .cut corner initial terminal first.2 last.2⟩

/-- Grafting one original leaf returns its complete supplied subdivision value literally. -/
theorem graft_original (sector : Sector form) (entries : Subdivisions [sector]) :
    graft (.original sector) entries = entries 0 := by rfl

/-- Grafting a cut retains its exact original corner caches and the two ordered child grafts. -/
theorem graft_cut {base first last middle : Purelib.Geometry.Plane.Point Rational}
    (corner : Corner form base first last) (initial : Corner form base first middle)
    (terminal : Corner form base middle last) {before after : List (Sector form)}
    (firstCut : Refinement (ofCorner initial) before) (lastCut : Refinement (ofCorner terminal) after)
    (entries : Subdivisions (before ++ after)) :
    graft (.cut corner initial terminal firstCut lastCut) entries =
      let first := graft firstCut entries.left
      let last := graft lastCut entries.right
      ⟨first.1 ++ last.1, .cut corner initial terminal first.2 last.2⟩ := by rfl

/-- Pointwise complete subdivision agreement preserves the same whole graft without comparing callback functions. -/
theorem graft_congr {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (first second : Subdivisions leaves)
    (same : ∀ index, first index = second index) : graft tree first = graft tree second := by
  induction tree with
  | original sector => exact same 0
  | @cut base initial final middle corner before after leftLeaves rightLeaves firstTree lastTree
      firstEqual lastEqual =>
      have leftEqual (index : Fin leftLeaves.length) : first.left index = second.left index := by
        let bound := (Append.length_append leftLeaves rightLeaves).symm ▸
          Nat.lt_of_lt_of_le index.isLt (Nat.le_add_right leftLeaves.length rightLeaves.length)
        let combined : Fin (leftLeaves ++ rightLeaves).length := ⟨index.val, bound⟩
        exact eq_of_heq ((first.left_original index combined rfl).trans
          ((heq_of_eq (same combined)).trans (second.left_original index combined rfl).symm))
      have rightEqual (index : Fin rightLeaves.length) : first.right index = second.right index := by
        let bound := (Append.length_append leftLeaves rightLeaves).symm ▸
          Nat.add_lt_add_left index.isLt leftLeaves.length
        let combined : Fin (leftLeaves ++ rightLeaves).length := ⟨leftLeaves.length + index.val, bound⟩
        exact eq_of_heq ((first.right_original index combined rfl).trans
          ((heq_of_eq (same combined)).trans (second.right_original index combined rfl).symm))
      have left := firstEqual first.left second.left leftEqual
      have right := lastEqual first.right second.right rightEqual
      rewrite [graft_cut, graft_cut, left, right]
      rfl

/-- Grafting flattens precisely the supplied leaf subdivisions in their original bounded occurrence order. -/
theorem graft_pieces {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (entries : Subdivisions leaves) :
    (graft tree entries).1 = (List.ofFn (fun index => (entries index).1)).flatten := by
  induction tree with
  | original sector =>
      change (entries 0).1 = (entries 0).1 ++ []
      exact (Append.append_nil _).symm
  | cut corner initial terminal first last firstOriginal lastOriginal =>
      change (graft first entries.left).1 ++ (graft last entries.right).1 = _
      exact (congrArg₂ List.append (firstOriginal entries.left) (lastOriginal entries.right)).trans
        ((Flatten.flatten_append _ _).symm.trans
          (congrArg List.flatten entries.pieces_append.symm))

/-- Read the actual retained internal cut rays in their original left-to-right tree order.

The list copies only the spine of the displayed original cut occurrences.
Each ray is the saved left vector of that cut's terminal corner; no corner,
point, metric or isometry factory is evaluated.
-/
def cuts : {original : Sector form} → {leaves : List (Sector form)} →
    Refinement original leaves → List (Point Rational)
  | _, _, .original _ => []
  | _, _, .cut _ _ terminal before after => cuts before ++ terminal.left :: cuts after

/-- An uncut original sector contributes no internal cut ray. -/
theorem cuts_original (sector : Sector form) : cuts (.original sector) = [] := by rfl

/-- An actual cut retains its original saved middle ray between its two child ray lists. -/
theorem cuts_cut {base first last middle : Point Rational}
    (corner : Corner form base first last) (initial : Corner form base first middle)
    (terminal : Corner form base middle last) {before after : List (Sector form)}
    (firstCut : Refinement (ofCorner initial) before) (lastCut : Refinement (ofCorner terminal) after) :
    cuts (.cut corner initial terminal firstCut lastCut) =
      cuts firstCut ++ terminal.left :: cuts lastCut := by rfl

/-- The saved original corner orientation reads the same positive determinant of its original point vectors. -/
private theorem point_orientation {base first last : Point Rational} (corner : Corner form base first last) :
    0 < positionDeterminant
      (Point.Vector.displacement base first) (Point.Vector.displacement base last) := by
  have positive := corner.oriented
  rewrite [corner.turn_readback] at positive
  exact positive

/-- Every saved internal ray lies strictly between the same original root's two saved bounding rays. -/
theorem cuts_inside {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (ray : Point Rational) (member : ray ∈ tree.cuts) :
    0 < positionDeterminant original.corner.left ray ∧
      0 < positionDeterminant ray original.corner.right := by
  induction tree with
  | original sector => nomatch member
  | cut corner initial terminal before after beforeInside afterInside =>
      change ray ∈ before.cuts ++ terminal.left :: after.cuts at member
      change 0 < positionDeterminant corner.left ray ∧
        0 < positionDeterminant ray corner.right
      rewrite [corner.left_eq, corner.right_eq]
      rcases Membership.mem_append.mp member with atFirst | atLast
      · have inside := beforeInside atFirst
        change 0 < positionDeterminant initial.left ray ∧
          0 < positionDeterminant ray initial.right at inside
        rewrite [initial.left_eq, initial.right_eq] at inside
        exact Plane.Sector.split_interior _ _ _ _
          (point_orientation initial) (point_orientation terminal) (point_orientation corner) (.inl inside)
      · cases atLast with
        | head =>
            rewrite [terminal.left_eq]
            exact ⟨point_orientation initial, point_orientation terminal⟩
        | tail _ inAfter =>
            have inside := afterInside inAfter
            change 0 < positionDeterminant terminal.left ray ∧
              0 < positionDeterminant ray terminal.right at inside
            rewrite [terminal.left_eq, terminal.right_eq] at inside
            exact Plane.Sector.split_interior _ _ _ _
              (point_orientation initial) (point_orientation terminal) (point_orientation corner) (.inr inside)

/-- Any two saved internal rays keep the positive orientation specified by their original occurrence order. -/
theorem cuts_ordered {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) :
    tree.cuts.Pairwise (fun before after => 0 < positionDeterminant before after) := by
  induction tree with
  | original => exact .nil
  | cut corner initial terminal before after beforeOrdered afterOrdered =>
      change (before.cuts ++ terminal.left :: after.cuts).Pairwise _
      have afterAll : (terminal.left :: after.cuts).Pairwise
          (fun before after => 0 < positionDeterminant before after) := by
        apply List.Pairwise.cons
        · intro ray member
          exact (after.cuts_inside ray member).1
        · exact afterOrdered
      apply Pairwise.pairwise_append beforeOrdered afterAll
      intro left leftMember right rightMember
      have first := before.cuts_inside left leftMember
      change 0 < positionDeterminant initial.left left ∧
        0 < positionDeterminant left initial.right at first
      cases rightMember with
      | head =>
          have same : initial.right = terminal.left := initial.right_eq.trans terminal.left_eq.symm
          exact same ▸ first.2
      | tail _ member =>
          have last := after.cuts_inside right member
          change 0 < positionDeterminant terminal.left right ∧
            0 < positionDeterminant right terminal.right at last
          rewrite [initial.left_eq, initial.right_eq] at first
          rewrite [terminal.left_eq, terminal.right_eq] at last
          exact Plane.Sector.split_order _ _ _ _ _
            (point_orientation initial) (point_orientation terminal) (point_orientation corner) first last

/-- The original finite cut tree has one more actual leaf occurrence than saved internal ray occurrences. -/
theorem cuts_length {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) : tree.cuts.length + 1 = leaves.length := by
  induction tree with
  | original => rfl
  | cut corner initial terminal before after firstLength lastLength =>
      change (before.cuts ++ terminal.left :: after.cuts).length + 1 = _
      rewrite [Append.length_append, Append.length_append]
      change before.cuts.length + (after.cuts.length + 1) + 1 = _
      omega0

/-- Every retained leaf keeps the same actual original base-point index through the displayed cut tree. -/
theorem leaf_base {original : Sector form} {leaves : List (Sector form)}
    (tree : Refinement original leaves) (leaf : Sector form) (member : leaf ∈ leaves) : leaf.base = original.base := by
  induction tree with
  | original sector =>
      cases member with
      | head => rfl
      | tail _ impossible => nomatch impossible
  | cut corner initial terminal before after firstBase lastBase =>
      rcases Membership.mem_append.mp member with first | last
      · exact firstBase first
      · exact lastBase last

end Purelib.Geometry.Triangles.Metric.Sector.Refinement

end
