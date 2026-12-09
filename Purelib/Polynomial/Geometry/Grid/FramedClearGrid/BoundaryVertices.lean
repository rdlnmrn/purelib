module

public import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryVertices.Arcs
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.Nodup
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Distinct starts of the original refined ambient frame -/

public section

namespace Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid.Walks
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box} {grid : ClearGrid polynomial ambient}

/-- A start occurring on a strictly directed path is its first start or lies strictly after it. -/
private theorem start_or_after (order : Canonical → Canonical → Prop)
    (trans : ∀ {x y z}, order x y → order y z → order x z)
    {word : List PreparedBoxBoundary.Edge} {first last : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word first last) :
    (∀ edge ∈ word, order edge.1 edge.2) →
      ∀ edge ∈ word, first = edge.1 ∨ order first edge.1 := by
  induction path with
  | nil point =>
    intro _ edge member
    exact (List.not_mem_nil member).elim
  | @cons head tail finish path ih =>
    intro forward edge member
    rcases Membership.mem_cons.mp member with read | member
    · exact .inl (congrArg Prod.fst read).symm
    · have first := forward head (List.Mem.head _)
      have rest := ih (fun item used => forward item (List.Mem.tail _ used)) edge member
      rcases rest with aligned | following
      · exact .inr (Eq.mp (congrArg (order head.1) aligned) first)
      · exact .inr (trans first following)

/-- A path strictly directed by one transitive irreflexive relation has distinct starts. -/
private theorem strict_sources (order : Canonical → Canonical → Prop)
    (trans : ∀ {x y z}, order x y → order y z → order x z)
    (irrefl : ∀ x, ¬ order x x) {word : List PreparedBoxBoundary.Edge} {first last : Canonical}
    (path : PathEndpoints Prod.fst Prod.snd word first last) :
    (∀ edge ∈ word, order edge.1 edge.2) → (word.map Prod.fst).Nodup := by
  induction path with
  | nil _ => intro _; exact .nil
  | @cons head tail finish path ih =>
    intro forward
    have after (edge : PreparedBoxBoundary.Edge) (used : edge ∈ tail) :=
      forward edge (List.Mem.tail _ used)
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih after⟩
    intro value member same
    obtain ⟨other, used, projection⟩ := Map.mem_map.mp member
    have first := forward head (List.Mem.head _)
    have aligned := projection.trans same.symm
    rcases start_or_after order trans path after other used with matchStart | following
    · exact irrefl head.1 (Eq.mp (congrArg (order head.1) (matchStart.trans aligned)) first)
    · exact irrefl head.1 (Eq.mp (congrArg (order head.1) aligned) (trans first following))

/-- A reversed original refined walk member reads its original forward edge in opposite order. -/
private theorem reverse_member {start finish : Canonical} (walk : Walk grid start finish) (depth : Nat)
    (edge : PreparedBoxBoundary.Edge) (member : edge ∈ walk.reverse.refinedKeys depth) :
    edge.swap ∈ walk.refinedKeys depth :=
  (PreparedBoxBoundary.mem_reverseEdges _ edge.swap).mp
    (Eq.mp (congrArg (fun edges => edge ∈ edges) (Walk.refinedKeys_reverse depth walk)) member)

/-- The actual refined ambient walk assigns each source vertex to exactly one original signed occurrence.

Each directed dyadic side is strictly monotone. At a corner, the signed
source bounds include the outgoing side and exclude the preceding side.
The proof uses the same retained adjacent axis subdivisions throughout.
-/
theorem refinedKeys_sources_nodup (frame : AmbientFrame grid) (proper : ambient.Proper) (depth : Nat) :
    ((frame.boundary.refinedKeys depth).map Prod.fst).Nodup := by
  let lower := frame.axes.horizontal ambient.yLower frame.yLower
  let east := frame.axes.vertical ambient.xUpper frame.xUpper
  let upper := frame.axes.horizontal ambient.yUpper frame.yUpper
  let west := frame.axes.vertical ambient.xLower frame.xLower
  let bottom := lower.refinedKeys depth
  let right := east.refinedKeys depth
  let top := upper.reverse.refinedKeys depth
  let left := west.reverse.refinedKeys depth
  have bottomGeometry (p : Canonical) (member : p ∈ bottom.map Prod.fst) :
      p.re < ambient.xUpper ∧ p.im = ambient.yLower := by
    obtain ⟨edge, used, rfl⟩ := Map.mem_map.mp member
    have data := frame.axes.horizontal_edge depth ambient.yLower frame.yLower edge used
    exact ⟨data.2.2.1.trans_le data.2.1, data.2.2.2.1⟩
  have rightGeometry (p : Canonical) (member : p ∈ right.map Prod.fst) :
      p.im < ambient.yUpper ∧ p.re = ambient.xUpper := by
    obtain ⟨edge, used, rfl⟩ := Map.mem_map.mp member
    have data := frame.axes.vertical_edge depth ambient.xUpper frame.xUpper edge used
    exact ⟨data.2.2.1.trans_le data.2.1, data.2.2.2.1⟩
  have topGeometry (p : Canonical) (member : p ∈ top.map Prod.fst) :
      ambient.xLower < p.re ∧ p.im = ambient.yUpper := by
    obtain ⟨edge, used, rfl⟩ := Map.mem_map.mp member
    have data := frame.axes.horizontal_edge depth ambient.yUpper frame.yUpper edge.swap
      (reverse_member upper depth edge used)
    exact ⟨data.1.trans_lt data.2.2.1, data.2.2.2.2⟩
  have leftGeometry (p : Canonical) (member : p ∈ left.map Prod.fst) :
      ambient.yLower < p.im ∧ p.re = ambient.xLower := by
    obtain ⟨edge, used, rfl⟩ := Map.mem_map.mp member
    have data := frame.axes.vertical_edge depth ambient.xLower frame.xLower edge.swap
      (reverse_member west depth edge used)
    exact ⟨data.1.trans_lt data.2.2.1, data.2.2.2.2⟩
  have split : frame.boundary.refinedKeys depth = bottom ++ (right ++ (top ++ left)) := by
    change (lower.append (east.append (upper.reverse.append west.reverse))).refinedKeys depth = _
    rw [Walk.refinedKeys_append, Walk.refinedKeys_append, Walk.refinedKeys_append]
  have bottomUnique : (bottom.map Prod.fst).Nodup :=
    strict_sources (fun x y => x.re < y.re) (fun a b => a.trans b) (fun x => lt_irrefl x.re)
      (lower.refinedKeys_endpoints depth) (fun edge used =>
        (frame.axes.horizontal_edge depth ambient.yLower frame.yLower edge used).2.2.1)
  have rightUnique : (right.map Prod.fst).Nodup :=
    strict_sources (fun x y => x.im < y.im) (fun a b => a.trans b) (fun x => lt_irrefl x.im)
      (east.refinedKeys_endpoints depth) (fun edge used =>
        (frame.axes.vertical_edge depth ambient.xUpper frame.xUpper edge used).2.2.1)
  have topUnique : (top.map Prod.fst).Nodup :=
    strict_sources (fun x y => y.re < x.re) (fun a b => b.trans a) (fun x => lt_irrefl x.re)
      (upper.reverse.refinedKeys_endpoints depth) (fun edge used =>
        (frame.axes.horizontal_edge depth ambient.yUpper frame.yUpper edge.swap
          (reverse_member upper depth edge used)).2.2.1)
  have leftUnique : (left.map Prod.fst).Nodup :=
    strict_sources (fun x y => y.im < x.im) (fun a b => b.trans a) (fun x => lt_irrefl x.im)
      (west.reverse.refinedKeys_endpoints depth) (fun edge used =>
        (frame.axes.vertical_edge depth ambient.xLower frame.xLower edge.swap
          (reverse_member west depth edge used)).2.2.1)
  have upperUnique : (top.map Prod.fst ++ left.map Prod.fst).Nodup := by
    apply Nodup.nodup_append topUnique leftUnique
    intro point topMember other leftMember equal
    cases equal
    have strict := (topGeometry point topMember).1
    rw [(leftGeometry point leftMember).2] at strict
    exact lt_irrefl _ strict
  have remainingUnique : (right.map Prod.fst ++ (top.map Prod.fst ++ left.map Prod.fst)).Nodup := by
    apply Nodup.nodup_append rightUnique upperUnique
    intro point rightMember other otherMember equal
    cases equal
    rcases Membership.mem_append.mp otherMember with topMember | leftMember
    · have strict := (rightGeometry point rightMember).1
      rw [(topGeometry point topMember).2] at strict
      exact lt_irrefl _ strict
    · exact (ne_of_lt proper.1) ((leftGeometry point leftMember).2.symm.trans
        (rightGeometry point rightMember).2)
  rw [split, Map.map_append, Map.map_append, Map.map_append]
  apply Nodup.nodup_append bottomUnique remainingUnique
  intro point bottomMember other otherMember equal
  cases equal
  rcases Membership.mem_append.mp otherMember with rightMember | upperMember
  · have strict := (bottomGeometry point bottomMember).1
    rw [(rightGeometry point rightMember).2] at strict
    exact lt_irrefl _ strict
  · rcases Membership.mem_append.mp upperMember with topMember | leftMember
    · exact (ne_of_lt proper.2) ((bottomGeometry point bottomMember).2.symm.trans
        (topGeometry point topMember).2)
    · have strict := (leftGeometry point leftMember).1
      rw [(bottomGeometry point bottomMember).2] at strict
      exact lt_irrefl _ strict

end Purelib.Polynomial.Geometry.Grid.FramedClearGrid.AmbientFrame

end
