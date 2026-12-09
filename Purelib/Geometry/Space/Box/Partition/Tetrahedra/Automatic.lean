module

public import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Geometry.Space.Tetrahedron.CommonFace.Proposal.Automatic
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.ContactReference.Coverage
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Data.Rat.Interval.Width
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Tactic.Ring

/-! # Finite intersection proposals for every pair of a box partition's tetrahedra -/

namespace Purelib.Geometry.Space.Box.Partition.Tetrahedra

open Purelib.Data.Fin (Bijection Check casesDependent divNat modNat
  divNat_mkDivMod modNat_mkDivMod mkDivMod_divNat_modNat)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn)
open Purelib.Data.Rat
open Purelib.Data.Rat.Bounds.Abs (abs_of_nonnegative abs_of_nonpositive)
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Arithmetic (sub_eq_add_neg_direct)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection (midpoint lower_lt_midpoint midpoint_lt_upper)
open Purelib.Geometry.Space.Metric (Plane3)
open Purelib.Geometry.Space.Tetrahedron (Barycentric CommonFace Separation)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

universe u

variable {box : Box}

/-- The original unit direction for the selected coordinate. -/
public def axisNormal (axis : Fin 3) : Vector3 Rational :=
  Fin.cases ⟨1, 0, 0⟩ (Fin.cases ⟨0, 1, 0⟩ (Fin.cases ⟨0, 0, 1⟩ Fin.elim0)) axis

/-- Dotting the selected unit normal into a spatial vector reads its original coordinate. -/
public theorem axisNormal_dot (axis : Fin 3) (point : Fin 3 → Rational) :
    (axisNormal axis).dot ⟨point 0, point 1, point 2⟩ = point axis := by
  have axes : ∀ index : Fin 3, index = 0 ∨ index = 1 ∨ index = 2 := by decide +kernel
  rcases axes axis with rfl | rfl | rfl
  · change 1 * point 0 + 0 * point 1 + 0 * point 2 = point 0
    ring1
  · change 0 * point 0 + 1 * point 1 + 0 * point 2 = point 1
    ring1
  · change 0 * point 0 + 0 * point 1 + 1 * point 2 = point 2
    ring1

set_option genInjectivity false in
/-- A strict gap on one original axis separates the two closed leaf boxes.

The direction records which original box lies lower on that axis. The
retained rational inequality also separates every pair of their tetrahedra.
-/
public inductive StrictGap (first last : Box) where
  /-- The first box lies below the last box on the original axis. -/
  | before (axis : Fin 3) (gap : (first.axis axis).upper < (last.axis axis).lower)
  /-- The last box lies below the first box on the original axis. -/
  | after (axis : Fin 3) (gap : (last.axis axis).upper < (first.axis axis).lower)

/-- Check the three original coordinate intervals for a strict gap in either direction. -/
public def strictGap? (first last : Box) : Option (StrictGap first last) :=
  ([0, 1, 2] : List (Fin 3)).findSome? fun axis =>
    if before : (first.axis axis).upper < (last.axis axis).lower then
      some (.before axis before)
    else if after : (last.axis axis).upper < (first.axis axis).lower then
      some (.after axis after)
    else none

/-- A missing list search result means no original occurrence produced a result. -/
private theorem findSome?_eq_none_at {Item Value : Type} (check : Item → Option Value) :
    ∀ (items : List Item) {item : Item}, item ∈ items → items.findSome? check = none → check item = none
  | [], _, absent, _ => nomatch absent
  | first :: rest, item, member, missing => by
    change (match check first with | some value => some value | none => rest.findSome? check) = none at missing
    cases read : check first with
    | some value => rw [read] at missing; cases missing
    | none =>
      rw [read] at missing
      cases member with
      | head => exact read
      | tail _ later => exact findSome?_eq_none_at check rest later missing

/-- The actual strict-gap scan finds a gap whenever any coordinate is strictly separating. -/
public theorem strictGap?_some {first last : Box} (witness : StrictGap first last) :
    ∃ found, strictGap? first last = some found := by
  cases read : strictGap? first last with
  | some found => exact ⟨found, rfl⟩
  | none =>
    let axes : List (Fin 3) := [0, 1, 2]
    have covered (axis : Fin 3) : axis ∈ axes := by
      change axis ∈ ([0, 1, 2] : List (Fin 3))
      have all : ∀ entry : Fin 3, entry = 0 ∨ entry = 1 ∨ entry = 2 := by decide +kernel
      rcases all axis with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    let check (axis : Fin 3) : Option (StrictGap first last) :=
      if before : (first.axis axis).upper < (last.axis axis).lower then some (.before axis before)
      else if after : (last.axis axis).upper < (first.axis axis).lower then some (.after axis after)
      else none
    have missing : axes.findSome? check = none := read
    cases witness with
    | before axis gap =>
      have absent := findSome?_eq_none_at check axes (covered axis) missing
      dsimp only [check] at absent
      rw [dite_eq_left gap] at absent
      cases absent
    | after axis gap =>
      have absent := findSome?_eq_none_at check axes (covered axis) missing
      dsimp only [check] at absent
      by_cases other : (first.axis axis).upper < (last.axis axis).lower
      · rw [dite_eq_left other] at absent
        cases absent
      · rw [dite_eq_right other, dite_eq_left gap] at absent
        cases absent

namespace StrictGap

variable {first last : Box}

/-- Read the midpoint plane oriented from the original first box to the original last box. -/
public def plane : StrictGap first last → Plane3 Rational
  | .before axis _ => ⟨axisNormal axis, -(((first.axis axis).upper + (last.axis axis).lower) / 2)⟩
  | .after axis _ => ⟨(axisNormal axis).neg, ((last.axis axis).upper + (first.axis axis).lower) / 2⟩

/-- An original vertex lies within its original box interval on the selected axis. -/
private theorem vertex_in_axis (box : Box) (cell : Fin 6) (axis : Fin 3) (vertex : Fin 4) :
    (box.axis axis).Contains (box.tetrahedronCoordinate cell axis vertex) := by
  have contained := box.tetrahedron_contains cell (Barycentric.vertex vertex) axis
  change (box.axis axis).Contains ((Barycentric.vertex vertex).affine (box.tetrahedronCoordinate cell axis))
    at contained
  rw [Barycentric.vertex_affine] at contained
  exact contained

/-- The unit normal reads one original coordinate of a tetrahedron vertex. -/
private theorem normal_vertex (box : Box) (cell : Fin 6) (axis : Fin 3) (vertex : Fin 4) :
    (axisNormal axis).dot (box.tetrahedronVertices cell vertex) = box.tetrahedronCoordinate cell axis vertex := by
  rw [box.tetrahedronVertices_eq]
  exact axisNormal_dot axis (fun coordinate => box.tetrahedronCoordinate cell coordinate vertex)

/-- The opposite unit normal reads the negated original coordinate. -/
private theorem negative_normal_vertex (box : Box) (cell : Fin 6) (axis : Fin 3) (vertex : Fin 4) :
    (axisNormal axis).neg.dot (box.tetrahedronVertices cell vertex) =
      -box.tetrahedronCoordinate cell axis vertex := by
  rw [← normal_vertex]
  unfold Vector3.dot Vector3.neg
  ring1

/-- The midpoint plane is strictly below zero on each original first vertex. -/
private theorem first_strict (saved : StrictGap first last) (left : Fin 6) (vertex : Fin 4) :
    saved.plane.normal.dot (first.tetrahedronVertices left vertex) + saved.plane.constant < 0 := by
  cases saved with
  | before axis gap =>
    let bounds : Bounds := ⟨(first.axis axis).upper, (last.axis axis).lower, gap.le⟩
    have lower := (vertex_in_axis first left axis vertex).2.trans_lt
      (lower_lt_midpoint bounds gap)
    change (axisNormal axis).dot (first.tetrahedronVertices left vertex) + -midpoint bounds < 0
    rw [normal_vertex, ← sub_eq_add_neg_direct]
    exact Arithmetic.sub_neg_direct lower
  | after axis gap =>
    let bounds : Bounds := ⟨(last.axis axis).upper, (first.axis axis).lower, gap.le⟩
    have upper := (midpoint_lt_upper bounds gap).trans_le
      (vertex_in_axis first left axis vertex).1
    change (axisNormal axis).neg.dot (first.tetrahedronVertices left vertex) +
      midpoint bounds < 0
    rw [negative_normal_vertex, add_comm, ← sub_eq_add_neg_direct]
    exact Arithmetic.sub_neg_direct upper

/-- The midpoint plane is strictly above zero on each original last vertex. -/
private theorem last_strict (saved : StrictGap first last) (right : Fin 6) (vertex : Fin 4) :
    0 < saved.plane.normal.dot (last.tetrahedronVertices right vertex) + saved.plane.constant := by
  cases saved with
  | before axis gap =>
    let bounds : Bounds := ⟨(first.axis axis).upper, (last.axis axis).lower, gap.le⟩
    have upper := (midpoint_lt_upper bounds gap).trans_le
      (vertex_in_axis last right axis vertex).1
    change 0 < (axisNormal axis).dot (last.tetrahedronVertices right vertex) + -midpoint bounds
    rw [normal_vertex, ← sub_eq_add_neg_direct]
    exact Arithmetic.sub_pos_direct upper
  | after axis gap =>
    let bounds : Bounds := ⟨(last.axis axis).upper, (first.axis axis).lower, gap.le⟩
    have lower := (vertex_in_axis last right axis vertex).2.trans_lt
      (lower_lt_midpoint bounds gap)
    change 0 < (axisNormal axis).neg.dot (last.tetrahedronVertices right vertex) +
      midpoint bounds
    rw [negative_normal_vertex, add_comm, ← sub_eq_add_neg_direct]
    exact Arithmetic.sub_pos_direct lower

/-- One checked leaf gap gives the empty common face of any two original tetrahedra of the leaves. -/
public def commonFace (saved : StrictGap first last) (left right : Fin 6) :
    CommonFace (first.tetrahedronVertices left) (last.tetrahedronVertices right) :=
  let separator : Separation (first.tetrahedronVertices left) (last.tetrahedronVertices right) :=
    ⟨saved.plane, fun vertex => (saved.first_strict left vertex).le,
      fun vertex => (saved.last_strict right vertex).le⟩
  ⟨Bijection.identity 4, (fun _ => false), (fun _ shared => nomatch shared),
    (fun vertex _ => ⟨separator, saved.first_strict left vertex⟩),
    (fun vertex _ => ⟨separator, saved.last_strict right vertex⟩)⟩

end StrictGap

/-- Generate a common-face proposal for every actual tetrahedron pair.

A strict gap between the two original leaf boxes supplies a single
candidate plane. All remaining pairs use the original vertex families
with the general finite search, and the usual verifier checks each result.
-/
public def automaticProposals (partition : Partition box) : Proposals partition :=
  let leaves := partition.leaves
  fun first last =>
    let left := leaves.get (divNat first)
    let right := leaves.get (divNat last)
    match strictGap? left right with
    | some gap => CommonFace.Proposal.separatedBy gap.plane
    | none => CommonFace.Proposal.automatic (vertices partition first) (vertices partition last)

/-- The retained entries at all 36 original tetrahedron pairs of two given leaves. -/
public abbrev LeafEntries (partition : Partition box)
    (first last : Fin partition.leaves.length) :=
  DependentVector fun pair : Fin (6 * 6) =>
    Entry partition (Fin.mkDivMod first (divNat pair)) (Fin.mkDivMod last (modNat pair))

set_option genInjectivity false in
/-- One pair of original leaf boxes accounts for all of its original tetrahedra.

A checked strict gap suffices for every tetrahedron pair in the block.
Every other block retains the original submitted planes and their outcomes
at all 36 exact local indices.
-/
public inductive LeafPair (partition : Partition box)
    (first last : Fin partition.leaves.length) where
  /-- The two original leaves are strictly separated along one coordinate. -/
  | separated (gap : StrictGap (partition.leaves.get first) (partition.leaves.get last))
  /-- The actual plane checks and outcomes for the original local pairs. -/
  | inspected (entries : LeafEntries partition first last)

namespace LeafPair

variable {partition : Partition box} {first last : Fin partition.leaves.length}

/-- A local pair is supported by the original strict gap or an accepted original outcome. -/
@[expose] public def Accepted (entry : LeafPair partition first last) (pair : Fin (6 * 6)) : Prop :=
  match entry with
  | .separated _ => True
  | .inspected rows => (rows.get pair).outcome.Accepted

/-- A strict block accounts for every pair and an inspected block must accept all original outcomes. -/
@[expose] public def Ready (entry : LeafPair partition first last) : Prop :=
  ∀ pair, entry.Accepted pair

/-- Check the whole block, obtaining all original local pair witnesses or one exact unresolved index. -/
public def verify (entry : LeafPair partition first last) : Check entry.Accepted :=
  match entry with
  | .separated _ => .valid fun _ => True.intro
  | .inspected rows => Check.check (fun pair => (rows.get pair).outcome.Accepted)

/-- Reuse the retained witness for the original local tetrahedra, constructing the empty face from the saved gap. -/
public def checkedFace (entry : LeafPair partition first last) (ready : entry.Ready)
    (left right : Fin 6) :
    CommonFace (vertices partition (Fin.mkDivMod first left)) (vertices partition (Fin.mkDivMod last right)) := by
  cases entry with
  | separated gap =>
    rw [vertices_mkDivMod, vertices_mkDivMod]
    exact gap.commonFace left right
  | inspected rows =>
    let pair := Fin.mkDivMod left right
    have face := ((rows.get pair).outcome.checkedFace (ready pair)).val
    change CommonFace (vertices partition (Fin.mkDivMod first (divNat (Fin.mkDivMod left right))))
      (vertices partition (Fin.mkDivMod last (modNat (Fin.mkDivMod left right)))) at face
    rw [divNat_mkDivMod, modNat_mkDivMod] at face
    exact face

end LeafPair

/-- The complete finite compressed automatic inspection of the original leaf partition. -/
public abbrev AutomaticInspection (partition : Partition box) :=
  DependentVector fun first : Fin partition.leaves.length =>
    DependentVector fun last : Fin partition.leaves.length => LeafPair partition first last

/-- Each coordinate is either the same interval or meets exactly at one original endpoint. -/
@[expose] public def ContactAxes (first last : Box) : Prop :=
  ∀ axis : Fin 3, first.axis axis = last.axis axis ∨
    (first.axis axis).upper = (last.axis axis).lower ∨ (last.axis axis).upper = (first.axis axis).lower

set_option genInjectivity false in
/-- The normalizer for two original leaf intervals meeting along one grid axis. -/
private structure ContactCoordinate where
  /-- The reference position is equal, above, or below in this order. -/
  relative : Fin 3
  /-- The slope of the affine reference coordinate on a common interval. -/
  scale : Rational
  /-- The offset of that reference coordinate or the fixed reference contact value. -/
  offset : Rational
  /-- The signed coefficient bringing original off-contact vertices farther apart. -/
  contactScale : Rational
  /-- The shift of the original contact reading to zero at the common boundary. -/
  contactOffset : Rational

/-- Normalize matching intervals and detect full endpoint contacts of positive-width intervals. -/
private def contactCoordinate (first last : Bounds) : Option ContactCoordinate :=
  let firstWidth := first.width
  let lastWidth := last.width
  if 0 < firstWidth ∧ 0 < lastWidth then
    if first.lower = last.lower ∧ first.upper = last.upper then
      some ⟨0, 1 / firstWidth, -first.lower / firstWidth, 0, 0⟩
    else if first.upper = last.lower then
      let width := min firstWidth lastWidth
      some ⟨1, 0, 1, 1 / width, -first.upper / width⟩
    else if last.upper = first.lower then
      let width := min firstWidth lastWidth
      some ⟨2, 0, 0, -1 / width, first.lower / width⟩
    else none
  else none

/-- A proper aligned axis has a result in the actual contact normalizer. -/
private theorem contactCoordinate_some {first last : Bounds}
    (firstProper : first.lower < first.upper) (lastProper : last.lower < last.upper)
    (aligned : first = last ∨ first.upper = last.lower ∨ last.upper = first.lower) :
    ∃ found, contactCoordinate first last = some found := by
  unfold contactCoordinate
  dsimp only
  rw [ite_eq_left ⟨Bounds.width_pos firstProper, Bounds.width_pos lastProper⟩]
  by_cases same : first.lower = last.lower ∧ first.upper = last.upper
  · rw [ite_eq_left same]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right same]
    by_cases before : first.upper = last.lower
    · rw [ite_eq_left before]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right before]
      rcases aligned with eq | eq | eq
      · exact (same ⟨congrArg Bounds.lower eq, congrArg Bounds.upper eq⟩).elim
      · exact (before eq).elim
      · rw [ite_eq_left eq]
        exact ⟨_, rfl⟩

/-- The actual normalized tag reads either the two equal endpoints or the indicated contact endpoint. -/
private theorem contactCoordinate_kind {first last : Bounds} {found : ContactCoordinate}
    (read : contactCoordinate first last = some found) :
    (found.relative = 0 ∧ first.lower = last.lower ∧ first.upper = last.upper) ∨
      (found.relative = 1 ∧ first.upper = last.lower) ∨
      (found.relative = 2 ∧ last.upper = first.lower) := by
  unfold contactCoordinate at read
  dsimp only at read
  by_cases proper : 0 < first.width ∧ 0 < last.width
  · rw [ite_eq_left proper] at read
    by_cases same : first.lower = last.lower ∧ first.upper = last.upper
    · rw [ite_eq_left same] at read
      cases read
      exact .inl ⟨rfl, same⟩
    · rw [ite_eq_right same] at read
      by_cases before : first.upper = last.lower
      · rw [ite_eq_left before] at read
        cases read
        exact .inr (.inl ⟨rfl, before⟩)
      · rw [ite_eq_right before] at read
        by_cases after : last.upper = first.lower
        · rw [ite_eq_left after] at read
          cases read
          exact .inr (.inr ⟨rfl, after⟩)
        · rw [ite_eq_right after] at read
          cases read
  · rw [ite_eq_right proper] at read
    cases read

/-- Read one of the two endpoints of a coordinate interval. -/
private def boundEndpoint (interval : Bounds) (upper : Bool) : Rational :=
  if upper then interval.upper else interval.lower

/-- Read the original box endpoint through its actual axis interval. -/
private theorem endpoint_bound_read (leaf : Box) (axis : Fin 3) (upper : Bool) :
    leaf.endpoint axis upper = boundEndpoint (leaf.axis axis) upper := by
  cases upper
  · exact leaf.endpoint_lower axis
  · exact leaf.endpoint_upper axis

/-- Restore each reference endpoint to the corresponding common physical coordinate. -/
private def restoreEndpoint (first last : Bounds) (point : Rational) : Rational :=
  if point = 0 then first.lower else if point = 1 then first.upper
  else if point = 2 then last.upper else last.lower

/-- Read the reference coordinate of an original endpoint of either interval. -/
private def normalizeEndpoint (first last : Bounds) (point : Rational) : Rational :=
  if point = first.lower then 0 else if point = first.upper then 1
  else if point = last.upper then 2 else -1

/-- Restoring either first reference endpoint gives its first original endpoint. -/
private theorem restoreEndpoint_first (first last : Bounds) (upper : Bool) :
    boundEndpoint first upper =
      restoreEndpoint first last (boundEndpoint (ContactReference.interval 0) upper) := by
  cases upper
  · exact (ite_eq_left rfl).symm
  · change first.upper = restoreEndpoint first last 1
    unfold restoreEndpoint
    rw [ite_eq_right (by decide +kernel : (1 : Rational) ≠ 0), ite_eq_left rfl]

/-- Normalizing either first original endpoint gives its fixed reference endpoint. -/
private theorem normalizeEndpoint_first {first last : Bounds}
    (proper : first.lower < first.upper) (upper : Bool) :
    boundEndpoint (ContactReference.interval 0) upper =
      normalizeEndpoint first last (boundEndpoint first upper) := by
  cases upper
  · exact (ite_eq_left rfl).symm
  · change (1 : Rational) = normalizeEndpoint first last first.upper
    unfold normalizeEndpoint
    rw [ite_eq_right proper.ne', ite_eq_left rfl]

/-- Restoring either last reference endpoint gives its actual original endpoint under the chosen contact tag. -/
private theorem restoreEndpoint_last {first last : Bounds} {found : ContactCoordinate}
    (read : contactCoordinate first last = some found) (upper : Bool) :
    boundEndpoint last upper =
      restoreEndpoint first last (boundEndpoint (ContactReference.interval found.relative) upper) := by
  rcases contactCoordinate_kind read with ⟨reference, lower, higher⟩ | ⟨reference, before⟩ | ⟨reference, after⟩
  · rw [reference, ← restoreEndpoint_first first last upper]
    cases upper
    · exact lower.symm
    · exact higher.symm
  · rw [reference]
    cases upper
    · exact before.symm.trans (restoreEndpoint_first first last true)
    · change last.upper = restoreEndpoint first last 2
      unfold restoreEndpoint
      rw [ite_eq_right (by decide +kernel : (2 : Rational) ≠ 0),
        ite_eq_right (by decide +kernel : (2 : Rational) ≠ 1), ite_eq_left rfl]
  · rw [reference]
    cases upper
    · change last.lower = restoreEndpoint first last (-1)
      unfold restoreEndpoint
      rw [ite_eq_right (by decide +kernel : (-1 : Rational) ≠ 0),
        ite_eq_right (by decide +kernel : (-1 : Rational) ≠ 1),
        ite_eq_right (by decide +kernel : (-1 : Rational) ≠ 2)]
    · exact after.trans (restoreEndpoint_first first last false)

/-- Normalizing either last original endpoint gives the endpoint selected by the actual contact tag. -/
private theorem normalizeEndpoint_last {first last : Bounds} {found : ContactCoordinate}
    (firstProper : first.lower < first.upper) (lastProper : last.lower < last.upper)
    (read : contactCoordinate first last = some found) (upper : Bool) :
    boundEndpoint (ContactReference.interval found.relative) upper =
      normalizeEndpoint first last (boundEndpoint last upper) := by
  rcases contactCoordinate_kind read with ⟨reference, lower, higher⟩ | ⟨reference, before⟩ | ⟨reference, after⟩
  · rw [reference, normalizeEndpoint_first firstProper upper]
    congr 1
    cases upper
    · exact lower
    · exact higher
  · rw [reference]
    cases upper
    · have normalized := normalizeEndpoint_first (last := last) firstProper true
      change (1 : Rational) = normalizeEndpoint first last first.upper at normalized
      change (1 : Rational) = normalizeEndpoint first last last.lower
      exact normalized.trans (congrArg (normalizeEndpoint first last) before)
    · change (2 : Rational) = normalizeEndpoint first last last.upper
      have gap : first.upper < last.upper := before ▸ lastProper
      unfold normalizeEndpoint
      rw [ite_eq_right (firstProper.trans gap).ne', ite_eq_right gap.ne', ite_eq_left rfl]
  · rw [reference]
    cases upper
    · change (-1 : Rational) = normalizeEndpoint first last last.lower
      have gap : last.lower < first.lower := after ▸ lastProper
      unfold normalizeEndpoint
      rw [ite_eq_right gap.ne, ite_eq_right (gap.trans firstProper).ne, ite_eq_right lastProper.ne]
    · have normalized := normalizeEndpoint_first (last := last) firstProper false
      change (0 : Rational) = normalizeEndpoint first last first.lower at normalized
      change (0 : Rational) = normalizeEndpoint first last last.upper
      exact normalized.trans (congrArg (normalizeEndpoint first last) after.symm)

/-- Reindexing three coordinate maps reads every original tetrahedral corner. -/
private theorem tetrahedronVertices_map {source target : Box} (mapping : Fin 3 → Rational → Rational)
    (endpoints : ∀ axis upper, target.endpoint axis upper = mapping axis (source.endpoint axis upper))
    (cell : Fin 6) (vertex : Fin 4) :
    target.tetrahedronVertices cell vertex =
      ⟨mapping 0 (source.tetrahedronVertices cell vertex).t,
        mapping 1 (source.tetrahedronVertices cell vertex).r,
        mapping 2 (source.tetrahedronVertices cell vertex).s⟩ := by
  have read := target.tetrahedronVertices_eq cell vertex
  rw [tetrahedronCoordinate_transport mapping endpoints cell 0 vertex,
    tetrahedronCoordinate_transport mapping endpoints cell 1 vertex,
    tetrahedronCoordinate_transport mapping endpoints cell 2 vertex] at read
  rw [source.tetrahedronVertices_eq cell vertex]
  exact read

/-- The computed unit pattern preserves and reflects every equality of actual original tetrahedral vertices.

The same coordinate map applies to both original boxes. Restoring both
unit vertex banks recovers their original positions even if touching
intervals have different widths.
-/
private theorem referenceVertices_match {first last : Box}
    (firstProper : first.Proper) (lastProper : last.Proper) {x y z : ContactCoordinate}
    (readX : contactCoordinate (first.axis 0) (last.axis 0) = some x)
    (readY : contactCoordinate (first.axis 1) (last.axis 1) = some y)
    (readZ : contactCoordinate (first.axis 2) (last.axis 2) = some z)
    (left right : Fin 6) (a b : Fin 4) :
    ContactReference.firstBox.tetrahedronVertices left a =
      (ContactReference.lastBox x.relative y.relative z.relative).tetrahedronVertices right b ↔
    first.tetrahedronVertices left a = last.tetrahedronVertices right b := by
  let reference := ContactReference.lastBox x.relative y.relative z.relative
  let restore (axis : Fin 3) := restoreEndpoint (first.axis axis) (last.axis axis)
  let normalize (axis : Fin 3) := normalizeEndpoint (first.axis axis) (last.axis axis)
  have axes : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  let selected : Fin 3 → ContactCoordinate := Fin.cases x (Fin.cases y (fun _ => z))
  have read (axis : Fin 3) : contactCoordinate (first.axis axis) (last.axis axis) =
      some (selected axis) := by
    rcases axes axis with equal | equal | equal <;> subst axis
    · exact readX
    · exact readY
    · exact readZ
  have referenceAxis (axis : Fin 3) : reference.axis axis =
      ContactReference.interval (selected axis).relative := by
    rcases axes axis with equal | equal | equal <;> subst axis <;> rfl
  have restoreFirst (axis : Fin 3) (upper : Bool) :
      first.endpoint axis upper = restore axis (ContactReference.firstBox.endpoint axis upper) := by
    rw [endpoint_bound_read first axis upper, endpoint_bound_read ContactReference.firstBox axis upper]
    exact restoreEndpoint_first _ _ upper
  have restoreLast (axis : Fin 3) (upper : Bool) :
      last.endpoint axis upper = restore axis (reference.endpoint axis upper) := by
    rw [endpoint_bound_read last axis upper, endpoint_bound_read reference axis upper, referenceAxis]
    exact restoreEndpoint_last (read axis) upper
  have normalizeFirst (axis : Fin 3) (upper : Bool) :
      ContactReference.firstBox.endpoint axis upper = normalize axis (first.endpoint axis upper) := by
    rw [endpoint_bound_read first axis upper, endpoint_bound_read ContactReference.firstBox axis upper]
    exact normalizeEndpoint_first (firstProper axis) upper
  have normalizeLast (axis : Fin 3) (upper : Bool) :
      reference.endpoint axis upper = normalize axis (last.endpoint axis upper) := by
    rw [endpoint_bound_read last axis upper, endpoint_bound_read reference axis upper, referenceAxis]
    exact normalizeEndpoint_last (firstProper axis) (lastProper axis) (read axis) upper
  constructor
  · intro matched
    rw [tetrahedronVertices_map restore restoreFirst left a, tetrahedronVertices_map restore restoreLast right b,
      matched]
  · intro matched
    rw [tetrahedronVertices_map normalize normalizeFirst left a,
      tetrahedronVertices_map normalize normalizeLast right b, matched]

/-- The reference coordinate read by the actual transported plane. -/
private def ContactCoordinate.reference (saved : ContactCoordinate) (point : Rational) : Rational :=
  saved.scale * point + saved.offset

/-- The signed off-contact coordinate read by the actual transported plane. -/
private def ContactCoordinate.penalty (saved : ContactCoordinate) (point : Rational) : Rational :=
  saved.contactScale * point + saved.contactOffset

/-- A coincident coordinate reads exactly zero or one at each original endpoint. -/
private theorem scaledEndpoint (source : Bounds) (positive : 0 < source.width) (upper : Bool) :
    (1 / source.width) * boundEndpoint source upper + -source.lower / source.width =
      boundEndpoint (ContactReference.interval 0) upper := by
  rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct (-source.lower)]
  cases upper
  · change (1 * source.width⁻¹) * source.lower + -source.lower * source.width⁻¹ = 0
    ring1
  · change (1 * source.width⁻¹) * source.upper + -source.lower * source.width⁻¹ = 1
    calc
      _ = source.width * source.width⁻¹ := by unfold Bounds.width; ring1
      _ = 1 := Fraction.Field.mul_inv_cancel _ positive.ne'

/-- Either proper original width is at least the minimum used by the actual contact plane. -/
private theorem width_charge {width minimum : Rational}
    (positive : 0 < minimum) (bounded : minimum ≤ width) :
    (1 ≤ width / minimum) ∧ (-width / minimum ≤ -1) := by
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos positive).mpr
    rw [one_mul]
    exact bounded
  · apply (Fraction.Order.Field.div_le_iff_pos positive).mpr
    calc
      -width ≤ -minimum := Arithmetic.neg_le_neg_direct bounded
      _ = -1 * minimum := by ring1

/-- The forward contact coefficient is exactly the gap divided by the smaller width. -/
private theorem forwardPenalty (point contact width : Rational) :
    (1 / width) * point + -contact / width = (point - contact) / width := by
  rw [Fraction.Field.div_eq_mul_inv_direct 1, Fraction.Field.div_eq_mul_inv_direct (-contact),
    Fraction.Field.div_eq_mul_inv_direct (point - contact)]
  ring1

/-- The backward contact coefficient is exactly the reversed gap divided by the smaller width. -/
private theorem backwardPenalty (point contact width : Rational) :
    (-1 / width) * point + contact / width = (contact - point) / width := by
  rw [Fraction.Field.div_eq_mul_inv_direct (-1), Fraction.Field.div_eq_mul_inv_direct contact,
    Fraction.Field.div_eq_mul_inv_direct (contact - point)]
  ring1

/-- Near an actual contact, this coordinate agrees with the original unit vertex.

Away from a contact the penalty has absolute size at least one with
the appropriate orientation. This bound uses the minimum of the two
positive original widths.
-/
private theorem contactEndpoint_read {first last : Bounds} {saved : ContactCoordinate}
    (read : contactCoordinate first last = some saved) :
    (∀ upper,
      let point := boundEndpoint first upper
      let reference := saved.reference point
      let penalty := saved.penalty point
      (reference = 0 ∨ reference = 1) ∧
        (penalty ≤ -1 ∨ (penalty = 0 ∧ reference = boundEndpoint (ContactReference.interval 0) upper))) ∧
    (∀ upper,
      let point := boundEndpoint last upper
      let reference := saved.reference point
      let penalty := saved.penalty point
      (reference = 0 ∨ reference = 1) ∧
        (1 ≤ penalty ∨ (penalty = 0 ∧
           reference = boundEndpoint (ContactReference.interval saved.relative) upper))) := by
  unfold contactCoordinate at read
  dsimp only at read
  by_cases proper : 0 < first.width ∧ 0 < last.width
  · rw [ite_eq_left proper] at read
    by_cases same : first.lower = last.lower ∧ first.upper = last.upper
    · rw [ite_eq_left same] at read
      cases read
      have endpoints (upper : Bool) : boundEndpoint last upper = boundEndpoint first upper := by
        cases upper
        · exact same.1.symm
        · exact same.2.symm
      have unit (upper : Bool) :
          boundEndpoint (ContactReference.interval 0) upper = 0 ∨
            boundEndpoint (ContactReference.interval 0) upper = 1 := by
        cases upper
        · exact .inl rfl
        · exact .inr rfl
      have reading (upper : Bool) :
          ContactCoordinate.reference ⟨0, 1 / first.width, -first.lower / first.width, 0, 0⟩
              (boundEndpoint first upper) = boundEndpoint (ContactReference.interval 0) upper :=
        scaledEndpoint first proper.1 upper
      constructor
      · intro upper
        refine ⟨(reading upper).symm ▸ unit upper, .inr ⟨?_, reading upper⟩⟩
        dsimp only [ContactCoordinate.penalty]
        ring1
      · intro upper
        have restored := (congrArg (ContactCoordinate.reference
          ⟨0, 1 / first.width, -first.lower / first.width, 0, 0⟩) (endpoints upper)).trans (reading upper)
        refine ⟨restored.symm ▸ unit upper, .inr ⟨?_, restored⟩⟩
        dsimp only [ContactCoordinate.penalty]
        ring1
    · rw [ite_eq_right same] at read
      let width := min first.width last.width
      have widthPositive : 0 < width := Basic.lt_min proper.1 proper.2
      have leftWide := width_charge widthPositive (Basic.min_le_left first.width last.width)
      have rightWide := width_charge widthPositive (Basic.min_le_right first.width last.width)
      by_cases before : first.upper = last.lower
      · rw [ite_eq_left before] at read
        cases read
        have penalty (point : Rational) :
            ContactCoordinate.penalty ⟨1, 0, 1, 1 / width, -first.upper / width⟩ point =
              (point - first.upper) / width := forwardPenalty _ _ _
        have firstOff : (first.lower - first.upper) / width ≤ -1 := by
          have opposite : first.lower - first.upper = -first.width := by unfold Bounds.width; ring1
          rw [opposite]
          exact leftWide.2
        have lastOff : 1 ≤ (last.upper - first.upper) / width := by
          rw [before]
          exact rightWide.1
        have contact : (first.upper - first.upper) / width = 0 := by
          rw [Fraction.Field.div_eq_mul_inv_direct]
          ring1
        constructor
        · intro upper
          have norm : ContactCoordinate.reference ⟨1, 0, 1, 1 / width, -first.upper / width⟩
              (boundEndpoint first upper) = 1 := by
            dsimp only [ContactCoordinate.reference]
            ring1
          refine ⟨.inr norm, ?_⟩
          rw [penalty]
          cases upper
          · exact .inl firstOff
          · exact .inr ⟨contact, norm⟩
        · intro upper
          have norm : ContactCoordinate.reference ⟨1, 0, 1, 1 / width, -first.upper / width⟩
              (boundEndpoint last upper) = 1 := by
            dsimp only [ContactCoordinate.reference]
            ring1
          refine ⟨.inr norm, ?_⟩
          rw [penalty]
          cases upper
          · have atContact : (last.lower - first.upper) / width = 0 :=
              (congrArg (fun point => (point - first.upper) / width) before.symm).trans contact
            exact .inr ⟨atContact, norm⟩
          · exact .inl lastOff
      · rw [ite_eq_right before] at read
        by_cases after : last.upper = first.lower
        · rw [ite_eq_left after] at read
          cases read
          have penalty (point : Rational) :
              ContactCoordinate.penalty ⟨2, 0, 0, -1 / width, first.lower / width⟩ point =
                (first.lower - point) / width := backwardPenalty _ _ _
          have firstOff : (first.lower - first.upper) / width ≤ -1 := by
            have opposite : first.lower - first.upper = -first.width := by unfold Bounds.width; ring1
            rw [opposite]
            exact leftWide.2
          have lastOff : 1 ≤ (first.lower - last.lower) / width := by
            rw [← after]
            exact rightWide.1
          have contact : (first.lower - first.lower) / width = 0 := by
            rw [Fraction.Field.div_eq_mul_inv_direct]
            ring1
          constructor
          · intro upper
            have norm : ContactCoordinate.reference ⟨2, 0, 0, -1 / width, first.lower / width⟩
                (boundEndpoint first upper) = 0 := by
              dsimp only [ContactCoordinate.reference]
              ring1
            refine ⟨.inl norm, ?_⟩
            rw [penalty]
            cases upper
            · exact .inr ⟨contact, norm⟩
            · exact .inl firstOff
          · intro upper
            have norm : ContactCoordinate.reference ⟨2, 0, 0, -1 / width, first.lower / width⟩
                (boundEndpoint last upper) = 0 := by
              dsimp only [ContactCoordinate.reference]
              ring1
            refine ⟨.inl norm, ?_⟩
            rw [penalty]
            cases upper
            · exact .inl lastOff
            · have atContact : (first.lower - last.upper) / width = 0 :=
                (congrArg (fun point => (first.lower - point) / width) after).trans contact
              exact .inr ⟨atContact, norm⟩
        · rw [ite_eq_right after] at read
          cases read
  · rw [ite_eq_right proper] at read
    cases read

/-- A scalar is bounded on both sides by its absolute value. -/
private theorem value_abs_bound (value : Rational) :
    -Fraction.abs value ≤ value ∧ value ≤ Fraction.abs value := by
  rcases Basic.le_total 0 value with positive | negative
  · rw [abs_of_nonnegative positive]
    refine ⟨?_, le_refl _⟩
    have lower := Arithmetic.neg_le_neg_direct positive
    rw [neg_zero] at lower
    exact lower.trans positive
  · rw [abs_of_nonpositive negative, neg_neg]
    refine ⟨le_refl _, ?_⟩
    have upper := Arithmetic.neg_le_neg_direct negative
    rw [neg_zero] at upper
    exact negative.trans upper

/-- A zero-or-one coordinate multiplies a coefficient by magnitude at most its absolute value. -/
private theorem unit_product_bound (coefficient value : Rational) (unit : value = 0 ∨ value = 1) :
    -Fraction.abs coefficient ≤ coefficient * value ∧ coefficient * value ≤ Fraction.abs coefficient := by
  rcases unit with zero | one
  · rw [zero, mul_zero]
    have nonnegative := Arithmetic.abs_nonneg_direct coefficient
    have nonpositive := Arithmetic.neg_le_neg_direct nonnegative
    rw [neg_zero] at nonpositive
    exact ⟨nonpositive, nonnegative⟩
  · rw [one, mul_one]
    exact value_abs_bound coefficient

/-- The retained unit box coefficient magnitude is positive and strictly bounds all its corner readings. -/
private theorem planeMagnitude_bounds (plane : Plane3 Rational) (point : Vector3 Rational)
    (tUnit : point.t = 0 ∨ point.t = 1) (rUnit : point.r = 0 ∨ point.r = 1)
    (sUnit : point.s = 0 ∨ point.s = 1) :
    -ContactReference.magnitude plane < ContactReference.reading plane point ∧
      ContactReference.reading plane point < ContactReference.magnitude plane := by
  let magnitude := Fraction.abs plane.normal.t + Fraction.abs plane.normal.r +
    Fraction.abs plane.normal.s + Fraction.abs plane.constant
  have magnitude_eq : ContactReference.magnitude plane = 1 + magnitude := by
    unfold ContactReference.magnitude magnitude
    ring1
  have strict : magnitude < ContactReference.magnitude plane := by
    rw [magnitude_eq]
    have raised := Arithmetic.add_lt_add_right_direct (by decide +kernel : (0 : Rational) < 1) magnitude
    rwa [zero_add] at raised
  have tBound := unit_product_bound plane.normal.t point.t tUnit
  have rBound := unit_product_bound plane.normal.r point.r rUnit
  have sBound := unit_product_bound plane.normal.s point.s sUnit
  have cBound := value_abs_bound plane.constant
  have upper := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct tBound.2 rBound.2) sBound.2) cBound.2
  have lower := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct
    (Arithmetic.add_le_add_direct tBound.1 rBound.1) sBound.1) cBound.1
  have opposite : -magnitude = -Fraction.abs plane.normal.t + -Fraction.abs plane.normal.r +
      -Fraction.abs plane.normal.s + -Fraction.abs plane.constant := by
    unfold magnitude
    ring1
  rw [← opposite] at lower
  exact ⟨(Arithmetic.neg_lt_neg_direct strict).trans_le lower, upper.trans_lt strict⟩

/-- A unit or zero contribution is nonnegative, and one unit contribution pays for the three-axis sum. -/
private theorem sum_charge {a b c : Rational} (aSide : 1 ≤ a ∨ a = 0)
    (bSide : 1 ≤ b ∨ b = 0) (cSide : 1 ≤ c ∨ c = 0) :
    1 ≤ a + b + c ∨ (a = 0 ∧ b = 0 ∧ c = 0) := by
  have onePositive : (0 : Rational) ≤ 1 := by decide +kernel
  have nonnegative {value : Rational} (side : 1 ≤ value ∨ value = 0) : 0 ≤ value := by
    rcases side with charged | zero
    · exact onePositive.trans charged
    · rw [zero]
  rcases aSide with aCharge | aZero
  · left
    have pay := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct aCharge (nonnegative bSide))
      (nonnegative cSide)
    rwa [add_zero, add_zero] at pay
  · rcases bSide with bCharge | bZero
    · left
      have pay := Arithmetic.add_le_add_direct (Arithmetic.add_le_add_direct (nonnegative (.inr aZero)) bCharge)
        (nonnegative cSide)
      rwa [zero_add, add_zero] at pay
    · rcases cSide with cCharge | cZero
      · left
        rw [aZero, bZero, zero_add, zero_add]
        exact cCharge
      · exact .inr ⟨aZero, bZero, cZero⟩

/-- Read the exact reference-coordinate portion of the moved plane at an original vertex. -/
private def referencePoint (x y z : ContactCoordinate) (point : Vector3 Rational) : Vector3 Rational :=
  ⟨x.reference point.t, y.reference point.r, z.reference point.s⟩

/-- Add the three actual signed off-contact readings at an original vertex. -/
private def contactPenalty (x y z : ContactCoordinate) (point : Vector3 Rational) : Rational :=
  x.penalty point.t + y.penalty point.r + z.penalty point.s

/-- Retain the 27 original relative unit patterns and 36 candidate cell pairs per pattern. -/
private def contactProposals :=
  vectorOfFn fun x : Fin 3 => vectorOfFn fun y : Fin 3 => vectorOfFn fun z : Fin 3 =>
    vectorOfFn fun left : Fin 6 => vectorOfFn (ContactReference.proposal x y z left)

/-- Read the retained proposal on the exact three normalized pattern indices. -/
private def contactCandidate (x y z : ContactCoordinate) (left right : Fin 6) : ContactReference.Proposal :=
  ((((contactProposals.get x.relative).get y.relative).get z.relative).get left).get right

/-- The finite reference bank lookup reads the exact original pattern proposal. -/
private theorem contactCandidate_eq (x y z : ContactCoordinate) (left right : Fin 6) :
    contactCandidate x y z left right = ContactReference.proposal x.relative y.relative z.relative left right := by
  unfold contactCandidate contactProposals
  repeat rw [Purelib.Data.Vector.Basic.vectorOfFn_apply]

/-- Normalize the same three original axes read by the contact candidate. -/
private def contactCoordinates (first last : Box) :
    Option (ContactCoordinate × ContactCoordinate × ContactCoordinate) := do
  let x ← contactCoordinate (first.axis 0) (last.axis 0)
  let y ← contactCoordinate (first.axis 1) (last.axis 1)
  let z ← contactCoordinate (first.axis 2) (last.axis 2)
  return (x, y, z)

/-- Coordinatewise alignment ensures that the actual proposal lookup has all three relative indices. -/
private theorem contactCoordinates_some {first last : Box}
    (firstProper : first.Proper) (lastProper : last.Proper) (touch : ContactAxes first last) :
    ∃ x y z, contactCoordinates first last = some (x, y, z) := by
  obtain ⟨x, readX⟩ := contactCoordinate_some (firstProper 0) (lastProper 0) (touch 0)
  obtain ⟨y, readY⟩ := contactCoordinate_some (firstProper 1) (lastProper 1) (touch 1)
  obtain ⟨z, readZ⟩ := contactCoordinate_some (firstProper 2) (lastProper 2) (touch 2)
  refine ⟨x, y, z, ?_⟩
  unfold contactCoordinates
  rw [readX, readY, readZ]
  rfl

/-- Exact original normalizer readback for each of the three selected unit tags. -/
private theorem contactCoordinates_read {first last : Box} {x y z : ContactCoordinate}
    (read : contactCoordinates first last = some (x, y, z)) :
    contactCoordinate (first.axis 0) (last.axis 0) = some x ∧
    contactCoordinate (first.axis 1) (last.axis 1) = some y ∧
    contactCoordinate (first.axis 2) (last.axis 2) = some z := by
  unfold contactCoordinates at read
  cases readX : contactCoordinate (first.axis 0) (last.axis 0) with
  | none => rw [readX] at read; cases read
  | some foundX =>
    cases readY : contactCoordinate (first.axis 1) (last.axis 1) with
    | none => rw [readX, readY] at read; cases read
    | some foundY =>
      cases readZ : contactCoordinate (first.axis 2) (last.axis 2) with
      | none => rw [readX, readY, readZ] at read; cases read
      | some foundZ =>
        rw [readX, readY, readZ] at read
        cases read
        exact ⟨rfl, rfl, rfl⟩

/-- Move a reference proposal to the original boxes, then let the exact checker validate it.

On the contact face each offset agrees with its reference value. Away from
that face a larger positive multiple of the original contact reading gives
the two strict directions, even with unequal original interval widths.
-/
private def contactProposal {leftVertices rightVertices : Fin 4 → Vector3 Rational}
    (saved : ContactReference.Proposal) (x y z : ContactCoordinate) : CommonFace.Proposal leftVertices rightVertices :=
  let reference := saved.plane.normal
  let offset := saved.plane.constant + reference.t * x.offset + reference.r * y.offset + reference.s * z.offset
  let coefficient := fun (component : Rational) (axis : ContactCoordinate) =>
    component * axis.scale + saved.magnitude * axis.contactScale
  let normal := ⟨coefficient reference.t x, coefficient reference.r y, coefficient reference.s z⟩
  let constant := offset + saved.magnitude * (x.contactOffset + y.contactOffset + z.contactOffset)
  ⟨saved.order, saved.shared, 1, fun _ => ⟨normal, constant⟩⟩

/-- The transported plane reading is the unit reading plus its exact magnitude-scaled penalty. -/
private theorem contactProposal_read {first last : Fin 4 → Vector3 Rational}
    (saved : ContactReference.Proposal) (x y z : ContactCoordinate) (point : Vector3 Rational) :
    let proposal := contactProposal (leftVertices := first) (rightVertices := last) saved x y z
    ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩) point =
      ContactReference.reading saved.plane (referencePoint x y z point) +
        saved.magnitude * contactPenalty x y z point := by
  dsimp only [ContactReference.reading, contactProposal, Vector3.dot, referencePoint, ContactCoordinate.reference,
    contactPenalty, ContactCoordinate.penalty]
  ring1

/-- Lift exact endpoint charges and reference values to an actual staircase vertex.

The common sign is minus one on the first side and one on the last.
Away from the contact, at least one coordinate pays a unit signed
penalty. Otherwise all three recover the original reference vertex.
-/
private theorem contactVertex_read (source reference : Box) (x y z : ContactCoordinate)
    (sign : Rational) (cell : Fin 6) (vertex : Fin 4)
    (endpoints : ∀ axis upper,
      let coordinate : ContactCoordinate := Fin.cases x (Fin.cases y (fun _ => z)) axis
      let point := source.endpoint axis upper
      let normal := coordinate.reference point
      (normal = 0 ∨ normal = 1) ∧ (1 ≤ sign * coordinate.penalty point ∨
        (coordinate.penalty point = 0 ∧ normal = reference.endpoint axis upper))) :
    let point := source.tetrahedronVertices cell vertex
    let normal := referencePoint x y z point
    (normal.t = 0 ∨ normal.t = 1) ∧ (normal.r = 0 ∨ normal.r = 1) ∧
      (normal.s = 0 ∨ normal.s = 1) ∧ (1 ≤ sign * contactPenalty x y z point ∨
        (contactPenalty x y z point = 0 ∧ normal = reference.tetrahedronVertices cell vertex)) := by
  let coordinate : Fin 3 → ContactCoordinate := Fin.cases x (Fin.cases y (fun _ => z))
  have atVertex (axis : Fin 3) :
      let point := source.tetrahedronCoordinate cell axis vertex
      let normal := (coordinate axis).reference point
      (normal = 0 ∨ normal = 1) ∧ (1 ≤ sign * (coordinate axis).penalty point ∨
        ((coordinate axis).penalty point = 0 ∧ normal = reference.tetrahedronCoordinate cell axis vertex)) := by
    obtain ⟨upper, chosen⟩ := tetrahedronCoordinate_chooseEndpoint cell axis vertex
    dsimp only
    rw [chosen source, chosen reference]
    exact endpoints axis upper
  have tRead := atVertex 0
  have rRead := atVertex 1
  have sRead := atVertex 2
  let t := source.tetrahedronCoordinate cell 0 vertex
  let r := source.tetrahedronCoordinate cell 1 vertex
  let s := source.tetrahedronCoordinate cell 2 vertex
  have charge (saved : ContactCoordinate) (value unit : Rational)
      (read : 1 ≤ sign * saved.penalty value ∨
        (saved.penalty value = 0 ∧ saved.reference value = unit)) :
      1 ≤ sign * saved.penalty value ∨ sign * saved.penalty value = 0 := by
    rcases read with away | near
    · exact .inl away
    · right
      rw [near.1, mul_zero]
  have sum := sum_charge (charge x t _ tRead.2) (charge y r _ rRead.2) (charge z s _ sRead.2)
  have nonzero {value : Rational} (zero : value = 0) (unit : 1 ≤ value) : False := by
    rw [zero] at unit
    exact (by decide +kernel : ¬ (1 : Rational) ≤ 0) unit
  have near (saved : ContactCoordinate) (value unit : Rational) (zero : sign * saved.penalty value = 0)
      (read : 1 ≤ sign * saved.penalty value ∨
        (saved.penalty value = 0 ∧ saved.reference value = unit)) :
      saved.penalty value = 0 ∧ saved.reference value = unit := by
    rcases read with away | near
    · exact (nonzero zero away).elim
    · exact near
  dsimp only
  rw [source.tetrahedronVertices_eq cell vertex, reference.tetrahedronVertices_eq cell vertex]
  refine ⟨tRead.1, rRead.1, sRead.1, ?_⟩
  rcases sum with away | ⟨tZero, rZero, sZero⟩
  · left
    exact away.trans_eq (by unfold contactPenalty t r s; dsimp only; ring1)
  · have tContact := near x t _ tZero tRead.2
    have rContact := near y r _ rZero rRead.2
    have sContact := near z s _ sZero sRead.2
    right
    constructor
    · change x.penalty t + y.penalty r + z.penalty s = 0
      rw [tContact.1, rContact.1, sContact.1, zero_add, zero_add]
    · change (⟨x.reference t, y.reference r, z.reference s⟩ : Vector3 Rational) = _
      rw [tContact.2, rContact.2, sContact.2]

/-- A magnitude-scaled negative charge strictly dominates any unit reference corner reading. -/
private theorem first_charge_strict (reading magnitude charge : Rational)
    (positive : 0 < magnitude) (inside : reading < magnitude) (away : 1 ≤ -1 * charge) :
    reading + magnitude * charge < 0 := by
  have bounded : charge ≤ -1 := by
    have reverse := Arithmetic.neg_le_neg_direct away
    exact (by ring1 : charge = -(-1 * charge)).trans_le reverse
  calc
    _ ≤ reading + magnitude * (-1) :=
      Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded positive.le)
    _ < magnitude + magnitude * (-1) := Arithmetic.add_lt_add_right_direct inside _
    _ = 0 := by ring1

/-- A magnitude-scaled positive charge strictly dominates any unit reference corner reading. -/
private theorem last_charge_strict (reading magnitude charge : Rational)
    (positive : 0 < magnitude) (inside : -magnitude < reading) (away : 1 ≤ 1 * charge) :
    0 < reading + magnitude * charge := by
  rw [one_mul] at away
  calc
    _ = -magnitude + magnitude * 1 := by ring1
    _ < reading + magnitude * 1 := Arithmetic.add_lt_add_right_direct inside _
    _ ≤ reading + magnitude * charge :=
      Arithmetic.add_le_add_direct (le_refl _) (Arithmetic.mul_le_mul_of_nonneg_left_direct away positive.le)

attribute [local irreducible] ContactReference.proposal in
/-- Transport the reference signs to both original tetrahedra, using the actual submitted moved plane.

A contact vertex has exactly its reference reading. At any vertex off
the contact, the strict signed penalty dominates its unit reading by
the retained coefficient magnitude.
-/
private theorem contactProposal_signs {first last : Box} {x y z : ContactCoordinate}
    (readX : contactCoordinate (first.axis 0) (last.axis 0) = some x)
    (readY : contactCoordinate (first.axis 1) (last.axis 1) = some y)
    (readZ : contactCoordinate (first.axis 2) (last.axis 2) = some z)
    (left right : Fin 6) (source : ContactReference.signed x.relative y.relative z.relative left right) :
    let saved := contactCandidate x y z left right
    let proposal := contactProposal (leftVertices := first.tetrahedronVertices left)
      (rightVertices := last.tetrahedronVertices right) saved x y z
    ∀ slot,
      let below := ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩) (first.tetrahedronVertices left slot)
      let above := ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩)
        (last.tetrahedronVertices right (proposal.order.forward slot))
      below ≤ 0 ∧ 0 ≤ above ∧ (proposal.shared slot = false → below < 0 ∧ 0 < above) := by
  let coord : Fin 3 → ContactCoordinate := Fin.cases x (Fin.cases y (fun _ => z))
  let reference := ContactReference.lastBox x.relative y.relative z.relative
  have axes : ∀ axis : Fin 3, axis = 0 ∨ axis = 1 ∨ axis = 2 := by decide +kernel
  have read (axis : Fin 3) :
      contactCoordinate (first.axis axis) (last.axis axis) = some (coord axis) := by
    rcases axes axis with equal | equal | equal <;> subst axis
    · exact readX
    · exact readY
    · exact readZ
  have referenceAxis (axis : Fin 3) : reference.axis axis = ContactReference.interval (coord axis).relative := by
    rcases axes axis with equal | equal | equal <;> subst axis <;> rfl
  have firstRead (slot : Fin 4) :=
    contactVertex_read first ContactReference.firstBox x y z (-1) left slot (fun axis upper => by
      dsimp only
      rw [endpoint_bound_read first axis upper, endpoint_bound_read ContactReference.firstBox axis upper]
      obtain ⟨unit, near | paid⟩ := (contactEndpoint_read (read axis)).1 upper
      · refine ⟨unit, .inl ?_⟩
        calc
          (1 : Rational) = -(-1) := by ring1
          _ ≤ -((coord axis).penalty (boundEndpoint (first.axis axis) upper)) :=
            Arithmetic.neg_le_neg_direct near
          _ = -1 * (coord axis).penalty (boundEndpoint (first.axis axis) upper) := by ring1
      · exact ⟨unit, .inr paid⟩)
  have lastRead (slot : Fin 4) :=
    contactVertex_read last reference x y z 1 right slot (fun axis upper => by
      dsimp only
      rw [endpoint_bound_read last axis upper, endpoint_bound_read reference axis upper, referenceAxis]
      obtain ⟨unit, near | paid⟩ := (contactEndpoint_read (read axis)).2 upper
      · rw [one_mul]
        exact ⟨unit, .inl near⟩
      · exact ⟨unit, .inr paid⟩)
  dsimp only
  rw [contactCandidate_eq]
  let saved := ContactReference.proposal x.relative y.relative z.relative left right
  have magnitude : saved.magnitude = ContactReference.magnitude saved.plane :=
    ContactReference.proposal_magnitude x.relative y.relative z.relative left right
  have positive : 0 < saved.magnitude := by
    have onePositive : (0 : Rational) < 1 := by decide +kernel
    rw [magnitude]
    unfold ContactReference.magnitude
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct
      (Arithmetic.add_pos_of_pos_of_nonneg_direct (Arithmetic.add_pos_of_pos_of_nonneg_direct onePositive
        (Arithmetic.abs_nonneg_direct saved.plane.constant))
        (Arithmetic.abs_nonneg_direct saved.plane.normal.t)) (Arithmetic.abs_nonneg_direct saved.plane.normal.r))
      (Arithmetic.abs_nonneg_direct saved.plane.normal.s)
  intro slot
  change ContactReference.Signs saved (ContactReference.firstBox.tetrahedronVertices left)
    (reference.tetrahedronVertices right) at source
  have sourceSigns := source slot
  have destinationFirst :
      let point := first.tetrahedronVertices left slot
      let proposal := contactProposal (leftVertices := first.tetrahedronVertices left)
        (rightVertices := last.tetrahedronVertices right) saved x y z
      ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩) point < 0 ∨
        ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩) point =
          ContactReference.reading saved.plane (ContactReference.firstBox.tetrahedronVertices left slot) := by
    let point := first.tetrahedronVertices left slot
    obtain ⟨tUnit, rUnit, sUnit, away | ⟨zero, near⟩⟩ := firstRead slot
    · left
      rw [contactProposal_read]
      have bounded := (planeMagnitude_bounds saved.plane (referencePoint x y z point) tUnit rUnit sUnit).2
      exact first_charge_strict _ _ _ positive (bounded.trans_eq magnitude.symm) away
    · right
      rw [contactProposal_read, near, zero, mul_zero, add_zero]
  have destinationLast :
      let atSlot := saved.order.forward slot
      let point := last.tetrahedronVertices right atSlot
      let proposal := contactProposal (leftVertices := first.tetrahedronVertices left)
        (rightVertices := last.tetrahedronVertices right) saved x y z
      0 < ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩) point ∨
        ContactReference.reading (proposal.planes ⟨0, Nat.zero_lt_one⟩) point =
          ContactReference.reading saved.plane (reference.tetrahedronVertices right atSlot) := by
    let atSlot := saved.order.forward slot
    let point := last.tetrahedronVertices right atSlot
    obtain ⟨tUnit, rUnit, sUnit, away | ⟨zero, near⟩⟩ := lastRead atSlot
    · left
      rw [contactProposal_read]
      have bounded := (planeMagnitude_bounds saved.plane (referencePoint x y z point) tUnit rUnit sUnit).1
      have floor : -saved.magnitude < ContactReference.reading saved.plane (referencePoint x y z point) :=
        (congrArg Neg.neg magnitude).trans_lt bounded
      exact last_charge_strict _ _ _ positive floor away
    · right
      rw [contactProposal_read, near, zero, mul_zero, add_zero]
  refine ⟨?_, ?_, fun unshared => ⟨?_, ?_⟩⟩
  · rcases destinationFirst with strict | same
    · exact strict.le
    · exact same.trans_le sourceSigns.1
  · rcases destinationLast with strict | same
    · exact strict.le
    · exact sourceSigns.2.1.trans_eq same.symm
  · rcases destinationFirst with strict | same
    · exact strict
    · exact same.trans_lt (sourceSigns.2.2 unshared).1
  · rcases destinationLast with strict | same
    · exact strict
    · exact (sourceSigns.2.2 unshared).2.trans_eq same.symm

/-- Build the original local proposal using the three readings already computed for the whole leaf pair. -/
private def contactProposalFrom (first last : Box) (coordinates : Option (ContactCoordinate ×
    ContactCoordinate × ContactCoordinate)) (left right : Fin 6) :
    Option (CommonFace.Proposal (first.tetrahedronVertices left) (last.tetrahedronVertices right)) :=
  coordinates.map fun (x, y, z) => contactProposal (contactCandidate x y z left right) x y z

/-- The actual normalized contact proposal on an original tetrahedron pair before plane verification. -/
public def contactProposal? (first last : Box) (left right : Fin 6) :
    Option (CommonFace.Proposal (first.tetrahedronVertices left) (last.tetrahedronVertices right)) :=
  contactProposalFrom first last (contactCoordinates first last) left right

/-- A successful lookup uses exactly the true shared original vertex matches in its retained order.

The finite reference lookup reflects and preserves equality on both
original vertex banks. The statement applies before the moved plane
checks, so those checks remain separate obligations.
-/
public theorem contactProposal?_shared {first last : Box} (firstProper : first.Proper) (lastProper : last.Proper)
    (touch : ContactAxes first last) (left right : Fin 6) :
    ∃ proposal, contactProposal? first last left right = some proposal ∧ ∀ slot : Fin 4,
      proposal.shared slot = decide
        (first.tetrahedronVertices left slot = last.tetrahedronVertices right (proposal.order.forward slot)) := by
  obtain ⟨x, y, z, coords⟩ := contactCoordinates_some firstProper lastProper touch
  refine ⟨contactProposal (contactCandidate x y z left right) x y z, ?_, ?_⟩
  · unfold contactProposal?
    rw [coords]
    rfl
  · obtain ⟨readX, readY, readZ⟩ := contactCoordinates_read coords
    intro slot
    rw [contactCandidate_eq]
    let unit := ContactReference.proposal x.relative y.relative z.relative left right
    change unit.shared slot = decide
      (first.tetrahedronVertices left slot = last.tetrahedronVertices right (unit.order.forward slot))
    have shared := ContactReference.proposal_shared x.relative y.relative z.relative left right slot
    rw [shared]
    have matching := referenceVertices_match firstProper lastProper readX readY readZ
      left right slot (unit.order.forward slot)
    by_cases actual : first.tetrahedronVertices left slot = last.tetrahedronVertices right (unit.order.forward slot)
    · rw [decide_eq_true actual, decide_eq_true (matching.mpr actual)]
    · rw [decide_eq_false actual, decide_eq_false (fun matched => actual (matching.mp matched))]

/-- The actual normalized proposal for any proper aligned touching boxes passes its original verifier. -/
public theorem contactProposal?_accepted {first last : Box} (firstProper : first.Proper) (lastProper : last.Proper)
    (touch : ContactAxes first last) (left right : Fin 6) :
    ∃ proposal, contactProposal? first last left right = some proposal ∧
      (CommonFace.Proposal.verify proposal.inspect).Accepted := by
  obtain ⟨x, y, z, coords⟩ := contactCoordinates_some firstProper lastProper touch
  let saved := contactCandidate x y z left right
  let proposal := contactProposal (leftVertices := first.tetrahedronVertices left)
    (rightVertices := last.tetrahedronVertices right) saved x y z
  have selected : contactProposal? first last left right = some proposal := by
    unfold contactProposal?
    rw [coords]
    rfl
  obtain ⟨chosen, chosenRead, shared⟩ := contactProposal?_shared firstProper lastProper touch left right
  rw [Option.some.inj (chosenRead.symm.trans selected)] at shared
  obtain ⟨readX, readY, readZ⟩ := contactCoordinates_read coords
  have signs := contactProposal_signs readX readY readZ left right
    (ContactReference.proposal_signed x.relative y.relative z.relative left right)
  refine ⟨proposal, selected, ?_⟩
  have zeroPlane : ∀ index : Fin proposal.planeCount, index = ⟨0, Nat.zero_lt_one⟩ :=
    (by decide +kernel : ∀ index : Fin 1, index = 0)
  apply CommonFace.Proposal.verify_inspect_accepted
  · intro plane slot
    rw [zeroPlane plane]
    exact (signs slot).1
  · intro plane slot
    rw [zeroPlane plane, ← proposal.order.forward_backward slot]
    exact (signs (proposal.order.backward slot)).2.1
  · intro slot included
    exact of_decide_eq_true ((shared slot).symm.trans included)
  · intro slot outside
    exact ⟨⟨0, Nat.zero_lt_one⟩, ((signs slot).2.2 outside).1⟩
  · intro slot outside
    exact ⟨⟨0, Nat.zero_lt_one⟩, ((signs slot).2.2 outside).2⟩

/-- Check one original pair using the same original vertex families already selected for its leaf block. -/
private def inspectLeafPair (partition : Partition box) (first last : Fin partition.leaves.length)
    (firstBox lastBox : Box) (firstOriginal : firstBox = partition.leaves.get first)
    (lastOriginal : lastBox = partition.leaves.get last)
    (left right : Fin 6) (candidate : Option (CommonFace.Proposal (firstBox.tetrahedronVertices left)
      (lastBox.tetrahedronVertices right))) : Entry partition (Fin.mkDivMod first left) (Fin.mkDivMod last right) :=
  let leftVertices := firstBox.tetrahedronVertices left
  let rightVertices := lastBox.tetrahedronVertices right
  have firstEq := (vertices_mkDivMod partition first left).trans
    (congrArg (fun leaf => leaf.tetrahedronVertices left) firstOriginal.symm)
  have lastEq := (vertices_mkDivMod partition last right).trans
    (congrArg (fun leaf => leaf.tetrahedronVertices right) lastOriginal.symm)
  let inspect := fun (proposal : CommonFace.Proposal leftVertices rightVertices) =>
    let attempt := proposal.inspect
    (⟨proposal, attempt, CommonFace.Proposal.verify attempt⟩ :
      (proposal : CommonFace.Proposal leftVertices rightVertices) ×
      (attempt : proposal.Attempt) × proposal.Outcome attempt)
  let fallback := fun _ : Unit => inspect (CommonFace.Proposal.automatic leftVertices rightVertices)
  let packet := match candidate with
    | none => fallback ()
    | some proposal =>
      let attempted := inspect proposal
      if attempted.2.2.Accepted then attempted else fallback ()
  let original : (proposal : CommonFace.Proposal (vertices partition (Fin.mkDivMod first left))
      (vertices partition (Fin.mkDivMod last right))) ×
      (attempt : proposal.Attempt) × proposal.Outcome attempt :=
    firstEq.symm ▸ lastEq.symm ▸ packet
  ⟨original.1, original.2.1, original.2.2⟩

/-- The accepted normalized candidate is the accepted original row, through the original vertex identities. -/
private theorem inspectLeafPair_accepted (partition : Partition box) (first last : Fin partition.leaves.length)
    (firstBox lastBox : Box) (firstOriginal : firstBox = partition.leaves.get first)
    (lastOriginal : lastBox = partition.leaves.get last) (left right : Fin 6)
    (proposal : CommonFace.Proposal (firstBox.tetrahedronVertices left) (lastBox.tetrahedronVertices right))
    (accepted : (CommonFace.Proposal.verify proposal.inspect).Accepted) :
    (inspectLeafPair partition first last firstBox lastBox firstOriginal lastOriginal left right
      (some proposal)).outcome.Accepted := by
  unfold inspectLeafPair
  dsimp only
  rw [ite_eq_left accepted]
  have transport {first last next initial : Fin 4 → Vector3 Rational} (firstEq : first = initial)
      (lastEq : last = next) (packet : (proposal : CommonFace.Proposal first last) ×
        (attempt : proposal.Attempt) × proposal.Outcome attempt) (paid : packet.2.2.Accepted) :
      ((firstEq ▸ lastEq ▸ packet : (proposal : CommonFace.Proposal initial next) ×
        (attempt : proposal.Attempt) × proposal.Outcome attempt)).2.2.Accepted := by
    cases firstEq
    cases lastEq
    exact paid
  exact transport _ _ _ accepted

/-- Materialize each original leaf pair once and inspect only the pairs whose closed boxes touch or overlap. -/
public def inspectAutomatic (partition : Partition box) : AutomaticInspection partition :=
  let leaves := partition.leaves
  let leafArr := leaves.toArray
  DependentVector.ofFnParallelWith 8 fun first =>
    let left := leafArr[first.val]'first.isLt
    DependentVector.ofFn fun last =>
      let right := leafArr[last.val]'last.isLt
      match strictGap? left right with
      | some gap => .separated gap
      | none =>
        let coordinates := contactCoordinates left right
        .inspected (DependentVector.ofFn fun pair =>
          let cell := divNat pair
          let next := modNat pair
          let candidate := contactProposalFrom left right coordinates cell next
          inspectLeafPair partition first last left right rfl rfl cell next candidate)

/-- Every actual local pair in a strictly separated original leaf block is accepted. -/
public theorem inspectAutomatic_ready_of_strictGap (partition : Partition box)
    (first last : Fin partition.leaves.length)
    (gap : StrictGap (partition.leaves.get first) (partition.leaves.get last)) :
    (((inspectAutomatic partition).get first).get last).Ready := by
  obtain ⟨found, reads⟩ := strictGap?_some gap
  unfold inspectAutomatic
  rw [DependentVector.ofFnParallelWith_get 8, DependentVector.ofFn_get]
  dsimp only
  have reads' : strictGap? (partition.leaves.toArray[first.val]'first.isLt)
      (partition.leaves.toArray[last.val]'last.isLt) = some found := reads
  rw [reads']
  exact fun _ => True.intro

/-- Proper aligned touching leaves certify all their actual original tetrahedral intersections. -/
public theorem inspectAutomatic_ready_of_contact (partition : Partition box) (proper : box.Proper)
    (first last : Fin partition.leaves.length)
    (touch : ContactAxes (partition.leaves.get first) (partition.leaves.get last)) :
    (((inspectAutomatic partition).get first).get last).Ready := by
  unfold inspectAutomatic
  rw [DependentVector.ofFnParallelWith_get 8, DependentVector.ofFn_get]
  dsimp only
  cases gap : strictGap? (partition.leaves.toArray[first.val]'first.isLt)
      (partition.leaves.toArray[last.val]'last.isLt) with
  | some separated => exact fun _ => True.intro
  | none =>
    intro pair
    dsimp only [LeafPair.Accepted]
    rw [DependentVector.ofFn_get]
    let firstBox := partition.leaves.get first
    let lastBox := partition.leaves.get last
    have firstProper := partition.leaf_proper proper (List.getElem_mem first.isLt)
    have lastProper := partition.leaf_proper proper (List.getElem_mem last.isLt)
    obtain ⟨proposal, selected, paid⟩ := contactProposal?_accepted (first := firstBox) (last := lastBox)
      firstProper lastProper touch (divNat pair) (modNat pair)
    change (inspectLeafPair partition first last firstBox lastBox rfl rfl (divNat pair) (modNat pair)
      (contactProposal? firstBox lastBox (divNat pair) (modNat pair))).outcome.Accepted
    rw [selected]
    exact inspectLeafPair_accepted partition first last firstBox lastBox rfl rfl _ _ proposal paid

/-- The maximum of the original lower endpoints is an actual rational point of both closed boxes. -/
public theorem ContactAxes.commonPoint {first last : Box} (contact : ContactAxes first last) :
    let point := fun axis : Fin 3 => max (first.axis axis).lower (last.axis axis).lower
    first.Contains point ∧ last.Contains point := by
  have overlaps (axis : Fin 3) : (first.axis axis).lower ≤ (last.axis axis).upper ∧
      (last.axis axis).lower ≤ (first.axis axis).upper := by
    rcases contact axis with coincident | before | after
    · rw [coincident]
      exact ⟨(last.axis axis).valid, (last.axis axis).valid⟩
    · exact ⟨((first.axis axis).valid.trans_eq before).trans (last.axis axis).valid, before.symm.le⟩
    · exact ⟨after.symm.le, ((last.axis axis).valid.trans_eq after).trans (first.axis axis).valid⟩
  exact ⟨fun axis => ⟨Basic.le_max_left _ _, Basic.max_le (first.axis axis).valid (overlaps axis).2⟩,
    fun axis => ⟨Basic.le_max_right _ _, Basic.max_le (overlaps axis).1 (last.axis axis).valid⟩⟩

/-- An automatic refusal among aligned leaves can occur only on an exact coincident-or-touching block.

A strict gap is resolved directly by the original checker. The assumed
per-axis alignment then forces every weak gap in the refused leaf pair
to be a literal endpoint equality.
-/
public theorem inspectAutomatic_failure_contact (partition : Partition box)
    (first last : Fin partition.leaves.length) (pair : Fin (6 * 6))
    (aligned : ∀ axis, AxisCompatible ((partition.leaves.get first).axis axis)
      ((partition.leaves.get last).axis axis))
    (refused : ¬ (((inspectAutomatic partition).get first).get last).Accepted pair) :
    ContactAxes (partition.leaves.get first) (partition.leaves.get last) := by
  intro axis
  have excluded (gap : StrictGap (partition.leaves.get first) (partition.leaves.get last)) : False :=
    refused (inspectAutomatic_ready_of_strictGap partition first last gap pair)
  rcases aligned axis with same | before | after
  · exact Or.inl same
  · exact Or.inr (Or.inl (Basic.le_antisymm _ _ before
      (le_of_not_gt (fun strict => excluded (.before axis strict)))))
  · exact Or.inr (Or.inr (Basic.le_antisymm _ _ after
      (le_of_not_gt (fun strict => excluded (.after axis strict)))))

namespace AutomaticInspection

variable {partition : Partition box}

/-- Every pair of original leaf boxes accounts for every one of its original tetrahedron pairs. -/
@[expose] public def Ready (inspection : AutomaticInspection partition) : Prop :=
  ∀ first last, ((inspection.get first).get last).Ready

set_option genInjectivity false in
/-- Complete original coverage or the actual original leaf and local indices of a failure. -/
public inductive Outcome (inspection : AutomaticInspection partition) where
  /-- Every original leaf pair satisfies all its actual tetrahedron pairs. -/
  | certified (ready : inspection.Ready)
  /-- This original leaf pair and local tetrahedron indices identify a retained unresolved outcome. -/
  | unresolved (first last : Fin partition.leaves.length) (pair : Fin (6 * 6))
      (failure : ¬ ((inspection.get first).get last).Accepted pair)

/-- Decide successive dependent entries by traversing the retained vector once. -/
private def checkVector : {size : Nat} → {family : Fin size → Type u} →
    (items : DependentVector family) → (test : (i : Fin size) → family i → Prop) →
      ((i : Fin size) → (entry : family i) → Decidable (test i entry)) →
      Check (fun index => test index (items.get index))
  | _, _, .nil, _, _ => .valid (fun index => Fin.elim0 index)
  | _, _, .cons head tail, test, decideEntry =>
    match decideEntry 0 head with
    | .isFalse rejected => .invalid 0 rejected
    | .isTrue accepted =>
      match checkVector tail (fun index => test index.succ) (fun index => decideEntry index.succ) with
      | .valid rest => .valid (casesDependent accepted rest)
      | .invalid index rejected => .invalid index.succ rejected

/-- The retained finite check decides whether all of its bounded indexed predicates hold. -/
private def allDecidable {n : Nat} {holds : Fin n → Prop} (checked : Check holds) :
    Decidable (∀ index, holds index) :=
  match checked with
  | .valid ready => .isTrue ready
  | .invalid index missing => .isFalse (fun ready => missing (ready index))

/-- Check one retained leaf row, reading strict-gap groups directly and inspecting the retained outcomes otherwise. -/
private def verifyRow {first : Fin partition.leaves.length}
    (row : DependentVector (fun last : Fin partition.leaves.length => LeafPair partition first last)) :
    Check (fun last => (row.get last).Ready) :=
  checkVector row (fun _ group => LeafPair.Ready group) (fun _ group => allDecidable (LeafPair.verify group))

/-- Verify one compressed block per original leaf pair and recover exact local failure indices if required. -/
public def verify (inspection : AutomaticInspection partition) : inspection.Outcome :=
  match checkVector inspection
      (fun first (row : DependentVector (fun last => LeafPair partition first last)) =>
        ∀ last, (row.get last).Ready) (fun _ row => allDecidable (verifyRow row)) with
  | .valid ready => .certified ready
  | .invalid first failed =>
    let row := inspection.get first
    match verifyRow row with
    | .valid ready => False.elim (failed ready)
    | .invalid last missing =>
      match (row.get last).verify with
      | .valid ready => False.elim (missing ready)
      | .invalid pair unresolved => .unresolved first last pair unresolved

/-- Read the checked common face at two arbitrary original leaf-major tetrahedron indices. -/
public def checkedFace (inspection : AutomaticInspection partition) (ready : inspection.Ready)
    (first last : Index partition) : CommonFace (vertices partition first) (vertices partition last) := by
  have face := ((inspection.get (divNat first)).get (divNat last)).checkedFace
    (ready (divNat first) (divNat last)) (modNat first) (modNat last)
  rw [mkDivMod_divNat_modNat, mkDivMod_divNat_modNat] at face
  exact face

end AutomaticInspection

/-- All actual automatic pair inspections succeed on a proper coordinatewise compatible partition.

Strict leaf gaps use their existing checked separations. Every
remaining original pair is an aligned touch and the cached reference
proposal checks against its actual moved vertices.
-/
public theorem inspectAutomatic_ready (partition : Partition box) (proper : box.Proper)
    (aligned : ∀ first last : Fin partition.leaves.length, ∀ axis,
      AxisCompatible ((partition.leaves.get first).axis axis) ((partition.leaves.get last).axis axis)) :
    (inspectAutomatic partition).Ready := by
  intro first last
  cases ((inspectAutomatic partition).get first |>.get last).verify with
  | valid accepted => exact accepted
  | invalid pair refused =>
    have contact := inspectAutomatic_failure_contact partition first last pair (aligned first last) refused
    exact (refused (inspectAutomatic_ready_of_contact partition proper first last contact pair)).elim

end Purelib.Geometry.Space.Box.Partition.Tetrahedra
