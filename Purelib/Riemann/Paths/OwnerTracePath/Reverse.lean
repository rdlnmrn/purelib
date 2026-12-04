module

import Purelib.Riemann.Paths.OwnerTracePath.Between
public import Purelib.Riemann.Paths.OwnerTracePath.Between.Readings
public import Purelib.Riemann.Paths.OwnerTracePath.Occurrences
public import Purelib.Riemann.RootContinuation.SquareRootTrace.Occurrences
public import Purelib.Riemann.Paths.OwnerTraceReadings.Reverse
import Purelib.Riemann.Paths.OwnerTracePath
import Purelib.Riemann.RootContinuation.SquareRootTrace
import Purelib.Data.List.Reverse
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Chain
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Winding.Polygon.Subdivision
import Purelib.Riemann.Paths.OwnerTracePath.Split.Links
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Riemann.Paths.OwnerTraceReadings

/-! # Reversing actual retained native reading spines

A reverse realizer is indexed by each original ordered link occurrence.
It must supply its own reverse edge certificate on the GIVEN readings and
GIVEN checked forward edge. Neither forward Small nor endpoint names alone
provide this data. The actual reverse fold uses the original complete
interior/end readings and each original checked forward distance cache.
-/

public section

namespace Purelib.Riemann.Paths.OwnerTracePath

open Purelib
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Paths.OwnerTraceReadings
open Purelib.Riemann.RootContinuation.SquareRootTrace (EdgeData Edge Chain)
open Purelib.Data.List

namespace OwnerLink

variable {polynomial : CoefficientPolynomial} {start finish : Canonical}
    {left : Owner (polynomial.eval start)} {right : Owner (polynomial.eval finish)}

/-- An actual reverse edge operation on the SAME complete readings and checked original forward edge.

Its cache equations retain the given displacement and the original final
reading's norm and residual. The reverse quantitative proof is additional
mathematical data, not inferred from the forward edge's Small certificate.
-/
@[expose] def ReverseData (link : OwnerLink polynomial start finish left right) :=
  ∀ (first : OwnerReading left) (last : OwnerReading right),
    link.leftIndex ≤ first.index → link.rightIndex ≤ last.index →
    (forward : Edge polynomial first.value last.value start finish) →
      { backward : Edge polynomial last.value first.value finish start //
        backward.data.distance = forward.data.distance ∧
        backward.data.rootNorm = last.reading.norm ∧ backward.data.residual = last.reading.residualNorm }

/-- Reverse an original link's roles, retaining both exact tails and selected floors.

A later independent realization may call the original link's arithmetic
realizer. The retained-spine reverse fold below instead passes its GIVEN
checked forward edge directly and performs no forward realization replay.
-/
def reverse (link : OwnerLink polynomial start finish left right) (paid : ReverseData link) :
    OwnerLink polynomial finish start right left where
  leftTail := link.rightTail
  rightTail := link.leftTail
  leftIndex := link.rightIndex
  rightIndex := link.leftIndex
  left_ge := link.right_ge
  right_ge := link.left_ge
  realize := fun last first lastLater firstLater =>
    let forward := link.realize first last firstLater lastLater
    (paid ⟨link.leftTail, first⟩ ⟨link.rightTail, last⟩ firstLater lastLater forward).val

/-- Reverse a stationary link on the GIVEN cached symmetric join and reuse its checked forward displacement.

Both native reading objects and the actual comparison floors remain fixed.
Only zero base variation is constructed; no selector or reading runs.
-/
def stationaryReverseData (point : Canonical) {left right : Owner (polynomial.eval point)}
    (join : OwnerJoin left right) (sameLower : join.leftTail.lower = join.rightTail.lower)
    (swapped : { value : OwnerJoin right left // value = join.symm sameLower }) :
    ReverseData (OwnerLink.stationary polynomial point join) := by
  intro first last firstLater lastLater forward
  have leftFloor : swapped.val.comparison.leftIndex = join.comparison.rightIndex :=
    (congrArg (fun value : OwnerJoin right left => value.comparison.leftIndex) swapped.property).trans
      (join.symm_leftIndex sameLower)
  have rightFloor : swapped.val.comparison.rightIndex = join.comparison.leftIndex :=
    (congrArg (fun value : OwnerJoin right left => value.comparison.rightIndex) swapped.property).trans
      (join.symm_rightIndex sameLower)
  have leftTail : swapped.val.leftTail = join.rightTail :=
    (congrArg (fun value : OwnerJoin right left => value.leftTail) swapped.property).trans
      (join.symm_leftTail sameLower)
  have rightTail : swapped.val.rightTail = join.leftTail :=
    (congrArg (fun value : OwnerJoin right left => value.rightTail) swapped.property).trans
      (join.symm_rightTail sameLower)
  let incoming := last.inTail swapped.val.leftTail
    (Eq.mpr (congrArg (fun tail : OwnerTail right => tail.first ≤ last.index) leftTail)
      (join.comparison.right_ge.trans lastLater))
  let outgoing := first.inTail swapped.val.rightTail
    (Eq.mpr (congrArg (fun tail : OwnerTail left => tail.first ≤ first.index) rightTail)
      (join.comparison.left_ge.trans firstLater))
  have distance := swapped.val.distance incoming outgoing
    (leftFloor.trans_le lastLater) (rightFloor.trans_le firstLater)
  have symmetry : Canonical.normSq (last.value - first.value) =
      Canonical.normSq (first.value - last.value) := by
    rewrite [← Canonical.normSq_neg (first.value - last.value)]
    congr 1
    ring1
  have distanceEq := forward.data.distance_eq.trans symmetry
  let data : EdgeData polynomial last.value first.value point point :=
    { rootNorm := last.reading.norm
      rootNorm_eq := last.reading.norm_eq
      distance := forward.data.distance
      distance_eq := distanceEq
      residual := last.reading.residualNorm
      residual_eq := last.reading.residualNorm_eq
      variation := 0
      variation_eq := by
        intro time
        rewrite [Polynomial.Dense.Basic.DensePolynomial.eval_zero]
        have same : Affine.line point (point - point) time = point := by
          unfold Affine.line
          ring1
        rewrite [same, Basic.sub_self]
        rfl
      movementBound := 0
      movementBound_valid := by
        intro time _inside
        rewrite [Polynomial.Dense.Basic.DensePolynomial.eval_zero, Canonical.normSq_zero]
        exact Order.Basic.le_refl _ }
  let backward : Edge polynomial last.value first.value point point :=
    ⟨data, last.tail.lower_positive.trans_le last.reading.lower,
      distanceEq.trans_le distance, last.reading.residual_small,
      Order.Field.div_nonneg_direct
        (Order.Arithmetic.sq_nonneg_direct _)
        (Data.Rat.Fraction.Cast.Order.natCast_pos_direct (n := 1024) (by decide +kernel)).le⟩
  exact ⟨backward, rfl, rfl, rfl⟩

end OwnerLink

namespace OwnerPath

variable {polynomial : CoefficientPolynomial}

/-- Reverse operations on the actual ordered original link occurrences, including stationary links. -/
@[expose] def Reversals : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → OwnerPath polynomial start left finish right → Type
  | _, _, _, _, .nil _ _ => PUnit
  | _, _, _, _, .cons link tail => OwnerLink.ReverseData link × Reversals tail

/-- Join the two GIVEN reverse-operation spines without rebuilding either original path or link. -/
def Reversals.append : {start middle finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {center : Owner (polynomial.eval middle)} → {right : Owner (polynomial.eval finish)} →
    (front : OwnerPath polynomial start left middle center) →
    (back : OwnerPath polynomial middle center finish right) →
    Reversals front → Reversals back → Reversals (front.append back)
  | _, _, _, _, _, _, .nil _ _, _, _, after => after
  | _, _, _, _, _, _, .cons _ tail, back, before, after =>
      ⟨before.1, Reversals.append tail back before.2 after⟩

/-- Reverse all original link occurrences and their exact Owner roles, retaining stationary links separately. -/
def reversePath : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    Reversals path → OwnerPath polynomial finish right start left
  | _, _, _, _, .nil point owner, _ => .nil point owner
  | start, _, left, _, .cons link tail, paid =>
      (reversePath tail paid.2).append (.cons (link.reverse paid.1) (.nil start left))

/-- Reversing the empty original traversal preserves its exact single endpoint. -/
theorem reversePath_nil (point : Canonical) (owner : Owner (polynomial.eval point)) :
    OwnerPath.reversePath (.nil point owner) () = .nil point owner := (rfl)

/-- The reverse of two exact joined paths traverses their original reversals in the opposite order. -/
theorem reversePath_append
    {polynomial : CoefficientPolynomial} :
    {start middle finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {center : Owner (polynomial.eval middle)} → {last : Owner (polynomial.eval finish)} →
    (front : OwnerPath polynomial start first middle center) →
    (back : OwnerPath polynomial middle center finish last) →
    (before : Reversals front) → (after : Reversals back) →
    OwnerPath.reversePath (front.append back) (Reversals.append front back before after) =
      (OwnerPath.reversePath back after).append (OwnerPath.reversePath front before)
  | _, _, _, _, _, _, .nil _ _, back, _, after => (OwnerPath.append_nil (OwnerPath.reversePath back after)).symm
  | start, _, _, first, _, _, .cons link tail, back, before, after => by
      change (OwnerPath.reversePath (tail.append back) (Reversals.append tail back before.2 after)).append
          (.cons (link.reverse before.1) (.nil start first)) =
        (OwnerPath.reversePath back after).append
          ((OwnerPath.reversePath tail before.2).append (.cons (link.reverse before.1) (.nil start first)))
      rewrite [reversePath_append tail back before.2 after, OwnerPath.append_assoc]
      rfl

/-- The entire ordered base word reverses, preserving repeated and stationary occurrences. -/
theorem reversePath_vertices : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    (paid : Reversals path) → finish :: (reversePath path paid).vertices = (start :: path.vertices).reverse
  | _, _, _, _, .nil _ _, _ => rfl
  | start, finish, _, _, .cons (middle := middle) link tail, paid => by
      have after := reversePath_vertices tail paid.2
      change finish :: ((reversePath tail paid.2).append _).vertices = _
      rewrite [OwnerPath.append_vertices]
      change (finish :: (reversePath tail paid.2).vertices) ++ [start] = _
      exact (congrArg (fun values => values ++ [start]) after).trans
        (Reverse.reverse_cons start (middle :: tail.vertices)).symm

/-- Exact endpoint transport retains all supplied reverse operations on the original path. -/
def Reversals.castEndpoints {start finish nextStart nextFinish : Canonical}
    {left : Owner (polynomial.eval start)} {right : Owner (polynomial.eval finish)}
    {nextLeft : Owner (polynomial.eval nextStart)} {nextRight : Owner (polynomial.eval nextFinish)}
    (path : OwnerPath polynomial start left finish right)
    (startEq : start = nextStart) (finishEq : finish = nextFinish)
    (leftEq : HEq left nextLeft) (rightEq : HEq right nextRight)
    (paid : Reversals path) : Reversals (path.castEndpoints startEq finishEq leftEq rightEq) := by
  cases startEq
  cases finishEq
  cases eq_of_heq leftEq
  cases eq_of_heq rightEq
  exact paid

/-- The reversed affine edge has opposite winding at two retained regular endpoints. -/
private theorem segment_reverse_winding (start finish : Canonical)
    (firstNonzero : polynomial.eval start ≠ 0) (lastNonzero : polynomial.eval finish ≠ 0) :
    (Polynomial.Dense.Gaussian.Path.Segment.segment polynomial finish start).doubledWinding =
      -(Polynomial.Dense.Gaussian.Path.Segment.segment polynomial start finish).doubledWinding := by
  have first : polynomial.eval (Affine.line start (finish - start) 0) ≠ 0 := by
    rewrite [Affine.line_zero]
    exact firstNonzero
  have last : polynomial.eval (Affine.line start (finish - start) 1) ≠ 0 := by
    rewrite [Affine.line_one]
    exact lastNonzero
  have forward := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine
    polynomial start (finish - start) 0 1 first
  have backward := Winding.Polygon.Subdivision.segmentRaw_eq_ofLine
    polynomial start (finish - start) 1 0 last
  rewrite [Affine.line_zero, Affine.line_one] at forward backward
  rewrite [forward, backward]
  exact Polynomial.Dense.Rational.CauchyIndex.Basic.cauchyIndex2_reverse _ _ _ _

/-- Reversing the actual paid path negates its winding without deleting any occurrence.

The supplied reverse operations retain every original stationary or moving
link. Edge reversal and ordered append account for the complete base word.
-/
theorem reversePath_winding : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    (paid : Reversals path) →
      Winding.Polygon.Basic.chainRaw polynomial finish (reversePath path paid).vertices =
        -Winding.Polygon.Basic.chainRaw polynomial start path.vertices
  | _, _, _, _, .nil _ _, _ => rfl
  | start, _, left, _, .cons (middle := middle) (center := center) _link tail, paid => by
      change Winding.Polygon.Basic.chainRaw polynomial _
        ((reversePath tail paid.2).append _).vertices = _
      rewrite [append_vertices, Winding.Polygon.Basic.chainRaw_append,
        (reversePath tail paid.2).vertices_terminal, reversePath_winding tail paid.2]
      change -Winding.Polygon.Basic.chainRaw polynomial middle tail.vertices +
        ((Polynomial.Dense.Gaussian.Path.Segment.segment polynomial middle start).doubledWinding + 0) =
          -((Polynomial.Dense.Gaussian.Path.Segment.segment polynomial start middle).doubledWinding +
            Winding.Polygon.Basic.chainRaw polynomial middle tail.vertices)
      rewrite [segment_reverse_winding start middle left.parameterNonzero center.parameterNonzero]
      omega0

namespace Reversals

/-- A complete link/reverse-operation view at one literal bounded path position.

The original stored-operation provenance comes from the atLink reader;
this exact pair type introduces no new root or Owner identity.
-/
@[expose] def Lookup {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (index : Fin path.vertices.length) : Type :=
  (link : LinkAt path index) × { _data : OwnerLink.ReverseData link // link = path.linkAt index }

/-- Project one bounded original link/reverse-operation pair without applying either realizer. -/
@[expose] def atLink : {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (paid : Reversals path) → (index : Fin path.vertices.length) → Reversals.Lookup path index
  | _, _, _, _, .nil _ _, _, index => Fin.elim0 index
  | _, _, _, _, .cons link tail, paid, index =>
      Fin.cases ⟨link, ⟨paid.1, (linkAt_zero link tail).symm⟩⟩
        (fun remaining =>
          let selected := Reversals.atLink tail paid.2 remaining
          ⟨selected.1, ⟨selected.2.val,
            selected.2.property.trans (eq_of_heq (linkAt_succ link tail remaining)).symm⟩⟩) index
termination_by structural _ _ _ _ path _ _ => path

namespace Lookup

variable {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} {path : OwnerPath polynomial start first finish last}
    {index : Fin path.vertices.length} (selected : Reversals.Lookup path index)

/-- The original whole retained link at this SAME bounded occurrence. -/
@[expose] def link : LinkAt path index := selected.1

/-- The SAME stored original reverse operation, projected without being applied. -/
@[expose] def data : OwnerLink.ReverseData selected.link := selected.2.val

/-- The complete selected link is the original owned bounded link lookup on the GIVEN path. -/
theorem link_eq : selected.link = path.linkAt index := selected.2.property

end Lookup

end Reversals

/-- Reversal retains exactly the original number of signed links, including every stationary occurrence. -/
theorem reversePath_length {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) : (reversePath path paid).vertices.length = path.vertices.length := by
  have count := (congrArg List.length (reversePath_vertices path paid)).trans
    (Reverse.length_reverse (start :: path.vertices))
  exact Nat.succ.inj count

/-- The original occurrence bound pays the actual reversed-position natural index. -/
theorem reverseIndex_lt {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) (index : Fin path.vertices.length) :
    path.vertices.length - (index.val + 1) < (reversePath path paid).vertices.length :=
  Eq.mpr (congrArg (fun count : Nat => path.vertices.length - (index.val + 1) < count)
    (reversePath_length path paid)) (by have bounded := index.isLt; omega0)

/-- The actual reverse occurrence bound pays its original-position natural index. -/
theorem forwardIndex_lt {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) (index : Fin (reversePath path paid).vertices.length) :
    path.vertices.length - (index.val + 1) < path.vertices.length := by
  have bounded : index.val < path.vertices.length :=
    Eq.mp (congrArg (fun count : Nat => index.val < count) (reversePath_length path paid)) index.isLt
  omega0

/-- The exact bounded reverse position of an original signed link, computed only from its actual count and index. -/
@[expose] def reverseIndex {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) (index : Fin path.vertices.length) : Fin (reversePath path paid).vertices.length :=
  ⟨path.vertices.length - (index.val + 1), reverseIndex_lt path paid index⟩

/-- The original position of a GIVEN bounded reverse edge is computed without materializing another path. -/
@[expose] def forwardIndex {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) (index : Fin (reversePath path paid).vertices.length) : Fin path.vertices.length :=
  ⟨path.vertices.length - (index.val + 1), forwardIndex_lt path paid index⟩

/-- Every actual reverse position is covered by its computed bounded original occurrence. -/
theorem reverseIndex_forwardIndex {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) (index : Fin (reversePath path paid).vertices.length) :
    reverseIndex path paid (forwardIndex path paid index) = index := by
  apply Fin.ext
  have bounded : index.val < path.vertices.length :=
    Eq.mp (congrArg (fun count : Nat => index.val < count) (reversePath_length path paid)) index.isLt
  change path.vertices.length - (path.vertices.length - (index.val + 1) + 1) = index.val
  omega0

/-- Every original occurrence is retained by the inverse bounded reverse-position reader. -/
theorem forwardIndex_reverseIndex {start finish : Canonical} {first : Owner (polynomial.eval start)}
    {last : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start first finish last)
    (paid : Reversals path) (index : Fin path.vertices.length) :
    forwardIndex path paid (reverseIndex path paid index) = index := by
  apply Fin.ext
  have bounded := index.isLt
  change path.vertices.length - (path.vertices.length - (index.val + 1) + 1) = index.val
  omega0

/-- The actual reversed path swaps the two SAME whole Owner roles at the literal reversed constructor position. -/
theorem reversePath_occurs : {start finish : Canonical} → {first : Owner (polynomial.eval start)} →
    {last : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start first finish last) →
    (paid : Reversals path) → (index : Fin path.vertices.length) →
    Occurs ((Reversals.atLink path paid index).link.reverse (Reversals.atLink path paid index).data)
      (reversePath path paid) (path.vertices.length - (index.val + 1))
  | _, _, _, _, .nil _ _, _, index => Fin.elim0 index
  | start, _, first, _, .cons link tail, paid, index => by
      refine Fin.cases ?_ (fun following => ?_) index
      · change Occurs (link.reverse paid.1)
          ((reversePath tail paid.2).append (.cons (link.reverse paid.1) (.nil start first)))
          ((tail.vertices.length + 1) - (0 + 1))
        have present := Occurs.append_right (link.reverse paid.1) (reversePath tail paid.2)
          (.cons (link.reverse paid.1) (.nil start first)) 0
          (Occurs.head (link.reverse paid.1) (.nil start first))
        have scalar : (reversePath tail paid.2).vertices.length + 0 =
            (tail.vertices.length + 1) - (0 + 1) := by
          rewrite [reversePath_length tail paid.2]
          omega0
        exact Occurs.index scalar present
      · change Occurs ((Reversals.atLink tail paid.2 following).link.reverse
          (Reversals.atLink tail paid.2 following).data)
          ((reversePath tail paid.2).append (.cons (link.reverse paid.1) (.nil start first)))
          ((tail.vertices.length + 1) - ((following.val + 1) + 1))
        have present := Occurs.append_left _ (reversePath tail paid.2)
          (.cons (link.reverse paid.1) (.nil start first))
          (tail.vertices.length - (following.val + 1)) (reversePath_occurs tail paid.2 following)
        exact Occurs.index (by omega0 : tail.vertices.length - (following.val + 1) =
          (tail.vertices.length + 1) - ((following.val + 1) + 1)) present
termination_by structural _ _ _ _ path _ _ => path

/-- An original reverse realization with literal supplied endpoint objects and the complete reversed root word. -/
@[expose] def ReverseResult {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start left finish right)
    (paid : Reversals path) (first : OwnerReading left) (last : OwnerReading right)
    (roots : List Canonical) :=
  { result : Realization (reversePath path paid) last.index first.index //
    result.first = last ∧ result.last = first ∧
      last.value :: result.roots = (first.value :: roots).reverse }

/-- Reverse a nonempty original path on its GIVEN complete native reading spine and checked forward edges. -/
private def reverseCons : {start middle finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {center : Owner (polynomial.eval middle)} → {right : Owner (polynomial.eval finish)} →
    (link : OwnerLink polynomial start middle left center) →
    (tail : OwnerPath polynomial middle center finish right) →
    (paid : Reversals (.cons link tail)) → (first : OwnerReading left) → (last : OwnerReading right) →
    link.leftIndex ≤ first.index → targetMinimum (.cons link tail) ≤ last.index →
    (interiors : InteriorReadings (.cons link tail)) →
    Chain polynomial first.value (InteriorReadings.values (.cons link tail) interiors ++ [last.value])
      start (OwnerPath.cons link tail).vertices →
    ReverseResult (.cons link tail) paid first last
      (InteriorReadings.values (.cons link tail) interiors ++ [last.value])
  | start, middle, _, _left, _, _, link, .nil _ _, paid, first, last,
      firstLater, lastLater, _interiors, chain => by
      change Chain polynomial first.value [last.value] start [middle] at chain
      cases chain with
      | cons forward _tailChain =>
          let backward := paid.1 first last firstLater lastLater forward
          let result : Realization (reversePath (.cons link (.nil _ _)) paid) last.index first.index :=
            { first := last
              last := first
              first_ge := Nat.le_refl _
              last_ge := Nat.le_refl _
              roots := [first.value]
              chain := .cons backward.val (.nil first.value start)
              terminal_root := rfl }
          exact ⟨result, rfl, rfl, rfl⟩
  | start, middle, _, left, _, _, link, .cons following remaining, paid, first, last,
      firstLater, lastLater, interiors, chain => by
      change Chain polynomial first.value
        (interiors.1.val.value :: InteriorReadings.values (OwnerPath.cons following remaining) interiors.2 ++
          [last.value]) start (middle :: (OwnerPath.cons following remaining).vertices) at chain
      cases chain with
      | cons forward tailChain =>
          let next := interiors.1.val
          have incoming : link.rightIndex ≤ next.index :=
            (Data.Nat.Order.le_max_left _ _).trans_eq interiors.1.property.2.symm
          have outgoing : following.leftIndex ≤ next.index :=
            (Data.Nat.Order.le_max_right _ _).trans_eq interiors.1.property.2.symm
          let after := reverseCons following remaining paid.2 next last outgoing lastLater interiors.2 tailChain
          let backward := paid.1 first next firstLater incoming forward
          let reversed := reversePath (.cons following remaining) paid.2
          let final : Chain polynomial
              (Geometry.Rational.Polygon.Chain.terminal after.val.first.value after.val.roots) [first.value]
              (Geometry.Rational.Polygon.Chain.terminal _ reversed.vertices) [start] :=
            Eq.mpr (congrArg₂ (fun root base => Chain polynomial root [first.value] base [start])
              (after.val.terminal_root.trans (congrArg OwnerReading.value after.property.2.1))
              reversed.vertices_terminal) (.cons backward.val (.nil first.value start))
          let chained := Chain.append after.val.chain final
          let result : Realization (reversePath (.cons link (.cons following remaining)) paid)
              last.index first.index :=
            { first := last
              last := first
              first_ge := Nat.le_refl _
              last_ge := Nat.le_refl _
              roots := after.val.roots ++ [first.value]
              chain := Eq.mp (congrArg₂ (fun root bases =>
                  Chain polynomial root (after.val.roots ++ [first.value]) _ bases)
                (congrArg OwnerReading.value after.property.1)
                (OwnerPath.append_vertices reversed (.cons (link.reverse paid.1) (.nil start left))).symm) chained
              terminal_root := Geometry.Rational.Polygon.Chain.terminal_append_singleton _ _ _ }
          have rootWord : last.value :: result.roots =
              (first.value :: (next.value :: InteriorReadings.values (.cons following remaining) interiors.2 ++
                [last.value])).reverse :=
            (congrArg (fun roots => roots ++ [first.value]) after.property.2.2).trans
              (Reverse.reverse_cons first.value _).symm
          exact ⟨result, rfl, rfl, rootWord⟩
termination_by structural _ _ _ _ _ _ _ tail _ _ _ _ _ _ _ => tail

section OccurrenceProofs

open Purelib.Riemann.RootContinuation

/-- The original reverse fold retains each actual backward checked constructor at its reversed native occurrence. -/
private theorem reverseCons_occurs : {start middle finish : Canonical} →
    {left : Owner (polynomial.eval start)} → {center : Owner (polynomial.eval middle)} →
    {right : Owner (polynomial.eval finish)} → (link : OwnerLink polynomial start middle left center) →
    (tail : OwnerPath polynomial middle center finish right) → (paid : Reversals (.cons link tail)) →
    (first : OwnerReading left) → (last : OwnerReading right) →
    (firstLater : link.leftIndex ≤ first.index) → (lastLater : targetMinimum (.cons link tail) ≤ last.index) →
    (interiors : InteriorReadings (.cons link tail)) →
    (chain : Chain polynomial first.value (InteriorReadings.values (.cons link tail) interiors ++ [last.value])
      start (OwnerPath.cons link tail).vertices) →
    (index : Fin (OwnerPath.cons link tail).vertices.length) →
    let selected := Reversals.atLink (.cons link tail) paid index
    let incoming := InteriorReadings.atVertex (.cons link tail) first last interiors index.castSucc
    let outgoing := InteriorReadings.atVertex (.cons link tail) first last interiors index.succ
    let later := InteriorReadings.floors (.cons link tail) first last interiors firstLater lastLater index
    let leftPaid := Eq.mpr (congrArg (fun actual : LinkAt (.cons link tail) index =>
      actual.leftIndex ≤ incoming.index) selected.link_eq) later.1
    let rightPaid := Eq.mpr (congrArg (fun actual : LinkAt (.cons link tail) index =>
      actual.rightIndex ≤ outgoing.index) selected.link_eq) later.2
    Chain.Occurs
      (selected.data incoming outgoing leftPaid rightPaid
        (InteriorReadings.edgeFrom (.cons link tail) first last interiors chain index)).val
      (reverseCons link tail paid first last firstLater lastLater interiors chain).val.chain
      ((OwnerPath.cons link tail).vertices.length - (index.val + 1))
  | start, middle, _, left, _, _, link, .nil _ _, paid, first, last,
      firstLater, lastLater, interiors, chain, index => by
      change Chain polynomial first.value [last.value] start [middle] at chain
      cases chain with
      | cons forward tailChain =>
          cases tailChain
          refine Fin.cases ?_ (fun impossible => Fin.elim0 impossible) index
          change Chain.Occurs (paid.1 first last firstLater lastLater forward).val
            (.cons (paid.1 first last firstLater lastLater forward).val (.nil first.value start)) 0
          exact Chain.Occurs.head _ _
  | start, middle, _, left, _, _, link, .cons following remaining, paid, first, last,
      firstLater, lastLater, interiors, chain, index => by
      change Chain polynomial first.value
        (interiors.1.val.value :: InteriorReadings.values (OwnerPath.cons following remaining) interiors.2 ++
          [last.value]) start (middle :: (OwnerPath.cons following remaining).vertices) at chain
      cases chain with
      | cons forward tailChain =>
          let next := interiors.1.val
          have incoming : link.rightIndex ≤ next.index :=
            (Data.Nat.Order.le_max_left _ _).trans_eq interiors.1.property.2.symm
          have outgoing : following.leftIndex ≤ next.index :=
            (Data.Nat.Order.le_max_right _ _).trans_eq interiors.1.property.2.symm
          let after := reverseCons following remaining paid.2 next last outgoing lastLater interiors.2 tailChain
          let backward := paid.1 first next firstLater incoming forward
          let reversed := reversePath (.cons following remaining) paid.2
          let final : Chain polynomial
              (Geometry.Rational.Polygon.Chain.terminal after.val.first.value after.val.roots) [first.value]
              (Geometry.Rational.Polygon.Chain.terminal _ reversed.vertices) [start] :=
            Eq.mpr (congrArg₂ (fun root base => Chain polynomial root [first.value] base [start])
              (after.val.terminal_root.trans (congrArg OwnerReading.value after.property.2.1))
              reversed.vertices_terminal) (.cons backward.val (.nil first.value start))
          let chained := Chain.append after.val.chain final
          have rootEq := congrArg OwnerReading.value after.property.1
          have basesEq := (OwnerPath.append_vertices reversed
            (.cons (link.reverse paid.1) (.nil start left))).symm
          refine Fin.cases ?_ (fun selectedIndex => ?_) index
          · have singleton := Chain.Occurs.head backward.val (.nil first.value start)
            have finalFound : Chain.Occurs backward.val final 0 :=
              Chain.Occurs.cast (.cons backward.val (.nil first.value start))
                (after.val.terminal_root.trans (congrArg OwnerReading.value after.property.2.1)).symm
                rfl reversed.vertices_terminal.symm rfl singleton
            have found := Chain.Occurs.append_right backward.val after.val.chain final 0 finalFound
            have transported := Chain.Occurs.cast chained rootEq rfl rfl basesEq found
            have position : (reversePath (.cons following remaining) paid.2).vertices.length + 0 =
                ((OwnerPath.cons following remaining).vertices.length + 1) - (0 + 1) := by
              rewrite [reversePath_length (.cons following remaining) paid.2]
              omega0
            have atPosition := Chain.Occurs.index position transported
            cases remaining <;> exact atPosition
          · have before := reverseCons_occurs following remaining paid.2 next last outgoing lastLater
              interiors.2 tailChain selectedIndex
            have found := Chain.Occurs.append_left _ after.val.chain final
              ((OwnerPath.cons following remaining).vertices.length - (selectedIndex.val + 1)) before
            have transported := Chain.Occurs.cast chained rootEq rfl rfl basesEq found
            change Chain.Occurs _
              (Eq.mp (congrArg₂ (fun root bases =>
                Chain polynomial root (after.val.roots ++ [first.value]) _ bases) rootEq basesEq) chained)
              (((OwnerPath.cons following remaining).vertices.length + 1) - ((selectedIndex.val + 1) + 1))
            exact Chain.Occurs.index (by omega0 :
              (OwnerPath.cons following remaining).vertices.length - (selectedIndex.val + 1) =
                ((OwnerPath.cons following remaining).vertices.length + 1) - ((selectedIndex.val + 1) + 1))
              transported
termination_by structural _ _ _ _ _ _ _ tail _ _ _ _ _ _ _ _ => tail

end OccurrenceProofs

/-- Reverse the SAME supplied-endpoint realization, reusing every native reading and checked forward edge.

The actual reverse data comes from the original quantitative/link caches.
No Owner, tail, request, comparison or observation is acquired here.
The first and last reverse reading objects are the literal old last and
first objects; the complete original root word reverses in order.
-/
def reverseBetween : {start finish : Canonical} → {left : Owner (polynomial.eval start)} →
    {right : Owner (polynomial.eval finish)} → (path : OwnerPath polynomial start left finish right) →
    (nonempty : path.vertices ≠ []) → (paid : Reversals path) →
    (first : OwnerReading left) → (last : OwnerReading right) →
    (firstLater : sourceMinimum path ≤ first.index) → (lastLater : targetMinimum path ≤ last.index) →
    (observed : Between path first last) → ReverseResult path paid first last observed.realization.roots
  | _, _, _, _, .nil _ _, nonempty, _, _, _, _, _, _ => False.elim (nonempty rfl)
  | start, _, _, _, .cons link tail, _, paid, first, last, firstLater, lastLater, observed => by
      let roots := InteriorReadings.values (OwnerPath.cons link tail) observed.interiors ++ [last.value]
      let forward : Chain polynomial first.value roots start (OwnerPath.cons link tail).vertices :=
        Eq.mp (congrArg₂ (fun root values =>
          Chain polynomial root values start (OwnerPath.cons link tail).vertices)
          (congrArg OwnerReading.value observed.first_eq) observed.roots_eq) observed.realization.chain
      let result := reverseCons link tail paid first last firstLater lastLater observed.interiors forward
      exact Eq.mpr (congrArg (ReverseResult (OwnerPath.cons link tail) paid first last) observed.roots_eq) result

namespace ReverseResult

variable {start finish : Canonical} {left : Owner (polynomial.eval start)} {right : Owner (polynomial.eval finish)}
    {path : OwnerPath polynomial start left finish right} {paid : Reversals path}
    {first : OwnerReading left} {last : OwnerReading right} {roots : List Canonical}
    (cached : ReverseResult path paid first last roots)

/-- Read the SAME actual reverse realization without sampling. -/
@[expose] def realization : Realization (reversePath path paid) last.index first.index := cached.val

/-- The complete original last reading is the reverse trace's first reading. -/
theorem first_eq : cached.realization.first = last := cached.property.1

/-- The complete original first reading is the reverse trace's last reading. -/
theorem last_eq : cached.realization.last = first := cached.property.2.1

/-- Every original root occurrence reverses, including the separate stationary handoff reading. -/
theorem root_word : last.value :: cached.realization.roots = (first.value :: roots).reverse := cached.property.2.2

end ReverseResult

section OccurrenceReaders

open Purelib.Riemann.RootContinuation

namespace ReverseResult

/-- Reindexing only the root-word certificate preserves the SAME complete retained reverse realization. -/
private theorem castRoots_realization {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} {path : OwnerPath polynomial start left finish right}
    {paid : Reversals path} {first : OwnerReading left} {last : OwnerReading right}
    {roots next : List Canonical} (same : roots = next) (original : ReverseResult path paid first last roots) :
    (Eq.mp (congrArg (ReverseResult path paid first last) same) original).val = original.val := by
  cases same
  rfl

end ReverseResult

namespace Between

/-- One actual checked reverse realization has its original complete native pair and forward-edge occurrence.

This is a finite cache-incidence proposition. It retains the given native
spine, original reverse-operation lookup and actual checked chain; it
asserts no homotopy filling or equality of independent root Owners.
-/
@[expose] def ReverseAt {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} {path : OwnerPath polynomial start left finish right}
    {first : OwnerReading left} {last : OwnerReading right} (observed : Between path first last)
    (paid : Reversals path) (firstLater : sourceMinimum path ≤ first.index)
    (lastLater : targetMinimum path ≤ last.index)
    (backward : Realization (reversePath path paid) last.index first.index) (index : Fin path.vertices.length) : Prop :=
    let selected := Reversals.atLink path paid index
    let incoming := observed.firstAt index
    let outgoing := observed.lastAt index
    let later := InteriorReadings.floors path first last observed.interiors firstLater lastLater index
    let leftPaid := Eq.mpr (congrArg (fun actual : LinkAt path index =>
      actual.leftIndex ≤ incoming.index) selected.link_eq) later.1
    let rightPaid := Eq.mpr (congrArg (fun actual : LinkAt path index =>
      actual.rightIndex ≤ outgoing.index) selected.link_eq) later.2
    Chain.Occurs
      (selected.data incoming outgoing leftPaid rightPaid (observed.checkedAt index)).val
      backward.chain (path.vertices.length - (index.val + 1))

end Between

/-- The GIVEN actual reverse result pairs each stored backward edge with its SAME original native pair/forward edge.

Only the whole original reverseBetween factory is used. The backward
operation appearing in this proposition describes the already constructed
edge; no producer is run by the read-only data extraction below.
-/
theorem reverseBetween_occurs {start finish : Canonical} {left : Owner (polynomial.eval start)}
    {right : Owner (polynomial.eval finish)} (path : OwnerPath polynomial start left finish right)
    (nonempty : path.vertices ≠ []) (paid : Reversals path) (first : OwnerReading left) (last : OwnerReading right)
    (firstLater : sourceMinimum path ≤ first.index) (lastLater : targetMinimum path ≤ last.index)
    (observed : Between path first last) (retained : ReverseResult path paid first last observed.realization.roots)
    (factory : retained = reverseBetween path nonempty paid first last firstLater lastLater observed)
    (index : Fin path.vertices.length) :
    Between.ReverseAt observed paid firstLater lastLater retained.realization index := by
  cases factory
  cases path with
  | nil => exact False.elim (nonempty rfl)
  | cons link tail =>
      let roots := InteriorReadings.values (OwnerPath.cons link tail) observed.interiors ++ [last.value]
      let forward : Chain polynomial first.value roots start (OwnerPath.cons link tail).vertices :=
        Eq.mp (congrArg₂ (fun root values =>
          Chain polynomial root values start (OwnerPath.cons link tail).vertices)
          (congrArg OwnerReading.value observed.first_eq) observed.roots_eq) observed.realization.chain
      let original := reverseCons link tail paid first last firstLater lastLater observed.interiors forward
      have same : (reverseBetween (.cons link tail) nonempty paid first last firstLater lastLater observed).val =
          original.val := by
        change (Eq.mpr (congrArg (ReverseResult (.cons link tail) paid first last) observed.roots_eq)
          original).val = original.val
        exact ReverseResult.castRoots_realization observed.roots_eq.symm original
      have before := reverseCons_occurs link tail paid first last firstLater lastLater
        observed.interiors forward index
      have originalAt : Between.ReverseAt observed paid firstLater lastLater original.val index := by
        unfold Between.ReverseAt
        rewrite [Between.checkedAt_eq (cached := observed) index]
        exact before
      exact Eq.mpr (congrArg (fun result : Realization (reversePath (.cons link tail) paid)
        last.index first.index => Between.ReverseAt observed paid firstLater lastLater result index) same) originalAt

end OccurrenceReaders

end OwnerPath

end Purelib.Riemann.Paths.OwnerTracePath

end
