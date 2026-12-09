module

public import Purelib.Geometry.Rational.Polygon.Boundary
public import Purelib.Topology.Polygon.Stokes.VertexWord.Arc
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Fin.Cyclic.Bijection
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Exact boundary readings of complementary retained vertex arcs -/

public section

namespace Purelib.Geometry.Rational.Polygon.Boundary

open Purelib.Data renaming Vector → Vec
open Purelib.Data.Gaussian.Basic (Canonical gaussian_eq_of_sub_eq_zero)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin.Cyclic
open Purelib.Geometry.Rational.Affine
open Purelib.Topology.Polygon.Stokes

variable {vertexCount count : Nat} {base : Fin count}

/-- Every ordinary first-arc edge reads its same original edge at every rational parameter.

The retained orbit supplies the original bounded source position. Its
published arc successor law supplies the same original cyclic target;
neither the vertex word nor the affine parameter is replaced.
-/
theorem point_arcTo (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (edge : Fin cut.val) (time : Fraction.Rational) :
    point (Nat.zero_lt_succ cut.val)
      (fun index => coordinates (VertexWord.arcTo positive values orbit cut index))
      edge.castSucc time =
        point positive (fun index => coordinates (values index))
          (orbit.get ⟨edge.val, Nat.lt_trans edge.isLt cut.isLt⟩) time := by
  unfold point
  dsimp only
  rewrite [Successor.cyclicSuccessor_castSucc]
  exact congrArg₂ (fun first last : Canonical => line first (last - first) time)
    (congrArg coordinates (VertexWord.arcTo_apply positive values orbit cut edge.castSucc))
    (congrArg coordinates (VertexWord.arcTo_succ positive values orbit cut edge))

/-- The first arc closes along the exact original cut-to-base chord at every rational parameter.

Its source and target are the retained cut and base occurrences in the
original vertex word. The statement includes degenerate cuts and arbitrary
rational parameters without geometric assumptions.
-/
theorem point_arcTo_last (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (time : Fraction.Rational) :
    point (Nat.zero_lt_succ cut.val)
      (fun index => coordinates (VertexWord.arcTo positive values orbit cut index))
      (Fin.last cut.val) time =
        line (coordinates (values (orbit.get cut)))
          (coordinates (values base) - coordinates (values (orbit.get cut))) time := by
  unfold point
  dsimp only
  rewrite [Successor.cyclicSuccessor_last]
  exact congrArg₂ (fun first last : Canonical => line first (last - first) time)
    (congrArg coordinates (VertexWord.arcTo_last positive values orbit cut))
    (congrArg coordinates (VertexWord.arcTo_first positive values orbit cut))

/-- Every ordinary complementary-arc edge reads its original edge at every rational parameter.

The source uses the same retained orbit entry after the original cut.
The target is its original cyclic successor, including the final original
return to the retained base before the complementary arc closes.
-/
theorem point_arcFrom (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (edge : Fin (orbit.labels.length - cut.val)) (time : Fraction.Rational) :
    point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
      (fun index => coordinates (VertexWord.arcFrom positive values orbit cut index))
      edge.castSucc time =
        point positive (fun index => coordinates (values index))
          (orbit.get ⟨cut.val + edge.val,
            (Nat.add_lt_add_left edge.isLt cut.val).trans_eq
              (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))⟩) time := by
  have before : cut.val + edge.val < orbit.labels.length :=
    (Nat.add_lt_add_left edge.isLt cut.val).trans_eq
      (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))
  have source : VertexWord.arcFrom positive values orbit cut edge.castSucc =
      values (orbit.get ⟨cut.val + edge.val, before⟩) :=
    (VertexWord.arcFrom_apply positive values orbit cut edge.castSucc).trans
      (congrArg values (VertexWord.arcPosition_before positive orbit _ before))
  unfold point
  dsimp only
  rewrite [Successor.cyclicSuccessor_castSucc]
  exact congrArg₂ (fun first last : Canonical => line first (last - first) time)
    (congrArg coordinates source)
    (congrArg coordinates (VertexWord.arcFrom_succ positive values orbit cut edge))

/-- The complementary arc closes along the original base-to-cut chord at every rational parameter.

Its endpoint occurrences are exactly the first arc's retained endpoints
in reverse order. The original coordinate function and original rational
parameter are preserved, including degenerate cuts.
-/
theorem point_arcFrom_last (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (time : Fraction.Rational) :
    point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
      (fun index => coordinates (VertexWord.arcFrom positive values orbit cut index))
      (Fin.last (orbit.labels.length - cut.val)) time =
        line (coordinates (values base))
          (coordinates (values (orbit.get cut)) - coordinates (values base)) time := by
  unfold point
  dsimp only
  rewrite [Successor.cyclicSuccessor_last]
  exact congrArg₂ (fun first last : Canonical => line first (last - first) time)
    (congrArg coordinates (VertexWord.arcFrom_last positive values orbit cut))
    (congrArg coordinates (VertexWord.arcFrom_first positive values orbit cut))

/-- Ordinary edges and the closing edge together exclude a query from the complete cyclic boundary. -/
private theorem off_of_edge_parts (length : Nat) (coordinates : Fin (length + 1) → Canonical)
    (query : Canonical)
    (ordinary : ∀ (edge : Fin length) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ length) coordinates edge.castSucc time ≠ query)
    (closing : ∀ (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      point (Nat.zero_lt_succ length) coordinates (Fin.last length) time ≠ query) :
    ∀ (edge : Fin (length + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ length) coordinates edge time ≠ query := by
  intro edge time unit same
  by_cases final : edge = Fin.last length
  · exact closing time unit ((congrArg
      (fun index => point (Nat.zero_lt_succ length) coordinates index time) final).symm.trans same)
  have before : edge.val < length :=
    Nat.lt_of_le_of_ne (Nat.le_of_lt_succ edge.isLt) (fun last => final (Fin.ext last))
  exact ordinary ⟨edge.val, before⟩ time unit same

/-- A query off the original boundary and its closed splitting chord is off both retained arc boundaries.

Every ordinary edge uses its original source occurrence at the same
parameter. The complementary closing edges use the original splitting
chord with the parameter reversed for the first arc.
-/
theorem off_arcs (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (query : Canonical)
    (parentOff : ∀ (edge : Fin count) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point positive (fun index => coordinates (values index)) edge time ≠ query)
    (chordOff : ∀ (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      line (coordinates (values base))
        (coordinates (values (orbit.get cut)) - coordinates (values base)) time ≠ query) :
    (∀ (edge : Fin (cut.val + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ cut.val)
        (fun index => coordinates (VertexWord.arcTo positive values orbit cut index)) edge time ≠ query) ∧
    (∀ (edge : Fin (orbit.labels.length - cut.val + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
        (fun index => coordinates (VertexWord.arcFrom positive values orbit cut index)) edge time ≠ query) := by
  constructor
  · apply off_of_edge_parts
    · intro edge time unit same
      exact parentOff _ time unit
        ((point_arcTo positive coordinates values orbit cut edge time).symm.trans same)
    · intro time unit same
      have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
        ⟨Arithmetic.sub_nonneg_direct unit.2,
          (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
      exact chordOff (1 - time) complement
        ((Segment.line_reverse (coordinates (values (orbit.get cut)))
          (coordinates (values base)) time).trans
            ((point_arcTo_last positive coordinates values orbit cut time).symm.trans same))
  · apply off_of_edge_parts
    · intro edge time unit same
      exact parentOff _ time unit
        ((point_arcFrom positive coordinates values orbit cut edge time).symm.trans same)
    · intro time unit same
      exact chordOff time unit
        ((point_arcFrom_last positive coordinates values orbit cut time).symm.trans same)

/-- An original vertex absent from an edge chain and its closing chord is off its complete boundary.

Ordinary edges retain original readings. Original embedding makes a
meeting with the displayed original vertex an endpoint meeting, where
the chain's vertex exclusions apply at the same source or target.
-/
private theorem vertex_off_of_closing_chord (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Embedded positive coordinates)
    (length : Nat) (child : Fin (length + 1) → Canonical) (vertex : Fin count)
    (vertexApart : ∀ index, child index ≠ coordinates vertex)
    (originalEdge : Fin length → Fin count)
    (ordinary : ∀ (edge : Fin length) (time : Fraction.Rational),
      point (Nat.zero_lt_succ length) child edge.castSucc time =
        point positive coordinates (originalEdge edge) time)
    (closing : ∀ (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      point (Nat.zero_lt_succ length) child (Fin.last length) time ≠ coordinates vertex) :
    ∀ (edge : Fin (length + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ length) child edge time ≠ coordinates vertex := by
  apply off_of_edge_parts length child (coordinates vertex) _ closing
  intro edge time unit same
  have original := (ordinary edge time).symm.trans same
  rcases (embedded.vertex_meeting (originalEdge edge) vertex unit).mp original with source | target
  · exact vertexApart edge.castSucc
      ((point_zero (Nat.zero_lt_succ length) child edge.castSucc).symm.trans
        ((ordinary edge 0).trans ((point_zero positive coordinates (originalEdge edge)).trans
          (congrArg coordinates source.1))))
  · exact vertexApart (Successor.cyclicSuccessor (Nat.zero_lt_succ length) edge.castSucc)
      ((point_one (Nat.zero_lt_succ length) child edge.castSucc).symm.trans
        ((ordinary edge 1).trans ((point_one positive coordinates (originalEdge edge)).trans
          (congrArg coordinates target.1))))

/-- Closing an injective original edge chain by an excluded chord preserves its cyclic contacts.

Every ordinary child edge retains an original boundary edge at the same
parameter. The final edge joins the displayed original endpoints, and
its open segment misses every closed original edge. Original embedding,
child vertex injectivity and the distinct chord endpoints then identify
both independent parameters of every child meeting.
-/
private theorem embedded_of_closing_chord (positive : 0 < count)
    (coordinates : Fin count → Canonical) (embedded : Embedded positive coordinates)
    (length : Nat) (child : Fin (length + 1) → Canonical)
    (unique : Function.Injective child) (source target : Fin count)
    (different : coordinates target ≠ coordinates source)
    (first : child ⟨0, Nat.zero_lt_succ length⟩ = coordinates target)
    (last : child (Fin.last length) = coordinates source)
    (originalEdge : Fin length → Fin count)
    (ordinary : ∀ (edge : Fin length) (time : Fraction.Rational),
      point (Nat.zero_lt_succ length) child edge.castSucc time =
        point positive coordinates (originalEdge edge) time)
    (apart : ∀ (edge : Fin count) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        point positive coordinates edge edgeTime ≠
          line (coordinates source) (coordinates target - coordinates source) chordTime) :
    Embedded (Nat.zero_lt_succ length) child := by
  let childPositive := Nat.zero_lt_succ length
  have directionNonzero : coordinates target - coordinates source ≠ 0 := by
    intro zero
    exact different (gaussian_eq_of_sub_eq_zero zero)
  have sourceRead (edge : Fin length) : child edge.castSucc = coordinates (originalEdge edge) :=
    (point_zero childPositive child edge.castSucc).symm.trans
      ((ordinary edge 0).trans (point_zero positive coordinates (originalEdge edge)))
  have targetRead (edge : Fin length) :
      child (Successor.cyclicSuccessor childPositive edge.castSucc) =
        coordinates (Successor.cyclicSuccessor positive (originalEdge edge)) :=
    (point_one childPositive child edge.castSucc).symm.trans
      ((ordinary edge 1).trans (point_one positive coordinates (originalEdge edge)))
  have closingTarget : child (Successor.cyclicSuccessor childPositive (Fin.last length)) =
      coordinates target :=
    (congrArg child (Successor.cyclicSuccessor_last childPositive)).trans first
  have closingPoint (time : Fraction.Rational) :
      point childPositive child (Fin.last length) time =
        line (coordinates source) (coordinates target - coordinates source) time := by
    unfold point
    rewrite [Successor.cyclicSuccessor_last]
    exact congrArg₂ (fun start finish : Canonical => line start (finish - start) time) last first
  have ordinaryIndex (edge : Fin (length + 1)) (notLast : edge ≠ Fin.last length) :
      ∃ index : Fin length, index.castSucc = edge := by
    have before : edge.val < length :=
      Nat.lt_of_le_of_ne (Nat.le_of_lt_succ edge.isLt) (fun same => notLast (Fin.ext same))
    exact ⟨⟨edge.val, before⟩, Fin.ext rfl⟩
  have closingContact (edge : Fin length) {firstTime lastTime : Fraction.Rational}
      (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
      (same : point childPositive child (Fin.last length) firstTime =
        point childPositive child edge.castSucc lastTime) :
      Contact childPositive (Fin.last length) edge.castSucc firstTime lastTime := by
    have original := (ordinary edge lastTime).symm.trans (same.symm.trans (closingPoint firstTime))
    by_cases zero : firstTime = 0
    · rewrite [zero, line_zero] at original
      rcases (embedded.vertex_meeting (originalEdge edge) source lastUnit).mp original with
        atSource | atTarget
      · have indices := unique ((sourceRead edge).trans
          ((congrArg coordinates atSource.1).trans last.symm))
        have impossible : edge.val = length := congrArg Fin.val indices
        exact (Nat.ne_of_lt edge.isLt impossible).elim
      · have next := unique ((targetRead edge).trans
          ((congrArg coordinates atTarget.1).trans last.symm))
        exact .inr (.inr ⟨next, zero, atTarget.2⟩)
    by_cases one : firstTime = 1
    · rewrite [one, line_one] at original
      rcases (embedded.vertex_meeting (originalEdge edge) target lastUnit).mp original with
        atSource | atTarget
      · have next := (unique ((sourceRead edge).trans
          ((congrArg coordinates atSource.1).trans closingTarget.symm))).symm
        exact .inr (.inl ⟨next, one, atSource.2⟩)
      · have targets := unique ((targetRead edge).trans
          ((congrArg coordinates atTarget.1).trans closingTarget.symm))
        have indices := congrArg (Predecessor.cyclicPredecessor childPositive) targets
        rewrite [Successor.predecessor_successor, Successor.predecessor_successor] at indices
        have impossible : edge.val = length := congrArg Fin.val indices
        exact (Nat.ne_of_lt edge.isLt impossible).elim
    have interior : 0 < firstTime ∧ firstTime < 1 :=
      ⟨⟨firstUnit.1, fun reverse => zero (Basic.le_antisymm _ _ reverse firstUnit.1)⟩,
        ⟨firstUnit.2, fun reverse => one (Basic.le_antisymm _ _ firstUnit.2 reverse)⟩⟩
    exact (apart (originalEdge edge) lastTime firstTime lastUnit interior original).elim
  intro firstEdge lastEdge firstTime lastTime firstUnit lastUnit
  constructor
  · intro same
    by_cases firstLast : firstEdge = Fin.last length
    · subst firstEdge
      by_cases lastLast : lastEdge = Fin.last length
      · subst lastEdge
        have times := line_injective (coordinates source) (coordinates target - coordinates source)
          directionNonzero
          ((closingPoint firstTime).symm.trans (same.trans (closingPoint lastTime)))
        exact .inl ⟨rfl, times⟩
      · obtain ⟨lastIndex, lastRead⟩ := ordinaryIndex lastEdge lastLast
        rewrite [← lastRead] at same ⊢
        exact closingContact lastIndex firstUnit lastUnit same
    · by_cases lastLast : lastEdge = Fin.last length
      · subst lastEdge
        obtain ⟨firstIndex, firstRead⟩ := ordinaryIndex firstEdge firstLast
        rewrite [← firstRead] at same ⊢
        exact Contact.symm (closingContact firstIndex lastUnit firstUnit same.symm)
      · obtain ⟨firstIndex, firstRead⟩ := ordinaryIndex firstEdge firstLast
        obtain ⟨lastIndex, lastRead⟩ := ordinaryIndex lastEdge lastLast
        rewrite [← firstRead, ← lastRead] at same ⊢
        have original := (ordinary firstIndex firstTime).symm.trans
          (same.trans (ordinary lastIndex lastTime))
        rcases (embedded (originalEdge firstIndex) (originalEdge lastIndex)
          firstTime lastTime firstUnit lastUnit).mp original with sameEdge | nextEdge | previousEdge
        · have indices := unique ((sourceRead firstIndex).trans
            ((congrArg coordinates sameEdge.1).trans (sourceRead lastIndex).symm))
          exact .inl ⟨indices, sameEdge.2⟩
        · have next := unique ((targetRead firstIndex).trans
            ((congrArg coordinates nextEdge.1).trans (sourceRead lastIndex).symm))
          exact .inr (.inl ⟨next, nextEdge.2⟩)
        · have previous := unique ((targetRead lastIndex).trans
            ((congrArg coordinates previousEdge.1).trans (sourceRead firstIndex).symm))
          exact .inr (.inr ⟨previous, previousEdge.2⟩)
  · exact point_eq_of_contact childPositive child

namespace Embedded

/-- An original vertex different from both splitting endpoints misses the entire closed chord.

Original coordinate injectivity excludes its two endpoints. The supplied
open-chord exclusion applies to the vertex's own original boundary
occurrence at parameter zero for every strict chord parameter.
-/
theorem chord_vertex_apart (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (embedded : Embedded positive (fun index => coordinates (values index)))
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin count) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        point positive (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (vertex : Fin count) (notBase : vertex ≠ base) (notCut : vertex ≠ orbit.get cut) :
    ∀ (time : Fraction.Rational), (0 ≤ time ∧ time ≤ 1) →
      line (coordinates (values base))
        (coordinates (values (orbit.get cut)) - coordinates (values base)) time ≠
          coordinates (values vertex) := by
  intro time unit same
  by_cases zero : time = 0
  · rewrite [zero, line_zero] at same
    exact notBase (embedded.vertex_injective same).symm
  by_cases one : time = 1
  · rewrite [one, line_one] at same
    exact notCut (embedded.vertex_injective same).symm
  have interior : 0 < time ∧ time < 1 :=
    ⟨⟨unit.1, fun reverse => zero (Basic.le_antisymm _ _ reverse unit.1)⟩,
      ⟨unit.2, fun reverse => one (Basic.le_antisymm _ _ unit.2 reverse)⟩⟩
  exact apart vertex 0 time (by decide) interior
    ((point_zero positive (fun index => coordinates (values index)) vertex).trans same.symm)

/-- An original vertex absent from the retained first-arc positions misses that arc's closed boundary.

The exclusion concerns original bounded positions, retaining their stored
orbit identities. Original embedding restricts an ordinary-edge meeting
to one of those positions, and the same chord exclusion handles the
closing edge with its original reversed parameter.
-/
theorem vertex_off_arcTo (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (embedded : Embedded positive (fun index => coordinates (values index)))
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin count) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        point positive (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (vertex : Fin count)
    (outside : ∀ index : Fin (cut.val + 1),
      orbit.get ⟨index.val, Nat.lt_of_lt_of_le index.isLt (Nat.succ_le_of_lt cut.isLt)⟩ ≠ vertex) :
    ∀ (edge : Fin (cut.val + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ cut.val)
        (fun index => coordinates (VertexWord.arcTo positive values orbit cut index)) edge time ≠
          coordinates (values vertex) := by
  let original := fun index => coordinates (values index)
  let child := fun index => coordinates (VertexWord.arcTo positive values orbit cut index)
  have vertexApart (index : Fin (cut.val + 1)) : child index ≠ original vertex := by
    intro same
    exact outside index (embedded.vertex_injective
      ((congrArg coordinates (VertexWord.arcTo_apply positive values orbit cut index)).symm.trans same))
  have notBase : vertex ≠ base := by
    intro same
    exact vertexApart ⟨0, Nat.zero_lt_succ cut.val⟩
      ((congrArg coordinates (VertexWord.arcTo_first positive values orbit cut)).trans
        (congrArg original same).symm)
  have notCut : vertex ≠ orbit.get cut := by
    intro same
    exact vertexApart (Fin.last cut.val)
      ((congrArg coordinates (VertexWord.arcTo_last positive values orbit cut)).trans
        (congrArg original same).symm)
  have chordOff := chord_vertex_apart positive coordinates values embedded orbit cut apart vertex notBase notCut
  apply vertex_off_of_closing_chord positive original embedded cut.val child vertex vertexApart
    (fun edge => orbit.get ⟨edge.val, Nat.lt_trans edge.isLt cut.isLt⟩)
    (fun edge time => point_arcTo positive coordinates values orbit cut edge time)
  intro time unit same
  have complement : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct unit.2,
      (Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
  exact chordOff (1 - time) complement
    ((Segment.line_reverse (original (orbit.get cut)) (original base) time).trans
      ((point_arcTo_last positive coordinates values orbit cut time).symm.trans same))

/-- An original vertex absent from the complementary retained positions misses that arc's closed boundary.

The final closed-spine position is the original base occurrence. Its
vertex exclusion and those at all ordinary retained positions rule out
endpoint meetings; the original excluded chord handles the closing edge.
-/
theorem vertex_off_arcFrom (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (embedded : Embedded positive (fun index => coordinates (values index)))
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin count) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        point positive (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime)
    (vertex : Fin count)
    (outside : ∀ index : Fin (orbit.labels.length - cut.val + 1),
      VertexWord.arcPosition positive orbit orbit.labels.length rfl ⟨cut.val + index.val, by
        have bound := index.isLt
        have cutBound := cut.isLt
        omega0⟩ ≠ vertex) :
    ∀ (edge : Fin (orbit.labels.length - cut.val + 1)) (time : Fraction.Rational),
      (0 ≤ time ∧ time ≤ 1) → point (Nat.zero_lt_succ (orbit.labels.length - cut.val))
        (fun index => coordinates (VertexWord.arcFrom positive values orbit cut index)) edge time ≠
          coordinates (values vertex) := by
  let original := fun index => coordinates (values index)
  let child := fun index => coordinates (VertexWord.arcFrom positive values orbit cut index)
  have vertexApart (index : Fin (orbit.labels.length - cut.val + 1)) : child index ≠ original vertex := by
    intro same
    exact outside index (embedded.vertex_injective
      ((congrArg coordinates (VertexWord.arcFrom_apply positive values orbit cut index)).symm.trans same))
  have notBase : vertex ≠ base := by
    intro same
    exact vertexApart (Fin.last (orbit.labels.length - cut.val))
      ((congrArg coordinates (VertexWord.arcFrom_last positive values orbit cut)).trans
        (congrArg original same).symm)
  have notCut : vertex ≠ orbit.get cut := by
    intro same
    exact vertexApart ⟨0, Nat.zero_lt_succ (orbit.labels.length - cut.val)⟩
      ((congrArg coordinates (VertexWord.arcFrom_first positive values orbit cut)).trans
        (congrArg original same).symm)
  have chordOff := chord_vertex_apart positive coordinates values embedded orbit cut apart vertex notBase notCut
  apply vertex_off_of_closing_chord positive original embedded (orbit.labels.length - cut.val) child vertex
    vertexApart (fun edge => orbit.get ⟨cut.val + edge.val,
      (Nat.add_lt_add_left edge.isLt cut.val).trans_eq
        (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))⟩)
    (fun edge time => point_arcFrom positive coordinates values orbit cut edge time)
  intro time unit same
  exact chordOff time unit
    ((point_arcFrom_last positive coordinates values orbit cut time).symm.trans same)

/-- An excluded open original chord makes both retained complementary arc words embedded.

The supplied orbit and cut retain the original bounded occurrences. One
open base-to-cut exclusion law forces distinct endpoints and a positive
cut, so the original injective readings remain injective on both arcs.
Every ordinary edge then keeps its original contact law, and the closing
chords retain only the prescribed cyclic endpoint meetings.
-/
theorem arcs (positive : 0 < count) (coordinates : Fin vertexCount → Canonical)
    (values : Vec (Fin vertexCount) count)
    (embedded : Embedded positive (fun index => coordinates (values index)))
    (orbit : (Successor.bijection positive).Orbit base) (cut : Fin orbit.labels.length)
    (apart : ∀ (edge : Fin count) (edgeTime chordTime : Fraction.Rational),
      (0 ≤ edgeTime ∧ edgeTime ≤ 1) → (0 < chordTime ∧ chordTime < 1) →
        point positive (fun index => coordinates (values index)) edge edgeTime ≠
          line (coordinates (values base))
            (coordinates (values (orbit.get cut)) - coordinates (values base)) chordTime) :
    Embedded (Nat.zero_lt_succ cut.val)
        (fun index => coordinates (VertexWord.arcTo positive values orbit cut index)) ∧
      Embedded (Nat.zero_lt_succ (orbit.labels.length - cut.val))
        (fun index => coordinates (VertexWord.arcFrom positive values orbit cut index)) := by
  let original := fun index => coordinates (values index)
  have different : original (orbit.get cut) ≠ original base := by
    intro same
    have middle : line (original base) (original (orbit.get cut) - original base) (1 / 2) =
        original base := by
      rewrite [same]
      exact Segment.line_self _ _
    exact apart base 0 (1 / 2) (by decide) (by decide)
      ((point_zero positive original base).trans middle.symm)
  have cutPositive : 0 < cut.val := by
    apply Nat.pos_of_ne_zero
    intro zero
    have originalCut : orbit.get cut = base := by
      rewrite [orbit.get_eq, zero]
      rfl
    exact different (congrArg original originalCut)
  have toUnique : Function.Injective
      (fun index => coordinates (VertexWord.arcTo positive values orbit cut index)) := by
    intro first last same
    apply VertexWord.arcTo_reading_injective positive orbit cut original embedded.vertex_injective
    exact (congrArg coordinates (VertexWord.arcTo_apply positive values orbit cut first)).symm.trans
      (same.trans (congrArg coordinates (VertexWord.arcTo_apply positive values orbit cut last)))
  have fromUnique : Function.Injective
      (fun index => coordinates (VertexWord.arcFrom positive values orbit cut index)) := by
    intro first last same
    apply VertexWord.arcFrom_reading_injective positive orbit cut cutPositive original
      embedded.vertex_injective
    exact (congrArg coordinates
      (VertexWord.arcFrom_apply positive values orbit cut first)).symm.trans
      (same.trans (congrArg coordinates (VertexWord.arcFrom_apply positive values orbit cut last)))
  constructor
  · apply embedded_of_closing_chord positive original embedded cut.val _ toUnique
      (orbit.get cut) base different.symm
      (congrArg coordinates (VertexWord.arcTo_first positive values orbit cut))
      (congrArg coordinates (VertexWord.arcTo_last positive values orbit cut))
      (fun edge => orbit.get ⟨edge.val, Nat.lt_trans edge.isLt cut.isLt⟩)
    · intro edge time
      exact point_arcTo positive coordinates values orbit cut edge time
    · intro edge edgeTime chordTime edgeUnit chordInterior same
      have complement : 0 < 1 - chordTime ∧ 1 - chordTime < 1 :=
        ⟨Arithmetic.sub_pos_direct chordInterior.2,
          (Arithmetic.sub_lt_sub_left_direct chordInterior.1 1).trans_eq (by ring1)⟩
      exact apart edge edgeTime (1 - chordTime) edgeUnit complement
        (same.trans
          (Segment.line_reverse (original (orbit.get cut)) (original base) chordTime).symm)
  · apply embedded_of_closing_chord positive original embedded (orbit.labels.length - cut.val)
      _ fromUnique
      base (orbit.get cut) different
      (congrArg coordinates (VertexWord.arcFrom_first positive values orbit cut))
      (congrArg coordinates (VertexWord.arcFrom_last positive values orbit cut))
      (fun edge => orbit.get ⟨cut.val + edge.val,
        (Nat.add_lt_add_left edge.isLt cut.val).trans_eq
          (Nat.add_sub_of_le (Nat.le_of_lt cut.isLt))⟩)
    · intro edge time
      exact point_arcFrom positive coordinates values orbit cut edge time
    · exact apart

end Embedded

end Purelib.Geometry.Rational.Polygon.Boundary
