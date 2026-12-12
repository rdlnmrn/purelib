module

public import Purelib.Topology.Surface.Cut.WordAreaBounds.ClosedCut
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.Word.Pairing
import Purelib.Topology.Surface.Cut.WordErrors
import Purelib.Tactic.Ring

/-! # Pay the original closed-word correction by relative primitive displacements -/

namespace Purelib.Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample

open Purelib.Approximation.Rational.Budget
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Surface.Word
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea edgeListArea)
open Purelib.Topology.Surface.Cut
open PrimitivePoint (Bounded)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}

/-- Subtracting the same primitive origin preserves the ordered increment. -/
private theorem recentered_increment (first last origin : PrimitivePoint) :
    (last.sub origin).sub (first.sub origin) = last.sub first :=
  congrArg₂ PrimitivePoint.mk (by
    change (last.left - origin.left) - (first.left - origin.left) = last.left - first.left
    ring1)
    (by
      change (last.right - origin.right) - (first.right - origin.right) = last.right - first.right
      ring1)

/-- Shifting every primitive point contributes only the telescoping endpoint correction. -/
private theorem recentered_edgeListArea (primitive : Fin source → PrimitivePoint) (origin : PrimitivePoint)
    {first last : Fin source} (path : PathEndpoints OrientedEdge.start OrientedEdge.finish edges first last) :
    edgeListArea (fun vertex => (primitive vertex).sub origin) edges =
      edgeListArea primitive edges - edgeArea origin ((primitive last).sub (primitive first)) := by
  induction path with
  | nil vertex =>
    change 0 = 0 - edgeArea origin ((primitive vertex).sub (primitive vertex))
    unfold edgeArea PrimitivePoint.sub
    ring1
  | @cons edge remaining finish tail previous =>
    let shifted (vertex : Fin source) := (primitive vertex).sub origin
    change edgeArea (shifted edge.start) (shifted edge.finish) + edgeListArea shifted remaining =
      edgeArea (primitive edge.start) (primitive edge.finish) + edgeListArea primitive remaining -
        edgeArea origin ((primitive finish).sub (primitive edge.start))
    rw [previous]
    dsimp only [shifted]
    unfold edgeArea PrimitivePoint.sub
    ring1

/-- Relative readings at the actual anchor suffice to pay the retained closed-word correction.

The original closed area and each ordered generator increment keep the
same value after recentering. Hence the existing original correction and
its translated expression share the same bound.
-/
public theorem closedCorrection_accurate_of_pairing_relative
    {retained : BoundaryWord.ClosedCutWord labels edges} {primitive : Fin source → PrimitivePoint}
    {anchor : Fin source} (sample : AreaSample retained.word primitive (primitive anchor))
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    {magnitude allowance : AreaCoordinate} (positive : 0 < allowance) (nonnegative : 0 ≤ magnitude)
    (bounded : ∀ vertex, Bounded ((primitive vertex).sub (primitive anchor)) magnitude)
    (paired : ∀ pair ∈ retained.pairing.pairs,
      Bounded (((primitive pair.first.finish).sub (primitive pair.first.start)).add
        ((primitive pair.second.finish).sub (primitive pair.second.start)))
        (Aggregate.perTerm
          (Weighted.allowance allowance (WordAreaBounds.CutWordArea.areaWeight magnitude edges.length))
          edges.length)) :
    normSq sample.closedCorrection < allowance := by
  let origin := primitive anchor
  let shifted (vertex : Fin source) := (primitive vertex).sub origin
  let translated := AreaSample.build retained.word shifted (shifted anchor)
  have increment (first last : Fin source) :
      (shifted last).sub (shifted first) = (primitive last).sub (primitive first) :=
    recentered_increment (primitive first) (primitive last) origin
  have pairedShifted (pair) (member : pair ∈ retained.pairing.pairs) : Bounded
      (((shifted pair.first.finish).sub (shifted pair.first.start)).add
        ((shifted pair.second.finish).sub (shifted pair.second.start)))
      (Aggregate.perTerm (Weighted.allowance allowance
        (WordAreaBounds.CutWordArea.areaWeight magnitude edges.length)) edges.length) := by
    rw [increment, increment]
    exact paired pair member
  have values (index : Fin retained.word.alphabet.count) : translated.values index = sample.values index :=
    (WordErrors.CutBoundaryWord.AreaSample.values_apply translated index).trans
      ((increment _ _).trans (WordErrors.CutBoundaryWord.AreaSample.values_apply sample index).symm)
  let matrix := fun row column => retained.word.signature.matrix row column
  have sameContract : Pairing.contract matrix translated.values = Pairing.contract matrix sample.values :=
    sumFin_congr fun row => sumFin_congr fun column => by
      rw [values row, values column]
  have sameArea : edgeListArea shifted edges = edgeListArea primitive edges :=
    (recentered_edgeListArea primitive origin closed).trans (by unfold edgeArea PrimitivePoint.sub; ring1)
  have sameCorrection : translated.closedCorrection = sample.closedCorrection := by
    have areaRead := (translated.closed_area_eq closed).symm.trans (sameArea.trans (sample.closed_area_eq closed))
    exact (show translated.closedCorrection =
        (Pairing.contract matrix translated.values + translated.closedCorrection) -
          Pairing.contract matrix translated.values by ring1).trans
      ((congrArg₂ (· - ·) areaRead sameContract).trans (by ring1))
  exact (congrArg normSq sameCorrection).symm.trans_lt
    (translated.closedCorrection_accurate_of_pairing closed positive nonnegative bounded pairedShifted)

end Purelib.Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample
