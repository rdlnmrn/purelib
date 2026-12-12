module

public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed
public import Purelib.Topology.Surface.Cut.WordAreaBounds
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Topology.Surface.Word.Pairing
import Purelib.Algebra.FiniteSum.Fin

/-! # Bound the complete closed-word correction from the original paired sides -/

namespace Purelib.Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample

open Purelib.Approximation.Rational.Budget
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open PrimitivePoint (Bounded)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea)
open Purelib.Topology.Surface.Cut

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}

/-- The complete closed cut has zero total discrepancy between actual and modeled increments.

The actual endpoint returns to the original anchor. Each stored generator
occurs with opposite signs, so the modeled coefficient sum also vanishes.
-/
public theorem closedCut_errorTotal_eq_zero
    {retained : BoundaryWord.ClosedCutWord labels edges} {primitive : Fin source → PrimitivePoint}
    {anchor : Fin source} (sample : AreaSample retained.word primitive (primitive anchor))
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor) :
    sample.errorTotal = PrimitivePoint.zero := by
  have total (index : Fin retained.word.alphabet.count) :
      Pairing.totalAt (WordArea.CutWordArea.word retained.word.alphabet.entries) index = 0 := by
    rw [← CutBoundaryWord.coefficients_entries retained.word, ← retained.word.signature.total_eq,
      IntegralPairing.CutBoundaryWord.total_eq_oneSided, retained.oneSided_false index]
    rfl
  have modeled : Pairing.linear
      (Pairing.totalAt (WordArea.CutWordArea.word retained.word.alphabet.entries)) sample.values =
      PrimitivePoint.zero := by
    apply Eq.trans _ (Pairing.linear_zero sample.values)
    unfold Pairing.linear
    apply congrArg₂ PrimitivePoint.mk
    · exact sumFin_congr (fun index => congrArg
        (fun value : Int => value * (sample.values index).left) (total index))
    · exact sumFin_congr (fun index => congrArg
        (fun value : Int => value * (sample.values index).right) (total index))
  have ordered : PathEndpoints OrientedEdge.start OrientedEdge.finish
      (retained.word.alphabet.entries.map BoundaryWord.CutWordEntry.edge) anchor anchor := by
    rw [retained.word.alphabet.edges_eq]
    exact closed
  rw [sample.errorTotal_eq, sample.steps_eq, WordArea.CutWordArea.errorTotal_eq _ _ _ ordered, modeled]
  change (⟨(primitive anchor).left - (primitive anchor).left - 0,
    (primitive anchor).right - (primitive anchor).right - 0⟩ : PrimitivePoint) = ⟨0, 0⟩
  exact congrArg₂ PrimitivePoint.mk
    ((congrArg (· - 0) (Gaussian.Basic.sub_self _)).trans (Gaussian.Basic.sub_zero 0))
    ((congrArg (· - 0) (Gaussian.Basic.sub_self _)).trans (Gaussian.Basic.sub_zero 0))

/-- On a complete closed cut the full correction is the actual accumulated step correction.

The endpoint term vanishes by the exact ordered paired-word total,
independently of the value at the original anchor.
-/
public theorem closedCut_closedCorrection_eq
    {retained : BoundaryWord.ClosedCutWord labels edges} {primitive : Fin source → PrimitivePoint}
    {anchor : Fin source} (sample : AreaSample retained.word primitive (primitive anchor))
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor) :
    sample.closedCorrection = sample.correction := by
  rw [sample.closedCorrection_eq, sample.closedCut_errorTotal_eq_zero closed]
  have zero : edgeArea (primitive anchor) PrimitivePoint.zero = 0 := by
    change (primitive anchor).left * 0 - 0 * (primitive anchor).right = 0
    rw [Gaussian.Basic.mul_zero, Gaussian.Basic.zero_mul, Gaussian.Basic.sub_self]
  rw [zero, Gaussian.Basic.sub_zero]

/-- The original paired increments pay the complete retained closed-word area correction.

The common endpoint bound controls both components of each actual
generator. The original ordered pairs bound the errors of every
negative occurrence, and complete pairing makes the anchor term zero.
-/
public theorem closedCorrection_accurate_of_pairing
    {retained : BoundaryWord.ClosedCutWord labels edges} {primitive : Fin source → PrimitivePoint}
    {anchor : Fin source} (sample : AreaSample retained.word primitive (primitive anchor))
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor)
    {magnitude allowance : AreaCoordinate} (positive : 0 < allowance) (nonnegative : 0 ≤ magnitude)
    (bounded : ∀ vertex, Bounded (primitive vertex) magnitude)
    (paired : ∀ pair ∈ retained.pairing.pairs,
      Bounded (((primitive pair.first.finish).sub (primitive pair.first.start)).add
        ((primitive pair.second.finish).sub (primitive pair.second.start)))
        (Aggregate.perTerm
          (Weighted.allowance allowance (WordAreaBounds.CutWordArea.areaWeight magnitude edges.length))
          edges.length)) :
    normSq sample.closedCorrection < allowance := by
  have provenance : ∀ entry ∈ retained.word.alphabet.entries, entry.PairProvenance retained.pairing.pairs := by
    rw [retained.word_eq]
    exact BoundaryWord.ProjectedEdgePairing.boundaryWord_provenance retained.pairing
  have perPairNonnegative := (Aggregate.perTerm_positive
    (Weighted.allowance_positive positive (WordAreaBounds.CutWordArea.areaWeight_nonnegative
      nonnegative edges.length)) edges.length).le
  rw [sample.closedCut_closedCorrection_eq closed]
  have valuesRead := WordErrors.CutBoundaryWord.AreaSample.values_apply sample
  apply WordAreaBounds.CutBoundaryWord.AreaSample.correction_accurate sample closed positive nonnegative
    (WordErrors.CutWordArea.errors_of_pairing perPairNonnegative provenance valuesRead paired)
  · intro entry _
    rw [WordErrors.SignedGenerator.linear_eq, valuesRead]
    have difference : Bounded
        ((primitive (retained.word.alphabet.generators entry.letter.index).finish).sub
          (primitive (retained.word.alphabet.generators entry.letter.index).start)) (4 * magnitude) :=
      WordAreaBounds.PrimitivePoint.Bounded.sub (bounded _) (bounded _)
    split
    · exact WordAreaBounds.PrimitivePoint.Bounded.neg difference
    · exact difference
  · intro entry _
    exact bounded entry.edge.start

end Purelib.Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample
