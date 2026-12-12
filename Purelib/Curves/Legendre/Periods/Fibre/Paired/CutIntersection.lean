module

public import Purelib.Curves.Legendre.Periods.Fibre
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.ReferenceIntersections
public import Purelib.Curves.Legendre.Degeneration
public import Purelib.Topology.Surface.Sewing.CutIntersection
import Purelib.Curves.Legendre.Periods.Fibre.Paired
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchIntersectionRelations
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Fin.Two
import Purelib.Tactic.Ring

/-! # The cut-word intersection of the actual labelled collision pair

In the real Legendre chamber, the canonical ordered genus-one row lies
from the fixed-one branch to the moving branch. The actual moving-to-fixed
based pairs read as B minus A at zero and minus A at one when paired
against any closed row of the same cut. The original physical-loop
certificate discharges the repeated-branch correction in this pairing.
-/

public section

namespace Purelib.Curves.Legendre.Periods.Fibre.BranchLabels

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_zero)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open BasedBranchCutCoordinates (ReferenceCutBank)
open BasedBranchCutCoordinates.Pair (CutCoordinates)
open BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered Pair)
open OrderedBranchPairs.Ordered (Paired)
open Paired.PeriodPrograms (Prepared)
open Paired.PeriodCoordinates (CutBank ClosedCoordinates)
open Paired.ReferenceIntersections.CutBank (ReferenceReduction)
open Purelib.Curves.Legendre.Degeneration
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Sewing.CutIntersection.CutBoundaryWord.IntegralPairing

variable {parameter : Canonical} {frame : Paths.Frame parameter}
    {branches : BranchIsolation.Data (frameCurve frame)} {higher : 1 < (frameCurve frame).polynomial.natDegree}
    {base : FramedPuncturedGrid (frameCurve frame) branches higher} {lifted : LiftedPuncturedGrid base}
    {bank : BasedBranchBank lifted} {sheet : Fin 2} {ordered : Ordered bank sheet} {paired : Paired ordered}
    {prepared : Prepared paired} {cut : CutBank prepared}

/-- Use the existing reference rows with the same retained cut geometry, pairing, normal form and retraction. -/
private def referenceView (reference : ReferenceReduction cut) :
    ReferenceCutBank bank paired.split.ending.reference sheet :=
  ⟨cut.geometry, cut.integral, cut.normal, cut.retraction, reference.rows⟩

/-- The actual moving-to-fixed pair has the canonical closed-row intersections for the selected collision.

All pairings use the same literal cut word, integral pairing and retraction.
The sign is oriented from the moving branch to the selected fixed branch.
The zero-site answer includes the corrected B row, whose preceding A prefix
is empty at the unique genus-one index.
-/
theorem collision_intersection (labels : BranchLabels frame base.bank.toBranchCellBank)
    (real : parameter.im = 0) (positive : 0 < parameter.re) (unit : parameter.re < 1)
    (reference : ReferenceReduction cut) {word : List (OrientedEdge lifted.vertices.count)}
    (right : ClosedCoordinates word cut.integral) (site : Fin 2)
    (pair : Pair bank (labels.val.backward 1) (labels.val.backward (fixedLabel site)) sheet)
    (coordinates : CutCoordinates pair cut.integral) :
    SpanningCoordinates.intersection coordinates.span right.span =
      if site = 0 then
        SpanningCoordinates.intersection (cut.rows.get 0).b.span right.span -
          SpanningCoordinates.intersection (cut.rows.get 0).a.span right.span
      else -SpanningCoordinates.intersection (cut.rows.get 0).a.span right.span := by
  let crossing (index : BranchIsolation.Data.Index branches) :=
    SpanningCoordinates.intersection (reference.rows.get index).cut.span right.span
  have indices := labels.paired_labels real positive unit paired
  let rowA := SpanningCoordinates.intersection (cut.rows.get 0).a.span right.span
  let rowB := SpanningCoordinates.intersection (cut.rows.get 0).b.span right.span
  let fixedOne := labels.val.backward 2
  let moving := labels.val.backward 1
  have a : rowA = crossing fixedOne - crossing moving := by
    have actual := reference.a_intersection right (0 : Fin 1)
    rewrite [congrArg Prod.fst indices.1, congrArg Prod.snd indices.1] at actual
    exact actual
  have b : rowB = crossing fixedOne := by
    have actual := reference.b_intersection right (0 : Fin 1)
    rewrite [congrArg Prod.fst indices.1] at actual
    change rowB = crossing fixedOne + sumFin (fun earlier : Fin 1 => if earlier.val < 0 then
      SpanningCoordinates.intersection (cut.rows.get earlier).a.span right.span else 0) at actual
    have prefixZero : sumFin (fun earlier : Fin 1 => if earlier.val < 0 then
        SpanningCoordinates.intersection (cut.rows.get earlier).a.span right.span else 0) = 0 :=
      (sumFin_congr (fun earlier => ite_eq_right (Nat.not_lt_zero earlier.val))).trans sumFin_zero
    rewrite [prefixZero, Int.add_zero] at actual
    exact actual
  have exactPair : SpanningCoordinates.intersection coordinates.span right.span =
      crossing moving - crossing (labels.val.backward (fixedLabel site)) :=
    BasedBranchIntersectionRelations.ReferenceCutBank.reference_intersection
      (referenceView reference) right pair coordinates
  rcases Data.Fin.Two.finTwo_cases site with zero | one
  · subst site
    rewrite [ite_eq_left rfl]
    have fixed : labels.val.backward (fixedLabel 0) = paired.split.ending.reference := indices.2.symm
    have referenceZero : crossing paired.split.ending.reference = 0 := reference.reference_zero right
    calc
      _ = crossing moving := by
        rewrite [exactPair, fixed, referenceZero]
        ring1
      _ = crossing fixedOne - (crossing fixedOne - crossing moving) := by ring1
      _ = _ := congrArg₂ Int.sub b.symm a.symm
  · subst site
    rewrite [ite_eq_right (by decide +kernel : (1 : Fin 2) ≠ 0)]
    calc
      _ = crossing moving - crossing fixedOne := exactPair
      _ = -(crossing fixedOne - crossing moving) := by ring1
      _ = _ := congrArg Int.neg a.symm

end Purelib.Curves.Legendre.Periods.Fibre.BranchLabels

end
