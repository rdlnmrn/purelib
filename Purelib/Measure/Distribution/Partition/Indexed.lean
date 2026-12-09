module

public import Purelib.Measure.Distribution.Partition.Characterization
public import Purelib.GameTheory.SimplexVector
import Purelib.Measure.Distribution.Partition.Expectation
import Purelib.Data.List.OfFn.Basic

/-! Partition cell masses as a finite probability vector, with exact integration of cellwise observables. -/

public section

namespace Purelib.Measure.PositiveEventPartition

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat.Fraction
open Purelib.GameTheory

variable {α : Type} {D : Distribution α} (P : PositiveEventPartition D)

private theorem sum_table (s : List (α → Bool)) (v : (α → Bool) → Rational) :
    sumFin (fun i : Fin s.length => v (s[i.val]'i.isLt)) = (s.map v).sum :=
  (sumFin_eq_list_sum _).trans (congrArg List.sum (Data.List.OfFn.Basic.ofFn_map_cast s rfl v))

/-- The probability vector of the original indexed positive partition cells. -/
def probabilities : SimplexVector P.events.length where
  weight i := D.probability (P.events[i.val]'i.isLt)
  nonneg i := (P.positive _ (List.getElem_mem i.isLt)).le
  sum_one := (sum_table P.events D.probability).trans P.toEventPartition.probabilities_sum_one

/-- Each weight reads the exact probability of the retained event at that index. -/
theorem probabilities_weight (i : Fin P.events.length) :
    P.probabilities.weight i = D.probability (P.events[i.val]'i.isLt) := (rfl)

/-- Integrating a cellwise observable amounts to averaging its retained values with the partition probabilities. -/
theorem mean_cellValues {f : α → Rational} (H : P.CellwiseObservable f) :
    P.probabilities.mean (fun i => H.cellValue (P.events[i.val]'i.isLt)) = D.expectation f := by
  calc
    _ = sumFin (fun i : Fin P.events.length => D.eventIntegral (P.events[i.val]'i.isLt) f) := by
      apply sumFin_congr
      intro i
      exact (Purelib.Data.Rat.Fraction.mul_comm _ _).trans
        (P.eventIntegral_cellwise f H _ (List.getElem_mem i.isLt)).symm
    _ = _ := (sum_table P.events (fun e => D.eventIntegral e f)).trans (P.toEventPartition.total_expectation f)

end Purelib.Measure.PositiveEventPartition
