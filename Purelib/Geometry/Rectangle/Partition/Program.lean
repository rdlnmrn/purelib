module

public import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
public import Purelib.Integration.Program.Gaussian.Admission.Restriction
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius

/-!
# Admitted programs on an original retained axis partition

The original partition's increasing walk supplies its actual exhaustive
interval occurrences and endpoints. Supplied bounded cell and program
banks remain unchanged. Genuine whole-cell admissions, rather than a
boundary-integral equality, derive their ordered source reassembly.
-/

public section

namespace Purelib.Geometry.Rectangle.AxisPartition

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (ofFn_cast)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

/-- The retained exhaustive walk has exactly the original cached bounded occurrence count. -/
private theorem walk_count {cuts : List Rational} (partition : AxisPartition 0 1 cuts) :
    partition.count = partition.walk.edges.length :=
  partition.count_eq.trans (congrArg List.length partition.walk_edges.symm)

/-- Exact original cell readbacks preserve each same bounded walk occurrence and its original parent. -/
private theorem walk_cell {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (index : Fin partition.walk.edges.length) :
    cells (Fin.cast partition.walk_count.symm index) = partition.walk.edges[index.val]'index.isLt := by
  refine (original _).trans ?_
  exact getElem_congr partition.walk_edges.symm rfl (Fin.cast partition.count_eq
    (Fin.cast partition.walk_count.symm index)).isLt

/-- Genuine original cell admissions bound the same-stage discrepancy on the exhaustive retained partition.

The original increasing walk supplies every actual bounded occurrence and
both original endpoints. The true affine coefficient chain pays the
finite sample telescope; no output balance or restriction-program factory
is assumed, and the actual source and target models remain unchanged.
-/
theorem admitted_sample_le {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (source : RefinementProgram) (coefficient : Rational → Canonical)
    (sourceAdmitted : source.Admits coefficient) (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits (fun time =>
      coefficient ((cells index).lower + ((cells index).upper - (cells index).lower) * time) *
        (⟨(cells index).upper - (cells index).lower, 0⟩ : Canonical))) (stage : Nat) :
    Norm.Basic.normSq ((source.model stage).integralSample -
      (RefinementProgram.geometricSum (List.ofFn programs)).sample stage) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale source.errorScale (List.ofFn programs)) stage := by
  have actual := RefinementProgram.Admits.walk_sample_le partition.walk
    (fun _ member => partition.interval_bounds member) sourceAdmitted
    (fun index => programs (Fin.cast partition.walk_count.symm index)) (by
      intro index
      have genuine := admitted (Fin.cast partition.walk_count.symm index)
      rewrite [partition.walk_cell cells original index] at genuine
      exact genuine) stage
  rewrite [ofFn_cast partition.walk_count.symm programs] at actual
  exact actual

/-- Genuine admissions derive a reassembly comparison indexed by both supplied original output caches.

The original cell readbacks and finite table equation retain every bounded
occurrence, including its order. The actual per-occurrence heads and both
whole geometric observations are supplied caches. The existing exhaustive
walk proves the endpoint telescope. Neither a desired source balance nor intermediate
restriction-program factories are inputs.
-/
def admitted_output_ofObservations {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (source : RefinementProgram) (coefficient : Rational → Canonical)
    (sourceAdmitted : source.Admits coefficient) (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits (fun time =>
      coefficient ((cells index).lower + ((cells index).upper - (cells index).lower) * time) *
        (⟨(cells index).upper - (cells index).lower, 0⟩ : Canonical)))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs)
    (heads : Fin partition.count → CoherentNamed)
    (heads_eq : ∀ index, heads index = (programs index).output)
    (first last : CoherentNamed) (first_eq : first = source.output)
    (last_eq : last = RefinementProgram.outputSum word)
    (before after : Geometric.GeometricApproximation) (before_eq : before = source.geometric)
    (after_eq : after = RefinementProgram.geometricSum word) :
    Equivalence.NamedEquivalent first.name last.name :=
  RefinementProgram.Admits.walk_output_equivalent_ofObservations partition.walk
    (fun _ member => partition.interval_bounds member) sourceAdmitted programs
    (fun index => Fin.cast partition.walk_count.symm index) (by
      intro index
      have actual := admitted (Fin.cast partition.walk_count.symm index)
      have cell := partition.walk_cell cells original index
      rewrite [cell] at actual
      exact actual) (List.ofFn (fun index : Fin partition.count => index))
    (ofFn_cast partition.walk_count.symm (fun index : Fin partition.count => index)).symm
    word (word_eq.trans Purelib.Data.List.OfFn.Basic.map_ofFn.symm)
    heads heads_eq first last first_eq last_eq before after before_eq after_eq

/-- Construct the missing observations for the original retained-axis output contract.

The same adopting comparison derives reassembly from actual admissions and
endpoint chains. Callers with retained head and geometric observations pass
them to the adopting entry instead.
-/
def admitted_output {cuts : List Rational} (partition : AxisPartition 0 1 cuts)
    (cells : Fin partition.count → Interval)
    (original : ∀ index, cells index =
      partition.intervals[(Fin.cast partition.count_eq index).val]'(Fin.cast partition.count_eq index).isLt)
    (source : RefinementProgram) (coefficient : Rational → Canonical)
    (sourceAdmitted : source.Admits coefficient) (programs : Fin partition.count → RefinementProgram)
    (admitted : ∀ index, (programs index).Admits (fun time =>
      coefficient ((cells index).lower + ((cells index).upper - (cells index).lower) * time) *
        (⟨(cells index).upper - (cells index).lower, 0⟩ : Canonical)))
    (word : List RefinementProgram) (word_eq : word = List.ofFn programs)
    (first last : CoherentNamed) (first_eq : first = source.output)
    (last_eq : last = RefinementProgram.outputSum word) :
    Equivalence.NamedEquivalent first.name last.name :=
  partition.admitted_output_ofObservations cells original source coefficient sourceAdmitted programs admitted
    word word_eq
    (fun index => (programs index).output) (fun _ => rfl) first last first_eq last_eq
    source.geometric (RefinementProgram.geometricSum word) rfl rfl

end Purelib.Geometry.Rectangle.AxisPartition
