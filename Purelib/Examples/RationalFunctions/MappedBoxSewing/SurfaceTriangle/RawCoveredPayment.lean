module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCovered

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Integration.Partition.Interval.Bisection
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.OfFn.Basic
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Integration.Program.Gaussian.Combination
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Admission.Restriction
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.Gaussian.Norm.Sum.Basic

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Jacobian.Boundary.SurfaceReference.Triangle
namespace Raw.Covered.Payment

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum)
open Purelib.Integration
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

/-- Every actual retained physical leaf lies in the same original unit source interval. -/
private theorem within (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (Covered.physical root index).Within 0 1 := by
  have ordered : (Covered.physical root index).start ≤ (Covered.physical root index).finish := by
    rewrite [Covered.physical_original]
    exact ((Covered.leaves.get root)[index.val]'index.isLt).1.valid
  exact ⟨(Covered.endpoints root index).1.1, ordered, (Covered.endpoints root index).2.2⟩

/-- Retain the exact ordered physical interval word before any source-payment callbacks. -/
private def intervals : VectorData (List Partition.Interval) 3 :=
  vectorOfFn fun root => List.ofFn (Covered.physical root)

/-- The actual physical interval word keeps the same original strict-cover length. -/
private theorem interval_count (root : Fin 3) :
    (intervals.get root).length = (Covered.leaves.get root).length := by
  rewrite [show intervals.get root = List.ofFn (Covered.physical root) from vectorOfFn_apply _ root]
  exact length_ofFn

/-- The actual physical interval word keeps the same original strict-leaf interval order. -/
private theorem interval_original (root : Fin 3) :
    intervals.get root = (Covered.leaves.get root).map Path.Cover.Leaf.interval := by
  exact (vectorOfFn_apply _ root).trans
    ((ofFn_congr (Covered.physical_original root)).trans
      (ofFn_map_cast (Covered.leaves.get root) rfl Path.Cover.Leaf.interval))

/-- The original cover supplies the real unit-endpoint chain of these same retained physical intervals. -/
private theorem chain (root : Fin 3) : Partition.Interval.Chain 0 1 (intervals.get root) := by
  have actual := (Normalized.scans.get root).traversal.cover.leaves_chain
  rewrite [← Covered.leaves_original root] at actual
  have first := (Normalized.scans.get root).start_eq.trans (Corners.preparations.get root).edge_start
  have last := (Normalized.scans.get root).stop_eq.trans (Corners.preparations.get root).edge_stop
  rewrite [first, last, ← interval_original root] at actual
  exact actual

/-- Every interval in the original chronological word retains its true closed unit bounds. -/
private theorem bounds (root : Fin 3) (interval : Partition.Interval) (member : interval ∈ intervals.get root) :
    interval.Within 0 1 := by
  have retained := Eq.mp (congrArg (fun word => interval ∈ word) (vectorOfFn_apply
    (fun root => List.ofFn (Covered.physical root)) root)) member
  obtain ⟨index, original⟩ := mem_ofFn.mp retained
  exact Eq.mp (congrArg (fun value : Partition.Interval => value.Within 0 1) original) (within root index)

/-- Read the same original leaf programme pointer stored in its completed source row. -/
private def program (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : RefinementProgram :=
  ((Covered.sources.get root).get index).program

/-- The original formal restriction jets give each saved programme its actual signed affine coefficient. -/
private theorem admitted (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (program root index).Admits (fun time =>
      (Corners.preparations.get root).turningCoefficient 1
        ((Covered.physical root index).start +
          ((Covered.physical root index).finish - (Covered.physical root index).start) * time) *
        (⟨(Covered.physical root index).finish - (Covered.physical root index).start, 0⟩ : Canonical)) := by
  have actual := Covered.admitted root index
  rewrite [Covered.sources_original root] at actual
  exact actual.congr (fun time _ _ =>
    (((Covered.banks.get root).pieces.get index).turningCoefficient_congr
      ((Corners.preparations.get root).restrict
        (0 + (1 - 0) * (Covered.physical root index).start)
        (0 + (1 - 0) * (Covered.physical root index).finish)) rfl (by ring1) (by ring1) 1 time).trans
      ((Corners.preparations.get root).turningCoefficient_restrict
        (Covered.physical root index).start (Covered.physical root index).finish 1 time))

/-- Retain the original leaf index order once before whole-fold and comparison construction. -/
@[expose] public def Positions (root : Fin 3) := List (Fin (Covered.leaves.get root).length)

/-- Cache the actual original chronological occurrence indices. -/
@[expose] public def positions : DependentVector Positions := .ofFn fun _ => List.ofFn (fun index => index)

/-- The cached occurrence order is the original complete bounded index enumeration. -/
public theorem positions_original (root : Fin 3) : positions.get root = List.ofFn (fun index => index) :=
  DependentVector.ofFn_get _ root

/-- Cache the same original programme word without invoking any programme or output factory. -/
private def words : VectorData (List RefinementProgram) 3 := vectorOfFn fun root => List.ofFn (program root)

/-- The saved programme word is exactly the actual original ordered leaf occurrence map. -/
private theorem word_original (root : Fin 3) :
    (positions.get root).map (program root) = words.get root := by
  rewrite [positions_original root]
  have displayed : (List.ofFn (fun index : Fin (Covered.leaves.get root).length => index)).map
      (program root) = List.ofFn (program root) := map_ofFn
  exact displayed.trans (vectorOfFn_apply (fun root : Fin 3 => List.ofFn (program root)) root).symm

/-- The genuine original finite primitive telescope bounds the same root and leaf programme samples. -/
private theorem sample_le (root : Fin 3) (stage : Nat) :
    normSq (((Corners.sources.get root).program.model stage).integralSample -
      gaussianSum ((words.get root).map fun actual => (actual.model stage).integralSample)) ≤
      quarterRadius (RefinementProgram.Admits.restrictionScale
        (Corners.sources.get root).program.errorScale (words.get root)) stage := by
  have leaf_admitted (index : Fin (intervals.get root).length) :
      (program root (Fin.cast (interval_count root) index)).Admits (fun time =>
        let interval := (intervals.get root)[index.val]'index.isLt
        (Corners.preparations.get root).turningCoefficient 1
          (interval.start + (interval.finish - interval.start) * time) *
            (⟨interval.finish - interval.start, 0⟩ : Canonical)) := by
    have original : (intervals.get root)[index.val]'index.isLt =
        Covered.physical root (Fin.cast (interval_count root) index) := by
      have read {left right : List Partition.Interval} (same : left = right) (entry : Fin left.length) :
          left[entry.val]'entry.isLt =
            right[entry.val]'(Eq.mp (congrArg (fun word => entry.val < word.length) same) entry.isLt) := by
        cases same
        rfl
      have displayed : intervals.get root = List.ofFn (Covered.physical root) := vectorOfFn_apply _ root
      have bounded : index.val < (List.ofFn (Covered.physical root)).length :=
        Eq.mp (congrArg (fun word => index.val < word.length) displayed) index.isLt
      exact (read displayed index).trans
        (getElem_ofFn (Covered.physical root) (Fin.cast (interval_count root) index) bounded)
    rewrite [original]
    exact admitted root (Fin.cast (interval_count root) index)
  have actual := RefinementProgram.Admits.chain_sample_le (chain root) (bounds root)
    (Corners.admitted root) (fun index => program root (Fin.cast (interval_count root) index)) leaf_admitted stage
  have order := ofFn_cast (interval_count root) (program root)
  rewrite [order, ← show words.get root = List.ofFn (program root) from vectorOfFn_apply _ root,
    RefinementProgram.geometricSum_sample_eq_gaussianSum] at actual
  exact actual

/-- Read the actual saved output of one original completed leaf observation. -/
@[expose] public def head (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : CoherentNamed :=
  ((Covered.observations.get root).get index).output

/-- Read the actual saved geometric stream of one original completed leaf observation. -/
public def geometric (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : GeometricApproximation :=
  ((Covered.observations.get root).get index).geometric

/-- The two new whole folds keep the same productive and geometric leaf observations. -/
@[expose] public def Fold := CoherentNamed × GeometricApproximation

/-- Cache only the missing whole leaf folds from the actual saved heads and geometric streams. -/
@[expose] public def folds : VectorData Fold 3 := vectorOfFn fun root =>
  (Sum.sumList ((positions.get root).map (head root)),
    Sum.geometricList ((positions.get root).map (geometric root)))

/-- The productive fold keeps the exact original chronological head word. -/
public theorem output_original (root : Fin 3) :
    (folds.get root).1 = Sum.sumList ((positions.get root).map (head root)) :=
  congrArg Prod.fst (vectorOfFn_apply _ root)

/-- The geometric fold keeps the exact original chronological geometric word. -/
private theorem geometric_original (root : Fin 3) :
    (folds.get root).2 = Sum.geometricList ((positions.get root).map (geometric root)) :=
  congrArg Prod.snd (vectorOfFn_apply _ root)

/-- The missing whole-fold controller relates the actual two saved leaf folds. -/
private def FoldMeaning (root : Fin 3) := NamedEquivalent
  (folds.get root).1.name (folds.get root).2.toApproximation.toNamed

/-- Compose the original saved leaf controllers once into the missing whole-fold controller. -/
private def foldMeaningAt (root : Fin 3) : FoldMeaning root :=
  Sum.equivalent_geometric_ofHeadComparisons (head root) (geometric root)
    (fun index => ((Covered.observations.get root).get index).comparison) (positions.get root)
    (folds.get root).1 (folds.get root).2 (output_original root) (geometric_original root)

/-- Retain every newly required whole-leaf controller before any root-to-word consumer. -/
private def foldMeanings : DependentVector FoldMeaning := .ofFn foldMeaningAt

/-- Each stored whole-leaf controller is its exact supplied-head composition with the saved leaf factors. -/
private theorem fold_meaning_original (root : Fin 3) : foldMeanings.get root =
    Sum.equivalent_geometric_ofHeadComparisons (head root) (geometric root)
      (fun index => ((Covered.observations.get root).get index).comparison) (positions.get root)
      (folds.get root).1 (folds.get root).2 (output_original root) (geometric_original root) :=
  DependentVector.ofFn_get _ root

/-- The exact programme error budgets determine the actual finite restriction payment. -/
private def payment (root : Fin 3) : Rational := RefinementProgram.Admits.restrictionScale
  (Corners.sources.get root).program.errorScale (words.get root)

/-- The genuine original source allowance proves the actual finite payment nonnegative. -/
private theorem payment_nonnegative (root : Fin 3) : 0 ≤ payment root :=
  RefinementProgram.Admits.restrictionScale_nonneg _ (Corners.sources.get root).program.errorScale_nonneg _

/-- The paid comparison retains the original root output and the same ordered leaf output fold. -/
@[expose] public def Meaning (root : Fin 3) :=
  NamedEquivalent (Corners.observations.get root).output.name (folds.get root).1.name

/-- Pay the real cover-chain discrepancy using both original saved whole controllers in their original order. -/
public def compareAt (root : Fin 3) : Meaning root :=
  RefinementProgram.whole_word_output_equivalent_ofObservations (Corners.sources.get root).program
    (program root) (positions.get root) (words.get root) (word_original root) (head root) (geometric root)
    (fun index => ((Covered.observations.get root).get index).output_original)
    (fun index => ((Covered.observations.get root).get index).geometric_original)
    (Corners.observations.get root).output (folds.get root).1
    (Corners.observations.get root).geometric (folds.get root).2
    (Corners.observations.get root).output_original (Corners.observations.get root).geometric_original
    (output_original root) (geometric_original root)
    (fun index => ((Covered.observations.get root).get index).comparison)
    (fun index => ((Covered.observations.get root).get index).comparison_original)
    (Corners.observations.get root).comparison (Corners.observations.get root).comparison_original
    (foldMeanings.get root) (fold_meaning_original root) (payment root) (payment_nonnegative root)
    (sample_le root)

/-- Retain the three actual paid whole-to-leaf comparisons once before canonical endpoint consumers. -/
@[expose] public def meanings : DependentVector Meaning := .ofFn compareAt

/-- Every paid comparison retains its complete original supplied-controller algorithm and same error payment. -/
private theorem meaning_original (root : Fin 3) : meanings.get root = compareAt root :=
  DependentVector.ofFn_get _ root

end Raw.Covered.Payment

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
