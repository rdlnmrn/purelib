module

public import Purelib.Geometry.Plane.PolynomialForm.Green
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.List.Permutation
import Purelib.Data.Gaussian.Norm.Sum.Indexed
public import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Tactic.Ring

/-!
# Exact finite families of polynomial mapped patches

The original maps, boxes and dependent derivative/boundary banks remain
indices. Ordered side occurrences are original bounded index pairs. A
constructive permutation accounts for every occurrence as an outer side
or one of the supplied right/top pairs. Actual coordinate-seam witnesses
derive each pair's source cancellation. The same retained source programs
therefore realize the derived finite outer source sum.
-/

public section

namespace Purelib.Geometry.Plane.PolynomialForm.Pullback.Family

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed sumNamed_equivalent_geometricSum)

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Sum
open Purelib.Data.List
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Integration.Polynomial.Gaussian.Partition
open Purelib.Integration.Polynomial.Gaussian.Segment.Basic (PolynomialSegment)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.CCL.Progressive
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Riemann.Periods

/-- The original dependent expression banks retain each original bounded map as their index. -/
abbrev Expressions {count : Nat} (maps : VectorData RationalMap count) :=
  DependentVector (fun index => RationalMap.Expressions (maps.get index))

/-- The original boundary caches retain their boxes and actual same-form pullback coefficients. -/
abbrev Boundaries {count : Nat} (maps : VectorData RationalMap count) (boxes : VectorData Box count)
    (expressions : Expressions maps) (original : VectorData (Sparse Rational 2) 2) :=
  DependentVector (fun index => PolynomialBoundary (boxes.get index)
    (coefficients (expressions.get index) original 0) (coefficients (expressions.get index) original 1))

/-- An original bounded patch index and its positively ordered bottom/right/top/left side index. -/
abbrev Occurrence (count : Nat) := Fin count × Fin 4

/-- The four original ordered side positions of one bounded patch. -/
@[expose] def sides {count : Nat} (index : Fin count) : List (Occurrence count) :=
  [(index, 0), (index, 1), (index, 2), (index, 3)]

/-- Enumerate every original patch-side occurrence once in patch and positive side order. -/
@[expose] def occurrences (count : Nat) : List (Occurrence count) :=
  (List.ofFn (fun index : Fin count => index)).flatMap sides

/-- Preserve both actual ordered side occurrences of every supplied right/top seam pair. -/
@[expose] def paired {count : Nat} (seams : List (Fin count × Fin count)) : List (Occurrence count) :=
  seams.flatMap (fun seam => [(seam.1, 1), (seam.2, 2)])

/-- Original side incidence accounts for every occurrence as outer or one of the retained internal pairs.

The witness is the existing constructive list permutation, retaining actual
bounded positions and multiplicities. Its certificate checker reports typed
failure on these same indexed lists.
-/
@[expose] def Incidence {count : Nat} (outer : List (Occurrence count))
    (seams : List (Fin count × Fin count)) : Prop :=
  List.Perm (occurrences count) (outer ++ paired seams)

variable {count : Nat} {maps : VectorData RationalMap count} {boxes : VectorData Box count}
variable {expressions : Expressions maps} {original : VectorData (Sparse Rational 2) 2}

/-- Each supplied original source row is the actual four-side source of its same retained boundary cache. -/
@[expose] def SourcesOriginal (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) : Prop :=
  ∀ index, sources.get index = (boundaries.get index).source

/-- Every original source row retains exactly its four positively ordered side positions. -/
theorem source_length {boundaries : Boundaries maps boxes expressions original}
    {sources : VectorData Source.PolynomialPath count} (same : SourcesOriginal boundaries sources) (index : Fin count) :
    (sources.get index).length = 4 := by
  rewrite [same index]
  rfl

/-- Read an actual already retained source segment at its original patch and side position. -/
@[expose] def side {boundaries : Boundaries maps boxes expressions original}
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources)
    (occurrence : Occurrence count) : PolynomialSegment :=
  (sources.get occurrence.1)[occurrence.2.val]'(by
    rewrite [source_length same occurrence.1]
    exact occurrence.2.isLt)

/-- The original lower-side lookup reads that same boundary source occurrence. -/
theorem side_bottom {boundaries : Boundaries maps boxes expressions original}
    {sources : VectorData Source.PolynomialPath count} (same : SourcesOriginal boundaries sources) (index : Fin count) :
    side sources same (index, 0) = (boundaries.get index).bottomSource := by
  exact getElem_congr (same index) (Eq.refl (0 : Nat)) (by
    rewrite [source_length same index]
    decide)

/-- The original right-side lookup reads that same boundary source occurrence. -/
theorem side_right {boundaries : Boundaries maps boxes expressions original}
    {sources : VectorData Source.PolynomialPath count} (same : SourcesOriginal boundaries sources) (index : Fin count) :
    side sources same (index, 1) = (boundaries.get index).rightSource := by
  exact getElem_congr (same index) (Eq.refl (1 : Nat)) (by
    rewrite [source_length same index]
    decide)

/-- The original upper-side lookup reads that same boundary source occurrence. -/
theorem side_top {boundaries : Boundaries maps boxes expressions original}
    {sources : VectorData Source.PolynomialPath count} (same : SourcesOriginal boundaries sources) (index : Fin count) :
    side sources same (index, 2) = (boundaries.get index).topSource := by
  exact getElem_congr (same index) (Eq.refl (2 : Nat)) (by
    rewrite [source_length same index]
    decide)

/-- The original left-side lookup reads that same boundary source occurrence. -/
theorem side_left {boundaries : Boundaries maps boxes expressions original}
    {sources : VectorData Source.PolynomialPath count} (same : SourcesOriginal boundaries sources) (index : Fin count) :
    side sources same (index, 3) = (boundaries.get index).leftSource := by
  exact getElem_congr (same index) (Eq.refl (3 : Nat)) (by
    rewrite [source_length same index]
    decide)

/-- The full original side inventory sums to the exact finite sum of its original boundary integrals. -/
theorem inventory_integral (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources) :
    Basic.gaussianSum ((occurrences count).map (fun occurrence => (side sources same occurrence).integralSample)) =
      sumFin (fun index => (boundaries.get index).integral) := by
  dsimp only [occurrences]
  rewrite [Basic.gaussianSum_map_flatMap]
  have each (index : Fin count) :
      Basic.gaussianSum ((sides index).map (fun occurrence => (side sources same occurrence).integralSample)) =
        (boundaries.get index).integral := by
    dsimp only [sides, List.map, Basic.gaussianSum]
    rewrite [side_bottom same, side_right same, side_top same, side_left same]
    have readback := (boundaries.get index).source_sample
    change _ + (_ + (_ + (_ + 0))) = _ at readback
    exact readback
  rewrite [Map.map_congr_left (fun index _ => each index), OfFn.Basic.map_ofFn]
  exact (Indexed.sumFin_eq_gaussianSum _).symm

/-- Every internal pair cancels by its actual coordinate seam and original reversed source parameter. -/
theorem paired_zero (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources)
    (unit : ∀ index, (maps.get index).UnitDenominators) (seams : List (Fin count × Fin count))
    (geometry : ∀ seam ∈ seams,
      (maps.get seam.1).RightTopSeam (boxes.get seam.1) (maps.get seam.2) (boxes.get seam.2)) :
    Basic.gaussianSum ((paired seams).map (fun occurrence => (side sources same occurrence).integralSample)) = 0 := by
  induction seams with
  | nil => rfl
  | cons seam remaining ih =>
    have cancel := seam_samples_cancel (geometry seam List.mem_cons_self) (unit seam.1) (unit seam.2)
      (expressions.get seam.1) (expressions.get seam.2) original
      (boundaries.get seam.1) (boundaries.get seam.2)
    change Basic.gaussianSum (((seam.1, 1) :: (seam.2, 2) :: paired remaining).map
      (fun occurrence => (side sources same occurrence).integralSample)) = 0
    change (side sources same (seam.1, 1)).integralSample +
      ((side sources same (seam.2, 2)).integralSample + Basic.gaussianSum ((paired remaining).map
        (fun occurrence => (side sources same occurrence).integralSample))) = 0
    rewrite [side_right same, side_top same, ih (fun pair member => geometry pair (List.mem_cons_of_mem seam member))]
    calc
      _ = (boundaries.get seam.1).rightSource.integralSample +
        (boundaries.get seam.2).topSource.integralSample := by ring1
      _ = 0 := cancel

/-- Finite constructive incidence and genuine original seam geometry derive the outer source sum. -/
theorem integrals_outer (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources)
    (unit : ∀ index, (maps.get index).UnitDenominators)
    (outer : List (Occurrence count)) (seams : List (Fin count × Fin count)) (incidence : Incidence outer seams)
    (geometry : ∀ seam ∈ seams,
      (maps.get seam.1).RightTopSeam (boxes.get seam.1) (maps.get seam.2) (boxes.get seam.2)) :
    sumFin (fun index => (boundaries.get index).integral) =
      Basic.gaussianSum (outer.map (fun occurrence => (side sources same occurrence).integralSample)) := by
  have reordered := Basic.gaussianSum_map_perm (fun occurrence => (side sources same occurrence).integralSample)
    incidence
  rewrite [Map.map_append, Basic.gaussianSum_append, paired_zero boundaries sources same unit seams geometry,
    Data.Gaussian.Basic.add_zero] at reordered
  exact (inventory_integral boundaries sources same).symm.trans reordered

/-- The same finite incidence identifies genuine pulled-curl Green moments with the retained outer side samples. -/
theorem green_outer (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources)
    (unit : ∀ index, (maps.get index).UnitDenominators)
    (outer : List (Occurrence count)) (seams : List (Fin count × Fin count)) (incidence : Incidence outer seams)
    (geometry : ∀ seam ∈ seams,
      (maps.get seam.1).RightTopSeam (boxes.get seam.1) (maps.get seam.2) (boxes.get seam.2)) :
    sumFin (fun index => (⟨Sparse.rectangleIntegral (boxes.get index)
      (exterior (coefficients (expressions.get index) original)), 0⟩ : Canonical)) =
      Basic.gaussianSum (outer.map (fun occurrence => (side sources same occurrence).integralSample)) := by
  have each (index : Fin count) : (boundaries.get index).integral =
      (⟨Sparse.rectangleIntegral (boxes.get index)
        (exterior (coefficients (expressions.get index) original)), 0⟩ : Canonical) :=
    (boundaries.get index).green
  exact (sumFin_congr each).symm.trans (integrals_outer boundaries sources same unit outer seams incidence geometry)

/-- The physical polynomial density over the original signed chart patches equals the retained outer source sum.

The signed Jacobian weights use each patch's own map and derivative bank.
Incidence cancels matching interior sources of the same target one-form.
-/
theorem density_outer (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources)
    (unit : ∀ index, (maps.get index).UnitDenominators)
    (outer : List (Occurrence count)) (seams : List (Fin count × Fin count)) (incidence : Incidence outer seams)
    (geometry : ∀ seam ∈ seams,
      (maps.get seam.1).RightTopSeam (boxes.get seam.1) (maps.get seam.2) (boxes.get seam.2)) :
    sumFin (fun index => (⟨Sparse.rectangleIntegral (boxes.get index)
      (density (expressions.get index) (exterior original)), 0⟩ : Canonical)) =
      Basic.gaussianSum (outer.map (fun occurrence => (side sources same occurrence).integralSample)) := by
  have each (index : Fin count) :
      (⟨Sparse.rectangleIntegral (boxes.get index)
        (density (expressions.get index) (exterior original)), 0⟩ : Canonical) =
      (⟨Sparse.rectangleIntegral (boxes.get index)
        (exterior (coefficients (expressions.get index) original)), 0⟩ : Canonical) :=
    congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
      (exterior_moment_eq (unit index) (expressions.get index) original (boxes.get index)).symm
  exact (sumFin_congr each).trans (green_outer boundaries sources same unit outer seams incidence geometry)

/-- The original finite policies retain the same already cached source rows. -/
abbrev Policies {count : Nat} (sources : VectorData Source.PolynomialPath count) :=
  DependentVector (fun index => IntegrationPrograms.PartitionPolicy (sources.get index))

/-- The finite sum of supplied original program outputs realizes the derived outer source stream.

All program construction equations are proof-only provenance on the actual
cached programs. The original finite coherent/geometric sum operations
aggregate their same retained stage samples. Incidence and differentiated
coordinate-seam laws supply the balance, rather than a Stokes or Euler
premise. Physical image coverage and chart frame changes remain separate.
-/
def outputs_outer (boundaries : Boundaries maps boxes expressions original)
    (sources : VectorData Source.PolynomialPath count) (same : SourcesOriginal boundaries sources)
    (unit : ∀ index, (maps.get index).UnitDenominators)
    (outer : List (Occurrence count)) (seams : List (Fin count × Fin count)) (incidence : Incidence outer seams)
    (geometry : ∀ seam ∈ seams,
      (maps.get seam.1).RightTopSeam (boxes.get seam.1) (maps.get seam.2) (boxes.get seam.2))
    (policies : Policies sources) (programs : VectorData CachedProgram count)
    (programsOriginal : ∀ index, programs.get index =
      IntegrationPrograms.polynomialProgram (sources.get index) (policies.get index))
    (target : GeometricApproximation)
    (targetSamples : ∀ stage, target.sample stage =
      Basic.gaussianSum (outer.map (fun occurrence => (side sources same occurrence).integralSample))) :
    Equivalence.NamedEquivalent (sumNamed (fun index => (programs.get index).output)).name
      (PeriodMatrix.geometricNamed target).name := by
  have total := sumNamed_equivalent_geometricSum
    (fun index => (programs.get index).output) (fun index => (programs.get index).geometric)
    (fun index => (programs.get index).output_equivalent_geometric)
  apply total.trans
  apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
  apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
  intro stage
  change (GeometricApproximation.sum (fun index => (programs.get index).geometric)).sample stage =
    target.sample stage
  rewrite [GeometricApproximation.sum_sample]
  have each (index : Fin count) : ((programs.get index).geometric).sample stage =
      (boundaries.get index).integral := by
    have sample := IntegrationPrograms.polynomialProgram_sample (sources.get index) (policies.get index) stage
    rewrite [← programsOriginal index, same index] at sample
    exact sample.trans (boundaries.get index).source_sample
  rewrite [sumFin_congr each, integrals_outer boundaries sources same unit outer seams incidence geometry,
    targetSamples stage]
  rfl

end Purelib.Geometry.Plane.PolynomialForm.Pullback.Family
