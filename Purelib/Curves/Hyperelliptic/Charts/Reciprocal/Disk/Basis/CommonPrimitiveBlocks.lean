module

import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Integration.Path.BoundaryRibbon
import Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PreparedObservationCoercivity
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Integration.Path.Dyadic.DyadicPrimitivePaths
public import Purelib.Integration.Path.Dyadic.DyadicPrimitivePathSamples
import Init.Prelude
import Purelib.Integration.Path.IncrementArea

section

open Purelib.Data.Gaussian

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Algebra

open Purelib.Algebra.FiniteSum.Rational

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisCommonInterval

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples

open Purelib.Data.Rat

open Purelib.Integration.Path

open Purelib.Integration.Path.Dyadic

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Riemann.Normalization

open Purelib.Riemann.Readings

public section

/-! Complete homogeneous area comparison on each retained common interval.
Every dyadic depth is covered, with the open endpoint correction paid. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveArea

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover Cell)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels (RootModel)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_congr)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisCommonInterval
  (PrimitiveSample PrimitiveRequest)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisSourceCovers (primitiveSlope
  primitiveSlope_nonnegative)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap} {covers :
    BasisSourceCovers parent}
  {index : Nat} {box : Geometry.Rational.Box}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Algebra.FiniteSum.Fin (sumFin_zero sumFin_mul_right)

open Purelib.Integration.Path.BoundaryRibbon (area area_bound)
open Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon (dyadicArea dyadicDifference)

namespace BasisCommonInterval.PrimitiveSample

variable {cover : Cover data} {interval :
  BasisCommonInterval cover covers}
  {polynomials : RegularBasisPolynomials cap
    index box}
  {target : Coordinate} {floor : Nat}

/-- The original coefficient-weighted source primitive anchored at the retained common interval's left endpoint. -/
@[expose] def sourcePath (sample : PrimitiveSample interval regular polynomials) (coefficients :
  GaussianVector genus)
    (parameter : Coordinate) : Gaussian :=
  sample.sourceValue coefficients parameter - sample.sourceValue coefficients interval.edge.left.parameter

/-- The original coefficient-weighted pullback primitive anchored at that same retained left endpoint. -/
@[expose] def pullbackPath (sample : PrimitiveSample interval regular polynomials) (coefficients :
  GaussianVector genus)
    (parameter : Coordinate) : Gaussian :=
  sample.pullbackValue coefficients parameter - sample.pullbackValue coefficients interval.edge.left.parameter

/-- The anchored original source path vanishes at the retained left endpoint. -/
theorem sourcePath_left (sample : PrimitiveSample interval regular polynomials) (coefficients :
  GaussianVector genus) :
    sourcePath
      sample coefficients interval.edge.left.parameter = 0 := Basic.sub_self _

/-- The anchored original pullback path vanishes at the retained left endpoint. -/
theorem pullbackPath_left (sample : PrimitiveSample interval regular polynomials) (coefficients :
  GaussianVector genus) :

      pullbackPath
      sample coefficients interval.edge.left.parameter = 0 := Basic.sub_self _

/-- The squared norm sum of the actual finite coefficient vector is nonnegative. -/
private theorem coefficient_nonnegative (coefficients : GaussianVector genus) : 0 ≤
  coefficientNormSq coefficients :=
  FiniteSum.Fin.sumFin_zero.symm.trans_le (Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
    Coordinate)) _
    (fun row => normSq_nonneg (coefficients row)))

/-- The original source-minus-pullback path drift satisfies the homogeneous retained tolerance bound between any two
interval points. -/
theorem path_drift (sample : PrimitiveSample interval regular polynomials)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index)
    (coefficients : GaussianVector genus) {first last : Coordinate}
    (firstInside : interval.edge.left.parameter ≤ first ∧ first ≤ interval.edge.right.parameter)
    (lastInside : interval.edge.left.parameter ≤ last ∧ last ≤ interval.edge.right.parameter) :
    Norm.Basic.normSq
      ((sourcePath
      sample coefficients last -
      pullbackPath
      sample coefficients last) -

        (sourcePath
        sample coefficients first -
        pullbackPath
        sample coefficients first)) ≤
      (target * coefficientNormSq coefficients) * (last - first)^2 := by
  have equal :
    (sourcePath
    sample coefficients last -
    pullbackPath
    sample coefficients last) -

        (sourcePath
        sample coefficients first -
        pullbackPath
        sample coefficients first) =
      (sample.sourceValue coefficients last - sample.sourceValue coefficients first) -
      (sample.pullbackValue coefficients last - sample.pullbackValue coefficients first) := by
    dsimp only
      [sourcePath,
      pullbackPath]
    ring1
  rw [equal]
  exact (sample.accurate request later coefficients firstInside lastInside).trans_eq (by ring1)

/-- Every actual pullback path increment has the homogeneous retained cover-slope bound. -/
theorem path_increment (sample : PrimitiveSample interval regular polynomials)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index)
    (coefficients : GaussianVector genus) {first last : Coordinate}
    (firstInside : interval.edge.left.parameter ≤ first ∧ first ≤ interval.edge.right.parameter)
    (lastInside : interval.edge.left.parameter ≤ last ∧ last ≤ interval.edge.right.parameter) :
    Norm.Basic.normSq
      (pullbackPath
      sample coefficients last -
      pullbackPath
      sample coefficients first) ≤
      (2 * (BasisSourceCovers.primitiveSlope covers + target) * coefficientNormSq
        coefficients) * (last - first)^2 := by
  have equal :
    pullbackPath
    sample coefficients last -
    pullbackPath
    sample coefficients first =
      sample.pullbackValue coefficients last - sample.pullbackValue coefficients first := by
    dsimp only
      [pullbackPath]
    ring1
  rw [equal]
  exact (PrimitiveSample.pullback_increment_bound sample request later coefficients firstInside lastInside).trans_eq (by
    ring1)

/-- The anchored source and pullback values have the original homogeneous tolerance bound throughout the retained
interval. -/
theorem path_point_error (sample : PrimitiveSample interval regular polynomials)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index)
    (coefficients : GaussianVector genus) {parameter : Coordinate}
    (inside : interval.edge.left.parameter ≤ parameter ∧ parameter ≤ interval.edge.right.parameter) :
    Norm.Basic.normSq
      (sourcePath
      sample coefficients parameter -
      pullbackPath
      sample coefficients parameter) ≤
      target * coefficientNormSq coefficients * (interval.edge.right.parameter -
        interval.edge.left.parameter)^2 := by
  have bound :=
    path_drift
    sample request later coefficients ⟨le_rfl, interval.ordered⟩ inside
  rw
    [sourcePath_left
    sample,
    pullbackPath_left
    sample, Basic.sub_self, Basic.sub_zero] at bound
  exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct inside.1)
      (Arithmetic.sub_le_sub_right_direct inside.2 _) 2)
    (Arithmetic.mul_nonneg_direct request.positive.le
      (coefficient_nonnegative
      coefficients)))

/-- Every dyadic ribbon on the original common interval satisfies the retained homogeneous fourth-power width bound. -/
theorem ribbon_bound (sample : PrimitiveSample interval regular polynomials)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index)
    (coefficients : GaussianVector genus) (depth : Nat) :
    Norm.Basic.normSq (dyadicDifference
      (sourcePath
      sample coefficients)
      (pullbackPath
      sample coefficients) depth
      interval.edge.left.parameter interval.edge.right.parameter) ≤
      8 * target * (8 * BasisSourceCovers.primitiveSlope covers + 9 * target) *
        (coefficientNormSq coefficients)^2 * (interval.edge.right.parameter -
          interval.edge.left.parameter)^4 := by
  have bound := DyadicBoundaryRibbon.dyadicDifference_bound
    (sourcePath
    sample coefficients)
    (pullbackPath
    sample coefficients)
    (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct request.positive.le
      (coefficient_nonnegative
      coefficients)) (Arithmetic.sq_nonneg_direct _))
    (fun _ inside =>
      path_point_error
      sample request later coefficients inside)
    (fun _ _ firstInside lastInside =>
      path_increment
      sample request later coefficients firstInside lastInside)
    (fun _ _ firstInside lastInside =>
      path_drift
      sample request later coefficients firstInside lastInside)
    depth ⟨le_rfl, interval.ordered⟩ ⟨interval.ordered, le_rfl⟩ interval.ordered
  exact bound.trans_eq (by ring1)

/-- The full anchored area error, including its endpoint term, is uniform in spatial depth and homogeneous for arbitrary
Gaussian coefficients. -/
theorem area_error (sample : PrimitiveSample interval regular polynomials)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index)
    (coefficients : GaussianVector genus) (depth : Nat) :
    Norm.Basic.normSq (dyadicArea
      (sourcePath
      sample coefficients) depth interval.edge.left.parameter interval.edge.right.parameter -
      dyadicArea
        (pullbackPath
        sample coefficients) depth interval.edge.left.parameter interval.edge.right.parameter) ≤
      target * (144 * BasisSourceCovers.primitiveSlope covers + 160 * target) *
        (coefficientNormSq coefficients)^2 * (interval.edge.right.parameter -
          interval.edge.left.parameter)^4 := by
  let endpoint := area
    (pullbackPath
    sample coefficients interval.edge.right.parameter)

      (sourcePath
      sample coefficients interval.edge.right.parameter -
      pullbackPath
      sample coefficients interval.edge.right.parameter)
  have rightBound :=
    path_increment
    sample request later coefficients ⟨le_rfl, interval.ordered⟩ ⟨interval.ordered, le_rfl⟩
  rw
    [pullbackPath_left
    sample, Basic.sub_zero] at rightBound
  have endpointBound : Norm.Basic.normSq endpoint ≤
      8 * (BasisSourceCovers.primitiveSlope covers + target) * target * (coefficientNormSq
        coefficients)^2 *
        (interval.edge.right.parameter - interval.edge.left.parameter)^4 := by
    have product := Arithmetic.mul_le_mul_direct rightBound

        (path_point_error
        sample request later coefficients ⟨interval.ordered, le_rfl⟩) (Norm.Basic.normSq_nonneg _)
      (Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
          (BasisSourceCovers.primitiveSlope_nonnegative covers) request.positive.le))

          (coefficient_nonnegative
          coefficients)) (Arithmetic.sq_nonneg_direct _))
    have bound := (area_bound
      (pullbackPath
      sample coefficients interval.edge.right.parameter)

        (sourcePath
        sample coefficients interval.edge.right.parameter -
        pullbackPath
        sample coefficients interval.edge.right.parameter)).trans
      ((show 4 * Norm.Basic.normSq
        (pullbackPath
        sample coefficients interval.edge.right.parameter) *
        Norm.Basic.normSq
          (sourcePath
          sample coefficients interval.edge.right.parameter -
          pullbackPath
          sample coefficients interval.edge.right.parameter) =
        4 * (Norm.Basic.normSq
          (pullbackPath
          sample coefficients interval.edge.right.parameter) *
          Norm.Basic.normSq
            (sourcePath
            sample coefficients interval.edge.right.parameter -
            pullbackPath
            sample coefficients interval.edge.right.parameter)) by ring1).trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct product (by decide)))
    exact bound.trans_eq (by ring1)
  have identity : dyadicArea
    (sourcePath
    sample coefficients) depth interval.edge.left.parameter interval.edge.right.parameter -
      dyadicArea
        (pullbackPath
        sample coefficients) depth interval.edge.left.parameter interval.edge.right.parameter =
      dyadicDifference
        (sourcePath
        sample coefficients)
        (pullbackPath
        sample coefficients) depth
        interval.edge.left.parameter interval.edge.right.parameter + endpoint := by
    rw [dyadicDifference,
      sourcePath_left
      sample,
      pullbackPath_left
      sample]
    dsimp only [endpoint, area]
    ring1
  rw [identity]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      (ribbon_bound
      sample request later coefficients depth) endpointBound)
      (by decide)).trans_eq (by ring1))

end BasisCommonInterval.PrimitiveSample
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveArea

end

section

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveArea.BasisCommonInterval

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds.BasisCommonInterval

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples

open Purelib.Integration.Path.Dyadic

open Purelib.Integration.Path.Dyadic.DyadicPrimitivePathSamples

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Riemann.Normalization

open Purelib.Riemann.Readings

public section

/-! Literal sampled blocks carry the original/pullback area and total bounds
needed for the complete parent polygon comparison. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBlocks

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cover Cell)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels (RootModel)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_congr)
open Purelib.Riemann.Readings.PreparedObservationCoercivity (coefficientNormSq)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisCommonInterval
  (PrimitiveSample PrimitiveRequest)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {regular : RegularBounds.Data cap} {covers :
    BasisSourceCovers parent}
  {index : Nat} {box : Geometry.Rational.Box}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Algebra.FiniteSum.Fin (sumFin_zero sumFin_mul_right)

open Purelib.Integration.Path.Dyadic.DyadicPrimitivePaths (dyadicIncrements_sub_constant pathArea_dyadicIncrements)
open Purelib.Integration.Path.Dyadic.DyadicBoundaryRibbon (dyadicArea)

namespace BasisCommonInterval.PrimitiveSample

variable {cover : Cover data} {interval :
  BasisCommonInterval cover covers}
  {polynomials : RegularBasisPolynomials cap
    index box}

set_option genInjectivity false in
/-- The actual dyadic source and pullback sample blocks on one retained common interval.

Both complete increment paths and executable summaries remain cached with their full area difference. -/
structure Block (sample : PrimitiveSample interval regular polynomials) (coefficients :
  GaussianVector genus)
    (depth : Nat) where
  /-- The actual original source sample at every retained dyadic vertex. -/ source :
    DyadicSample (sample.sourceValue coefficients) depth interval.edge.left.parameter
    interval.edge.right.parameter
  /-- The actual original pullback sample at those same dyadic vertices. -/ pullback :
    DyadicSample (sample.pullbackValue coefficients) depth interval.edge.left.parameter
    interval.edge.right.parameter
  /-- The cached difference of the two complete original sample areas. -/ difference : Gaussian
  /-- The area difference cache equals the source summary area minus the pullback summary area. -/ difference_eq :
    difference = source.summary.area - pullback.summary.area

constructive_injectivity Block

/-- Sample the actual functions once per dyadic vertex and retain their full increment paths, totals and areas. No
endpoint closure is assumed. -/
@[expose] def block (sample : PrimitiveSample interval regular polynomials) (coefficients :
  GaussianVector genus)
    (depth : Nat) :
      Block
      sample coefficients depth :=
  let source := DyadicSample.build (sample.sourceValue coefficients) depth interval.edge.left.parameter
    interval.edge.right.parameter
  let pullback := DyadicSample.build (sample.pullbackValue coefficients) depth interval.edge.left.parameter
    interval.edge.right.parameter
  ⟨source, pullback, source.summary.area - pullback.summary.area, rfl⟩

namespace Block

variable {sample :
  PrimitiveSample
  interval regular polynomials} {coefficients : GaussianVector genus}
  {depth : Nat} {target : Coordinate} {floor : Nat}

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBlocks.BasisCommonInterval.PrimitiveSample
  in
/-- The cached source block area equals its original anchored dyadic path area. -/
theorem source_area (block :
  Block
  sample coefficients depth) :
    block.source.summary.area = dyadicArea (PrimitiveSample.sourcePath sample coefficients) depth
      interval.edge.left.parameter interval.edge.right.parameter := by
  rw [block.source.summary.area_eq, block.source.increments_eq,
    ← dyadicIncrements_sub_constant (sample.sourceValue coefficients) (sample.sourceValue
      coefficients interval.edge.left.parameter)]
  exact pathArea_dyadicIncrements (PrimitiveSample.sourcePath sample coefficients) depth _ _
    (PrimitiveSample.sourcePath_left sample coefficients)

/-- The cached pullback block area equals its original anchored dyadic path area. -/
theorem pullback_area (block :
  Block
  sample coefficients depth) :
    block.pullback.summary.area = dyadicArea (PrimitiveSample.pullbackPath sample coefficients)
      depth interval.edge.left.parameter interval.edge.right.parameter := by
  rw [block.pullback.summary.area_eq, block.pullback.increments_eq,
    ← dyadicIncrements_sub_constant (sample.pullbackValue coefficients) (sample.pullbackValue
      coefficients interval.edge.left.parameter)]
  exact pathArea_dyadicIncrements (PrimitiveSample.pullbackPath sample coefficients) depth _ _
    (PrimitiveSample.pullbackPath_left sample coefficients)

/-- The actual cached block area difference satisfies the homogeneous original tolerance and fourth-power interval-width
bound. -/
theorem area_error (block :
  Block
  sample coefficients depth)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index) :
    Data.Gaussian.Norm.Basic.normSq block.difference ≤ target * (144 * BasisSourceCovers.primitiveSlope covers
      + 160 * target) *
      (coefficientNormSq coefficients)^2 * (interval.edge.right.parameter -
        interval.edge.left.parameter)^4 := by
  rw [block.difference_eq, block.source_area, block.pullback_area]
  exact PrimitiveSample.area_error sample request later coefficients depth

/-- The difference of the two original cached block totals satisfies the retained homogeneous increment bound. -/
theorem total_error (block :
  Block
  sample coefficients depth)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index) :
    Data.Gaussian.Norm.Basic.normSq (block.source.summary.total - block.pullback.summary.total) ≤
      target * (interval.edge.right.parameter - interval.edge.left.parameter)^2 *
        coefficientNormSq coefficients := by
  rw [block.source.total, block.pullback.total]
  exact sample.accurate request later coefficients ⟨le_rfl, interval.ordered⟩ ⟨interval.ordered, le_rfl⟩

/-- The actual cached source block total has the original cover-slope bound. -/
theorem source_total_bound (block :
  Block
  sample coefficients depth) :
    Data.Gaussian.Norm.Basic.normSq block.source.summary.total ≤ BasisSourceCovers.primitiveSlope covers *
      (interval.edge.right.parameter - interval.edge.left.parameter)^2 * coefficientNormSq
        coefficients := by
  rw [block.source.total]
  exact PrimitiveSample.source_increment_bound sample coefficients interval.edge.left.inside interval.edge.right.inside

/-- The actual cached pullback block total has the retained enlarged cover-slope bound. -/
theorem pullback_total_bound (block :
  Block
  sample coefficients depth)
    (request : PrimitiveRequest interval regular target floor) (later : request.index ≤ index) :
    Data.Gaussian.Norm.Basic.normSq block.pullback.summary.total ≤ 2 * (BasisSourceCovers.primitiveSlope covers
      + target) *
      (interval.edge.right.parameter - interval.edge.left.parameter)^2 * coefficientNormSq
        coefficients := by
  rw [block.pullback.total]
  exact PrimitiveSample.pullback_increment_bound sample request later coefficients ⟨le_rfl, interval.ordered⟩
    ⟨interval.ordered, le_rfl⟩

end Block
end BasisCommonInterval.PrimitiveSample
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBlocks

end
