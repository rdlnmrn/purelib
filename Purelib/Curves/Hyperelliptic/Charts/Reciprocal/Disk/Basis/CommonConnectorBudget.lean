module

import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSchedule
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBank
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveAcquisition
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Integration.Path.IncrementAreaJoins
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PreparedObservationCoercivity
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectedPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartArea
import Mathlib.Algebra.Ring.Defs
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Integration.Path.IncrementArea
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonAdjacency
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonJunctions
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse

open Purelib.Data.Rat.Fraction.Order

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectedPaths.BasisCommonChartRequests.Plans

open Purelib.Curves
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartPaths.BasisCommonChartRequests.Plans
  (Paths)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartReadings.BasisCommonChartRequests.Plans
  (Readings)

open Purelib.Data

open Purelib.Geometry

open Purelib

open Purelib.Riemann

public section

/-! Complete connector insertion errors depend on the retained interval count,
not on the number of internal chart segments. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectedArea

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : Branches.ClearSheetContinuation.Subdivision.ParameterEdge} {cell :
    UniformReciprocalCover.Cell data edge}
  {regular : RegularBounds.Data cap} {model :
    UniformReciprocalRootChannels.RootModel cell}
  {parameter target sourceTarget : Normalization.InverseRootPolynomial.Coordinate} {floor sourceFloor : Nat}
  {covers : SourceLocations.BasisSourceCovers parent}

variable {cover : UniformReciprocalCover.Cover data}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical

variable {depth : Nat} {allowance : Normalization.InverseRootPolynomial.Coordinate}

variable {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}

namespace BasisCommonChartRequests.Plans

variable {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index
  cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {originals : CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers index} {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Paths

variable {joinTarget : Normalization.InverseRootPolynomial.Coordinate} {radialDepth : Nat}

/-- Every actual inserted connector satisfies the retained homogeneous joining bound, including the supplied incoming
connector. -/
private theorem joinedBlocks_small (incoming : Normalization.InverseRootPolynomial.Gaussian) :
    {intervals : List (CommonCover.BasisCommonInterval cover covers)} →
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals} →
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} → {readings :
      Readings anchorBank
      bank stage requests plans} →
    (paths : Paths originals
      coefficients requests plans readings) →
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      joinTarget requests plans readings) →
    Gaussian.Norm.Basic.normSq incoming ≤ joinTarget * Readings.PreparedObservationCoercivity.coefficientNormSq
      coefficients →
    ∀ block ∈
      Paths.joinedBlocks
      incoming paths connectors, Gaussian.Norm.Basic.normSq block.1 ≤ joinTarget *
      Readings.PreparedObservationCoercivity.coefficientNormSq coefficients
  | _, .nil, _, _, _, _, _, _, member => False.elim (List.not_mem_nil member)
  | _, .cons _ .nil, _, _, _, _, small, block, member => by
      cases Purelib.Data.List.Membership.mem_singleton.mp member
      exact small
  | _, .cons _ (.cons _ _), _, _, paths, connectors, small, block, member => by
      rcases Purelib.Data.List.Membership.mem_cons.mp member with same | member
      · subst block; exact small
      · exact
          joinedBlocks_small
          connectors.1.increment paths.2 connectors.2 connectors.1.increment_bound block member

/-- The original chart block-total bounds also bound the corresponding blocks after connector insertion. -/
private theorem joinedBlocks_bounded (incoming : Normalization.InverseRootPolynomial.Gaussian)
    {intervals : List (CommonCover.BasisCommonInterval cover covers)}
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals}
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} {readings :
      Readings anchorBank
      bank stage requests plans}
    (paths : Paths originals
      coefficients requests plans readings)
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      joinTarget requests plans readings)
    {bound : Normalization.InverseRootPolynomial.Coordinate} (bounded : ∀ pair ∈ paths.pairs,
      Gaussian.Norm.Basic.normSq (Gaussian.Norm.Sum.Basic.gaussianSum pair.2) ≤ bound) :
    ∀ block ∈
      Paths.joinedBlocks
      incoming paths connectors, Gaussian.Norm.Basic.normSq (Gaussian.Norm.Sum.Basic.gaussianSum block.2)
      ≤ bound := by
  intro block member
  have inOriginal : block.2 ∈
    (Paths.joinedBlocks
    incoming paths connectors).map Prod.snd :=
    Data.List.Map.mem_map.mpr ⟨block, member, rfl⟩
  rw
    [Paths.joinedBlocks_original
    incoming paths connectors] at inOriginal
  obtain ⟨pair, inPairs, equal⟩ := Data.List.Map.mem_map.mp inOriginal
  rw [← equal]
  exact bounded pair inPairs

/-- The squared norm of the retained coefficient vector is nonnegative. -/
private theorem norm_nonnegative : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := open
  Purelib.Algebra in FiniteSum.Fin.sumFin_zero.symm.trans_le
  (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
    Normalization.InverseRootPolynomial.Coordinate)) _ (fun row => normSq_nonneg (coefficients
    row)))

/-- Every inserted connector is paid, including its interaction with all
other block totals. The leading zero fixes the original initial point. -/
theorem joined_area_bound
    {intervals : List (CommonCover.BasisCommonInterval cover covers)}
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals}
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} {readings :
      Readings anchorBank
      bank stage requests plans}
    (paths : Paths originals
      coefficients requests plans readings)
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      joinTarget requests plans readings)
    (positive : 0 ≤ joinTarget) {bound : Normalization.InverseRootPolynomial.Coordinate} (nonnegative : 0 ≤ bound)
    (bounded : ∀ pair ∈ paths.pairs, Gaussian.Norm.Basic.normSq (Gaussian.Norm.Sum.Basic.gaussianSum
      pair.2) ≤ bound * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients) :
    Gaussian.Norm.Basic.normSq
      ((Paths.joinedSummary
      0 paths connectors).area - paths.chartSummary.area) ≤
      (8 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * joinTarget * bound +
        64 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^4 * joinTarget * (joinTarget + bound))
          * (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := open Purelib.Data.Rat in open
          Purelib.Integration in by
  have errorNonnegative := Fraction.Order.Arithmetic.mul_nonneg_direct positive
    (norm_nonnegative
    (coefficients := coefficients))
  have zeroSmall : Gaussian.Norm.Basic.normSq (0 : Normalization.InverseRootPolynomial.Gaussian) ≤ joinTarget *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
    rw [Gaussian.Norm.Basic.normSq_zero]; exact errorNonnegative
  have estimate := Path.IncrementAreaJoins.joined_blocks_area_bound
    (Paths.joinedBlocks 0
    paths connectors)
    errorNonnegative (Fraction.Order.Arithmetic.mul_nonneg_direct nonnegative
      norm_nonnegative)

      (joinedBlocks_small
      0 paths connectors zeroSmall)
      (joinedBlocks_bounded
      0 paths connectors bounded)
  rw
    [Paths.joinedBlocks_count,
    Paths.joinedBlocks_original,
    ←
    (Paths.joinedSummary
    0 paths connectors).area_eq,
    ← paths.chartSummary.area_eq] at estimate
  exact estimate.trans_eq (by ring1)

/-- The total error from inserting all original connectors is bounded by the squared retained interval count times the
homogeneous joining target. -/
theorem joined_total_bound
    {intervals : List (CommonCover.BasisCommonInterval cover covers)}
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals}
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} {readings :
      Readings anchorBank
      bank stage requests plans}
    (paths : Paths originals
      coefficients requests plans readings)
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      joinTarget requests plans readings)
    (positive : 0 ≤ joinTarget) :
    Gaussian.Norm.Basic.normSq
      ((Paths.joinedSummary
      0 paths connectors).total - paths.chartSummary.total) ≤
      (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * joinTarget *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := open Purelib.Data.Rat in open
        Purelib.Integration in by
  have zeroSmall : Gaussian.Norm.Basic.normSq (0 : Normalization.InverseRootPolynomial.Gaussian) ≤ joinTarget *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := by
    rw [Gaussian.Norm.Basic.normSq_zero]; exact Fraction.Order.Arithmetic.mul_nonneg_direct positive
      norm_nonnegative
  have estimate := Path.IncrementAreaJoins.joined_blocks_total_bound
    (Paths.joinedBlocks 0
    paths connectors)

      (joinedBlocks_small
      0 paths connectors zeroSmall)
  rw
    [Paths.joinedBlocks_count,
    Paths.joinedBlocks_original,
    ←
    (Paths.joinedSummary
    0 paths connectors).total_eq,
    ← paths.chartSummary.total_eq] at estimate
  exact estimate.trans_eq (by ring1)

open Purelib.Data.Rat in
/-- The retained primitive blocks supply the chart-total ceiling, without
an additional numerical hypothesis or a new sampling bank. -/
theorem joined_parent_area_bound
    {intervals : List (CommonCover.BasisCommonInterval cover covers)}
    {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals}
    {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
      polynomials minimum requests} {readings :
      Readings anchorBank
      bank stage requests plans}
    (paths : Paths originals
      coefficients requests plans readings)
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      joinTarget requests plans readings)
    {primitiveTarget : Normalization.InverseRootPolynomial.Coordinate} {primitiveFloor : Nat}
    {primitivePlans : CommonPrimitiveAcquisition.CommonPrimitivePlans regular
      primitiveTarget primitiveFloor intervals}
    (blocks : CommonPrimitiveAcquisition.CommonPrimitivePlans.Blocks regular
      polynomials originals bank coefficients depth primitivePlans)
    (small : primitiveTarget ≤ 1) (positive : 0 ≤ joinTarget) :
    let bound := 2 * (2 *
      (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope covers + 1) +
      allowance^2)
    Gaussian.Norm.Basic.normSq
      ((Paths.joinedSummary
      0 paths connectors).area - paths.chartSummary.area) ≤
      (8 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * joinTarget * bound +
        64 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^4 * joinTarget * (joinTarget + bound))
          * (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := by
  dsimp only
  apply
    joined_area_bound
    paths connectors positive
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
      (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
        (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
        covers) (by decide)))
      (Arithmetic.sq_nonneg_direct allowance)))
  intro pair member
  exact (CommonChartArea.BasisCommonChartRequests.Plans.Paths.block_bounds
    small paths blocks pair member).2.2.2

end Paths
end BasisCommonChartRequests.Plans
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectedArea

end

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib

open Purelib.Riemann

public section

/-! Prepay physical connector insertion before polynomial and root sampling.
One local tolerance pays the complete parent area and endpoint errors. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBudget

open Purelib.Data.Rat.Fraction.Order

variable {genus count : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {cover : UniformReciprocalCover.Cover data} {covers :
    SourceLocations.BasisSourceCovers parent}
  {regular : RegularBounds.Data cap} {bounds :
    ReciprocalPaddedInverse.UniformBounds regular.padded}
  {depth floor sourceFloor : Nat} {target allowance : Normalization.InverseRootPolynomial.Coordinate}

open Purelib.Data.Rat.Fraction.Compatibility
open Purelib.Data.Gaussian.Basic.Canonical

variable {intervals : List (CommonCover.BasisCommonInterval cover covers)}

/-- A paid whole-parent request for inserting the original physical connectors.

It retains the primitive slope bound, actual interval count, one positive local tolerance and separate complete area and
endpoint payment inequalities. -/
structure BasisCommonConnectorBudget (basis : ReciprocalPaddedBasisBounds.BasisBounds
  bounds)
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals)
    (parentAllowance : Normalization.InverseRootPolynomial.Coordinate) (joinFloor : Nat) where
  /-- The retained common ceiling for the actual chart block totals. -/ bound :
    Normalization.InverseRootPolynomial.Coordinate
  /-- The ceiling uses the original primitive slope and chart allowance. -/ bound_eq : bound = 2 * (2 *
    (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope covers + 1) +
    allowance^2)
  /-- The cached whole-parent connector error weight. -/ weight : Normalization.InverseRootPolynomial.Coordinate
  /-- The weight pays the actual interval count and every connector interaction with retained block totals. -/ weight_eq
    : weight = (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 + 8 * (intervals.length :
    Normalization.InverseRootPolynomial.Coordinate)^2 * bound +
    64 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^4 * (1 + bound)
  /-- The common local connector tolerance. -/ tolerance : Normalization.InverseRootPolynomial.Coordinate
  /-- The tolerance is the minimum of one and the weighted allowance for the squared parent target. -/ tolerance_eq :
    tolerance = min 1 (Rational.Budget.Weighted.allowance (parentAllowance^2) weight)
  /-- The retained connector tolerance is positive. -/ positive : 0 < tolerance
  /-- The original physical junction requests at that same local tolerance and supplied floor. -/ junctions :
    CommonJunctions.Junctions basis tolerance joinFloor requests
  /-- The complete connector insertion area error is paid by the squared parent allowance. -/ area_paid : 8 *
    (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * tolerance * bound +
    64 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^4 * tolerance * (tolerance + bound) ≤
      parentAllowance^2
  /-- The complete connector total-increment error is paid by the squared parent allowance. -/ total_paid :
    (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * tolerance ≤ parentAllowance^2

constructive_injectivity BasisCommonConnectorBudget

namespace BasisCommonConnectorBudget

/-- Prepare all original physical junction requests and prepay their complete parent area and endpoint errors. -/
@[expose] def build (basis : ReciprocalPaddedBasisBounds.BasisBounds bounds)
    (requests : CommonChartSchedule.BasisCommonChartRequests regular depth
      target allowance floor sourceFloor intervals)
    (links : CommonAdjacency.BasisCommonInterval.Links intervals)
      (parentAllowance : Normalization.InverseRootPolynomial.Coordinate) (positive : 0 < parentAllowance)
    (joinFloor : Nat) : BasisCommonConnectorBudget
      basis requests parentAllowance joinFloor := open Purelib.Data.Rat in by
  let bound := 2 * (2 *
    (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope covers + 1) +
    allowance^2)
  have boundNonnegative : 0 ≤ bound := Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
    (Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
      (CommonPrimitiveBounds.BasisSourceCovers.primitiveSlope_nonnegative
      covers) (by decide)))
    (Arithmetic.sq_nonneg_direct allowance))
  let count := (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2
  let first := 8 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * bound
  let last := 64 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^4
  have countNonnegative : 0 ≤ count := Arithmetic.sq_nonneg_direct _
  have firstNonnegative : 0 ≤ first := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _))
      boundNonnegative
  have lastNonnegative : 0 ≤ last := Arithmetic.mul_nonneg_direct (by decide +kernel)
    (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4)
  have enlargedNonnegative : 0 ≤ last * (1 + bound) := Arithmetic.mul_nonneg_direct lastNonnegative
    (add_nonneg (by decide) boundNonnegative)
  let weight := count + first + last * (1 + bound)
  have weightNonnegative : 0 ≤ weight := add_nonneg (add_nonneg countNonnegative firstNonnegative) enlargedNonnegative
  let tolerance := min 1 (Rational.Budget.Weighted.allowance (parentAllowance^2) weight)
  have tolerancePositive : 0 < tolerance := Data.Rat.Fraction.Order.Basic.lt_min (by decide)
    (Rational.Budget.Weighted.allowance_positive (Arithmetic.pow_pos_direct positive 2)
      weightNonnegative)
  have small : tolerance ≤ 1 := Data.Rat.Fraction.Order.Basic.min_le_left _ _
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (show tolerance ≤ Rational.Budget.Weighted.allowance (parentAllowance^2) weight from
      Data.Rat.Fraction.Order.Basic.min_le_right _ _) weightNonnegative).trans
    (Rational.Budget.Weighted.mul_allowance_le (Arithmetic.sq_nonneg_direct parentAllowance)
      weightNonnegative)
  have totalCoefficient : count ≤ weight :=
    (le_add_of_nonneg_right firstNonnegative).trans (le_add_of_nonneg_right enlargedNonnegative)
  have areaCoefficient : first + last * (1 + bound) ≤ weight := by
    exact (le_add_of_nonneg_left countNonnegative).trans_eq (by dsimp only [weight]; ring1)
  have areaTerm := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct small (le_rfl : bound ≤ bound))
    (Arithmetic.mul_nonneg_direct lastNonnegative tolerancePositive.le)
  have area := Arithmetic.add_le_add_direct (le_rfl : first * tolerance ≤ first * tolerance) areaTerm
  let junctions := CommonJunctions.Junctions.build basis tolerance
    tolerancePositive joinFloor requests links
  refine ⟨bound, rfl, weight, rfl, tolerance, rfl, tolerancePositive, junctions, ?_, ?_⟩
  · exact (show 8 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^2 * tolerance * bound +
        64 * (intervals.length : Normalization.InverseRootPolynomial.Coordinate)^4 * tolerance * (tolerance + bound) =
        first * tolerance + last * tolerance * (tolerance + bound) by ring1).trans_le
      (area.trans ((show first * tolerance + last * tolerance * (1 + bound) =
        (first + last * (1 + bound)) * tolerance by ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct areaCoefficient tolerancePositive.le).trans
          paid)))
  · exact (Arithmetic.mul_le_mul_of_nonneg_right_direct totalCoefficient tolerancePositive.le).trans paid

variable {basis : ReciprocalPaddedBasisBounds.BasisBounds bounds}
  {requests : CommonChartSchedule.BasisCommonChartRequests regular depth
    target allowance floor sourceFloor intervals}
  {parentAllowance : Normalization.InverseRootPolynomial.Coordinate} {joinFloor : Nat}
  {index minimum stage : Nat} {box : Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box} {polynomials :
    Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
  {anchorBank : UniformReciprocalPrimitives.PrimitiveCells data index cover.mesh.edges}
  {bank : SourceLocations.BasisSourceLocations.SampleBank covers index}
  {originals : CommonPrimitiveSamples.BasisSourceLocations.PrimitiveBank
    covers index}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus} {radialDepth : Nat}
  {plans : CommonChartSchedule.BasisCommonChartRequests.Plans capSample
    polynomials minimum requests}
  {readings : Readings
    anchorBank bank stage requests plans}

/-- The actual joined parent area and original chart area meet the retained homogeneous connector-area bound. -/
theorem area_bounded (budget :
  BasisCommonConnectorBudget basis requests
  parentAllowance joinFloor)
    (paths : Paths originals
      coefficients requests plans readings)
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      budget.tolerance requests plans readings)
    {primitiveTarget : Normalization.InverseRootPolynomial.Coordinate} {primitiveFloor : Nat}
    {primitivePlans : CommonPrimitiveAcquisition.CommonPrimitivePlans regular
      primitiveTarget primitiveFloor intervals}
    (blocks : CommonPrimitiveAcquisition.CommonPrimitivePlans.Blocks regular
      polynomials originals bank coefficients depth primitivePlans)
    (small : primitiveTarget ≤ 1) :
    Gaussian.Norm.Basic.normSq
      ((CommonConnectedPaths.BasisCommonChartRequests.Plans.Paths.joinedSummary
      0 paths connectors).area - paths.chartSummary.area) ≤
      parentAllowance^2 * (Readings.PreparedObservationCoercivity.coefficientNormSq coefficients)^2 := open
        Purelib.Data.Rat in by
  have estimate :=
    CommonConnectedArea.BasisCommonChartRequests.Plans.Paths.joined_parent_area_bound
    paths connectors blocks small budget.positive.le
  dsimp only at estimate
  rw [← budget.bound_eq] at estimate
  exact estimate.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct budget.area_paid
    (Arithmetic.sq_nonneg_direct _))

/-- The actual joined parent total and original chart total meet the retained homogeneous connector endpoint bound. -/
theorem total_bounded (budget :
  BasisCommonConnectorBudget basis requests
  parentAllowance joinFloor)
    (paths : Paths originals
      coefficients requests plans readings)
    (connectors : CommonConnectorBank.Connectors coefficients radialDepth
      budget.tolerance requests plans readings) :
    Gaussian.Norm.Basic.normSq
      ((CommonConnectedPaths.BasisCommonChartRequests.Plans.Paths.joinedSummary
      0 paths connectors).total - paths.chartSummary.total) ≤
      parentAllowance^2 * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := open Purelib.Algebra
        in open Purelib.Data.Rat in by
  have nonnegative : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ : Fin genus => (0 :
      Normalization.InverseRootPolynomial.Coordinate)) _ (fun row => normSq_nonneg
      (coefficients row)))
  exact
    (CommonConnectedArea.BasisCommonChartRequests.Plans.Paths.joined_total_bound
    paths connectors budget.positive.le).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct budget.total_paid nonnegative)

end BasisCommonConnectorBudget
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonConnectorBudget

end
