module

import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedInverse
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalTargets
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.Preparation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootParentBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootJoiningBudget
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.FixedSourceMagnitude
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Integration.Budget.Trace.Family
import Purelib.Geometry.Path.Gaussian.IncrementArea
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Tactic.Ring
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfacePlans
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.SurfaceTraceRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootSurfaceRequest
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Polynomial.Dense.Gaussian

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.HierarchicalRequest.CommonBasisRequest

open Purelib.Data.Rat.Fraction.Order

open Purelib.Approximation

open Purelib.Curves
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram
  (SurfacePreparation SurfaceOccurrence SurfaceComponent)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalPaddedBasisBounds (BasisBounds)

open Purelib.Data.Rat

open Purelib.Geometry

open Purelib

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Pay retained root restoration before numerical and physical acquisition. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootSourceBudget

open Purelib.Approximation.InverseRootPolynomial (Coordinate)

open Purelib.Curves.Hyperelliptic.Normalization

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {program : PeriodPrograms.ExteriorProgram lifted differential} {prepared :
    SurfacePreparation
    regular domains program}

variable {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}
  {retained : Preparation.CommonBasisPreparation prepared}
  {basis : BasisBounds bounds}
  {target coefficientTarget : Coordinate} {coverFloor floor index minimum stage
    energyFloor radialDepth : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

namespace CommonBasisRequest

variable {request : Preparation.CommonBasisRequest retained basis
  target coefficientTarget coverFloor floor}
  {plans : request.Plans capSample polynomials minimum} {inputs : retained.Inputs index}
  {readings : Charts.Reciprocal.Disk.Basis.CommonParentPlans.Readings retained.anchors retained.sources
    request.schedule.bank plans inputs stage}

variable {fans : Connection.CommonBasisRequest.FanPreparation request
  plans inputs readings energyFloor}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

namespace Sampled

open Purelib.Data.Rat.Fraction.Compatibility

variable (sample : Connection.CommonBasisRequest.Sampled fans
  coefficients radialDepth) (comparisons :
  CommonPreparedComparison.CommonBasisRequest.Sampled.PreparedComparisons
  sample)
  {faceIndex : Nat} (banks : PhysicalRunEntries
    retained inputs coefficients faceIndex)

/-- A positive weighted allowance is no greater than its target when the weight is nonnegative. -/
private theorem allowance_le_target {weight target : Coordinate} (weightNN : 0 ≤
  weight) (positive : 0 < target) :
    Rational.Budget.Weighted.allowance target weight ≤ target := by
  have denominatorPositive : 0 < weight + 1 := Arithmetic.add_pos_of_nonneg_of_pos_direct weightNN (by
    decide)
  have allowanceNN := (Rational.Budget.Weighted.allowance_positive positive weightNN).le
  have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (show 1 ≤ weight + 1 from (Fraction.zero_add (1 : Coordinate)).symm.trans_le
      (Arithmetic.add_le_add_direct weightNN (Basic.le_refl _))) allowanceNN
  rw [Fraction.Field.mul_one_direct] at bound
  exact bound.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')

/-- The retained source allocation is bounded by the positive original source target. -/
theorem sourceAllowance_le_target (positive : 0 < target) : request.allocation.allowance ≤ target := by
  rw [request.allocation.allowance_eq]
  exact (Basic.min_le_right ..).trans
    (Sampled.allowance_le_target
    (Arithmetic.mul_nonneg_direct (by decide) (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)))
      positive)

/-- The root displacement ceiling depends only on the original covers. -/
def fixedRootMagnitude (retained : Preparation.CommonBasisPreparation
  prepared) : Coordinate :=
  2 *
    (FixedSourceMagnitude.CommonBasisRequest.Sampled.fixedParentMagnitude
    retained + 34)

/-- The root-displacement ceiling computed from the fixed original covers is nonnegative. -/
theorem fixedRootMagnitude_nonnegative (retained :
  Preparation.CommonBasisPreparation prepared) :
    0 ≤ Sampled.fixedRootMagnitude
      retained :=
  Arithmetic.mul_nonneg_direct (by decide) (add_nonneg
    (FixedSourceMagnitude.CommonBasisRequest.Sampled.fixedParentMagnitude_nonnegative
    retained) (by decide +kernel))

/-- For a positive source target capped by one, the retained root magnitude fits the fixed original-cover ceiling. -/
theorem rootParentMagnitude_le_fixed (positive : 0 < target) (small : target ≤ 1) :
    RootParentBounds.CommonBasisRequest.Sampled.rootParentMagnitude
      (request := request) (inputs := inputs) ≤
      Sampled.fixedRootMagnitude
      retained := by
  have square := Arithmetic.pow_le_pow_direct request.allocation.positive.le
    ((sourceAllowance_le_target
    positive).trans small) 2
  have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct square (by
      decide +kernel : (0 : Coordinate) ≤ 34)
  have scaled' : 34 * request.allocation.allowance^2 ≤ 34 := scaled.trans_eq (by ring1)
  exact Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (FixedSourceMagnitude.CommonBasisRequest.Sampled.parentMagnitude_le_fixed
      retained inputs) scaled') (by decide)

/-- Coefficient- and index-independent weight for all root-restoration errors. -/
def fixedRootSourceWeight (retained :
  Preparation.CommonBasisPreparation prepared) : Coordinate :=
  (16 * (prepared.occurrences.length : Coordinate)^4 *
    Sampled.componentMagnitude
    prepared 1 *
    Sampled.componentMagnitude
      prepared
      (Sampled.fixedRootMagnitude
      retained)) * 68

/-- The coefficient-independent source-restoration weight computed on the original covers is nonnegative. -/
theorem fixedRootSourceWeight_nonnegative (retained :
  Preparation.CommonBasisPreparation prepared) :
    0 ≤
      fixedRootSourceWeight
      retained :=
  Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.pow_nonneg_direct
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4))

      (Sampled.componentMagnitude_nonnegative
      (by decide)))

      (Sampled.componentMagnitude_nonnegative
      (fixedRootMagnitude_nonnegative
      retained))) (by decide +kernel)

/-- The source error decays quadratically in the original requested target,
with a weight fixed before any numerical or physical refinement. -/
theorem rootSourceCost_le_target (positive : 0 < target) (small : target ≤ 1) :
    RootJoiningBudget.CommonBasisRequest.Sampled.rootSourceCost
      (request := request) (inputs := inputs) ≤
      fixedRootSourceWeight
      retained * target^2 := by
  have componentLe := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (rootParentMagnitude_le_fixed
    (request := request) (inputs := inputs) positive small)
    (PairedFragmentBlocks.maximum_nonnegative
      (fun occurrence :
        SurfaceOccurrence
        regular domains differential =>
        (occurrence.compared.entered.cache.parents.length : Coordinate)^2)
          prepared.occurrences)
  have firstNN : 0 ≤ 16 * (prepared.occurrences.length : Coordinate)^4 *
    Sampled.componentMagnitude
    prepared 1 :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4))
        (Sampled.componentMagnitude_nonnegative
        (by decide))
  have factorLe := Arithmetic.mul_le_mul_of_nonneg_left_direct componentLe firstNN
  have sourceLe := Arithmetic.mul_le_mul_of_nonneg_right_direct factorLe
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 :
      Coordinate) ≤ 68) (Arithmetic.sq_nonneg_direct
      request.allocation.allowance))
  have square := Arithmetic.pow_le_pow_direct request.allocation.positive.le
    (sourceAllowance_le_target
    positive) 2
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct square
    (fixedRootSourceWeight_nonnegative
    retained)
  exact sourceLe.trans ((show
    (16 * (prepared.occurrences.length : Coordinate)^4 *
      Sampled.componentMagnitude
      prepared 1 *

        Sampled.componentMagnitude
        prepared
        (fixedRootMagnitude
        retained)) * (68 * request.allocation.allowance^2) =

        fixedRootSourceWeight
        retained * request.allocation.allowance^2 by
        unfold
          fixedRootSourceWeight;
          ring1).trans_le paid)

/-- An arbitrarily small root budget is paid by a target chosen on the fixed covers. -/
def rootSourceTarget (retained : Preparation.CommonBasisPreparation
  prepared) (rootAllowance : Coordinate) : Coordinate :=
  min 1 (Rational.Budget.Weighted.allowance (8 * rootAllowance^2)
    (Sampled.fixedRootSourceWeight
    retained))

/-- A positive root allowance gives a positive fixed-cover source target. -/
theorem rootSourceTarget_positive (retained :
  Preparation.CommonBasisPreparation prepared) {rootAllowance :
  Coordinate}
    (positive : 0 < rootAllowance) : 0 <
      Sampled.rootSourceTarget
      retained rootAllowance :=
  Basic.lt_min (by decide) (Rational.Budget.Weighted.allowance_positive
    (Arithmetic.mul_pos_direct (by decide) (Arithmetic.pow_pos_direct positive 2))
      (fixedRootSourceWeight_nonnegative
      retained))

/-- A positive source target below the fixed-cover ceiling pays the retained source-restoration cost. -/
theorem rootSourceCost_paid {rootAllowance : Coordinate} (positive : 0 < target)
    (targetPaid : target ≤
      Sampled.rootSourceTarget
      retained rootAllowance) :
    RootJoiningBudget.CommonBasisRequest.Sampled.rootSourceCost
      (request := request) (inputs := inputs) ≤ 8 * rootAllowance^2 := by
  have small : target ≤ 1 := targetPaid.trans (Basic.min_le_left ..)
  have square : target^2 ≤ target :=
    (show target^2 = target * target by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct small positive.le).trans_eq
        (Fraction.Field.mul_one_direct _))
  have allowanceLe := square.trans (targetPaid.trans (Basic.min_le_right ..))
  exact
    (rootSourceCost_le_target
    positive small).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct allowanceLe
      (fixedRootSourceWeight_nonnegative
      retained)).trans
      (Rational.Budget.Weighted.mul_allowance_le
        (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct
          rootAllowance))
          (fixedRootSourceWeight_nonnegative
          retained)))

end Sampled
end CommonBasisRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootSourceBudget

open Purelib.Curves

open Purelib.Geometry

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Pay every root-restoration cost before scheduling the complete surface. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootSourceSurface

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootSourceBudget.CommonBasisRequest.Sampled
  (rootSourceTarget rootSourceTarget_positive rootSourceCost_paid)

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}

variable {basis : BasisBounds bounds}
  {target coefficientTarget : InverseRootPolynomial.Coordinate} {coverFloor floor index minimum
    readingIndex : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

variable {energyFloor radialDepth : Nat}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Data.Gaussian.Basic.Canonical

/-- Choose the root-restoration target on the original surface components. -/
def sourceSurfaceTarget (rootAllowance : InverseRootPolynomial.Coordinate) : List
  (SurfaceComponent
  regular domains differential) → InverseRootPolynomial.Coordinate
  | [] => 1
  | head :: tail => min
    (RootSourceBudget.CommonBasisRequest.Sampled.rootSourceTarget
    (Preparation.CommonBasisPreparation.build head.prepared)
    rootAllowance)
      (RootSourceSurface.sourceSurfaceTarget
        rootAllowance tail)

/-- A positive root allowance gives a positive common source target on the original component list. -/
theorem sourceSurfaceTarget_positive {rootAllowance : InverseRootPolynomial.Coordinate} (positive : 0 <
  rootAllowance) :
    (components : List
      (SurfaceComponent
      regular domains differential)) → 0 <
      RootSourceSurface.sourceSurfaceTarget rootAllowance components
  | [] => by change (0 : InverseRootPolynomial.Coordinate) < 1; decide
  | head :: tail => Fraction.Order.Basic.lt_min
    (RootSourceBudget.CommonBasisRequest.Sampled.rootSourceTarget_positive
    (Preparation.CommonBasisPreparation.build head.prepared) positive)
      (RootSourceSurface.sourceSurfaceTarget_positive
        positive tail)

/-- The common surface source target is no greater than each original component fixed-cover target. -/
theorem sourceSurfaceTarget_le (rootAllowance : InverseRootPolynomial.Coordinate) :
    (components : List
      (SurfaceComponent
      regular domains differential)) → ∀ component ∈ components,
    RootSourceSurface.sourceSurfaceTarget rootAllowance components ≤
      RootSourceBudget.CommonBasisRequest.Sampled.rootSourceTarget
      (Preparation.CommonBasisPreparation.build component.prepared)
      rootAllowance
  | [], _, member => False.elim (List.not_mem_nil member)
  | _ :: tail, component, member => by
      cases member with
      | head => exact Fraction.Order.Basic.min_le_left ..
      | tail _ later =>
          exact (Fraction.Order.Basic.min_le_right ..).trans
            (RootSourceSurface.sourceSurfaceTarget_le
              rootAllowance tail component later)

namespace Plans.Samples

/-- Numerical plans inherit payments established entirely from their original covers. -/
theorem rootSourcePayments_of_targets {rootAllowance : InverseRootPolynomial.Coordinate} (positive : 0 <
  target) :
    (entries : List (SurfaceRequest.Entry (domains := domains)
      (differential := differential) basis target coefficientTarget coverFloor floor)) →
    (plans : SurfacePlans.Plans capSample polynomials minimum entries)
      →
    (∀ entry ∈ entries, target ≤
      RootSourceBudget.CommonBasisRequest.Sampled.rootSourceTarget
      entry.retained rootAllowance) →
    RootSurfaceRequest.Plans.Samples.RootSourcePayments rootAllowance
      entries plans
  | [], _, _ => True.intro
  | head :: tail, plans, paid =>
      ⟨rootSourceCost_paid (request := head.request) (inputs := plans.1.inputs) positive (paid head (List.mem_cons_self
        ..)),

          rootSourcePayments_of_targets
          positive tail plans.2 (fun entry member => paid entry (List.mem_cons_of_mem head member))⟩

end Plans.Samples

namespace ScheduledRequest
variable {prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential} {errorTarget rootAllowance : InverseRootPolynomial.Coordinate}
  (positive : 0 < target) (errorPositive : 0 < errorTarget)
  (scheduled : SurfaceTraceRequest.ScheduledRequest prepared basis
    target errorTarget floor)
  (canonical : scheduled = SurfaceTraceRequest.ScheduledRequest.build
    prepared basis target errorTarget positive errorPositive floor)
  (targetPaid : target ≤
    RootSourceSurface.sourceSurfaceTarget rootAllowance
    prepared.components)

include canonical targetPaid

/-- The existing canonical scheduler preserves precisely the covers used to
choose the root-restoration ceiling. -/
theorem entry_source_target (entry : SurfaceRequest.Entry (domains :=
  domains) (differential := differential) basis
    scheduled.request.localTarget scheduled.coefficientTarget scheduled.coverFloor floor)
    (member : entry ∈ scheduled.request.entries) :
    scheduled.request.localTarget ≤
      RootSourceBudget.CommonBasisRequest.Sampled.rootSourceTarget
      entry.retained rootAllowance := open Data.Rat in by
  subst scheduled
  let scheduled := SurfaceTraceRequest.ScheduledRequest.build prepared
    basis target errorTarget positive errorPositive floor
  rw [scheduled.entries_eq] at member
  obtain ⟨allocated, owned, rfl⟩ := Data.List.Map.mem_map.mp member
  change allocated ∈ (prepared.components.map
    SurfaceTraceRequest.TraceComponent.build).map
    (SurfaceTraceRequest.TraceComponent.allocate basis
      scheduled.localError scheduled.positive) at owned
  obtain ⟨owner, present, rfl⟩ := Data.List.Map.mem_map.mp owned
  obtain ⟨component, componentPresent, rfl⟩ := Data.List.Map.mem_map.mp present
  have weightNN : 0 ≤ 4 * (prepared.components.length : InverseRootPolynomial.Coordinate) :=
    Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _))
  have denominatorPositive : 0 < 4 * (prepared.components.length : InverseRootPolynomial.Coordinate) + 1
    :=
    Fraction.Order.Arithmetic.add_pos_of_nonneg_of_pos_direct weightNN (by decide)
  have product := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (show 1 ≤ 4 * (prepared.components.length : InverseRootPolynomial.Coordinate) + 1 from
      (Fraction.zero_add (1 : InverseRootPolynomial.Coordinate)).symm.trans_le
      (Fraction.Order.Arithmetic.add_le_add_direct weightNN (Fraction.Order.Basic.le_refl _)))
    scheduled.request.positive.le
  rw [Fraction.Field.mul_one_direct] at product
  have localLe : scheduled.request.localTarget ≤ target := by
    rw [scheduled.request.local_eq] at product
    exact product.trans_eq (Fraction.Field.div_mul_cancel_of_ne _ _ denominatorPositive.ne')
  exact localLe.trans (targetPaid.trans
    (RootSourceSurface.sourceSurfaceTarget_le rootAllowance
    prepared.components component componentPresent))

/-- All numerical stages satisfy the pre-acquisition source payment. -/
theorem root_sources_paid (plans : SurfacePlans.Plans capSample
  polynomials minimum scheduled.request.entries) :
    RootSurfaceRequest.Plans.Samples.RootSourcePayments rootAllowance
      scheduled.request.entries plans :=
  Plans.Samples.rootSourcePayments_of_targets
    scheduled.request.positive scheduled.request.entries plans
    (ScheduledRequest.entry_source_target positive
      errorPositive scheduled canonical targetPaid)

end ScheduledRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis.RootSourceSurface

open Purelib.Curves

open Purelib.Geometry

open Purelib

open Purelib.Data.Rat

open Purelib.Curves.Hyperelliptic

@[expose] public section

/-! Construct source and physical root-comparison payments from positive budgets. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis

open Purelib.Curves.Hyperelliptic.Normalization

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : Meshes.FramedPuncturedGrid curve branches higher}
  {lifted : Meshes.LiftedPuncturedGrid base} {differential : Differentials.Basic.Differential genus}
  {collar : Charts.Reciprocal.ReciprocalExteriorCollar.Data curve} {cap :
    Charts.Reciprocal.ReciprocalInnerInverse.Data curve collar}
  {regular : Charts.Reciprocal.Disk.RegularBounds.Data cap} {domains :
    Face.DomainBanks.FaceDomainBank lifted.frames base.faces.regulars}
  {bounds : Charts.Reciprocal.ReciprocalPaddedInverse.UniformBounds regular.padded}

variable {basis : BasisBounds bounds}
  {target coefficientTarget : InverseRootPolynomial.Coordinate} {coverFloor floor index minimum
    readingIndex : Nat}
  {box : Rational.Box} {capSample : Charts.Reciprocal.Cap.Primitives.Sample cap
    differential index box}
  {polynomials : CapBasisEnergy.RegularBasisPolynomials cap index box}

variable {energyFloor radialDepth : Nat}
  {coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus}

open Purelib.Data.Gaussian.Basic.Canonical

/-- A source-safe schedule caches the positive reduced target and the actual
canonical acquisition schedule, including its original component owners. -/
structure RootSourceSchedule (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential)
    (basis : BasisBounds bounds)
    (desired errorTarget rootAllowance : InverseRootPolynomial.Coordinate) (errorPositive : 0 <
      errorTarget) (floor : Nat) where
  /-- The common source-restoration ceiling computed on the original surface components. -/ ceiling :
    InverseRootPolynomial.Coordinate
  /-- The ceiling equals the fixed-cover source target of the original component list. -/ ceiling_eq : ceiling =
    RootSourceSurface.sourceSurfaceTarget rootAllowance
    prepared.components
  /-- The reduced positive source target used by the retained canonical scheduler. -/ target :
    InverseRootPolynomial.Coordinate
  /-- The reduced target is exactly the minimum of the desired target and source ceiling. -/ target_eq : target = min
    desired ceiling
  /-- The retained reduced source target is positive. -/ positive : 0 < target
  /-- The reduced source target does not exceed the desired target. -/ target_le : target ≤ desired
  /-- The reduced target fits the retained source-restoration ceiling. -/ source_paid : target ≤ ceiling
  /-- The canonical original-component trace scheduler at the reduced source target. -/ scheduled :
    SurfaceTraceRequest.ScheduledRequest prepared basis target
    errorTarget floor
  /-- The stored scheduler is exactly the original constructor at the retained reduced target. -/ canonical : scheduled
    = SurfaceTraceRequest.ScheduledRequest.build prepared basis target
    errorTarget positive errorPositive floor

constructive_injectivity RootSourceSchedule

namespace RootSourceSchedule
variable {prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential}
  {desired errorTarget rootAllowance : InverseRootPolynomial.Coordinate} {errorPositive : 0 < errorTarget}

/-- Reduce the desired source target to the fixed-cover ceiling and retain its canonical component scheduler.

Positive desired, error and root allowances supply the stored positivity and source-payment bounds before numerical
acquisition. -/
def build (prepared :
  SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.AllSurfacePreparation
  regular domains differential)
    (basis : BasisBounds bounds)
    (desired errorTarget rootAllowance : InverseRootPolynomial.Coordinate) (desiredPositive : 0 < desired)
    (errorPositive : 0 < errorTarget) (rootPositive : 0 < rootAllowance) (floor : Nat) :
    RootSourceSchedule prepared basis desired
      errorTarget rootAllowance errorPositive floor := by
  let ceiling := RootSourceSurface.sourceSurfaceTarget rootAllowance
    prepared.components
  let target := min desired ceiling
  have positive : 0 < target := Fraction.Order.Basic.lt_min desiredPositive
    (RootSourceSurface.sourceSurfaceTarget_positive rootPositive
    prepared.components)
  exact ⟨ceiling, rfl, target, rfl, positive, Fraction.Order.Basic.min_le_left .., Fraction.Order.Basic.min_le_right ..,
    SurfaceTraceRequest.ScheduledRequest.build prepared basis target
      errorTarget positive errorPositive floor, rfl⟩

variable (schedule :
  RootSourceSchedule prepared basis
  desired errorTarget rootAllowance errorPositive floor)

/-- Every later numerical plan inherits the automatically paid source cost. -/
theorem sources_paid (plans : SurfacePlans.Plans capSample polynomials
  minimum schedule.scheduled.request.entries) :
    RootSurfaceRequest.Plans.Samples.RootSourcePayments rootAllowance
      schedule.scheduled.request.entries plans :=
  RootSourceSurface.ScheduledRequest.root_sources_paid
    schedule.positive errorPositive schedule.scheduled schedule.canonical
    (schedule.source_paid.trans_eq schedule.ceiling_eq) plans

/-- Both root and physical comparison requests are now computed from positive
allowances; no source-restoration certificate is supplied by the caller. -/
def request (plans : SurfacePlans.Plans capSample polynomials minimum
  schedule.scheduled.request.entries)
    {physicalAllowance : InverseRootPolynomial.Coordinate} (physicalPositive : 0 < physicalAllowance)
      (rootPositive : 0 < rootAllowance) :
    RootSurfaceRequest.Plans.Samples.RootRequest physicalAllowance
      rootAllowance schedule.scheduled.request.entries plans :=
  RootSurfaceRequest.Plans.Samples.RootRequest.build physicalPositive
    rootPositive schedule.scheduled.request.entries plans
    (schedule.sources_paid plans)

end RootSourceSchedule
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.Basis
