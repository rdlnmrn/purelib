module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells.Comparison.Endpoints.CommonReadings
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.FragmentAccuracy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover
import Purelib.Roots.Continuation.RootOwnerFrames
import Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests
import Purelib.Roots.SquareRoot.Grid.RootFrames
import Purelib.Tactic.Ring

open Purelib.Integration.Rectangular

open Purelib.Data.Rat.Geometric.QuarterRadius

/-! # Retained primitive endpoint jumps and physical-fragment residual bounds

The independent analytic primitive endpoint jumps are computed from the
retained common readings and physical polynomial. Their sum keeps the
original physical residual without normalizing constants across owners.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

open Purelib
open Purelib.Algebra.FiniteSum.Rational
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedPrimitiveSplits (PrimitiveAxes)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction
open Purelib.Geometry.Rectangle.Partition
open Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore (CenteredEdge)
open Purelib.Curves.Hyperelliptic.Integration.RectangularSharedPrimitives.SharedPrimitiveValues (atPoint)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces (PuncturedFaces RegularLocation)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathPrimitiveCover.PreparedClearPathModels (CoveredTracedPath)
open Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches.PreparedClearPathModels (ParentCache)
open Purelib.Roots.Continuation.RootOwnerFrames (OwnerSelection)
open Purelib.Curves.Hyperelliptic.Readings.UniformPreparedRequests (LocalRequest)

private theorem zero_le_two : (0 : Rational) ≤ 2 := by decide

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential : Differential genus}
variable {branches : BranchIsolation.Data curve} {higher : 1 < curve.polynomial.natDegree}
variable {bank : BranchCellBank curve branches higher} {faces : PuncturedFaces bank}
variable {frames : Roots.SquareRoot.Grid.RootFrames bank.grid} {axes : PrimitiveAxes bank.grid}
variable {parent : CenteredEdge curve differential} {requestTarget : Rational}
variable {cuts : List Rational} {partition : Geometry.Rectangle.AxisPartition 0 1 cuts}
variable {interval : PreparedAxisPartitions.Interval} {domains : FaceDomainBank frames faces.regulars}
variable {request : LocalRequest parent count requestTarget}
variable {fragment : PrimitiveFragmentCell axes parent partition interval}
variable {location : RegularLocation faces.regulars fragment.cell}
variable {retained : PrimitiveFragmentCell.RegularRequest domains request fragment location}
variable {upper : retained.UpperEndpoint} {parentSheet : Fin 2}
variable {lower : CoveredTracedPath retained.compared.acquired.inward.path
  (retained.compared.acquired.pointFrame.owners retained.compared.acquired.selected.index)}
variable {forward : CoveredTracedPath upper.acquired.outward.path
  (upper.acquired.faceFrame.owners upper.acquired.entry.sheet)}
variable {lowerParents : ParentCache lower differential parentSheet}
variable {upperParents : ParentCache forward differential parentSheet}

namespace PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings

variable {fragments : Nat} {scalarTarget : Rational}
variable {scalar : Face.ScalarBudgets.BranchCellBank.DomainScalarBudget
  retained.compared.domain differential fragments scalarTarget}
variable {tolerance : Rational} {positive : 0 < tolerance}
variable {prepared : Preparation (lowerParents := lowerParents) (upperParents := upperParents)
  (scalar := scalar) tolerance positive}
variable {lowerEq : lower = CoveredTracedPath.build retained.compared.acquired.inward.path
  retained.compared.acquired.inward.within
  (retained.compared.acquired.pointFrame.owners retained.compared.acquired.selected.index)}
variable {lowerParentsEq : lowerParents = ParentCache.build lower differential parentSheet}
variable {lowerSelection : OwnerSelection retained.compared.acquired.faceFrame.owners lower.traced.finishOwner}
variable {lowerSelectionEq : lowerSelection = retained.compared.acquired.faceFrame.select lower.traced.finishOwner}
variable {forwardEq : forward = CoveredTracedPath.build upper.acquired.outward.path upper.acquired.outward.within
  (upper.acquired.faceFrame.owners upper.acquired.entry.sheet)}
variable {upperParentsEq : upperParents = ParentCache.build forward differential parentSheet}
variable {upperSelection : OwnerSelection upper.acquired.pointFrame.owners forward.traced.finishOwner}
variable {upperSelectionEq : upperSelection = upper.acquired.pointFrame.select forward.traced.finishOwner}

variable {requested : Requests (prepared := prepared) (lowerEq := lowerEq) (lowerParentsEq := lowerParentsEq)
    (lowerSelection := lowerSelection) (lowerSelectionEq := lowerSelectionEq) (forwardEq := forwardEq)
    (upperParentsEq := upperParentsEq) (upperSelection := upperSelection) (upperSelectionEq := upperSelectionEq)}

namespace Readings

section Retained

variable (observed : Readings (requested := requested))

/-- The two actual primitive endpoint jumps and the complete physical-fragment residual bound.

The old polynomial and the common retained mesh readings keep their own
owners and constants. Both oriented jumps are computed once; they are not
identified with any stationary root-expression observation jumps.
-/
@[expose] def PrimitiveJumps :=
  {value : Canonical // value = atPoint observed.shared.readings fragment.first -
    request.request.model.primitive.value.eval fragment.first} ×
  {value : Canonical // value = request.request.model.primitive.value.eval fragment.last -
    atPoint observed.shared.readings fragment.last} ×
  {value : Rational // value = Aggregate.countCoordinate retained.compared.split.count *
    (32 * Aggregate.countCoordinate retained.compared.split.count * prepared.budget.grid.globalBound +
      2 * Squares.coordinateSum (retained.compared.split.pieces.map fun piece =>
        request.facePieceCharge retained.compared.domain prepared.shared.bounds piece prepared.budget.grid.index))}

end Retained

namespace PrimitiveJumps

variable {observed : Readings (requested := requested)}

/-- Compute the two true primitive endpoint mismatches and the original complete physical residual payment once. -/
def build (observed : Readings (requested := requested)) : observed.PrimitiveJumps :=
  let source := atPoint observed.shared.readings fragment.first -
    request.request.model.primitive.value.eval fragment.first
  let target := request.request.model.primitive.value.eval fragment.last -
    atPoint observed.shared.readings fragment.last
  let bound := Aggregate.countCoordinate retained.compared.split.count *
    (32 * Aggregate.countCoordinate retained.compared.split.count * prepared.budget.grid.globalBound +
      2 * Squares.coordinateSum (retained.compared.split.pieces.map fun piece =>
        request.facePieceCharge retained.compared.domain prepared.shared.bounds piece prepared.budget.grid.index))
  ⟨⟨source, rfl⟩, ⟨target, rfl⟩, ⟨bound, rfl⟩⟩

variable (jumps : observed.PrimitiveJumps)

/-- Read the actual old-to-common primitive jump at the retained lower Point. -/
def source : Canonical := jumps.1.val

/-- Read the actual common-to-old primitive jump at the retained upper Point. -/
def target : Canonical := jumps.2.1.val

/-- Read the original count-weighted physical ownership and analytic-residual payment. -/
def bound : Rational := jumps.2.2.val

/-- The source scalar is the true difference of the same retained primitive readings. -/
theorem source_eq : jumps.source = atPoint observed.shared.readings fragment.first -
    request.request.model.primitive.value.eval fragment.first := jumps.1.property

/-- The target scalar preserves the reverse orientation from common readings back to the old primitive. -/
theorem target_eq : jumps.target = request.request.model.primitive.value.eval fragment.last -
    atPoint observed.shared.readings fragment.last := jumps.2.1.property

/-- The cached bound retains every original physical split charge and its full actual count. -/
theorem bound_eq : jumps.bound = Aggregate.countCoordinate retained.compared.split.count *
    (32 * Aggregate.countCoordinate retained.compared.split.count * prepared.budget.grid.globalBound +
      2 * Squares.coordinateSum (retained.compared.split.pieces.map fun piece =>
        request.facePieceCharge retained.compared.domain prepared.shared.bounds piece prepared.budget.grid.index)) :=
  jumps.2.2.property

/-- The actual physical piece's analytic charge is paid by the original scalar allocation.

The source request and common mesh retain independent stages. The scalar
certificate is raised only to the already selected common grid stage; the
request floor pays the original source residual. Connector pieces are not
included in this physical-piece estimate.
-/
theorem physicalPiece_analytic_lt
    (sourceLater : scalar.certificate.minimumIndex ≤ request.request.index)
    (piece : RectangularSegmentSplitting.SegmentPiece
      retained.compared.domain.geometry fragment.first fragment.last) :
    2 * request.facePieceCharge retained.compared.domain prepared.shared.bounds piece prepared.budget.grid.index <
      scalar.certificate.perFragment / 2 := by
  let raised := scalar.certificate.atGridIndex prepared.budget.grid.index prepared.scalar_later
  have boundsEq : prepared.shared.bounds = (scalar.meshBudget prepared.points).bounds := by
    rw [prepared.shared_eq]
  rw [boundsEq]
  change 2 * (scalar.meshBudget prepared.points).bounds.residualCharge piece
    (quarterRadius request.neighborhood.base.model.bound
      request.request.index) raised.grid.index < raised.perFragment / 2
  exact (scalar.meshBudget prepared.points).bounds.residualCharge_accurate raised piece
    (Face.FragmentAccuracy.uniform_residual request.neighborhood.base.model sourceLater)

/-- The original scalar ownership allocation pays the retained common grid bound. -/
theorem physicalOwnership_lt :
    32 * prepared.budget.grid.globalBound < scalar.certificate.perFragment / 2 := by
  let raised := scalar.certificate.atGridIndex prepared.budget.grid.index prepared.scalar_later
  have boundsEq : prepared.shared.globalBounds = scalar.globalBounds := by
    rw [prepared.shared_eq]
    rfl
  have scaleEq : prepared.budget.grid.edgeScale = raised.grid.edgeScale := by
    rw [prepared.budget.grid.edgeScale_eq, raised.grid.edgeScale_eq, boundsEq]
  have boundEq : prepared.budget.grid.globalBound = raised.grid.globalBound := by
    rw [prepared.budget.grid.globalBound_eq, raised.grid.globalBound_eq,
      prepared.budget.grid.edgeBound_eq, raised.grid.edgeBound_eq, scaleEq]
    rfl
  rw [boundEq]
  exact raised.ownership_accurate

/-- The complete actual physical residual is below the original scalar target.

The scalar allocation pays both factors of the retained physical split count.
Its source and face floors are independent, and no connector count is included
in this physical bound.
-/
theorem bound_lt (countLe : retained.compared.split.count ≤ fragments)
    (sourceLater : scalar.certificate.minimumIndex ≤ request.request.index) : jumps.bound < scalarTarget := by
  let split := retained.compared.split
  let count : Rational := Aggregate.countCoordinate split.count
  let allowance := scalar.certificate.perFragment
  let charge := fun piece : RectangularSegmentSplitting.SegmentPiece
      retained.compared.domain.geometry fragment.first fragment.last =>
    request.facePieceCharge retained.compared.domain prepared.shared.bounds piece prepared.budget.grid.index
  have countNonnegative : 0 ≤ count := by
    change 0 ≤ Aggregate.countCoordinate split.count
    rw [Aggregate.countCoordinate_eq]
    exact Data.Rat.Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)
  have analytic : 2 * Squares.coordinateSum (split.pieces.map charge) ≤
      count * (allowance / 2) := by
    rw [Squares.coordinateSum_map_eq_sumFin,
      ← Algebra.FiniteSum.Fin.sumFin_mul_left]
    have term := Algebra.FiniteSum.Rational.Order.IndexedBudget.sumFin_le
      (left := fun index : Fin split.pieces.length => 2 * charge (split.pieces[index.val]'index.isLt))
      (right := fun _ : Fin split.pieces.length => allowance / 2)
      (fun index => (physicalPiece_analytic_lt sourceLater (split.pieces[index.val]'index.isLt)).le)
    rw [Algebra.FiniteSum.Fin.Rational.sum_constant] at term
    have countEq : (split.pieces.length : Rational) = count :=
      (congrArg (fun value : Nat => (value : Rational)) split.count_eq.symm).trans
        (Aggregate.countCoordinate_eq split.count).symm
    exact term.trans_eq (congrArg (fun value : Rational => value * (allowance / 2)) countEq)
  have ownership : count * (32 * prepared.budget.grid.globalBound) ≤ count * (allowance / 2) :=
    Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct physicalOwnership_lt.le countNonnegative
  have inner : 32 * count * prepared.budget.grid.globalBound +
      2 * Squares.coordinateSum (split.pieces.map charge) ≤ count * allowance := by
    calc
      _ = count * (32 * prepared.budget.grid.globalBound) +
          2 * Squares.coordinateSum (split.pieces.map charge) := by ring1
      _ ≤ count * (allowance / 2) + count * (allowance / 2) :=
        Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct ownership analytic
      _ = count * allowance := by rw [← mul_add, Data.Rat.Fraction.Field.two_halves]
  have bounded := Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct inner countNonnegative
  have paid : count * (count * allowance) < scalarTarget :=
    Aggregate.count_mul_allowance_lt countLe scalar.certificate.target_positive scalar.certificate.perFragment_eq.le
  exact jumps.bound_eq.trans_lt (bounded.trans_lt paid)

/-- The physical primitive increment equals the shared increment plus its actual two endpoint mismatches. -/
theorem physical_increment : request.request.model.primitive.value.eval fragment.last -
    request.request.model.primitive.value.eval fragment.first = jumps.source +
      (atPoint observed.shared.readings fragment.last -
        atPoint observed.shared.readings fragment.first) + jumps.target := by
  rewrite [jumps.source_eq, jumps.target_eq]
  ring1

/-- The original physical residual pays the true combined primitive endpoint jump.

Neither endpoint mismatch is bounded separately or identified with zero. -/
theorem error_le : normSq (jumps.source + jumps.target) ≤ jumps.bound := by
  have signed : jumps.source + jumps.target =
      -((atPoint observed.shared.readings fragment.last -
        atPoint observed.shared.readings fragment.first) -
        (request.request.model.primitive.value.eval fragment.last -
          request.request.model.primitive.value.eval fragment.first)) := by
    rewrite [jumps.source_eq, jumps.target_eq]
    ring1
  rewrite [signed, Norm.Basic.normSq_neg, jumps.bound_eq]
  exact observed.physical_accurate

/-- Both new actual numerical integrals compare to the old physical primitive with its explicit nonzero residual.

The common increment joins these two quantities. The original physical
count-weighted charge and new numerical tolerance are both retained. No
stationary root-expression bound is substituted for a primitive payment.
-/
theorem replacement_le : normSq ((request.request.model.primitive.value.eval fragment.last -
    request.request.model.primitive.value.eval fragment.first) -
      (requested.lowerRequest.integralSample + requested.upperRequest.integralSample)) ≤
    2 * (jumps.bound + tolerance) := by
  have signed : (request.request.model.primitive.value.eval fragment.last -
      request.request.model.primitive.value.eval fragment.first) -
        (requested.lowerRequest.integralSample + requested.upperRequest.integralSample) =
      (jumps.source + jumps.target) +
        ((atPoint observed.shared.readings fragment.last -
          atPoint observed.shared.readings fragment.first) -
          (requested.lowerRequest.integralSample + requested.upperRequest.integralSample)) := by
    rewrite [jumps.source_eq, jumps.target_eq]
    ring1
  rewrite [signed]
  exact (Norm.Bounds.normSq_add_le_two _ _).trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Order.Arithmetic.add_le_add_direct jumps.error_le observed.replacement_accurate.le) zero_le_two)

end PrimitiveJumps

end Readings

end PrimitiveFragmentCell.RegularRequest.UpperEndpoint.CommonReadings

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.PreparedFragmentCells

end
