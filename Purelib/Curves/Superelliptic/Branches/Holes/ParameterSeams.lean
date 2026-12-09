module

public import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Data.Rat.Fraction.Field

/-!
# Cyclic comparisons of original endpoint-program banks

The original nominal parents, retained caches and ordered occurrences stay
unchanged. Construction, quantitative laws and exact readbacks remain in
the same mathematical namespaces.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterSeams

/-- A retained cyclic comparison pays a displayed clearance at every pair of its later endpoint readings.

The original incoming and outgoing program banks, row, selected comparison
indices and scalar clearance remain explicit. This exact proposition view
keeps the dependent seam certificate compact without changing its claim.
-/
@[expose] def ClearanceBound (overlaps : BranchOverlaps cycle start capSquare)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (accuracy : Fraction.Rational) (index : Fin cycle.edges.length)
    (comparison : Comparison (targets.overlap index).input.toApproximation
      (sources.overlap (overlaps.next index)).input.toApproximation overlaps.floor overlaps.floor accuracy)
    (clearance : Fraction.Rational) : Prop :=
  ∀ {leftLater rightLater : Nat}, comparison.leftIndex ≤ leftLater → comparison.rightIndex ≤ rightLater →
    Gaussian.Norm.Basic.normSq ((targets.overlap index).input.sample leftLater -
      (sources.overlap (overlaps.next index)).input.sample rightLater) < clearance

/-- One original cyclic comparison with its incoming root-interior request and paid sheet clearance.

The incoming endpoint retains its exact coordinate program. The stored
comparison keeps the requested outer tolerance and its actual selected
indices; the additional scalar certificate pays the same cached source-box
clearance at every pair of later readings.
-/
@[expose] def Entry (overlaps : BranchOverlaps cycle start capSquare)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (accuracy : Fraction.Rational) (index : Fin cycle.edges.length) : Type :=
  Occurrence.Samples.InteriorRequest (targets.samples index) ×
  (clearance : {value : Fraction.Rational // value = (targets.samples index).coordinate.interiorClearance}) ×
    {comparison : Comparison (targets.overlap index).input.toApproximation
        (sources.overlap (overlaps.next index)).input.toApproximation overlaps.floor overlaps.floor accuracy //
      ClearanceBound overlaps sources targets accuracy index comparison clearance.val}

namespace Entry

/-- The original incoming root-interior request and its cached strict-box clearance.

This exact prefix of a seam entry can be prepared before the comparison
accuracy and sample stage are chosen. The retained request and scalar
are later consumed by that same entry without rebuilding its root cache.
-/
@[expose] def Interior (overlaps : BranchOverlaps cycle start capSquare)
    (targets : overlaps.At 1 (by constructor <;> decide)) (index : Fin cycle.edges.length) : Type :=
  Occurrence.Samples.InteriorRequest (targets.samples index) ×
    {value : Fraction.Rational // value = (targets.samples index).coordinate.interiorClearance}

namespace Interior

variable {overlaps : BranchOverlaps cycle start capSquare}
  {targets : overlaps.At 1 (by constructor <;> decide)} {index : Fin cycle.edges.length}

/-- Read the retained request entering this original incoming root program's strict cached box. -/
@[expose] def request (interior : Interior overlaps targets index) :
    Occurrence.Samples.InteriorRequest (targets.samples index) := interior.1

/-- Read the same positive source-box clearance retained with the incoming request. -/
@[expose] def clearance (interior : Interior overlaps targets index) : Fraction.Rational := interior.2.val

/-- The retained scalar is the original incoming coordinate's strict-box clearance. -/
theorem clearance_eq (interior : Interior overlaps targets index) :
    interior.clearance = (targets.samples index).coordinate.interiorClearance := interior.2.property

/-- The retained incoming source-box clearance is strictly positive. -/
theorem clearance_positive (interior : Interior overlaps targets index) : 0 < interior.clearance := by
  rewrite [interior.clearance_eq]
  exact (targets.samples index).coordinate.interiorClearance_positive

/-- Prepare the original incoming request and its exact scalar clearance once. -/
def ofTarget (overlaps : BranchOverlaps cycle start capSquare)
    (targets : overlaps.At 1 (by constructor <;> decide)) (index : Fin cycle.edges.length) :
    Interior overlaps targets index :=
  let incoming := targets.samples index
  let request := incoming.interiorRequest
  let clearance := incoming.coordinate.interiorClearance
  ⟨request, clearance, rfl⟩

end Interior

variable {overlaps : BranchOverlaps cycle start capSquare}
  {sources : overlaps.At 0 (by constructor <;> decide)} {targets : overlaps.At 1 (by constructor <;> decide)}
  {accuracy : Fraction.Rational} {index : Fin cycle.edges.length}

/-- The common stage paying both selected comparison indices and the same incoming root-interior request. -/
@[expose] def stage (entry : Entry overlaps sources targets accuracy index) : Nat :=
  max (max entry.2.2.val.leftIndex entry.2.2.val.rightIndex) entry.1.stage

/-- The retained entry stage pays its original left comparison index. -/
theorem left_le_stage (entry : Entry overlaps sources targets accuracy index) :
    entry.2.2.val.leftIndex ≤ entry.stage :=
  (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _)

/-- The retained entry stage pays its original right comparison index. -/
theorem right_le_stage (entry : Entry overlaps sources targets accuracy index) :
    entry.2.2.val.rightIndex ≤ entry.stage :=
  (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_left _ _)

/-- The retained entry stage also enters the same incoming root program's strict cached box. -/
theorem interior_le_stage (entry : Entry overlaps sources targets accuracy index) :
    entry.1.stage ≤ entry.stage := Nat.Order.le_max_right _ _

end Entry

/-- Materialize every original incoming interior request and clearance before choosing comparison stages. -/
def prepareInteriors (overlaps : BranchOverlaps cycle start capSquare)
    (targets : overlaps.At 1 (by constructor <;> decide)) :
    DependentVector (Entry.Interior overlaps targets) :=
  DependentVector.ofFn fun index => Entry.Interior.ofTarget overlaps targets index

/-- The two original endpoint-program banks with their same cached incoming interior requests.

These retained values can be read when choosing a spatial depth and then
passed to the original point and seam constructors. This exact type view
keeps their dependent owners and numerical cache identities unchanged.
-/
@[expose] def EndpointBanks (overlaps : BranchOverlaps cycle start capSquare) : Type 2 :=
  (sources : overlaps.At 0 (by constructor <;> decide)) ×
  (targets : overlaps.At 1 (by constructor <;> decide)) ×
    DependentVector (Entry.Interior overlaps targets)

namespace EndpointBanks

variable {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the same retained original zero-endpoint program bank. -/
@[expose] def sources (banks : EndpointBanks overlaps) : overlaps.At 0 (by constructor <;> decide) := banks.1

/-- Read the same retained original unit-endpoint program bank. -/
@[expose] def targets (banks : EndpointBanks overlaps) : overlaps.At 1 (by constructor <;> decide) := banks.2.1

/-- Read the materialized incoming requests and clearances belonging to the same target programs. -/
@[expose] def interiors (banks : EndpointBanks overlaps) : DependentVector (Entry.Interior overlaps banks.targets) :=
  banks.2.2

/-- Prepare both original endpoint banks and their incoming interior prefixes exactly once. -/
def ofOverlaps (overlaps : BranchOverlaps cycle start capSquare) : EndpointBanks overlaps :=
  let sources := overlaps.atParameter 0 (by constructor <;> decide)
  let targets := overlaps.atParameter 1 (by constructor <;> decide)
  let interiors := prepareInteriors overlaps targets
  ⟨sources, targets, interiors⟩

end EndpointBanks

end ParameterSeams

/-- Finite comparisons at every original cyclic packet join with one retained common sample floor.

The complete original zero and unit endpoint banks remain indices. Each
comparison uses their actual geometric input programs at the same packet
edge and its original cyclic successor, including the final-to-first join.
-/
@[expose] def ParameterSeams (overlaps : BranchOverlaps cycle start capSquare)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (accuracy : Fraction.Rational) : Type 1 :=
  (entries : DependentVector (ParameterSeams.Entry overlaps sources targets accuracy)) ×
    {stage : Nat // stage = entries.maximum (fun _ entry => ParameterSeams.Entry.stage entry)}

namespace ParameterSeams

variable {overlaps : BranchOverlaps cycle start capSquare}
  {sources : overlaps.At 0 (by constructor <;> decide)} {targets : overlaps.At 1 (by constructor <;> decide)}
  {accuracy : Fraction.Rational}

/-- Read the same retained finite comparison of the actual incoming and outgoing parameter streams. -/
@[expose] def get (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length) :
    Comparison (targets.overlap index).input.toApproximation
      (sources.overlap (overlaps.next index)).input.toApproximation overlaps.floor overlaps.floor accuracy :=
  (seams.1.get index).2.2.val

/-- Read the common stage retained after all original cyclic endpoint comparisons. -/
@[expose] def stage (seams : ParameterSeams overlaps sources targets accuracy) : Nat := seams.2.val

/-- The stored common seam stage pays each incoming endpoint's original comparison request. -/
theorem left_ge (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length) :
    (seams.get index).leftIndex ≤ seams.stage :=
  (Entry.left_le_stage (seams.1.get index)).trans
    ((seams.1.get_le_maximum (fun _ entry => Entry.stage entry) index).trans_eq seams.2.property.symm)

/-- The stored common seam stage pays each outgoing endpoint's original comparison request. -/
theorem right_ge (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length) :
    (seams.get index).rightIndex ≤ seams.stage :=
  (Entry.right_le_stage (seams.1.get index)).trans
    ((seams.1.get_le_maximum (fun _ entry => Entry.stage entry) index).trans_eq seams.2.property.symm)

/-- Read the original finite request entering the incoming endpoint program's strict cached root box. -/
@[expose] def interiorRequest (seams : ParameterSeams overlaps sources targets accuracy)
    (index : Fin cycle.edges.length) : Occurrence.Samples.InteriorRequest (targets.samples index) :=
  (seams.1.get index).1

/-- Read the exact cached source-box clearance paid by this original cyclic comparison. -/
@[expose] def clearance (seams : ParameterSeams overlaps sources targets accuracy)
    (index : Fin cycle.edges.length) : Fraction.Rational := (seams.1.get index).2.1.val

/-- The retained seam clearance is the same incoming coordinate's original strict-box budget. -/
theorem clearance_eq (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length) :
    seams.clearance index = (targets.samples index).coordinate.interiorClearance :=
  (seams.1.get index).2.1.property

/-- Every retained cyclic seam has a positive incoming sheet-box clearance. -/
theorem clearance_positive (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length) :
    0 < seams.clearance index := by
  rewrite [seams.clearance_eq]
  exact (targets.samples index).coordinate.interiorClearance_positive

/-- The common seam stage pays its same incoming program's retained strict-interior request. -/
theorem interior_ge (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length) :
    (seams.interiorRequest index).stage ≤ seams.stage :=
  (Entry.interior_le_stage (seams.1.get index)).trans
    ((seams.1.get_le_maximum (fun _ entry => Entry.stage entry) index).trans_eq seams.2.property.symm)

/-- The same selected comparison indices pay the cached incoming root-box clearance at all later readings. -/
theorem close_clearance (seams : ParameterSeams overlaps sources targets accuracy) (index : Fin cycle.edges.length)
    {leftLater rightLater : Nat} (leftOrder : (seams.get index).leftIndex ≤ leftLater)
    (rightOrder : (seams.get index).rightIndex ≤ rightLater) :
    Gaussian.Norm.Basic.normSq ((targets.overlap index).input.sample leftLater -
      (sources.overlap (overlaps.next index)).input.sample rightLater) < seams.clearance index :=
  (seams.1.get index).2.2.property leftOrder rightOrder

/-- Every point within the paid incoming clearance stays in that original sheet source box.

The common seam stage enters the incoming program's retained strict
cached box. The supplied squared-distance bound uses the same retained
clearance and the actual incoming endpoint reading at that later stage.
-/
theorem contains_of_near (seams : ParameterSeams overlaps sources targets accuracy)
    (index : Fin cycle.edges.length) {stage : Nat} (later : seams.stage ≤ stage)
    {point : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (point - (targets.overlap index).input.sample stage) ≤
      seams.clearance index) :
    (Occurrence.Coordinates.sourceBox (boundary.occurrence (cycle.source index).position)
      (overlaps.coordinates.get (cycle.source index).position) (cycle.source index).sheet).Contains point := by
  let incoming := targets.samples index
  let floor := max (targets.overlap index).floor stage
  have tail : stage ≤ max (targets.overlap index).floor stage :=
    (Nat.Order.max_eq_natMax (targets.overlap index).floor stage).symm ▸
      Nat.Order.le_max_right (targets.overlap index).floor stage
  have paid : (seams.interiorRequest index).stage ≤ floor :=
    ((seams.interior_ge index).trans later).trans tail
  have same : (targets.overlap index).input.sample stage = incoming.geometric.sample floor :=
    ((targets.overlap index).input_sample stage).trans
      (congrArg (fun source : GeometricApproximation => source.sample floor) (targets.overlap index).source_eq)
  have scalar := congrArg Gaussian.Norm.Basic.normSq (congrArg (fun value => point - value) same.symm)
  exact incoming.source_contains_of_near (seams.interiorRequest index) (stage := floor) paid
    (scalar.trans_le (near.trans_eq (seams.clearance_eq index)))

/-- Later outgoing readings stay inside the same incoming endpoint's original sheet source box.

The common stage enters the incoming program's retained strict cached box.
Its actual comparison spends that coordinate's stored positive clearance,
so the nearby outgoing reading keeps the original incoming source owner.
-/
theorem source_contains (seams : ParameterSeams overlaps sources targets accuracy)
    (index : Fin cycle.edges.length) {leftStage rightStage : Nat}
    (leftLater : seams.stage ≤ leftStage) (rightLater : seams.stage ≤ rightStage) :
    (Occurrence.Coordinates.sourceBox (boundary.occurrence (cycle.source index).position)
      (overlaps.coordinates.get (cycle.source index).position) (cycle.source index).sheet).Contains
        ((sources.overlap (overlaps.next index)).input.sample rightStage) := by
  have close := seams.close_clearance index
    ((seams.left_ge index).trans leftLater) ((seams.right_ge index).trans rightLater)
  exact seams.contains_of_near index leftLater
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt close).le

/-- Transport the complete same seam-comparison bank along equal retained endpoint programs and accuracy. -/
@[expose] def transport (seams : ParameterSeams overlaps sources targets accuracy)
    {otherSources : overlaps.At 0 (by constructor <;> decide)}
    {otherTargets : overlaps.At 1 (by constructor <;> decide)} {otherAccuracy : Fraction.Rational}
    (sourceSame : sources = otherSources) (targetSame : targets = otherTargets) (paid : accuracy = otherAccuracy) :
    ParameterSeams overlaps otherSources otherTargets otherAccuracy := by
  cases sourceSame
  cases targetSame
  cases paid
  exact seams

/-- Transport preserves the complete original seam-comparison bank. -/
theorem transport_heq (seams : ParameterSeams overlaps sources targets accuracy)
    {otherSources : overlaps.At 0 (by constructor <;> decide)}
    {otherTargets : overlaps.At 1 (by constructor <;> decide)} {otherAccuracy : Fraction.Rational}
    (sourceSame : sources = otherSources) (targetSame : targets = otherTargets) (paid : accuracy = otherAccuracy) :
    HEq (seams.transport sourceSame targetSame paid) seams := by
  cases sourceSame
  cases targetSame
  cases paid
  rfl

/-- Equal-program transport keeps the same stored common seam stage. -/
theorem transport_stage (seams : ParameterSeams overlaps sources targets accuracy)
    {otherSources : overlaps.At 0 (by constructor <;> decide)}
    {otherTargets : overlaps.At 1 (by constructor <;> decide)} {otherAccuracy : Fraction.Rational}
    (sourceSame : sources = otherSources) (targetSame : targets = otherTargets) (paid : accuracy = otherAccuracy) :
    (seams.transport sourceSame targetSame paid).stage = seams.stage := by
  cases sourceSame
  cases targetSame
  cases paid
  rfl

section Preparation

variable (cells refined boundary cycle vertices identified)

/-- Prepare every actual cyclic parameter comparison once from the same retained endpoint programs.

The original grid bank supplies its already cached ambient. Its actual
packet endpoint comparisons identify both geometric input streams through
the same original vertex root, and one finite comparison per join computes
the shared floor without reconstructing any point or inverse cache.
-/
def ofReadings (overlaps : BranchOverlaps cycle start capSquare)
    (sources : overlaps.At 0 (by constructor <;> decide)) (targets : overlaps.At 1 (by constructor <;> decide))
    (accuracy : Fraction.Rational) (positive : 0 < accuracy)
    (interiors : DependentVector (Entry.Interior overlaps targets) := prepareInteriors overlaps targets) :
    ParameterSeams overlaps sources targets accuracy :=
  let ambient := domains.val.bank.ambient
  let entries := DependentVector.ofFn fun index : Fin cycle.edges.length =>
    let compared := seam_parameter (cells := cells) (refined := refined) (boundary := boundary) (cycle := cycle)
      (vertices := vertices) (identified := identified) (ambient := ambient)
      (ambient_eq := rfl) overlaps sources targets index
    let equivalent := GeometricApproximation.equivalent_of_named
      (targets.overlap index).input (sources.overlap (overlaps.next index)).input compared
    let interior := interiors.get index
    let clearance := interior.clearance
    let budget := min accuracy clearance
    have budgetPositive : 0 < budget :=
      Basic.lt_min positive interior.clearance_positive
    let raw := equivalent.compare overlaps.floor overlaps.floor budget budgetPositive
    let compared := raw.weaken accuracy (Basic.min_le_left accuracy clearance)
    have strong : ∀ {leftLater rightLater : Nat}, compared.leftIndex ≤ leftLater →
        compared.rightIndex ≤ rightLater →
          Gaussian.Norm.Basic.normSq ((targets.overlap index).input.sample leftLater -
            (sources.overlap (overlaps.next index)).input.sample rightLater) < clearance := by
      intro leftLater rightLater leftOrder rightOrder
      exact (raw.close ((raw.weaken_leftIndex (Basic.min_le_left accuracy clearance)) ▸ leftOrder)
        ((raw.weaken_rightIndex (Basic.min_le_left accuracy clearance)) ▸ rightOrder)).trans_le
          (Basic.min_le_right accuracy clearance)
    (⟨interior.request, interior.2, compared, strong⟩ : Entry overlaps sources targets accuracy index)
  let stage := entries.maximum (fun _ entry => Entry.stage entry)
  ⟨entries, stage, rfl⟩

end Preparation

end ParameterSeams

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
