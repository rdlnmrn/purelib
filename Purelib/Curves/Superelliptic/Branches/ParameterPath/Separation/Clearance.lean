module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Sheets
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Separation.Bounds
import Purelib.Curves.Superelliptic.Branches.Polygon.Directions
import Purelib.Curves.Superelliptic.Branches.Polygon.Comparison
import Purelib.Data.List.Map
import Purelib.Data.List.Prefix.Take
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field

/-!
# Uniform nonneighbor clearance of the original joined polygon

Near affine intervals use the retained common step and paid quadratic
residuals. Original separated positions and distinct source sheets retain
fixed lower bounds. Their coefficient minimum pays every original bounded
nonneighbor pair by the same dyadic squared step.
-/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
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
  {overlaps : BranchOverlaps cycle start capSquare}

public section

namespace ParameterPath.Separation

/-- The minimum coefficient pays the near affine, fixed affine and fixed sheet separation cases. -/
def clearanceCoefficient (overlaps : BranchOverlaps cycle start capSquare) (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) : Fraction.Rational :=
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let lipschitz := separated.path.sampling.lipschitz
  min (margin * separated.directions.stepBound / (64 * lipschitz))
    (min (margin * separated.bank.bound / (256 * lipschitz)) sheet.val)

/-- The clearance coefficient reads the original near, affine and sheet floors with their exact factors. -/
theorem clearanceCoefficient_eq (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet =
      min ((overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
          (64 * separated.path.sampling.lipschitz))
        (min ((overlaps.cap.neighborhoods.separation higher).margin * separated.bank.bound /
          (256 * separated.path.sampling.lipschitz)) sheet.val) := by
  unfold clearanceCoefficient
  rfl

/-- All three original geometric coefficients are positive. -/
theorem clearanceCoefficient_positive (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates) :
    0 < clearanceCoefficient overlaps separated sheet :=
  Basic.lt_min
    (Field.div_pos_direct
      (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos
        separated.directions.stepBound_positive)
      (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))
        separated.path.sampling.lipschitz_positive))
    (Basic.lt_min
      (Field.div_pos_direct
        (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos separated.bank.positive)
        (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 256) (by decide))
          separated.path.sampling.lipschitz_positive)) sheet.property.1)

/-- The retained joined reading keeps both channels and its original row and bounded chord labels. -/
private abbrev Reading {accuracy : Fraction.Rational} (path : ParameterPath overlaps accuracy) :=
  ParameterPath.Segment path × ((Canonical × Canonical) × (Canonical × Canonical))

/-- Read an original bounded occurrence without changing its retained label or either channel. -/
private abbrev entry {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) : Reading path :=
  polygon.joinedReadings[index.val]'index.isLt

/-- The actual bounded occurrence belongs to the same original retained joined word. -/
private theorem entry_mem {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (index : Fin polygon.joinedReadings.length) :
    entry polygon index ∈ polygon.joinedReadings :=
  List.getElem_mem index.isLt

/-- A retained joined reading stays in the original cap at every unit parameter. -/
private theorem parameter_inside {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (reading : Reading path) (included : reading ∈ polygon.joinedReadings)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    overlaps.cap.box.Contains (Affine.line reading.2.1.1 (reading.2.2.1 - reading.2.1.1) time) := by
  have mapped : (reading.2.1.1, reading.2.2.1) ∈ polygon.joinedParameterEdges := by
    rewrite [polygon.joinedParameterEdges_eq]
    exact List.Map.mem_map_of_mem included
  exact Polygon.joined_parameter_inside (path := path) polygon
    (edge := (reading.2.1.1, reading.2.2.1)) mapped unit

/-- A common retained row coefficient pays the actual joined reading's quadratic residual. -/
private theorem residual_lower {accuracy : Fraction.Rational}
    {sampling : ParameterSampling overlaps accuracy} (prepared : sampling.DirectionPreparation)
    (path : ParameterPath overlaps accuracy) (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (reading : Reading path) (included : reading ∈ polygon.joinedReadings)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval (Affine.line reading.2.1.2 (reading.2.2.2 - reading.2.1.2) time) -
        Affine.line reading.2.1.1 (reading.2.2.1 - reading.2.1.1) time ^ sheets) ≤
      2 * coefficient * (quarterRadius 1 path.sampling.depth) ^ 2 := by
  have rowBound := (prepared.coefficient_eq reading.1.1).symm.trans_le (bounded reading.1.1)
  exact (Polygon.joinedReadings_residual prepared path pathEq polygon included unit).trans
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.mul_le_mul_of_nonneg_left_direct rowBound (by decide : (0 : Fraction.Rational) ≤ 2))
      (Arithmetic.sq_nonneg_direct _))

/-- A paid local affine gap gives the parameter gap at every smaller common coefficient. -/
private theorem near_lower {accuracy : Fraction.Rational}
    {sampling : ParameterSampling overlaps accuracy} (prepared : sampling.DirectionPreparation)
    (path : ParameterPath overlaps accuracy) (pathEq : path = prepared.refineSeams.path) (polygon : Polygon path)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, prepared.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound / path.sampling.lipschitz)
    (common : Fraction.Rational)
    (commonLe : common ≤ (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      (64 * path.sampling.lipschitz))
    (first last : Reading path) (firstMember : first ∈ polygon.joinedReadings)
    (lastMember : last ∈ polygon.joinedReadings) {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1)
    (gap : prepared.stepBound * quarterRadius 1 path.sampling.depth ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.2 (first.2.2.2 - first.2.1.2) firstTime -
        Affine.line last.2.1.2 (last.2.2.2 - last.2.1.2) lastTime)) :
    common * quarterRadius 1 path.sampling.depth ≤ Gaussian.Norm.Basic.normSq
      (Affine.line first.2.1.1 (first.2.2.1 - first.2.1.1) firstTime -
        Affine.line last.2.1.1 (last.2.2.1 - last.2.1.1) lastTime) := by
  have lower := path.sampling.distance_lower_of_affine_gap _ _ _ _
    (polygon.joinedReadings_affine_inside firstMember firstUnit)
    (polygon.joinedReadings_affine_inside lastMember lastUnit)
    (parameter_inside polygon first firstMember firstUnit) (parameter_inside polygon last lastMember lastUnit)
    coefficientPositive.le (quarterRadius_nonneg (by decide) _) gap
    (residual_lower prepared path pathEq polygon coefficient bounded first firstMember firstUnit)
    (residual_lower prepared path pathEq polygon coefficient bounded last lastMember lastUnit) paid
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct commonLe (quarterRadius_nonneg (by decide) _)).trans lower

/-- The common minimum is bounded by its original local affine coefficient. -/
private theorem clearance_le_near (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        (64 * separated.path.sampling.lipschitz) :=
  Basic.min_le_left _ _

/-- The common minimum is bounded by its original fixed affine coefficient. -/
private theorem clearance_le_far (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.bank.bound /
        (256 * separated.path.sampling.lipschitz) :=
  (Basic.min_le_right _ _).trans (Basic.min_le_left _ _)

/-- Multiplying by the original squared dyadic step can only decrease the positive common coefficient. -/
private theorem clearance_times_width_le (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested) (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      clearanceCoefficient overlaps separated sheet :=
  (Arithmetic.mul_le_mul_of_nonneg_left_direct (quarterRadius_le_scale (by decide) _)
    (clearanceCoefficient_positive overlaps separated sheet).le).trans_eq (Fraction.Field.mul_one_direct _)

/-- The common squared-step bound is no larger than the retained sheet clearance. -/
private theorem clearance_le_sheet (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (sheet : SheetClearance cycle overlaps.coordinates) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤ sheet.val :=
  (clearance_times_width_le overlaps separated sheet).trans
    ((Basic.min_le_right _ _).trans (Basic.min_le_right _ _))

/-- Consecutive original labels are consecutive bounded positions in the same embedded joined word. -/
private theorem no_consecutive {accuracy : Fraction.Rational} {path : ParameterPath overlaps accuracy}
    (polygon : Polygon path) (embedded : polygon.Embedded) (first last : Fin polygon.joinedReadings.length)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (consecutive : (entry polygon first).1.Consecutive (entry polygon last).1) : False := by
  have direct := congrArg Prod.fst
    (polygon.joinedReadings_consecutive (entry_mem polygon first) (entry_mem polygon last) consecutive)
  have cyclic := congrArg Prod.fst (polygon.joined_closed.cyclic_get polygon.joinedReadings_pos first)
  exact notNext (polygon.joined_source_injective embedded _ _ (cyclic.symm.trans direct))

/-- Nonneighboring ordered original chord positions have the paid local parameter gap. -/
private theorem ordered_lower (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz)
    (first last : Fin polygon.joinedReadings.length)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (sameRow : (entry polygon first).1.1 = (entry polygon last).1.1)
    (firstPosition lastPosition : Fin separated.path.chords.length)
    (firstSelected : (entry polygon first).1.2 = some firstPosition)
    (lastSelected : (entry polygon last).1.2 = some lastPosition)
    (before : firstPosition.val < lastPosition.val)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (entry polygon first).2.1.1
            ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
          Affine.line (entry polygon last).2.1.1
            ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  have nextOrGap : firstPosition.val + 1 ≤ lastPosition.val := before
  rcases Nat.lt_or_eq_of_le nextOrGap with gap | adjacent
  · obtain ⟨before, between, skipped, after, word⟩ := List.Prefix.Take.split_separated_getElem
      separated.path.chords firstPosition.val lastPosition.val firstPosition.isLt lastPosition.isLt gap
    exact near_lower separated.directions separated.path separated.path_eq polygon
      coefficient coefficientPositive bounded paid _ (clearance_le_near overlaps separated sheet)
      _ _ (entry_mem polygon first) (entry_mem polygon last) firstUnit lastUnit
      (Polygon.joinedReadings_nonadjacent_affine_gap separated.directions separated.path polygon
        (entry_mem polygon first) (entry_mem polygon last) sameRow firstPosition lastPosition
        firstSelected lastSelected skipped before between after word firstUnit lastUnit)
  · exact False.elim (no_consecutive polygon (separated.embedded polygon) first last notNext
      ⟨firstPosition, lastPosition, firstSelected, lastSelected, Or.inl ⟨sameRow, adjacent⟩⟩)

/-- Nonneighboring rows at one original base vertex have a local affine or retained sheet gap. -/
private theorem vertex_lower (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz)
    (first last : Fin polygon.joinedReadings.length)
    (notNext : Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last)
    (baseJoin : (boundary.occurrence (cycle.source (entry polygon first).1.1).position).key.2 =
      (boundary.occurrence (cycle.source (entry polygon last).1.1).position).key.1)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (entry polygon first).2.1.1
            ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
          Affine.line (entry polygon last).2.1.1
            ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  obtain ⟨firstPosition, firstSelected⟩ := polygon.joinedReadings_position (entry_mem polygon first)
  obtain ⟨lastPosition, lastSelected⟩ := polygon.joinedReadings_position (entry_mem polygon last)
  rcases Nat.lt_or_eq_of_le firstPosition.isLt with following | terminal
  · have gap : quarterRadius 1 separated.path.sampling.depth ≤
        (1 - (entry polygon first).1.parameter firstTime) ^ 2 := by
      unfold ParameterPath.Segment.parameter
      rewrite [firstSelected]
      exact separated.path.parameter_gap_to_target_index firstPosition following firstUnit
    exact near_lower separated.directions separated.path separated.path_eq polygon
      coefficient coefficientPositive bounded paid _ (clearance_le_near overlaps separated sheet)
      _ _ (entry_mem polygon first) (entry_mem polygon last) firstUnit lastUnit
      (Polygon.joinedReadings_vertex_affine_gap separated.directions separated.path polygon
        (entry_mem polygon first) (entry_mem polygon last) baseJoin firstUnit lastUnit (Or.inl gap))
  · rcases Nat.eq_zero_or_pos lastPosition.val with initial | preceding
    · by_cases nextRow : (entry polygon last).1.1 = overlaps.next (entry polygon first).1.1
      · exact False.elim (no_consecutive polygon (separated.embedded polygon) first last notNext
          ⟨firstPosition, lastPosition, firstSelected, lastSelected, Or.inr ⟨nextRow, terminal, initial⟩⟩)
      · have different : (entry polygon first).1.1 ≠ overlaps.previous (entry polygon last).1.1 := by
          intro same
          exact nextRow
            ((congrArg overlaps.next same).trans (overlaps.next_previous (entry polygon last).1.1)).symm
        exact (clearance_le_sheet overlaps separated sheet).trans
          (SheetClearance.joined_predecessor_distance_lower cycle overlaps.coordinates sheet overlaps rfl
            separated.directions separated.path separated.path_eq polygon
            (entry_mem polygon first) (entry_mem polygon last) lastSelected initial
            (overlaps.previous (entry polygon last).1.1) (overlaps.next_previous (entry polygon last).1.1).symm
            (overlaps.previous_position (entry polygon first).1.1 (entry polygon last).1.1 baseJoin)
            different firstUnit lastUnit)
    · have gap : quarterRadius 1 separated.path.sampling.depth ≤
          ((entry polygon last).1.parameter lastTime) ^ 2 := by
        unfold ParameterPath.Segment.parameter
        rewrite [lastSelected]
        exact separated.path.parameter_gap_from_source_index lastPosition preceding lastUnit
      exact near_lower separated.directions separated.path separated.path_eq polygon
        coefficient coefficientPositive bounded paid _ (clearance_le_near overlaps separated sheet)
        _ _ (entry_mem polygon first) (entry_mem polygon last) firstUnit lastUnit
        (Polygon.joinedReadings_vertex_affine_gap separated.directions separated.path polygon
          (entry_mem polygon first) (entry_mem polygon last) baseJoin firstUnit lastUnit (Or.inr gap))

/-- An original successful affine box check pays the uniform coefficient throughout both joined edges. -/
private theorem far_lower (overlaps : BranchOverlaps cycle start capSquare) (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (first last : Fin polygon.joinedReadings.length)
    (found : ∃ certificate, separated.bank.pair (cycle.source (entry polygon first).1.1).position
      (cycle.source (entry polygon last).1.1).position = some certificate)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
      Gaussian.Norm.Basic.normSq
        (Affine.line (entry polygon first).2.1.1
            ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
          Affine.line (entry polygon last).2.1.1
            ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  obtain ⟨certificate, found⟩ := found
  have affineLower := separated.bank.distance_lower _ _ found
    ((entry polygon first).1.parameter_inside firstUnit) ((entry polygon last).1.parameter_inside lastUnit)
  have firstAffine :
      Affine.line (entry polygon first).2.1.2
          ((entry polygon first).2.2.2 - (entry polygon first).2.1.2) firstTime =
        (boundary.occurrence (cycle.source (entry polygon first).1.1).position).point
          ((entry polygon first).1.parameter firstTime) :=
    (congrArg (fun edge : Canonical × Canonical => Affine.line edge.1 (edge.2 - edge.1) firstTime)
      (polygon.joinedReadings_affine (entry_mem polygon first))).trans ((entry polygon first).1.affine_eq firstTime)
  have lastAffine :
      Affine.line (entry polygon last).2.1.2
          ((entry polygon last).2.2.2 - (entry polygon last).2.1.2) lastTime =
        (boundary.occurrence (cycle.source (entry polygon last).1.1).position).point
          ((entry polygon last).1.parameter lastTime) :=
    (congrArg (fun edge : Canonical × Canonical => Affine.line edge.1 (edge.2 - edge.1) lastTime)
      (polygon.joinedReadings_affine (entry_mem polygon last))).trans ((entry polygon last).1.affine_eq lastTime)
  have lower := affineLower.trans_eq (congrArg Gaussian.Norm.Basic.normSq
    (congrArg₂ (fun first last : Canonical => first - last) firstAffine.symm lastAffine.symm))
  have marginEq := congrArg (fun family : Neighborhoods curve => (family.separation higher).margin)
    overlaps.cap.neighborhoods_eq
  have fixedPaid := separated.payment.trans_eq
    (congrArg (fun value : Fraction.Rational => value * separated.bank.bound) marginEq.symm)
  exact ((clearance_times_width_le overlaps separated sheet).trans
    (clearance_le_far overlaps separated sheet)).trans
    (separated.path.sampling.distance_lower_of_fixed_affine_gap _ _ _ _
      (polygon.joinedReadings_affine_inside (entry_mem polygon first) firstUnit)
      (polygon.joinedReadings_affine_inside (entry_mem polygon last) lastUnit)
      (parameter_inside polygon _ (entry_mem polygon first) firstUnit)
      (parameter_inside polygon _ (entry_mem polygon last) lastUnit) lower
      (polygon.joinedReadings_power_error_bound (entry_mem polygon first) firstUnit).le
      (polygon.joinedReadings_power_error_bound (entry_mem polygon last) lastUnit).le fixedPaid)

/-- The three retained coefficients cover every original bounded nonneighbor pair at every unit parameter. -/
private theorem pairs_lower (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz) :
    ∀ (first last : Fin polygon.joinedReadings.length),
      (first ≠ last ∧ Successor.cyclicSuccessor polygon.joinedReadings_pos first ≠ last ∧
        Successor.cyclicSuccessor polygon.joinedReadings_pos last ≠ first) →
      ∀ (firstTime lastTime : Fraction.Rational),
        (0 ≤ firstTime ∧ firstTime ≤ 1) → (0 ≤ lastTime ∧ lastTime ≤ 1) →
        clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth ≤
          Gaussian.Norm.Basic.normSq
            (Affine.line (entry polygon first).2.1.1
                ((entry polygon first).2.2.1 - (entry polygon first).2.1.1) firstTime -
              Affine.line (entry polygon last).2.1.1
                ((entry polygon last).2.2.1 - (entry polygon last).2.1.1) lastTime) := by
  intro first last nonneighbors firstTime lastTime firstUnit lastUnit
  cases found : separated.bank.pair (cycle.source (entry polygon first).1.1).position
      (cycle.source (entry polygon last).1.1).position with
  | some certificate =>
      exact far_lower overlaps separated polygon sheet first last ⟨certificate, found⟩ firstUnit lastUnit
  | none =>
      rcases separated.bank.pair_none_classification _ _ found with samePosition | forward | backward
      · by_cases sameRow : (entry polygon first).1.1 = (entry polygon last).1.1
        · obtain ⟨firstPosition, firstSelected⟩ := polygon.joinedReadings_position (entry_mem polygon first)
          obtain ⟨lastPosition, lastSelected⟩ := polygon.joinedReadings_position (entry_mem polygon last)
          rcases Nat.lt_trichotomy firstPosition.val lastPosition.val with before | identical | after
          · exact ordered_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
              first last nonneighbors.2.1 sameRow firstPosition lastPosition
              firstSelected lastSelected before firstUnit lastUnit
          · have labels : (entry polygon first).1 = (entry polygon last).1 := Prod.ext sameRow
              (firstSelected.trans ((congrArg Option.some (Fin.ext identical)).trans lastSelected.symm))
            have actual := polygon.joinedReadings_label_eq (entry_mem polygon first) (entry_mem polygon last) labels
            exact False.elim (nonneighbors.1 (polygon.joined_source_injective (separated.embedded polygon) first last
              (congrArg (fun reading : Reading separated.path => reading.2.1.1) actual)))
          · exact (ordered_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
              last first nonneighbors.2.2 sameRow.symm lastPosition firstPosition lastSelected firstSelected
              after lastUnit firstUnit).trans_eq (Gaussian.Norm.Bounds.normSq_sub_symm _ _)
        · have differentSheet :
              (cycle.source (entry polygon first).1.1).sheet ≠ (cycle.source (entry polygon last).1.1).sheet := by
            intro sameSheet
            exact sameRow (cycle.source_index_eq samePosition sameSheet)
          exact (clearance_le_sheet overlaps separated sheet).trans
            (SheetClearance.joined_distance_lower cycle overlaps.coordinates sheet overlaps rfl separated.path polygon
              (entry_mem polygon first) (entry_mem polygon last) samePosition differentSheet firstUnit lastUnit)
      · exact vertex_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
          first last nonneighbors.2.1 forward firstUnit lastUnit
      · exact (vertex_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid
          last first nonneighbors.2.2 backward lastUnit firstUnit).trans_eq
            (Gaussian.Norm.Bounds.normSq_sub_symm _ _)

/-- Construct the original nonneighbor-clearance subtype at the computed uniform coefficient times the squared step.

The original separation, sheet summary and common row coefficient are
retained values. The paid linear depth allowance supplies all local gaps;
fixed affine and sheet gaps cover the other original rows. No segment
minimum, polygon search, path or coordinate bank is produced again.
-/
def globalClearance (overlaps : BranchOverlaps cycle start capSquare) (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz) : polygon.NonneighborClearance :=
  ⟨clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth,
    Arithmetic.mul_pos_direct (clearanceCoefficient_positive overlaps separated sheet)
      (quarterRadius_pos (by decide) _),
    pairs_lower overlaps separated polygon sheet coefficient coefficientPositive bounded paid⟩

/-- The retained clearance is exactly the computed coefficient times the original path's squared dyadic step. -/
theorem globalClearance_val (overlaps : BranchOverlaps cycle start capSquare)
    (separated : Separation overlaps requested)
    (polygon : Polygon separated.path) (sheet : SheetClearance cycle overlaps.coordinates)
    (coefficient : Fraction.Rational) (coefficientPositive : 0 < coefficient)
    (bounded : ∀ index, separated.directions.coefficient index ≤ coefficient)
    (paid : 64 * coefficient * quarterRadius 1 separated.path.sampling.depth ≤
      (overlaps.cap.neighborhoods.separation higher).margin * separated.directions.stepBound /
        separated.path.sampling.lipschitz) :
    (globalClearance overlaps separated polygon sheet coefficient coefficientPositive bounded paid).val =
      clearanceCoefficient overlaps separated sheet * quarterRadius 1 separated.path.sampling.depth := by
  rfl

end ParameterPath.Separation

end

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
