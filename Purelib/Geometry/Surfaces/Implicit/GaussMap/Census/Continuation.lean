module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Continuation
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.SmallWidth
import Purelib.Tactic.Ring

/-! # A uniform projective target neighbourhood of a complete original signed census -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Rational.Box.Square.Centered (centeredSquare_proper centeredSquare_contains_center)
open Purelib.Geometry.Rational.Box.Square.Centered.Affine (centeredSquare)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate jacobian)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray} {partition : box.Partition}

/-- Precisely the original named leaves retain local inverse sheets. -/
@[expose] public def LeafContinuation {cell : Box} : NamedLeaf system cell → Type
  | .inl _ => Unit
  | .inr name => name.Continuation

namespace LeafContinuation

/-- Build from the exact original resolved outcome at one leaf. -/
public def prepare {cell : Box} : (leaf : NamedLeaf system cell) → LeafContinuation leaf
  | .inl _ => ()
  | .inr name => NamedPreimage.Continuation.prepare name

/-- A named leaf reaches this radius, with the neutral unit bound on excluded entries. -/
public def radius {cell : Box} : (leaf : NamedLeaf system cell) → LeafContinuation leaf → Rational
  | .inl _, _ => 1
  | .inr _, saved => NamedPreimage.Continuation.radius saved

/-- The named and excluded entries both supply positive radius bounds. -/
public theorem radius_pos {cell : Box} (leaf : NamedLeaf system cell) (saved : LeafContinuation leaf) :
    0 < radius leaf saved := by
  cases leaf with
  | inl _ => exact (by decide : (0 : Rational) < 1)
  | inr _ => exact NamedPreimage.Continuation.radius_pos saved

end LeafContinuation

set_option genInjectivity false in
/-- The original complete census continues over a positive rational projective square.

Each continued sheet is indexed by its actual original named leaf. The one
original pivot interval controls how much an arbitrary target observation's
residual can move before the original census lookup is applied.
-/
public structure Continuation (census : Named system partition) where
  /-- The original third partial interval on the original entire source box. -/
  pivot : ValueRange system.pivot box
  /-- Local inverse sheets in the original census order. -/
  leaves : DependentVector fun index : Fin partition.leaves.length => LeafContinuation (census.leaf index)
  /-- The common rational target half-width. -/
  radius : Rational
  /-- The whole census continues over a nondegenerate target square. -/
  radius_pos : 0 < radius
  /-- The actual perturbation leaves a positive remainder of the original residual guard. -/
  driftPaid : pivot.range.magnitude * radius < census.cutoff
  /-- The same target square fits every retained original inverse sheet. -/
  leavesPaid : ∀ index, radius ≤ LeafContinuation.radius (census.leaf index) (leaves.get index)

namespace Continuation

variable {census : Named system partition}

/-- Compute the common target width from the named sheets and the original exclusion and boundary margins. -/
public def prepare (census : Named system partition) : Continuation census := by
  let pivot := ValueRange.ofEquation system.pivot box
  let leaves := DependentVector.ofFn fun index => LeafContinuation.prepare (census.leaf index)
  let widths := List.ofFn fun index => LeafContinuation.radius (census.leaf index) (leaves.get index)
  let guard := SmallWidth.shrinkingWidth pivot.range.magnitude census.cutoff
  let radius := min guard (positiveMinimum widths)
  have guardPos := SmallWidth.shrinkingWidth_pos pivot.range.magnitude_nonneg census.cutoff_pos
  have widthsPos : 0 < positiveMinimum widths := by
    apply positiveMinimum_pos
    intro value member
    obtain ⟨index, rfl⟩ := mem_ofFn.mp member
    exact LeafContinuation.radius_pos (census.leaf index) (leaves.get index)
  refine ⟨pivot, leaves, radius, Basic.lt_min guardPos widthsPos, ?_, ?_⟩
  · exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_left _ _)
      pivot.range.magnitude_nonneg).trans_lt
      (SmallWidth.coefficient_mul_shrinkingWidth_lt pivot.range.magnitude_nonneg census.cutoff_pos)
  · intro index
    exact (Basic.min_le_right _ _).trans (positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨index, rfl⟩))

/-- The common original projective target square. -/
public def target (continued : Continuation census) : RayBox :=
  centeredSquare ⟨ray.x, ray.y⟩ continued.radius continued.radius_pos.le

/-- Both target intervals have positive length. -/
public theorem target_proper (continued : Continuation census) : continued.target.Proper :=
  centeredSquare_proper _ continued.radius_pos

/-- The original ray belongs to the common target square. -/
public theorem center_inside (continued : Continuation census) : continued.target.Contains ⟨ray.x, ray.y⟩ :=
  centeredSquare_contains_center _ _ continued.radius_pos.le

/-- Read the same retained local sheet at an actual original named index. -/
public def sheet (continued : Continuation census) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name) :
    name.Continuation :=
  cast (congrArg LeafContinuation same) (continued.leaves.get index)

/-- The target radius is at most the actual local sheet radius at the given original index. -/
public theorem radius_le_sheet (continued : Continuation census) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name) :
    continued.radius ≤ (continued.sheet same).radius := by
  have paid := continued.leavesPaid index
  let read := continued.leaves.get index
  change continued.radius ≤ LeafContinuation.radius (census.leaf index) read at paid
  have bound {leaf : NamedLeaf system (partition.leaves.get index)} (data : LeafContinuation leaf)
      (heq : leaf = .inr name) :
      LeafContinuation.radius leaf data = (NamedPreimage.Continuation.radius
        (saved := name) (cast (congrArg LeafContinuation heq) data)) := by
    subst leaf
    rfl
  exact paid.trans_eq (bound read same)

private theorem offsets_le (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) :
    Fraction.abs (next.x - ray.x) ≤ continued.radius ∧ Fraction.abs (next.y - ray.y) ≤ continued.radius :=
  ⟨NamedPreimage.Continuation.offset_le member.1 member.2.1,
    NamedPreimage.Continuation.offset_le member.2.2.1 member.2.2.2⟩

/-- Every target ray belongs to each actual retained original inverse sheet. -/
public theorem sheet_contains (continued : Continuation census) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    {next : Point Rational} (member : continued.target.Contains ⟨next.x, next.y⟩) :
    (continued.sheet same).target.Contains ⟨next.x, next.y⟩ := by
  have offsets := continued.offsets_le member
  have bound := continued.radius_le_sheet same
  exact (continued.sheet same).member_of_offsets (offsets.1.trans bound) (offsets.2.trans bound)

/-- The remaining residual guard after paying the whole target's exact pivot displacement. -/
public def cutoff (continued : Continuation census) : Rational :=
  census.cutoff - continued.pivot.range.magnitude * continued.radius

/-- The uniform target residual guard is strictly positive. -/
public theorem cutoff_pos (continued : Continuation census) : 0 < continued.cutoff :=
  Arithmetic.sub_pos_direct continued.driftPaid

/-- Any sufficiently accurate original target observation receives its actual original name.

The two ray changes multiply the same original pivot. Their uniform bound
moves the observation into the original census's checked residual guard.
The original strict assignment and cut-face policy are used unchanged.
-/
public def assign (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point)) {budget : Rational}
    (nonnegative : 0 ≤ budget) (small : budget < continued.cutoff)
    (residual : (NormalEquations.build equation next).ResidualWithin point budget) :
    Assignment census point := by
  let drift := continued.pivot.range.magnitude * continued.radius
  have driftNonneg := Arithmetic.mul_nonneg_direct continued.pivot.range.magnitude_nonneg continued.radius_pos.le
  have full : budget + drift < census.cutoff :=
    (Arithmetic.add_lt_add_right_direct small drift).trans_eq (by unfold cutoff; ring1)
  have offsets := continued.offsets_le member
  exact census.assign point inside
    ((show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct nonnegative driftNonneg)) full
    (system.residualWithin_of_rayChange _ (continued.pivot.range.abs_le_magnitude (continued.pivot.contains inside))
      continued.pivot.range.magnitude_nonneg continued.radius_pos.le offsets.1 offsets.2 residual)

/-- An exact root in the original source box receives the same unique original named index. -/
public def assignZero (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point))
    (zero : evaluate (NormalEquations.build equation next).rows point = Vector3.zero) :
    Assignment census point :=
  continued.assign member point inside le_rfl continued.cutoff_pos (NormalEquations.residualWithin_of_zero zero)

/-- Read the continued name at an exact original leaf and positive target request. -/
public def read (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    (request : Rational) :
    {point : Vector3 Rational // (partition.leaves.get index).Contains (spatialCoordinate point)} :=
  (continued.sheet same).read (continued.sheet_contains same member) request

/-- The indexed original census reader uses the same exact local sheet reading. -/
public theorem read_eq_sheet (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    (request : Rational) :
    continued.read member same request = (continued.sheet same).read (continued.sheet_contains same member) request :=
  (rfl)

/-- The retained point is an actual positive-depth correction on this original named sheet. -/
public abbrev IsPositiveIterate (continued : Continuation census) {next : Point Rational}
    {index : Fin partition.leaves.length} {name : NamedPreimage system (partition.leaves.get index)}
    (same : census.leaf index = .inr name) (member : continued.target.Contains ⟨next.x, next.y⟩)
    (point : {value : Vector3 Rational // (partition.leaves.get index).Contains (spatialCoordinate value)}) : Prop :=
  let sheet := continued.sheet same
  let map := sheet.certify (continued.sheet_contains same member)
  ∃ depth, point = map.iterate name.attempt.seed (depth + 1)

/-- The prescribed sufficient-depth reading is an actual positive-depth correction. -/
public theorem read_isPositiveIterate (continued : Continuation census) {next : Point Rational}
    {index : Fin partition.leaves.length} {name : NamedPreimage system (partition.leaves.get index)}
    (same : census.leaf index = .inr name) (member : continued.target.Contains ⟨next.x, next.y⟩)
    (request : Rational) : continued.IsPositiveIterate same member (continued.read member same request) := by
  let sheet := continued.sheet same
  let admitted := continued.sheet_contains same member
  let map := sheet.certify admitted
  let depth := map.requestDepth request
  refine ⟨depth, (continued.read_eq_sheet member same request).trans ?_⟩
  apply Subtype.ext
  exact (sheet.read_step admitted request).trans (map.iterate_next name.attempt.seed depth).symm

/-- Every continued reading stays strictly inside its original leaf and off all original shared boundaries. -/
public theorem read_strictInside (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    (request : Rational) :
    (partition.leaves.get index).StrictContains (spatialCoordinate (continued.read member same request).val) :=
  (continued.sheet same).read_strictInside (continued.sheet_contains same member) request

/-- Each continued name pays all three polynomial residuals on the single original query system. -/
public theorem read_residual (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    {request : Rational} (positive : 0 < request) :
    (NormalEquations.build equation next).ResidualWithin (continued.read member same request).val request := by
  let sheet := continued.sheet same
  have original := sheet.read_residual (continued.sheet_contains same member) positive
  have rows := (sheet.equations next).rows_eq (NormalEquations.build equation next)
  intro axis
  rw [← rows]
  exact original axis

/-- Sufficiently accurate target observations cannot lie in any original excluded leaf. -/
public theorem excluded_of_residual (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {excluded : Exclusion system (partition.leaves.get index)} (same : census.leaf index = .inl excluded)
    {point : Vector3 Rational} (inside : (partition.leaves.get index).Contains (spatialCoordinate point))
    {budget : Rational} (nonnegative : 0 ≤ budget) (small : budget < continued.cutoff) :
    ¬ (NormalEquations.build equation next).ResidualWithin point budget := by
  intro residual
  have source := (partition.leaf_refines (List.get_mem partition.leaves index)).contains inside
  let assignment := continued.assign member point source nonnegative small residual
  have located := assignment.unique inside
  subst index
  rw [assignment.name_eq] at same
  nomatch same

/-- The original assignment of a paid continued reading recovers its exact original leaf index. -/
public theorem assign_read_index (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    {request : Rational} (positive : 0 < request) (small : request < continued.cutoff) :
    let point := continued.read member same request
    let inside := (partition.leaf_refines (List.get_mem partition.leaves index)).contains point.property
    (continued.assign member point.val inside positive.le small (continued.read_residual member same positive)).index =
      index := by
  intro point inside
  exact (continued.assign member point.val inside positive.le small
    (continued.read_residual member same positive)).unique point.property

/-- Two exact target roots in one original named leaf are the same original point. -/
public theorem unique_zero_in_leaf (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    {first last : Vector3 Rational}
    (firstIn : (partition.leaves.get index).Contains (spatialCoordinate first))
    (lastIn : (partition.leaves.get index).Contains (spatialCoordinate last))
    (firstZero : evaluate (NormalEquations.build equation next).rows first = Vector3.zero)
    (lastZero : evaluate (NormalEquations.build equation next).rows last = Vector3.zero) :
    first = last := by
  let sheet := continued.sheet same
  have rows := (sheet.equations next).rows_eq (NormalEquations.build equation next)
  apply (sheet.certify (continued.sheet_contains same member)).unique firstIn lastIn
  · rw [rows]
    exact firstZero
  · rw [rows]
    exact lastZero

/-- The actual target pivot and signed Jacobian at every named original point have the retained signs. -/
public theorem sheet_signs (continued : Continuation census) {next : Point Rational}
    (queried : NormalEquations equation next) (member : continued.target.Contains ⟨next.x, next.y⟩)
    {index : Fin partition.leaves.length}
    {name : NamedPreimage system (partition.leaves.get index)} (same : census.leaf index = .inr name)
    {point : Vector3 Rational} (inside : (partition.leaves.get index).Contains (spatialCoordinate point)) :
    let pivot := queried.pivot.eval (spatialCoordinate point)
    (name.positiveRay = decide (0 < pivot)) ∧
      (name.orientationPositive = decide (0 < pivot * (jacobian queried.rows point).determinant)) := by
  let sheet := continued.sheet same
  let localMember := continued.sheet_contains same member
  have pivot := (sheet.equations next).pivot_eq.trans queried.pivot_eq.symm
  have rows := (sheet.equations next).rows_eq queried
  have first := sheet.positiveRay_eq next inside
  have second := sheet.orientationPositive_eq localMember inside
  rw [pivot] at first second
  rw [rows] at second
  exact ⟨first, second⟩

/-- Evaluate one original leaf's actual signed target contribution. -/
public def observedContribution (continued : Continuation census) {next : Point Rational}
    (queried : NormalEquations equation next) (member : continued.target.Contains ⟨next.x, next.y⟩)
    (request : Rational) (positive : Bool) (index : Fin partition.leaves.length) : Int :=
  match same : census.leaf index with
  | .inl _ => 0
  | .inr _ =>
    let point := (continued.read member same request).val
    let pivot := queried.pivot.eval (spatialCoordinate point)
    if decide (0 < pivot) = positive then
      if decide (0 < pivot * (jacobian queried.rows point).determinant) then 1 else -1
    else 0

/-- Exact signed readback at a target query equals the original indexed contribution. -/
public theorem observedContribution_eq (continued : Continuation census) {next : Point Rational}
    (queried : NormalEquations equation next) (member : continued.target.Contains ⟨next.x, next.y⟩)
    (request : Rational) (positive : Bool) (index : Fin partition.leaves.length) :
    continued.observedContribution queried member request positive index = census.contribution index positive := by
  unfold observedContribution
  rw [census.contribution_eq_match]
  split
  · rename_i excluded same
    rw [same]
  · rename_i name same
    have original := congrArg (fun leaf : NamedLeaf system (partition.leaves.get index) =>
      match leaf with | .inl _ => 0 | .inr given => given.contribution positive) same
    refine Eq.trans ?_ original.symm
    let read := continued.read member same request
    have signs := continued.sheet_signs queried member same read.property
    change _ = name.contribution positive
    rw [name.contribution_eq_signs, show name.positiveRay = _ from signs.1,
      show name.orientationPositive = _ from signs.2]

/-- Fold all actual target contributions in the exact original leaf order. -/
public def observedCount (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) (request : Rational) (positive : Bool) : Int :=
  let queried := NormalEquations.build equation next
  sumFin (continued.observedContribution queried member request positive)

/-- The complete actual signed inverse count is constant on the retained projective target square. -/
public theorem observedCount_eq (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) (request : Rational) (positive : Bool) :
    continued.observedCount member request positive = census.signedCount positive := by
  rw [census.signedCount_eq_sum]
  exact sumFin_congr (continued.observedContribution_eq (NormalEquations.build equation next) member request positive)

end Continuation

namespace Assignment

variable {census : Named system partition}

/-- Every assigned target observation is close to the unique continued reading in its actual original leaf. -/
public theorem abs_sub_continued_read_le (continued : Continuation census) {next : Point Rational}
    (member : continued.target.Contains ⟨next.x, next.y⟩) {point : Vector3 Rational}
    (assignment : Assignment census point) {budget request : Rational}
    (nonnegative : 0 ≤ budget) (positive : 0 < request)
    (residual : (NormalEquations.build equation next).ResidualWithin point budget) (axis : Fin 3) :
    let sheet := continued.sheet assignment.name_eq
    let localMember := continued.sheet_contains assignment.name_eq member
    Fraction.abs (spatialCoordinate (continued.read member assignment.name_eq request).val axis -
      spatialCoordinate point axis) ≤
        (sheet.certify localMember).correctionMagnitude * (request + budget) /
          (1 - (sheet.certify localMember).rate) := by
  intro sheet localMember
  let seen := continued.read member assignment.name_eq request
  have distance := NormalEquations.abs_sub_residual_le residual
    (continued.read_residual member assignment.name_eq positive)
  have same := (sheet.equations next).rows_eq (NormalEquations.build equation next)
  apply (sheet.certify localMember).abs_sub_le_of_residuals assignment.strict.contains seen.property
    (Arithmetic.add_le_add_direct positive.le nonnegative) _ axis
  intro coordinate
  rw [same]
  exact distance coordinate

end Assignment

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
