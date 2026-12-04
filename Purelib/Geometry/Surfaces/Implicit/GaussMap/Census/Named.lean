module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Contraction.Residual
public import Purelib.Geometry.Space.Box.Partition.Interior
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.List.Minimum

/-! # Whole-partition signed census of finite original normal-preimage names -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat.List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Data.Vector (DependentVector)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem (evaluate)
open PolynomialSystem.Contraction (Attempt Certificate)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

/-- The two ways to resolve an original leaf in the strict-interior census. -/
public abbrev NamedLeaf (system : NormalEquations equation ray) (box : Box) :=
  Exclusion system box ⊕ NamedPreimage system box

/-- A submitted name did not pass one of the original checked contraction conditions. -/
@[expose] public def NameFailed {attempt : Attempt system.rows box} : NamedCheck attempt → Prop
  | .admitted _ _ => False
  | .contraction _ _ => True
  | .boundary _ _ _ => True
  | .pivot _ _ _ => True
  | .determinant _ _ _ _ _ => True

set_option genInjectivity false in
/-- The inspection of one actual leaf keeps original excluded ranges, a checked name, or the failed attempt. -/
public inductive NamedInspection (system : NormalEquations equation ray) (box : Box) where
  /-- The original range or the original contraction fully resolves the leaf. -/
  | resolved (leaf : NamedLeaf system box)
  /-- The original intervals each allow zero and no correction was submitted. -/
  | noProposal (ranges : Possible system box)
  /-- The original intervals allow zero and the supplied correction retained an obstruction. -/
  | unconfirmed (ranges : Possible system box) (attempt : Attempt system.rows box)
      (result : NamedCheck (system := system) attempt) (failed : NameFailed result)

namespace NamedInspection

/-- Scan the original ranges first, using the submitted correction only when all three allow zero. -/
public def inspect (system : NormalEquations equation ray) (box : Box)
    (propose : Unit → Option (Attempt system.rows box)) : NamedInspection system box :=
  match system.checkExclusion box with
  | .excluded saved => .resolved (.inl saved)
  | .possible ranges =>
    match propose () with
    | .none => .noProposal ranges
    | .some attempt =>
      match NamedCheck.check (system := system) attempt with
      | .admitted saved _ => .resolved (.inr saved)
      | .contraction result failed => .unconfirmed ranges attempt (.contraction result failed) True.intro
      | .boundary certificate axis possible => .unconfirmed ranges attempt (.boundary certificate axis possible)
          True.intro
      | .pivot certificate range possible => .unconfirmed ranges attempt (.pivot certificate range possible) True.intro
      | .determinant certificate pivot side secants possible =>
        .unconfirmed ranges attempt (.determinant certificate pivot side secants possible) True.intro

/-- Test completeness of this already retained original leaf. -/
@[expose] public def Resolved (leaf : NamedInspection system box) : Prop :=
  match leaf with
  | .resolved _ => True
  | .noProposal _ => False
  | .unconfirmed _ _ _ _ => False

/-- Decide completeness from the retained leaf outcome. -/
public instance (leaf : NamedInspection system box) : Decidable leaf.Resolved := by
  cases leaf
  · exact isTrue True.intro
  · exact isFalse id
  · exact isFalse id

/-- Read the resolved original result once its completeness was checked. -/
public def result (leaf : NamedInspection system box) (complete : leaf.Resolved) : NamedLeaf system box :=
  match leaf, complete with
  | .resolved result, _ => result
  | .noProposal _, impossible => False.elim impossible
  | .unconfirmed _ _ _ _, impossible => False.elim impossible

end NamedInspection

/-- The retained scan in exactly the original partition's finite leaf order. -/
public abbrev NamedScan (system : NormalEquations equation ray) (partition : box.Partition) :=
  DependentVector fun index : Fin partition.leaves.length => NamedInspection system (partition.leaves.get index)

namespace NamedScan

variable {partition : box.Partition}

/-- Check every original leaf at its original index against its own submitted correction. -/
public def inspect (system : NormalEquations equation ray) (partition : box.Partition)
    (proposals : ∀ index : Fin partition.leaves.length, Option (Attempt system.rows (partition.leaves.get index))) :
    NamedScan system partition :=
  DependentVector.ofFn fun index => .inspect system (partition.leaves.get index) (fun () => proposals index)

/-- Check all retained original leaves or return the first unresolved original index. -/
public def verify (scan : NamedScan system partition) : FiniteCheck (fun index => (scan.get index).Resolved) :=
  FiniteCheck.check fun index => (scan.get index).Resolved

end NamedScan

set_option genInjectivity false in
/-- A complete finite census of the original level's signed normal preimages in the original partition. -/
public structure Named (system : NormalEquations equation ray) (partition : box.Partition) where
  /-- The actual retained original leaf scan, in its original bounded order. -/
  scan : NamedScan system partition
  /-- All actual leaves were either excluded or named by an interior contraction. -/
  resolved : ∀ index, (scan.get index).Resolved

namespace Named

variable {partition : box.Partition}

/-- Read the exact resolved result at one original partition index. -/
public def leaf (census : Named system partition) (index : Fin partition.leaves.length) :
    NamedLeaf system (partition.leaves.get index) :=
  (census.scan.get index).result (census.resolved index)

/-- Construct the complete census of one resolved original leaf. -/
public def singleton (result : NamedLeaf system box) : Named system (.leaf box) := by
  let scan : NamedScan system (.leaf box) := .cons (.resolved result) .nil
  refine ⟨scan, ?_⟩
  intro index
  exact Fin.cases True.intro (fun impossible => Fin.elim0 impossible) index

/-- The single original census index reads back exactly the supplied resolved leaf. -/
public theorem singleton_leaf (result : NamedLeaf system box) :
    (singleton result).leaf ⟨0, Nat.zero_lt_succ _⟩ = result := (rfl)

/-- A single box's original positive residual guard for a checked census. -/
private def leafCutoff {cell : Box} : NamedLeaf system cell → Rational
  | .inl exclusion => exclusion.margin
  | .inr name => name.residualCutoff

/-- Each original resolved box supplies a strictly positive residual guard. -/
private theorem leafCutoff_pos {cell : Box} (leaf : NamedLeaf system cell) : 0 < leafCutoff leaf := by
  cases leaf with
  | inl exclusion => exact exclusion.margin_pos
  | inr name => exact name.residualCutoff_pos

/-- Below the minimum original guard, residual readings cannot be excluded or lie on unresolved boundaries. -/
public def cutoff (census : Named system partition) : Rational :=
  positiveMinimum (List.ofFn fun index => leafCutoff (census.leaf index))

/-- The finite original leaf family gives a strictly positive common guard. -/
public theorem cutoff_pos (census : Named system partition) : 0 < census.cutoff := by
  apply positiveMinimum_pos
  intro value member
  obtain ⟨index, rfl⟩ := mem_ofFn.mp member
  exact leafCutoff_pos (census.leaf index)

/-- The common guard is at most the selected original leaf's retained guard. -/
private theorem cutoff_le (census : Named system partition) (index : Fin partition.leaves.length) :
    census.cutoff ≤ leafCutoff (census.leaf index) :=
  positiveMinimum_le_of_mem (mem_ofFn.mpr ⟨index, rfl⟩)

set_option genInjectivity false in
/-- An actual sufficiently accurate point is assigned to its unique named original leaf. -/
public structure Assignment (census : Named system partition) (point : Vector3 Rational) where
  /-- The exact original bounded leaf found by point lookup. -/
  index : Fin partition.leaves.length
  /-- The same validated original signed cell name. -/
  name : NamedPreimage system (partition.leaves.get index)
  /-- The original census reads this exact name at the retained leaf. -/
  name_eq : census.leaf index = .inr name
  /-- The original point lies strictly inside this leaf, away from all shared cuts. -/
  strict : (partition.leaves.get index).StrictContains (spatialCoordinate point)

/-- Every sufficiently fine original residual reading locates to an original named leaf.

The original closed-box lookup supplies the actual leaf and tie-break.
An exclusion is impossible below its positive interval margin. In a
named leaf the original inward correction rules out shared-boundary hits.
-/
public def assign (census : Named system partition) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point)) {budget : Rational}
    (nonnegative : 0 ≤ budget) (small : budget < census.cutoff) (residual : system.ResidualWithin point budget) :
    Assignment census point := by
  let found := partition.locate (spatialCoordinate point) inside
  have guard := small.trans_le (census.cutoff_le found.val)
  cases read : census.leaf found.val with
  | inl excluded =>
    rw [read] at guard
    exact False.elim (by
      obtain ⟨axis, far⟩ := excluded.margin_le_residual found.property
      exact not_lt_of_ge (far.trans (residual axis)) guard)
  | inr name =>
    rw [read] at guard
    exact ⟨found.val, name, read, name.strict_of_residual found.property nonnegative guard.le residual⟩

/-- Every exact original common zero has an assigned original named leaf. -/
public def assignZero (census : Named system partition) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point)) (zero : evaluate system.rows point = Vector3.zero) :
    Assignment census point :=
  census.assign point inside le_rfl census.cutoff_pos (NormalEquations.residualWithin_of_zero zero)

/-- The name's original leaf is the only closed leaf that can contain the actual assigned point. -/
public theorem Assignment.unique {census : Named system partition} {point : Vector3 Rational}
    (assignment : Assignment census point) {other : Fin partition.leaves.length}
    (inside : (partition.leaves.get other).Contains (spatialCoordinate point)) : assignment.index = other :=
  partition.index_eq_of_strict_and_closed assignment.strict inside

/-- The retained name index is the original closed-box point lookup's index. -/
public theorem assign_index_eq_locate (census : Named system partition) (point : Vector3 Rational)
    (inside : box.Contains (spatialCoordinate point)) {budget : Rational}
    (nonnegative : 0 ≤ budget) (small : budget < census.cutoff) (residual : system.ResidualWithin point budget) :
    (census.assign point inside nonnegative small residual).index =
      (partition.locate (spatialCoordinate point) inside).val :=
  (census.assign point inside nonnegative small residual).unique (partition.locate _ inside).property

/-- The actual named point can be read at any request and compared with the original assigned observation. -/
public theorem Assignment.abs_sub_read_le {census : Named system partition} {point : Vector3 Rational}
    (assignment : Assignment census point) {budget request : Rational} (nonnegative : 0 ≤ budget)
    (positive : 0 < request) (residual : system.ResidualWithin point budget) (axis : Fin 3) :
    Fraction.abs (spatialCoordinate (assignment.name.read request).val axis - spatialCoordinate point axis) ≤
      Certificate.correctionMagnitude assignment.name.attempt * (request + budget) /
        (1 - assignment.name.attempt.rate) :=
  assignment.name.certificate.abs_sub_le_of_residuals assignment.strict.contains
    (assignment.name.read request).property (Arithmetic.add_le_add_direct positive.le nonnegative)
    (NormalEquations.abs_sub_residual_le residual (assignment.name.read_residual positive)) axis

/-- The signed contribution of the actual original leaf on the chosen oriented ray. -/
public def contribution (census : Named system partition) (index : Fin partition.leaves.length)
    (positive : Bool) : Int :=
  match census.leaf index with
  | .inl _ => 0
  | .inr name => name.contribution positive

/-- Read the same contribution from the actual retained leaf result. -/
public theorem contribution_eq_match (census : Named system partition) (index : Fin partition.leaves.length)
    (positive : Bool) : census.contribution index positive = match census.leaf index with
      | .inl _ => 0
      | .inr name => name.contribution positive := (rfl)

/-- The exact sum of all named original leaf contributions on one oriented ray. -/
public def signedCount (census : Named system partition) (positive : Bool) : Int :=
  sumFin fun index => census.contribution index positive

/-- The signed count folds the actual contributions in original leaf order. -/
public theorem signedCount_eq_sum (census : Named system partition) (positive : Bool) :
    census.signedCount positive = sumFin (fun index => census.contribution index positive) := (rfl)

end Named

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census
