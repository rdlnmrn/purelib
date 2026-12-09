module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Continuation
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Refinement
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Partition
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin.Bijection.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-! Finite comparison of oriented Gauss-map censuses at common chart readings. -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Algebra.FiniteSum.Fin (sumFin_bijection sumFin_congr)
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box : Box} {partition : box.Partition}

set_option genInjectivity false in
/-- An oriented normal chart with its actual census on the reindexed physical partition. -/
public structure Chart (equation : Sparse Rational 3) (partition : box.Partition) where
  /-- The pivot in physical coordinates. -/
  axis : Fin 3
  /-- The center in the corresponding projective coordinates. -/
  ray : Point Rational
  /-- The selected sign of the chart pivot. -/
  positive : Bool
  /-- The complete signed census of the original leaves in this chart. -/
  census : Named (NormalEquations.buildOn axis equation ray) (chartPartition axis partition).partition
  /-- The common regular target neighbourhood computed from this census. -/
  continued : Continuation census

constructive_injectivity Chart

namespace Chart

/-- Retain a chart's original census and compute its exact target neighbourhood once. -/
@[expose] public def prepare (axis : Fin 3) (ray : Point Rational) (positive : Bool)
    (census : Named (NormalEquations.buildOn axis equation ray) (chartPartition axis partition).partition) :
    Chart equation partition :=
  ⟨axis, ray, positive, census, Continuation.prepare census⟩

/-- The same census on the opposite oriented ray. -/
@[expose] public def antipode (chart : Chart equation partition) : Chart equation partition :=
  { chart with positive := !chart.positive }

/-- Normalize the physical direction by the selected chart pivot. -/
@[expose] public def project (axis : Fin 3) (direction : Vector3 Rational) : Point Rational :=
  let charted := chartPoint axis direction
  ⟨charted.t / charted.s, charted.r / charted.s⟩

/-- Count the signs on the chosen oriented ray. -/
@[expose] public def degree (chart : Chart equation partition) : Int :=
  chart.census.signedCount chart.positive

/-- Read the same physical source leaf in this chart. -/
@[expose] public def contribution (chart : Chart equation partition) (index : Fin partition.leaves.length) : Int :=
  chart.census.contribution ((chartPartition chart.axis partition).leaf index) chart.positive

private theorem degree_eq_sum (chart : Chart equation partition) :
    chart.degree = Purelib.Algebra.FiniteSum.Fin.sumFin chart.contribution := by
  let reindexed := chartPartition chart.axis partition
  let order : Bijection partition.leaves.length reindexed.partition.leaves.length :=
    ⟨reindexed.leaf, reindexed.originalLeaf, reindexed.originalLeaf_leaf, reindexed.leaf_originalLeaf⟩
  exact (chart.census.signedCount_eq_sum chart.positive).trans
    (sumFin_bijection order (fun index => chart.census.contribution index chart.positive)).symm

set_option genInjectivity false in
/-- A physical oriented direction admitted by both regular chart neighbourhoods. -/
public structure Overlap (first last : Chart equation partition) where
  /-- The actual common direction in physical coordinates. -/
  direction : Vector3 Rational
  /-- The first chart can normalize this direction. -/
  firstPivot : (chartPoint first.axis direction).s ≠ 0
  /-- The last chart can normalize this direction. -/
  lastPivot : (chartPoint last.axis direction).s ≠ 0
  /-- The first pivot sign refers to the displayed physical orientation. -/
  firstSign : decide (0 < (chartPoint first.axis direction).s) = first.positive
  /-- The last pivot sign refers to the displayed physical orientation. -/
  lastSign : decide (0 < (chartPoint last.axis direction).s) = last.positive
  /-- The first chart's actual normalized direction is admitted. -/
  firstMember : first.continued.target.Contains
    ⟨(project first.axis direction).x, (project first.axis direction).y⟩
  /-- The last chart's actual normalized direction is admitted. -/
  lastMember : last.continued.target.Contains
    ⟨(project last.axis direction).x, (project last.axis direction).y⟩

constructive_injectivity Overlap

variable {first last : Chart equation partition}

/-- Test the selected orientation at the shared physical sample. -/
public def orientedSign (chart : Chart equation partition) (direction point : Vector3 Rational) : Bool :=
  let system := NormalEquations.buildOn chart.axis equation (project chart.axis direction)
  decide (0 < system.pivot.eval (spatialCoordinate (chartPoint chart.axis point))) == chart.positive

/-- Read the signed cleared Jacobian at the same physical sample in this chart. -/
public def localSign (chart : Chart equation partition) (direction point : Vector3 Rational) : Bool :=
  let system := NormalEquations.buildOn chart.axis equation (project chart.axis direction)
  let read := chartPoint chart.axis point
  decide (0 < system.pivot.eval (spatialCoordinate read) *
    (PolynomialSystem.jacobian system.rows read).determinant)

private def signContribution (selected sign : Bool) : Int :=
  if selected then if sign then 1 else -1 else 0

private theorem signContribution_eq (side sign positive : Bool) :
    (if side = positive then if sign = true then (1 : Int) else -1 else 0) =
      signContribution (side == positive) sign := by
  cases side <;> cases sign <;> cases positive <;> rfl

private theorem contribution_of_observation (chart : Chart equation partition) (direction : Vector3 Rational)
    (member : chart.continued.target.Contains ⟨(project chart.axis direction).x, (project chart.axis direction).y⟩)
    {index : Fin partition.leaves.length}
    {name : NamedPreimage (NormalEquations.buildOn chart.axis equation chart.ray)
      ((chartPartition chart.axis partition).partition.leaves.get ((chartPartition chart.axis partition).leaf index))}
    (named : chart.census.leaf ((chartPartition chart.axis partition).leaf index) = .inr name)
    {point : Vector3 Rational} (inside : (partition.leaves.get index).Contains (spatialCoordinate point)) :
    chart.contribution index =
      signContribution (orientedSign chart direction point) (localSign chart direction point) := by
  have chartInside := (chartPartition_leaf_contains chart.axis partition index point).mpr inside
  have signs := chart.continued.sheet_signs (NormalEquations.buildOn chart.axis equation (project chart.axis direction))
    member named chartInside
  unfold contribution
  rw [chart.census.contribution_eq_match, named]
  change name.contribution chart.positive = _
  rw [name.contribution_eq_signs]
  rw [show name.positiveRay = _ from signs.1, show name.orientationPositive = _ from signs.2]
  exact signContribution_eq _ _ _

set_option genInjectivity false in
/-- The finite comparison at one actual physical partition leaf. -/
public inductive LeafCheck (overlap : Overlap first last) (index : Fin partition.leaves.length) where
  /-- Both original leaf outcomes certify exclusion. -/
  | excluded (equal : first.contribution index = last.contribution index)
  /-- A common physical observation verifies the same oriented signs in both named sheets. -/
  | matched (point : Vector3 Rational) (inside : (partition.leaves.get index).Contains (spatialCoordinate point))
      (equal : first.contribution index = last.contribution index)
  /-- One original leaf is named and the other is excluded. -/
  | differentOutcome (different :
      (first.census.leaf ((chartPartition first.axis partition).leaf index)).isRight ≠
      (last.census.leaf ((chartPartition last.axis partition).leaf index)).isRight)
  /-- The tested observation does not certify agreement of the selected signs. -/
  | differentSigns (point : Vector3 Rational)
      (inside : (partition.leaves.get index).Contains (spatialCoordinate point))
      (failure : ¬ (orientedSign first overlap.direction point = orientedSign last overlap.direction point ∧
        localSign first overlap.direction point = localSign last overlap.direction point))

constructive_injectivity LeafCheck

/-- Compare the two original chart outcomes at one physical leaf and finite reading request. -/
public def Overlap.inspectLeaf (overlap : Overlap first last) (index : Fin partition.leaves.length)
    (request : Rational) : LeafCheck overlap index := by
  let firstIndex := (chartPartition first.axis partition).leaf index
  let lastIndex := (chartPartition last.axis partition).leaf index
  cases firstRead : first.census.leaf firstIndex with
  | inl firstExcluded =>
    cases lastRead : last.census.leaf lastIndex with
    | inl lastExcluded =>
      exact .excluded (by unfold contribution; rw [first.census.contribution_eq_match,
        last.census.contribution_eq_match, firstRead, lastRead])
    | inr lastName =>
      exact .differentOutcome (by rw [firstRead, lastRead]; intro equal; cases equal)
  | inr firstName =>
    cases lastRead : last.census.leaf lastIndex with
    | inl lastExcluded =>
      exact .differentOutcome (by rw [firstRead, lastRead]; intro equal; cases equal)
    | inr lastName =>
      let reading := first.continued.read overlap.firstMember firstRead request
      let point := ambientPoint first.axis reading.val
      have chartBack := chartPoint_ambientPoint first.axis reading.val
      have inside : (partition.leaves.get index).Contains (spatialCoordinate point) :=
        (chartPartition_leaf_contains first.axis partition index point).mp (chartBack.symm ▸ reading.property)
      if signs : orientedSign first overlap.direction point = orientedSign last overlap.direction point ∧
          localSign first overlap.direction point = localSign last overlap.direction point then
        have lhs := contribution_of_observation first overlap.direction overlap.firstMember firstRead inside
        have rhs := contribution_of_observation last overlap.direction overlap.lastMember lastRead inside
        exact .matched point inside (lhs.trans ((congrArg₂ signContribution signs.1 signs.2).trans rhs.symm))
      else
        exact .differentSigns point inside signs

/-- Retain the comparison of each original physical leaf in order. -/
public def Overlap.inspect (overlap : Overlap first last) (request : Rational) :
    DependentVector (LeafCheck overlap) :=
  DependentVector.ofFn fun index => overlap.inspectLeaf index request

/-- Test whether the original leaf comparison resolved. -/
@[expose] public def LeafCheck.resolved {overlap : Overlap first last} {index : Fin partition.leaves.length} :
    LeafCheck overlap index → Bool
  | .excluded _ => true
  | .matched _ _ _ => true
  | .differentOutcome _ => false
  | .differentSigns _ _ _ => false

/-- A resolved leaf has the same contribution in both oriented charts. -/
public theorem LeafCheck.contribution_eq {overlap : Overlap first last} {index : Fin partition.leaves.length}
    (check : LeafCheck overlap index) (resolved : check.resolved = true) :
    first.contribution index = last.contribution index := by
  cases check with
  | excluded equal => exact equal
  | matched _ _ equal => exact equal
  | differentOutcome _ => cases resolved
  | differentSigns _ _ _ => cases resolved

/-- Find the first unresolved original leaf or certify the whole finite comparison. -/
public def Overlap.verify {overlap : Overlap first last} (checks : DependentVector (LeafCheck overlap)) :
    FiniteCheck (fun index => (checks.get index).resolved = true) :=
  FiniteCheck.check fun index => (checks.get index).resolved = true

/-- Resolved observations at every physical leaf identify the two oriented degrees. -/
public theorem Overlap.degree_eq {overlap : Overlap first last}
    (checks : DependentVector (LeafCheck overlap))
    (complete : ∀ index, (checks.get index).resolved = true) : first.degree = last.degree := by
  rw [first.degree_eq_sum, last.degree_eq_sum]
  exact sumFin_congr fun index => (checks.get index).contribution_eq (complete index)

set_option genInjectivity false in
/-- A sequence of certified finite chart transitions. -/
public inductive Path (first : Chart equation partition) :
    {other : box.Partition} → Chart equation other → Type 1 where
  /-- The empty chain retains its original chart. -/
  | nil : Path first first
  /-- Extend the original chain across an actual resolved overlap. -/
  | step {current : box.Partition} {middle next : Chart equation current}
      (previous : Path first middle) (overlap : Overlap middle next)
      (checks : DependentVector (LeafCheck overlap))
      (complete : ∀ index, (checks.get index).resolved = true) : Path first next
  /-- Change the physical partition at the same ray using the checked common refinement. -/
  | repartition {current next : box.Partition} {middle : Chart equation current}
      (previous : Path first middle)
      (census : Named (NormalEquations.buildOn middle.axis equation middle.ray)
        (chartPartition middle.axis next).partition)
      (common : (chartPartition middle.axis current).partition.CommonRefinement
        (chartPartition middle.axis next).partition)
      (refined : Named (NormalEquations.buildOn middle.axis equation middle.ray) common.partition) :
      Path first (Chart.prepare middle.axis middle.ray middle.positive census)

constructive_injectivity Path

/-- Certified chart continuation preserves the oriented signed count. -/
public theorem Path.degree_eq {other : box.Partition} {last : Chart equation other}
    (path : Path first last) : first.degree = last.degree := by
  induction path with
  | nil => rfl
  | step _ _ checks complete previous => exact previous.trans (Overlap.degree_eq checks complete)
  | repartition _ census common refined previous =>
    exact previous.trans (Named.signedCount_eq_of_common _ census common refined _)

/-- An antipodal continuation equates the two oriented counts of its original census. -/
public theorem Path.antipodal_balance {chart : Chart equation partition}
    (path : Path chart chart.antipode) : chart.census.signedCount true = chart.census.signedCount false := by
  have equal := path.degree_eq
  change chart.census.signedCount chart.positive = chart.census.signedCount (!chart.positive) at equal
  cases sign : chart.positive with
  | true => simpa [sign] using equal
  | false => simpa [sign] using equal.symm

end Chart

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
