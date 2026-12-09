module
public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Coframe
import Purelib.Data.Rat.Fraction.Cast.Order
public import Purelib.Algebra.FiniteSum.Prefix
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Membership
public import Purelib.Data.Vector.Dependent

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Dyadic
import Purelib.Data.Rat.Interval.Partition.Chain
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Bounds
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
public import Purelib.Data.List.Scan
import Purelib.Data.List.Reverse
import Purelib.Data.Gaussian.Norm.Product
import Purelib.Algebra.Quadratic.Pair.Norm.Product
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Actual interval readings from retained connection-word prefixes

The original scan operation constructs each physical and normalized prefix
product once from the original retained factor lists. Exact dependent aliases
adopt those caches. Bounded occurrence readings multiply the same cached
prefix by the original stored physical curve and quotient tangent, without
rebuilding a prefix, curve or differential.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Integration.Partition (Interval)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.List
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}
  {product : Multiplication}

/-- Original physical and normalized prefix-list caches indexed by the same retained word and factor lists. -/
@[expose] def Path (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) : Type :=
  { prefixes : List Canonical × List Canonical //
    prefixes.1 = Scan.scanl product 1 bank.cached.rotationFactors ∧
      prefixes.2 = Scan.scanl product 1 bank.cached.physicalFactors }

namespace Path

variable {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}

/-- Adopt supplied original prefix lists and their actual original scan equations without recomputing either list. -/
@[expose] def ofLists (rotations physical : List Canonical)
    (rotations_eq : rotations = Scan.scanl product 1 bank.cached.rotationFactors)
    (physical_eq : physical = Scan.scanl product 1 bank.cached.physicalFactors) : Path bank :=
  ⟨(rotations, physical), rotations_eq, physical_eq⟩

/-- Construct the two original scan caches once from the supplied original bank's retained factor lists. -/
@[expose] def ofBank (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) : Path bank :=
  let rotations := Scan.scanl product 1 bank.cached.rotationFactors
  let physical := Scan.scanl product 1 bank.cached.physicalFactors
  ofLists rotations physical rfl rfl

/-- Read the actual retained normalized prefix-list pointer. -/
@[expose] def rotations (reading : Path bank) : List Canonical := reading.val.1

/-- Read the actual retained physical prefix-list pointer. -/
@[expose] def physical (reading : Path bank) : List Canonical := reading.val.2

/-- The original normalized prefix list is its same retained factor-list scan. -/
theorem rotations_eq (reading : Path bank) :
    reading.rotations = Scan.scanl product 1 bank.cached.rotationFactors := reading.property.1

/-- The original physical prefix list is its same retained factor-list scan. -/
theorem physical_eq (reading : Path bank) :
    reading.physical = Scan.scanl product 1 bank.cached.physicalFactors := reading.property.2

/-- The original normalized prefix cache has one endpoint reading more than the actual occurrence inventory. -/
theorem rotations_length (reading : Path bank) : reading.rotations.length = bank.entries.length + 1 := by
  rewrite [reading.rotations_eq, Scan.length_scanl Reverse.reverse_append _ _ _,
    bank.cached.rotationFactors_eq, Map.length_map]
  rfl

/-- The original physical prefix cache has one endpoint reading more than the actual occurrence inventory. -/
theorem physical_length (reading : Path bank) : reading.physical.length = bank.entries.length + 1 := by
  rewrite [reading.physical_eq, Scan.length_scanl Reverse.reverse_append _ _ _,
    bank.cached.physicalFactors_eq, Map.length_map]
  rfl

/-- A retained occurrence index keeps the original bank's actual inventory and finite bound. -/
@[expose] def Index (bank :
    Bank scale path source coefficient rotationFactory product normalizerFamily) : Type := Fin bank.entries.length

/-- Select the actual original interval/step occurrence by its same original retained bound. -/
@[expose] def entry (_reading : Path bank) (index : Index bank) : Entry scale path source coefficient
  rotationFactory normalizerFamily :=
  bank.entries[index.val]'index.isLt

/-- Read a stored normalized prefix, keeping its actual original endpoint bound. -/
@[expose] def rotationPrefix (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) : Canonical :=
  reading.rotations[index]'(reading.rotations_length.symm ▸ Nat.lt_succ_of_le bound)

/-- Read a stored physical prefix, keeping its actual original endpoint bound. -/
@[expose] def physicalPrefix (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) : Canonical :=
  reading.physical[index]'(reading.physical_length.symm ▸ Nat.lt_succ_of_le bound)

/-- The actual interval value multiplies the stored physical prefix by the same retained original step curve. -/
@[expose] def point (reading : Path bank) (index : Index bank) (time : Rational) : Canonical :=
  product (reading.physicalPrefix index.val index.isLt.le) ((reading.entry index).values.curve.point time)

/-- Apply the same retained multiplication to the cached prefix and original quotient tangent reading. -/
@[expose] def tangent (reading : Path bank) (index : Index bank) (time : Rational) : Canonical :=
  product (reading.physicalPrefix index.val index.isLt.le)
    ((reading.entry index).values.differential.tangent time)

/-- The prefix builder preserves the complete original pair of once-computed chronological scans. -/
theorem ofBank_original (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) :
    ofBank bank =
      let rotations := Scan.scanl product 1 bank.cached.rotationFactors
      let physical := Scan.scanl product 1 bank.cached.physicalFactors
      (⟨(rotations, physical), rfl, rfl⟩ : Path bank) := rfl

/-- The actual stored normalized prefix is the chronological left fold of its retained preceding factors. -/
theorem rotationPrefix_fold (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    reading.rotationPrefix index bound = (bank.cached.rotationFactors.take index).foldl product 1 := by
  dsimp only [rotationPrefix]
  apply (getElem_congr reading.rotations_eq rfl _).trans
  exact Scan.getElem_scanl Reverse.reverse_append product _ _ _ _

/-- The actual stored physical prefix is the chronological left fold of its retained preceding factors. -/
theorem physicalPrefix_fold (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    reading.physicalPrefix index bound = (bank.cached.physicalFactors.take index).foldl product 1 := by
  dsimp only [physicalPrefix]
  apply (getElem_congr reading.physical_eq rfl _).trans
  exact Scan.getElem_scanl Reverse.reverse_append product _ _ _ _

variable {bank : Bank scale path source}

/-- Every retained normalized prefix reads the original product of its same original initial factor occurrences. -/
theorem rotationPrefix_eq (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    reading.rotationPrefix index bound = (bank.cached.rotationFactors.take index).prod := by
  dsimp only [rotationPrefix]
  apply (getElem_congr reading.rotations_eq rfl _).trans
  rewrite [Scan.getElem_scanl Reverse.reverse_append,
    Fold.foldl_mul Gaussian.Basic.mul_one Gaussian.Basic.mul_assoc, Gaussian.Basic.one_mul]
  rfl

/-- Equal actual bounded coordinates read the same original stored physical prefix with their own retained bounds. -/
theorem physicalPrefix_congr {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) (first second : Nat)
    (firstBound : first ≤ bank.entries.length) (secondBound : second ≤ bank.entries.length)
    (same : first = second) : reading.physicalPrefix first firstBound = reading.physicalPrefix second secondBound := by
  dsimp only [physicalPrefix]
  exact getElem_congr rfl same _

/-- Every retained physical prefix reads the original product of its same original initial factor occurrences. -/
theorem physicalPrefix_eq (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    reading.physicalPrefix index bound = (bank.cached.physicalFactors.take index).prod := by
  dsimp only [physicalPrefix]
  apply (getElem_congr reading.physical_eq rfl _).trans
  rewrite [Scan.getElem_scanl Reverse.reverse_append,
    Fold.foldl_mul Gaussian.Basic.mul_one Gaussian.Basic.mul_assoc, Gaussian.Basic.one_mul]
  rfl

/-- The retained physical prefix at the original starting endpoint is exactly the identity factor. -/
theorem physicalPrefix_zero {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) : reading.physicalPrefix 0 (Nat.zero_le _) = 1 := by
  rewrite [reading.physicalPrefix_fold]
  rfl

/-- The final stored physical prefix is the actual original product cache, without refolding it during execution. -/
theorem physicalPrefix_last (reading : Path bank) :
    reading.physicalPrefix bank.entries.length (Nat.le_refl _) = bank.cached.physicalProduct := by
  rewrite [reading.physicalPrefix_eq, bank.cached.physicalProduct_eq, bank.cached.physicalFactors_eq,
    ← Map.map_take, List.take_length]
  rfl

/-- The actual next normalized prefix multiplies the same cached prefix by the original stored occurrence factor. -/
theorem rotationPrefix_succ {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) (index : Index bank) :
    reading.rotationPrefix (index.val + 1) index.isLt =
      product (reading.rotationPrefix index.val index.isLt.le) ((reading.entry index).rotation) := by
  rewrite [reading.rotationPrefix_fold, reading.rotationPrefix_fold]
  have factorBound : index.val < bank.cached.rotationFactors.length := by
    rewrite [bank.cached.rotationFactors_eq, Map.length_map]
    exact index.isLt
  have factor : bank.cached.rotationFactors[index.val]'factorBound = (reading.entry index).rotation := by
    apply (getElem_congr bank.cached.rotationFactors_eq rfl _).trans
    exact Map.getElem_map Entry.rotation bank.entries index.val index.isLt _
  apply (Fold.foldl_take_succ product bank.cached.rotationFactors index.val factorBound 1).trans
  exact congrArg (product ((bank.cached.rotationFactors.take index.val).foldl product 1)) factor

/-- The actual next physical prefix multiplies the same cached prefix by the original stored occurrence factor. -/
theorem physicalPrefix_succ {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) (index : Index bank) :
    reading.physicalPrefix (index.val + 1) index.isLt =
      product (reading.physicalPrefix index.val index.isLt.le) ((reading.entry index).physical) := by
  rewrite [reading.physicalPrefix_fold, reading.physicalPrefix_fold]
  have factorBound : index.val < bank.cached.physicalFactors.length := by
    rewrite [bank.cached.physicalFactors_eq, Map.length_map]
    exact index.isLt
  have factor : bank.cached.physicalFactors[index.val]'factorBound = (reading.entry index).physical := by
    apply (getElem_congr bank.cached.physicalFactors_eq rfl _).trans
    exact Map.getElem_map Entry.physical bank.entries index.val index.isLt _
  apply (Fold.foldl_take_succ product bank.cached.physicalFactors index.val factorBound 1).trans
  exact congrArg (product ((bank.cached.physicalFactors.take index.val).foldl product 1)) factor

/-- The retained normalized prefix is unit length on every actual bounded occurrence. -/
theorem rotationPrefix_normSq (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    (reading.rotationPrefix index bound).normSq = 1 := by
  rewrite [reading.rotationPrefix_eq, bank.cached.rotationFactors_eq, ← Map.map_take]
  exact Gaussian.Norm.Product.normSq_prod_map (bank.entries.take index) Entry.rotation
    (fun entry _ => entry.rotation_normSq)

/-- An actual retained occurrence has the same original enclosing bounds supplied for its inventory. -/
theorem entry_within {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) (index : Index bank) (lower upper : Rational)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within lower upper) :
    (reading.entry index).interval.Within lower upper :=
  within (reading.entry index) (List.getElem_mem index.isLt)

/-- The actual preceding occurrence inventory chains the original start to the selected original interval start. -/
theorem prefix_chain {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) (index : Index bank) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval)) :
    Interval.Chain start (reading.entry index).interval.start
      ((bank.entries.take index.val).map Entry.interval) := by
  have retained := chain.take_to_start index.val (by rewrite [Map.length_map]; exact index.isLt)
  rewrite [← Map.map_take,
    Map.getElem_map Entry.interval bank.entries index.val index.isLt _] at retained
  exact retained

/-- The same cached physical prefix has its genuine telescoping metric normalizer at the selected interval start. -/
theorem physicalPrefix_normalization (reading : Path bank) (index : Index bank) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    reading.physicalPrefix index.val index.isLt.le =
      (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)), 0⟩ : Canonical) *
          reading.rotationPrefix index.val index.isLt.le := by
  rewrite [reading.physicalPrefix_eq, reading.rotationPrefix_eq, bank.cached.physicalFactors_eq,
    bank.cached.rotationFactors_eq, ← Map.map_take, ← Map.map_take]
  exact Bank.physical_product_chain start (reading.entry index).interval.start (bank.entries.take index.val)
    (reading.prefix_chain index start finish chain) startDomain
    (domains (reading.entry index) (List.getElem_mem index.isLt)).1
    (fun entry member => domains entry (List.mem_of_mem_take member))

/-- The original metric at an interval start measures its retained physical prefix by the initial metric. -/
theorem physicalPrefix_quadrance (reading : Path bank) (index : Index bank) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) ^ 2 *
      (reading.physicalPrefix index.val index.isLt.le).normSq =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 := by
  rewrite [reading.physicalPrefix_normalization index start finish chain startDomain domains,
    Canonical.normSq_mul, reading.rotationPrefix_normSq]
  have nonzero := (domains (reading.entry index) (List.getElem_mem index.isLt)).1.2.2.ne'
  have cancel := Fraction.Field.mul_inv_cancel _ nonzero
  change _ * (((_ / _) * (_ / _) + 0 * 0) * 1) = _
  rewrite [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
        ((scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) *
          (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))⁻¹) ^ 2) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- Reading the retained physical step at its original start gives that same stored prefix exactly. -/
theorem point_start (reading : Path bank) (index : Index bank)
    (domain : Step.Domain scale map (reading.entry index).interval.start) :
    reading.point index (reading.entry index).interval.start = reading.physicalPrefix index.val index.isLt.le := by
  dsimp only [point]
  rewrite [(reading.entry index).values.initial_point domain.1 domain.2.1 domain.2.2.ne' rfl,
    Gaussian.Basic.mul_one]
  rfl

/-- Reading the retained physical step at its original finish gives the next original stored prefix. -/
theorem point_finish {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    (reading : Path bank) (index : Index bank) :
    reading.point index (reading.entry index).interval.finish =
      reading.physicalPrefix (index.val + 1) index.isLt := by
  exact (reading.physicalPrefix_succ index).symm

/-- Adjacent actual interval readings meet at the same original physical endpoint and stored prefix. -/
theorem continuous (reading : Path bank) (index : Nat) (bound : index + 1 < bank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (domain : Step.Domain scale map (reading.entry ⟨index + 1, bound⟩).interval.start) :
    reading.point ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
      (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish =
      reading.point ⟨index + 1, bound⟩
        (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish := by
  have meeting := chain.adjacent index (by rewrite [Map.length_map]; exact bound)
  rewrite [Map.getElem_map Entry.interval bank.entries index _ _,
    Map.getElem_map Entry.interval bank.entries (index + 1) bound _] at meeting
  change (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish =
    (reading.entry ⟨index + 1, bound⟩).interval.start at meeting
  rewrite (config := {transparency := .default}) [reading.point_finish, meeting, reading.point_start _ domain]
  rfl

/-- The first actual physical reading is the identity at the chain's same original starting coordinate. -/
theorem initial (reading : Path bank) (nonempty : 0 < bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (domain : Step.Domain scale map start) :
    reading.point ⟨0, nonempty⟩ start = 1 := by
  have first := chain.first_start (by rewrite [Map.length_map]; exact nonempty)
  rewrite [Map.getElem_map Entry.interval bank.entries 0 nonempty _] at first
  change (reading.entry ⟨0, nonempty⟩).interval.start = start at first
  have initial := reading.point_start ⟨0, nonempty⟩ (first.symm ▸ domain)
  rewrite [first] at initial
  exact initial.trans reading.physicalPrefix_zero

/-- The final physical interval reading equals its original product cache at the same terminal time. -/
theorem endpoint (reading : Path bank) (index : Index bank) (last : index.val + 1 = bank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval)) :
    reading.point index finish = bank.cached.physicalProduct := by
  have endpoint := chain.last_finish index.val (by rewrite [Map.length_map]; exact index.isLt)
    (by rewrite [Map.length_map]; exact last)
  rewrite [Map.getElem_map Entry.interval bank.entries index.val index.isLt _] at endpoint
  change (reading.entry index).interval.finish = finish at endpoint
  rewrite [← endpoint, reading.point_finish]
  apply Eq.trans _ reading.physicalPrefix_last
  dsimp only [physicalPrefix]
  exact getElem_congr rfl last _

/-- Every actual interval reading preserves the original initial square-metric quadrance.

The stored prefix has the telescoping normalizer of the original preceding
chain. The same original physical step supplies the remaining normalization
at the actual requested time, including its genuine denominator domain.
-/
theorem point_quadrance (reading : Path bank) (index : Index bank) (start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (scale.eval (Point.environment (map.eval ⟨time, 0⟩))) ^ 2 * (reading.point index time).normSq =
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 := by
  dsimp only [point]
  rewrite [Canonical.normSq_mul]
  calc
    _ = (reading.physicalPrefix index.val index.isLt.le).normSq *
        ((scale.eval (Point.environment (map.eval ⟨time, 0⟩))) ^ 2 *
          ((reading.entry index).values.curve.point time).normSq) := by ring1
    _ = (reading.physicalPrefix index.val index.isLt.le).normSq *
        (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) ^ 2 :=
      congrArg ((reading.physicalPrefix index.val index.isLt.le).normSq * ·)
        ((reading.entry index).values.quadrance time domain.1 domain.2.1 domain.2.2.ne')
    _ = _ := (Fraction.Field.mul_comm _ _).trans
      (reading.physicalPrefix_quadrance index start finish chain startDomain domains)

/-- The same actual interval reading preserves the pairing of two supplied original vectors in the original metric.

The conclusion is about the retained metric field at the actual path point.
No transport equation or pairing identity is a hypothesis.
-/
theorem pairing (reading : Path bank) (index : Index bank) (start finish time : Rational)
    (first second : Canonical)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).pairing
      ⟨(reading.point index time * first).re, (reading.point index time * first).im⟩
      ⟨(reading.point index time * second).re, (reading.point index time * second).im⟩ =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
          (first.re * second.re + first.im * second.im) := by
  rewrite [Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  calc
    _ = ((scale.eval (Point.environment (map.eval ⟨time, 0⟩))) ^ 2 *
        (reading.point index time).normSq) * (first.re * second.re + first.im * second.im) := by
      dsimp only [Canonical.normSq]
      ring1
    _ = _ := congrArg (fun value : Rational => value * (first.re * second.re + first.im * second.im))
      (reading.point_quadrance index start finish time chain startDomain domain domains)

/-- Read the actual covariant derivative from one cached prefix, the same original step and its stored quotient tangent.

The original numeric connection is supplied at the actual physical path
point. This reader constructs no metric data, connection, step, differential,
factor list or prefix product.
-/
@[expose] def defect (reading : Path bank) (index : Index bank) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) : Point Rational :=
  let previous := reading.physicalPrefix index.val index.isLt.le
  let values := (reading.entry index).values
  let position := previous * values.curve.point time
  let derivative := previous * values.differential.tangent time
  let velocity := source.tangent time
  connection.covariantDerivative ⟨velocity.re, velocity.im⟩
    ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩

/-- The actual interval derivative is the original step defect times its retained constant prefix.

This follows from the actual square-conformal connection matrix. Its dilation
and rotation commute with constant Gaussian multiplication, with the original
metric, connection and derivative owners unchanged.
-/
theorem defect_eq (reading : Path bank) (index : Index bank) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (domain : Step.Domain scale map time) :
    reading.defect index time connection =
      let original := (reading.entry index).values.defect source time connection
      let result := reading.physicalPrefix index.val index.isLt.le * (⟨original.x, original.y⟩ : Canonical)
      (⟨result.re, result.im⟩ : Point Rational) := by
  dsimp only [defect, Step.Values.defect]
  exact Conformal.Square.covariantDerivative_mul connection
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    (reading.physicalPrefix index.val index.isLt.le) ((reading.entry index).values.curve.point time)
    ((reading.entry index).values.differential.tangent time) domain.2.1 domain.2.2.ne'

/-- The original metric measures the interval residual by its retained prefix and original step defect. -/
theorem defect_quadrance (reading : Path bank) (index : Index bank) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (domain : Step.Domain scale map time) :
    data.form.quadrance (reading.defect index time connection) =
      (reading.physicalPrefix index.val index.isLt.le).normSq *
        ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
          ((reading.entry index).values.defect source time connection) := by
  rewrite [data.form_eq, reading.defect_eq index time connection domain,
    Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
  dsimp only [Canonical.normSq]
  ring1

/-- Positive original metric domains exclude a zero terminal product of the same actual physical word. -/
theorem terminal_nonzero (reading : Path bank) (last : Index bank)
    (last_eq : last.val + 1 = bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) : bank.cached.physicalProduct ≠ 0 := by
  intro zero
  have actual := reading.point_quadrance last start finish finish chain startDomain finishDomain domains
  rewrite [reading.endpoint last last_eq start finish chain, zero] at actual
  have impossible : (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) *
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) = 0 := by
    calc
      _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 := by ring1
      _ = _ := actual.symm.trans (by
        dsimp only [Canonical.normSq]
        rewrite [Gaussian.Basic.zero_re, Gaussian.Basic.zero_im]
        ring1)
  exact (Fraction.Field.mul_ne_zero_direct startDomain.2.2.ne'
    startDomain.2.2.ne') impossible

/-- The actual retained D-prefix reads its same original preceding rotation occurrences in their stored order. -/
theorem quadratic_rotationPrefix_pair {coefficient : Rational → Rational} {determinant : Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)
      normalizerFamily}
    (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    (⟨(reading.rotationPrefix index bound).re, (reading.rotationPrefix index bound).im⟩ : Pair Rational determinant) =
      ((bank.entries.take index).map
        (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))).prod := by
  rewrite [reading.rotationPrefix_fold, bank.cached.rotationFactors_eq, ← Map.map_take,
    Quadratic.foldl_pair, Map.map_map]
  exact one_mul _

/-- The actual retained physical D-prefix reads its same original physical factors, without a runtime refold. -/
theorem quadratic_physicalPrefix_pair {coefficient : Rational → Rational} {determinant : Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)
      normalizerFamily}
    (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    (⟨(reading.physicalPrefix index bound).re, (reading.physicalPrefix index bound).im⟩ : Pair Rational determinant) =
      ((bank.entries.take index).map
        (fun entry => (⟨entry.physical.re, entry.physical.im⟩ : Pair Rational determinant))).prod := by
  rewrite [reading.physicalPrefix_fold, bank.cached.physicalFactors_eq, ← Map.map_take,
    Quadratic.foldl_pair, Map.map_map]
  exact one_mul _

/-- Every stored normalized prefix has unit norm for its same genuine positive determinant parameter. -/
theorem quadratic_rotationPrefix_norm {coefficient : Rational → Rational} {determinant : Rational}
    (positive : 0 < determinant)
    {bank : Bank scale path source coefficient (Step.Gram.rotation determinant)
      (Quadratic.multiply determinant) normalizerFamily}
    (reading : Path bank) (index : Nat) (bound : index ≤ bank.entries.length) :
    (⟨(reading.rotationPrefix index bound).re,
      (reading.rotationPrefix index bound).im⟩ : Pair Rational determinant).norm = 1 := by
  rewrite [reading.quadratic_rotationPrefix_pair]
  exact Pair.Norm.Product.norm_prod_map (bank.entries.take index)
    (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))
    (fun entry _ => entry.quadratic_rotation_norm positive)

/-- The SAME physical prefix has its true initial-to-occurrence scale ratio derived from the original endpoint chain. -/
theorem quadratic_physicalPrefix_normalization {coefficient : Rational → Rational} {determinant : Rational}
    (positive : 0 < determinant)
    {bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)}
    (reading : Path bank) (index : Index bank) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨(reading.physicalPrefix index.val index.isLt.le).re,
      (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational determinant) =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
          ⟨(reading.rotationPrefix index.val index.isLt.le).re,
            (reading.rotationPrefix index.val index.isLt.le).im⟩ := by
  rewrite [reading.quadratic_physicalPrefix_pair, reading.quadratic_rotationPrefix_pair]
  exact Bank.quadratic_physical_product_chain positive start (reading.entry index).interval.start
    (bank.entries.take index.val) (reading.prefix_chain index start finish chain) startDomain
    (domains (reading.entry index) (List.getElem_mem index.isLt)).1
    (fun entry member => domains entry (List.mem_of_mem_take member))

/-- The actual final D-prefix is exactly the same saved physical product cache. -/
theorem quadratic_physicalPrefix_last {coefficient : Rational → Rational} {determinant : Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)
      normalizerFamily}
    (reading : Path bank) :
    reading.physicalPrefix bank.entries.length (Nat.le_refl _) = bank.cached.physicalProduct := by
  have retainedPrefix := reading.quadratic_physicalPrefix_pair bank.entries.length (Nat.le_refl _)
  rewrite [List.take_length] at retainedPrefix
  have cached := congrArg Prod.snd bank.cached.quadratic_products_pair
  dsimp only at cached
  have same := retainedPrefix.trans cached.symm
  apply Gaussian.Basic.ext
  · exact congrArg Pair.re same
  · exact congrArg Pair.im same

/-- Read a physical Gram prefix matrix directly from the original once-stored physical prefix. -/
@[expose] def gramPrefixMatrix (form : GramForm Rational) {coefficient : Rational → Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)} (reading : Path bank) (index : Nat)
    (bound : index ≤ bank.entries.length) : Matrix2 Rational :=
  let retained := reading.physicalPrefix index bound
  Step.Gram.vectorMatrix form ⟨retained.re, retained.im⟩

/-- The saved final physical prefix and whole physical matrix are the same original endpoint action. -/
theorem gramPrefixMatrix_last (form : GramForm Rational) {coefficient : Rational → Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)} (reading : Path bank) :
    reading.gramPrefixMatrix form bank.entries.length (Nat.le_refl _) = bank.gramMatrix form := by
  dsimp only [gramPrefixMatrix, Bank.gramMatrix]
  rewrite [reading.quadratic_physicalPrefix_last]
  rfl

/-- The next physical prefix matrix is the actual original multiplication of the retained prefix and occurrence. -/
theorem gramPrefixMatrix_succ (form : GramForm Rational) {coefficient : Rational → Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)} (reading : Path bank) (index : Index bank) :
    reading.gramPrefixMatrix form (index.val + 1) index.isLt =
      Matrix2.mul (reading.gramPrefixMatrix form index.val index.isLt.le)
        (Step.Gram.vectorMatrix form ⟨(reading.entry index).physical.re, (reading.entry index).physical.im⟩) := by
  dsimp only [gramPrefixMatrix]
  rewrite [reading.physicalPrefix_succ, Quadratic.multiply_pair, Step.Gram.vectorMatrix_product]
  rfl

/-- Original scale cancellation gives every actual physical prefix its same initial Gram metric units. -/
theorem gramPrefixMatrix_scaled_quadrance (form : GramForm Rational) (positive : form.Positive)
    {coefficient : Rational → Rational}
    {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)} (reading : Path bank) (index : Index bank) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) (vector : Point Rational) :
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) ^ 2 *
      form.quadrance (Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector) =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * form.quadrance vector := by
  dsimp only [gramPrefixMatrix]
  rewrite [Step.Gram.vectorMatrix_quadrance form positive,
    reading.quadratic_physicalPrefix_normalization positive.2 index start finish chain startDomain domains,
    Pair.norm_scale, reading.quadratic_rotationPrefix_norm positive.2]
  have domain := (domains (reading.entry index) (List.getElem_mem index.isLt)).1
  have cancel := Fraction.Field.mul_inv_cancel
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) domain.2.2.ne'
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * form.quadrance vector *
      ((scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))⁻¹) *
        (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) *
          (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))⁻¹)) := by ring1
    _ = _ := by rewrite [cancel]; ring1

section GramPhysical

variable (form : GramForm Rational) {coefficient : Rational → Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Quadratic.multiply form.determinant)}
  {normalizerStart normalizerStop rotationStart rotationStop : Rational}

/-- Construct the physical map of one original occurrence from its saved prefix and supplied coordinate caches.

The same original normalizer and rotation preparations remain execution
operands. The computed prefix matrix acts on the initial vector once,
outside the two coordinate expressions of the original physical map.
-/
@[expose] def gramPhysicalMap (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) : RationalMap :=
  let initial := Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector
  Step.Gram.physicalMap form (normalizer.rationalMap 0) (rotation.rationalMap 0) initial

/-- Physical-map construction retains the complete original prefix action and both supplied preparations. -/
theorem gramPhysicalMap_original (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) :
    reading.gramPhysicalMap form index normalizer rotation vector =
      let initial := Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector
      Step.Gram.physicalMap form (normalizer.rationalMap 0) (rotation.rationalMap 0) initial := rfl

/-- Materialize only the missing physical quotient curve and its genuine Differential on the supplied caches. -/
def gramPhysical (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) :
    Σ target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0,
      target.curve.Differential :=
  let actual := reading.gramPhysicalMap form index normalizer rotation vector
  let target := RationalMap.Horizontal.ofMap actual 0
  ⟨target, RationalCurve.Differential.ofCurve target.curve⟩

/-- The physical constructor preserves its complete original Horizontal and quotient-Differential branch. -/
theorem gramPhysical_original (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) :
    reading.gramPhysical form index normalizer rotation vector =
      let actual := reading.gramPhysicalMap form index normalizer rotation vector
      let target := RationalMap.Horizontal.ofMap actual 0
      (⟨target, RationalCurve.Differential.ofCurve target.curve⟩ :
        Σ target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0,
          target.curve.Differential) := by
  exact Eq.trans (show _ = _ from rfl) (Eq.refl _)

/-- Original constant-prefix matrix action commutes with the same local real-scaled quadratic action. -/
private theorem gram_action (form : GramForm Rational) (positive : form.Positive)
    (retained rotation : Pair Rational form.determinant) (ratio : Rational) (vector : Point Rational) :
    Step.Gram.action form rotation ratio
      (Point.Vector.transform (Step.Gram.vectorMatrix form retained) vector) =
        Point.Vector.transform (Step.Gram.vectorMatrix form (retained * Pair.scale ratio rotation)) vector := by
  rewrite [← Step.Gram.action_scaled_rotation,
    ← Step.Gram.vectorMatrix_apply form positive,
    ← Point.Vector.transform_mul, ← Step.Gram.vectorMatrix_product, mul_comm (Pair.scale ratio rotation) retained]
  rfl

/-- Real Gaussian scaling reads the same scalar product in every retained quadratic parameter. -/
private theorem gram_real_product {determinant : Rational} (ratio : Rational) (value : Canonical) :
    (⟨((⟨ratio, 0⟩ : Canonical) * value).re,
      ((⟨ratio, 0⟩ : Canonical) * value).im⟩ : Pair Rational determinant) =
        Pair.scale ratio ⟨value.re, value.im⟩ := by
  apply Pair.ext <;> dsimp only [Pair.scale, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The supplied physical curve reads the SAME original parameter-D prefix/step product at every actual time.

Genuine normalizer domains and the original rotation factory derive the
point identity. The physical field and original coordinate word remain
distinct nominal curves; their equality is through this actual Gram action.
-/
theorem gramPhysical_point (positive : form.Positive)
    (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (time : Rational) (domain : Step.Domain scale map time) :
    target.curve.point time =
      let actual := Point.Vector.transform
        (Step.Gram.vectorMatrix form ⟨(reading.point index time).re, (reading.point index time).im⟩) vector
      (⟨actual.x, actual.y⟩ : Canonical) := by
  have normalizerDomain := Step.normalizer_defined scale map
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    ⟨time, 0⟩ domain.1 domain.2.1 domain.2.2.ne'
  have normalizerDefined := (reading.entry index).values.normalizer.defined time normalizerDomain
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have scalar := (reading.entry index).values.normalizer.point time normalizerDomain
  rewrite [Step.normalizer_eval _ _ _ _ domain.1 domain.2.1 domain.2.2.ne'] at scalar
  have localPoint := RationalCurve.point_mul _ _ time normalizerDefined rotationDefined
  rewrite [← (reading.entry index).values.curve_eq, scalar] at localPoint
  have actual := Step.Gram.physical_point form normalizer rotation
    (Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector)
    target time normalizerDefined rotationDefined
  rewrite [scalar] at actual
  apply actual.trans
  dsimp only [gramPrefixMatrix]
  rewrite [gram_action form positive]
  dsimp only [point]
  rewrite [Quadratic.multiply_pair, localPoint]
  rewrite [gram_real_product]
  rfl

/-- The same original Gram matrix action preserves addition in its retained quadratic operand. -/
private theorem gram_matrix_add (first last : Pair Rational form.determinant) (vector : Point Rational) :
    (⟨(Point.Vector.transform (Step.Gram.vectorMatrix form first) vector).x +
      (Point.Vector.transform (Step.Gram.vectorMatrix form last) vector).x,
      (Point.Vector.transform (Step.Gram.vectorMatrix form first) vector).y +
      (Point.Vector.transform (Step.Gram.vectorMatrix form last) vector).y⟩ : Point Rational) =
        Point.Vector.transform (Step.Gram.vectorMatrix form (first + last)) vector := by
  apply Point.ext <;> dsimp only [Step.Gram.vectorMatrix, Point.Vector.transform] <;>
    simp only [Pair.add_re, Pair.add_im] <;> ring1

/-- A supplied physical Differential reads the same retained prefix and original step quotient derivative.

The real scalar normalizer and both actual prepared differentials derive
the product rule. The target Differential is supplied and genuine; no
factory equality or desired tangent reading is assumed.
-/
theorem gramPhysical_tangent (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (differential : target.curve.Differential) (time : Rational) (domain : Step.Domain scale map time) :
    differential.tangent time =
      let actual := Point.Vector.transform
        (Step.Gram.vectorMatrix form ⟨(reading.tangent index time).re, (reading.tangent index time).im⟩) vector
      (⟨actual.x, actual.y⟩ : Canonical) := by
  have normalizerDomain := Step.normalizer_defined scale map
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    ⟨time, 0⟩ domain.1 domain.2.1 domain.2.2.ne'
  have normalizerDefined := (reading.entry index).values.normalizer.defined time normalizerDomain
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have scalar := (reading.entry index).values.normalizer.point time normalizerDomain
  rewrite [Step.normalizer_eval _ _ _ _ domain.1 domain.2.1 domain.2.2.ne'] at scalar
  have scalarDerivative := Step.normalizer_tangent path source
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (reading.entry index).values.normalizer normalizer.differential time domain.1 domain.2.1 domain.2.2.ne'
  have localDerivative := normalizer.differential.tangent_mul rotation.differential
    ((reading.entry index).values.differential.cast (reading.entry index).values.curve_eq)
    time normalizerDefined rotationDefined
  rewrite [RationalCurve.Differential.cast_tangent, scalar, scalarDerivative] at localDerivative
  have actual := Step.Gram.physical_tangent form normalizer rotation
    (Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector)
    target differential time normalizerDefined rotationDefined
  rewrite [scalar, scalarDerivative] at actual
  apply actual.trans
  dsimp only [gramPrefixMatrix]
  rewrite [gram_action form positive, gram_action form positive]
  dsimp only [tangent]
  have pairAdd (first last : Canonical) :
      (⟨(first + last).re, (first + last).im⟩ : Pair Rational form.determinant) =
        (⟨first.re, first.im⟩ : Pair Rational form.determinant) + ⟨last.re, last.im⟩ := rfl
  rewrite [Quadratic.multiply_pair, localDerivative, pairAdd, gram_real_product, gram_real_product, mul_add]
  exact congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical))
    (gram_matrix_add form _ _ vector)

/-- The actual within-occurrence physical field preserves the original global input Gram metric units. -/
theorem gramPhysical_metric (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (time start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    ((Field.conformalGram form (RationalFunction.mul scale scale)).formAt (map.eval ⟨time, 0⟩)).quadrance
      ⟨(target.curve.point time).re, (target.curve.point time).im⟩ =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * form.quadrance vector := by
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have actual := Step.Gram.physical_metric positive
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (reading.entry index).values.normalizer normalizer rotation
    (Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector)
    target time domain.1 domain.2.1 domain.2.2.ne' rotationDefined
  have units := reading.gramPrefixMatrix_scaled_quadrance form positive index start finish chain startDomain
    domains vector
  have unit : (⟨((reading.entry index).values.rotation.point time).re,
      ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational form.determinant).norm = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm positive.2 _ _ _
  rewrite [unit] at actual
  exact actual.trans ((show _ =
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩))) ^ 2 *
      form.quadrance (Point.Vector.transform
        (reading.gramPrefixMatrix form index.val index.isLt.le) vector) by ring1).trans units)

/-- The supplied physical field's covariant residual is the same local quadratic defect in global metric units.

The original Connection, source velocity and supplied target Differential
are retained. The real prefix isometry cancels only the original occurrence
scale, preserving the actual initial scale, determinant and vector.
-/
theorem gramPhysical_covariant_quadrance (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (differential : target.curve.Differential) (time start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (pointOriginal : point = map.eval ⟨time, 0⟩) :
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    data.form.quadrance (connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩) =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
          (((⟨(rotation.differential.tangent time).re, (rotation.differential.tangent time).im⟩ :
            Pair Rational form.determinant) +
              (⟨0, Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
                ⟨velocity.re, velocity.im⟩⟩ : Pair Rational form.determinant) *
                  ⟨((reading.entry index).values.rotation.point time).re,
                    ((reading.entry index).values.rotation.point time).im⟩).norm) * form.quadrance vector := by
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have actual := Step.Gram.physical_covariant_quadrance positive path source
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (reading.entry index).values.normalizer normalizer rotation
    (Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector)
    target differential time connection pointOriginal domain.1 domain.2.1 domain.2.2.ne' rotationDefined
  have units := reading.gramPrefixMatrix_scaled_quadrance form positive index start finish chain startDomain
    domains vector
  dsimp only at actual ⊢
  have scalar (localScale globalScale defect localNorm originalNorm : Rational)
      (units : localScale ^ 2 * localNorm = globalScale ^ 2 * originalNorm) :
      localScale * localScale * defect * localNorm = globalScale ^ 2 * defect * originalNorm := by
    calc
      _ = defect * (localScale ^ 2 * localNorm) := by ring1
      _ = defect * (globalScale ^ 2 * originalNorm) := congrArg (defect * ·) units
      _ = _ := by ring1
  exact actual.trans (scalar
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) _ _ _ units)

/-- The genuine finishing point of an occurrence is its SAME stored next physical prefix action. -/
theorem gramPhysical_finish (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (domain : Step.Domain scale map (reading.entry index).interval.finish) :
    target.curve.point (reading.entry index).interval.finish =
      let actual := Point.Vector.transform (reading.gramPrefixMatrix form (index.val + 1) index.isLt) vector
      (⟨actual.x, actual.y⟩ : Canonical) := by
  have actual := reading.gramPhysical_point form positive index normalizer rotation vector target
    (reading.entry index).interval.finish domain
  have next : reading.point index (reading.entry index).interval.finish =
      reading.physicalPrefix (index.val + 1) index.isLt := (reading.physicalPrefix_succ index).symm
  rewrite [next] at actual
  exact actual

/-- The physical field starts at its actual saved prefix action in the same original occurrence. -/
theorem gramPhysical_start (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (domain : Step.Domain scale map (reading.entry index).interval.start) :
    target.curve.point (reading.entry index).interval.start =
      let actual := Point.Vector.transform
        (reading.gramPrefixMatrix form index.val index.isLt.le) vector
      (⟨actual.x, actual.y⟩ : Canonical) := by
  have normalizerDomain := Step.normalizer_defined scale map
    (scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)))
    ⟨(reading.entry index).interval.start, 0⟩ domain.1 domain.2.1 domain.2.2.ne'
  have normalizerDefined := (reading.entry index).values.normalizer.defined _ normalizerDomain
  have rotationDefined :
      (reading.entry index).values.rotation.denominatorAt (reading.entry index).interval.start ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive.2 _ _ _
  have scalar := (reading.entry index).values.normalizer.point _ normalizerDomain
  rewrite [Step.normalizer_eval _ _ _ _ domain.1 domain.2.1 domain.2.2.ne'] at scalar
  have cancel : scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) /
      scale.eval (Point.environment (map.eval ⟨(reading.entry index).interval.start, 0⟩)) = 1 := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ domain.2.2.ne']
    rfl
  have initial : (reading.entry index).values.rotation.point (reading.entry index).interval.start = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_initial _ _ _
  have actual := Step.Gram.physical_point form normalizer rotation
    (Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector)
    target (reading.entry index).interval.start normalizerDefined rotationDefined
  rewrite [scalar, cancel, initial] at actual
  exact actual.trans (congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical))
    (Step.Gram.action_initial form positive _))

/-- The original first occurrence's physical map adopts its supplied old initial field without rebuilding it. -/
theorem gramPhysicalMap_first (positive : form.Positive) (reading : Path bank) (index : Index bank)
    (first : index.val = 0)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational) :
    reading.gramPhysicalMap form index normalizer rotation vector =
      Step.Gram.physicalMap form (normalizer.rationalMap 0) (rotation.rationalMap 0) vector := by
  have seed : Point.Vector.transform (reading.gramPrefixMatrix form index.val index.isLt.le) vector = vector := by
    have before := reading.physicalPrefix_congr index.val 0 index.isLt.le (Nat.zero_le _) first
    dsimp only [gramPrefixMatrix]
    rewrite [before, reading.physicalPrefix_zero]
    change Point.Vector.transform (Step.Gram.vectorMatrix form 1) vector = vector
    rewrite [Step.Gram.vectorMatrix_apply form positive]
    exact Step.Gram.action_initial form positive vector
  rewrite [reading.gramPhysicalMap_original, seed]
  rfl

/-- Actual source secant bounds pay the covariant residual of the same within-occurrence physical field.

The frozen coefficient is the original entry's real source reading. The
supplied positive-Gram connection, original quotient Differential and saved
prefix derive its global initial units before the genuine source secant
and quadratic-circle bound pay the local defect.
-/
theorem gramPhysical_covariant_le (positive : form.Positive)
    (circle : (Circle.quadratic form.determinant).Differential)
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (reading : Path bank) (index : Index bank)
    (normalizer : RationalCurve.Turning.Prepared (reading.entry index).values.normalizer.curve
      normalizerStart normalizerStop)
    (rotation : RationalCurve.Turning.Prepared (reading.entry index).values.rotation rotationStart rotationStop)
    (vector : Point Rational)
    (target : RationalMap.Horizontal (reading.gramPhysicalMap form index normalizer rotation vector) 0)
    (differential : target.curve.Differential) (time start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    {point : Point Rational}
    {admitted : (Field.conformalGram form (RationalFunction.mul scale scale)).Admitted point}
    {data : Field.Differential (Field.conformalGram form (RationalFunction.mul scale scale)) point admitted}
    (connection : Connection data) (pointOriginal : point = map.eval ⟨time, 0⟩)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor bound : Rational)
    (bounds : expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate time)
      (Gaussian.Cast.Path.ofCoordinate (reading.entry index).interval.start) floor bound) :
    let velocity := source.tangent time
    let position := target.curve.point time
    let derivative := differential.tangent time
    let frozen := coefficient (reading.entry index).interval.start
    let elapsed := time - (reading.entry index).interval.start
    data.form.quadrance (connection.covariantDerivative ⟨velocity.re, velocity.im⟩
      ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩) ≤
        2 * (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * form.determinant *
          (elapsed ^ 2 * (bound / (floor * floor)) +
            form.determinant ^ 2 * frozen ^ 2 * (-frozen * elapsed / 2) ^ 4) * form.quadrance vector := by
  have frozenOriginal := congrArg (fun values : Rational → Rational =>
    values (reading.entry index).interval.start) coefficientOriginal
  have variation : (Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩ - coefficient (reading.entry index).interval.start) ^ 2 ≤
      (time - (reading.entry index).interval.start) ^ 2 * (bound / (floor * floor)) := by
    rewrite [frozenOriginal]
    exact Step.Gram.angular_variation_bound positive scale path source time (reading.entry index).interval.start
      domain (domains (reading.entry index) (List.getElem_mem index.isLt)).1 expression original floor bound bounds
  have bounded := Step.Gram.rotation_defect_le positive.2 circle
    (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
    (rotation.differential.cast (reading.entry index).values.rotation_eq) time
    (Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    ((time - (reading.entry index).interval.start) ^ 2 * (bound / (floor * floor))) variation
  rewrite [RationalCurve.Differential.cast_tangent, ← (reading.entry index).values.rotation_eq] at bounded
  have actual := reading.gramPhysical_covariant_quadrance form positive index normalizer rotation vector target
    differential time start finish chain startDomain domain domains connection pointOriginal
  dsimp only at actual ⊢
  rewrite [actual]
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
      (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))))
    (form.quadrance_nonneg positive vector)
  exact paid.trans_eq (by ring1)

end GramPhysical

section QuadraticEndpoints

variable {determinant : Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant)}

/-- A retained quadratic physical step starts at the same original cached chronological prefix.

Positive parameter supplies the original rotation denominator domain. Its
actual initial point and the retained scale normalizer give the identity
factor, which the same parameter-dependent multiplication cancels.
-/
theorem quadratic_point_start (positive : 0 < determinant) (reading : Path bank) (index : Index bank)
    (domain : Step.Domain scale map (reading.entry index).interval.start) :
    reading.point index (reading.entry index).interval.start =
      reading.physicalPrefix index.val index.isLt.le := by
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt
      (reading.entry index).interval.start ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive _ _ _
  have rotationInitial : (reading.entry index).values.rotation.point
      (reading.entry index).interval.start = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_initial _ _ _
  have initial := (reading.entry index).values.initial_point_of_rotation
    domain.1 domain.2.1 domain.2.2.ne' rfl rotationDefined rotationInitial
  dsimp only [point]
  rewrite [initial]
  apply Gaussian.Basic.ext
  · change _ * 1 - determinant * _ * 0 = _
    ring1
  · change _ * 0 + _ * 1 = _
    ring1

/-- Adjacent retained quadratic occurrences meet at their original chain endpoint and the same stored prefix. -/
theorem quadratic_continuous (positive : 0 < determinant) (reading : Path bank)
    (index : Nat) (bound : index + 1 < bank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (domain : Step.Domain scale map (reading.entry ⟨index + 1, bound⟩).interval.start) :
    reading.point ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
      (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish =
      reading.point ⟨index + 1, bound⟩
        (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish := by
  have meeting := chain.adjacent index (by rewrite [Map.length_map]; exact bound)
  rewrite [Map.getElem_map Entry.interval bank.entries index _ _,
    Map.getElem_map Entry.interval bank.entries (index + 1) bound _] at meeting
  change (reading.entry ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).interval.finish =
    (reading.entry ⟨index + 1, bound⟩).interval.start at meeting
  rewrite (config := {transparency := .default})
    [reading.point_finish, meeting, reading.quadratic_point_start positive _ domain]
  rfl

/-- The first quadratic occurrence reads the identity at the original chain's same initial coordinate. -/
theorem quadratic_initial (positive : 0 < determinant) (reading : Path bank)
    (nonempty : 0 < bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (domain : Step.Domain scale map start) : reading.point ⟨0, nonempty⟩ start = 1 := by
  have first := chain.first_start (by rewrite [Map.length_map]; exact nonempty)
  rewrite [Map.getElem_map Entry.interval bank.entries 0 nonempty _] at first
  change (reading.entry ⟨0, nonempty⟩).interval.start = start at first
  have initial := reading.quadratic_point_start positive ⟨0, nonempty⟩ (first.symm ▸ domain)
  rewrite [first] at initial
  exact initial.trans reading.physicalPrefix_zero

/-- The final quadratic occurrence reads its same original physical product cache at the chain endpoint. -/
theorem quadratic_endpoint
    {bank : Bank scale path source coefficient (Step.Gram.rotation determinant)
      (Quadratic.multiply determinant) normalizerFamily}
    (reading : Path bank) (index : Index bank)
    (last : index.val + 1 = bank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval)) :
    reading.point index finish = bank.cached.physicalProduct := by
  have endpoint := chain.last_finish index.val (by rewrite [Map.length_map]; exact index.isLt)
    (by rewrite [Map.length_map]; exact last)
  rewrite [Map.getElem_map Entry.interval bank.entries index.val index.isLt _] at endpoint
  change (reading.entry index).interval.finish = finish at endpoint
  rewrite [← endpoint, reading.point_finish]
  exact (reading.physicalPrefix_congr _ _ index.isLt (Nat.le_refl _) last).trans
    reading.quadratic_physicalPrefix_last

end QuadraticEndpoints

end Path

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Partition (Interval)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {form : GramForm Rational}
  {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
    (Quadratic.multiply form.determinant)}

/-- Adjacent retained physical fields meet at the original chronological endpoint.

The two independent horizontal realizations keep their own preparations.
The original chain identifies the times, while both physical endpoint laws
read the same saved bounded prefix matrix acting on the same initial vector.
-/
theorem gramPhysical_continuous (positive : form.Positive) (reading : Path bank)
    (firstIndex lastIndex : Index bank) (adjacent : firstIndex.val + 1 = lastIndex.val)
    {firstNormalizerStart firstNormalizerStop firstRotationStart firstRotationStop
      lastNormalizerStart lastNormalizerStop lastRotationStart lastRotationStop : Rational}
    (firstNormalizer : RationalCurve.Turning.Prepared
      (reading.entry firstIndex).values.normalizer.curve firstNormalizerStart firstNormalizerStop)
    (firstRotation : RationalCurve.Turning.Prepared
      (reading.entry firstIndex).values.rotation firstRotationStart firstRotationStop)
    (lastNormalizer : RationalCurve.Turning.Prepared
      (reading.entry lastIndex).values.normalizer.curve lastNormalizerStart lastNormalizerStop)
    (lastRotation : RationalCurve.Turning.Prepared
      (reading.entry lastIndex).values.rotation lastRotationStart lastRotationStop)
    (vector : Point Rational)
    (first : RationalMap.Horizontal
      (reading.gramPhysicalMap form firstIndex firstNormalizer firstRotation vector) 0)
    (last : RationalMap.Horizontal
      (reading.gramPhysicalMap form lastIndex lastNormalizer lastRotation vector) 0)
    (initial terminal : Rational) (chain : Interval.Chain initial terminal (bank.entries.map Entry.interval))
    (firstDomain : Step.Domain scale map (reading.entry firstIndex).interval.finish)
    (lastDomain : Step.Domain scale map (reading.entry lastIndex).interval.start) :
    first.curve.point (reading.entry firstIndex).interval.finish =
      last.curve.point (reading.entry firstIndex).interval.finish := by
  have bound : firstIndex.val + 1 < bank.entries.length := adjacent.trans_lt lastIndex.isLt
  have meeting := chain.adjacent firstIndex.val (by rewrite [Map.length_map]; exact bound)
  rewrite [Map.getElem_map Entry.interval bank.entries firstIndex.val firstIndex.isLt _,
    Map.getElem_map Entry.interval bank.entries (firstIndex.val + 1) bound _] at meeting
  have indices : (⟨firstIndex.val + 1, bound⟩ : Index bank) = lastIndex := Fin.ext adjacent
  change (reading.entry firstIndex).interval.finish =
    (reading.entry ⟨firstIndex.val + 1, bound⟩).interval.start at meeting
  rewrite [indices] at meeting
  have finished := reading.gramPhysical_finish form positive firstIndex
    firstNormalizer firstRotation vector first firstDomain
  have started := reading.gramPhysical_start form positive lastIndex lastNormalizer lastRotation vector last lastDomain
  have retained := reading.physicalPrefix_congr (firstIndex.val + 1) lastIndex.val
    firstIndex.isLt lastIndex.isLt.le adjacent
  have matrices := congrArg (fun value : Canonical =>
    Step.Gram.vectorMatrix form ⟨value.re, value.im⟩) retained
  exact finished.trans ((congrArg (fun matrix =>
    let value := Point.Vector.transform matrix vector
    (⟨value.x, value.y⟩ : Canonical)) matrices).trans
      (started.symm.trans (congrArg last.curve.point meeting.symm)))

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.List
open Purelib.Integration.Partition (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}

/-- The original saved coframe prefix acts on the same retained initial coframe vector. -/
@[expose] def coframeInitial (reading : Path bank) (index : Index bank) (initial : Point Rational) : Point Rational :=
  let coordinate := Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
    ⟨initial.x, initial.y⟩
  ⟨coordinate.re, coordinate.im⟩

/-- Exact retained scalar rows identify the same original normalizer map in every bounded occurrence.

The rational scalar is materialized data, rather than a repeated call to a
normalizer producer. The equation joins it to its original Values parent;
no scale-ratio or completed square-root interpretation is imposed.
-/
abbrev Normalizers (reading : Path bank) :=
  DependentVector (fun index : Index bank =>
    {value : RationalFunction 2 // normalizerFamily (reading.entry index).interval.start =
      ⟨value, RationalFunction.constant 0⟩})

/-- The same original prepared rotation curves retain each bounded occurrence and its interval. -/
abbrev Preparations (reading : Path bank) :=
  DependentVector (fun index : Index bank =>
    Prepared (reading.entry index).values.rotation
      (reading.entry index).interval.start (reading.entry index).interval.finish)

/-- Exact retained rotation maps preserve their original prepared curve and conversion cache. -/
abbrev Rotations (reading : Path bank)
    (preparations : Preparations reading) :=
  DependentVector (fun index : Index bank =>
    {value : RationalMap // value = (preparations.get index).rationalMap 0})

/-- A physical occurrence retains the original bank index, scalar row, rotation map and coframe prefix. -/
abbrev FieldAt (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading)
    {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational) (index : Index bank) :=
  Step.Coframe.Physical metric density base parameter (normalizers.get index).val (rotations.get index).val
    (reading.coframeInitial index initial)

/-- The materialized physical column keeps each original occurrence's actual inverse, field and Differential caches. -/
abbrev Fields (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading)
    {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational) :=
  DependentVector (FieldAt reading metric density normalizers rotations initial)

/-- Optional rows refer to the same original physical family and retained finite indices. -/
abbrev FieldOptions (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading)
    {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational) :=
  DependentVector (fun index => Option (FieldAt reading metric density normalizers rotations initial index))

/-- Adopt a whole physical column before projections, otherwise construct only its genuinely missing rows.

The same stored scalar and rotation-map operands enter each original
Coframe.prepare call. Existing prefixes are read directly; this operation
runs no factor fold, normalizer, rotation or source preparation.
-/
def prepareFields (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading)
    {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational)
    (rows : FieldOptions reading metric density normalizers rotations initial)
    (cached : Option (Fields reading metric density normalizers rotations initial)) :
    Fields reading metric density normalizers rotations initial :=
  match cached with
  | some actual => actual
  | none => DependentVector.ofFn fun index =>
      match rows.get index with
      | some actual => actual
      | none => Step.Coframe.prepare metric density base parameter
          (normalizers.get index).val (rotations.get index).val (reading.coframeInitial index initial) none

/-- Whole physical-column adoption returns the complete supplied value before any producer or projection. -/
theorem prepareFields_some (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading)
    {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational)
    (rows : FieldOptions reading metric density normalizers rotations initial)
    (actual : Fields reading metric density normalizers rotations initial) :
    prepareFields reading metric density normalizers rotations initial rows (some actual) = actual := by rfl

/-- The missing physical-column branch retains every original scalar, map, prefix and optional row. -/
theorem prepareFields_none (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading)
    {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational)
    (rows : FieldOptions reading metric density normalizers rotations initial) :
    prepareFields reading metric density normalizers rotations initial rows none =
      DependentVector.ofFn (fun index =>
        Step.Coframe.prepare metric density base parameter (normalizers.get index).val (rotations.get index).val
          (reading.coframeInitial index initial) (rows.get index)) := by
  let missing (current : Index bank) : FieldAt reading metric density normalizers rotations initial current :=
    match rows.get current with
    | some actual => actual
    | none => Step.Coframe.prepare metric density base parameter
        (normalizers.get current).val (rotations.get current).val
        (reading.coframeInitial current initial) none
  let expected (current : Index bank) : FieldAt reading metric density normalizers rotations initial current :=
    Step.Coframe.prepare metric density base parameter (normalizers.get current).val (rotations.get current).val
      (reading.coframeInitial current initial) (rows.get current)
  apply DependentVector.ext
  intro index
  change (DependentVector.ofFn missing).get index = (DependentVector.ofFn expected).get index
  have left := DependentVector.ofFn_get missing index
  have right := DependentVector.ofFn_get expected index
  apply left.trans
  apply Eq.trans ?_ right.symm
  dsimp only [missing, expected]
  cases retained : rows.get index with
  | none => rfl
  | some actual =>
      exact (Step.Coframe.prepare_some metric density base parameter
        (normalizers.get index).val (rotations.get index).val (reading.coframeInitial index initial) actual).symm

/-- A retained row is returned before reading its scalar, map or original coframe prefix. -/
theorem prepareFields_row_some (reading : Path bank) (metric : Field) (density : RationalFunction 2)
    (normalizers : Normalizers reading) {preparations : Preparations reading}
    (rotations : Rotations reading preparations) (initial : Point Rational)
    (rows : FieldOptions reading metric density normalizers rotations initial) (index : Index bank)
    (actual : FieldAt reading metric density normalizers rotations initial index)
    (retained : rows.get index = some actual) :
    (prepareFields reading metric density normalizers rotations initial rows none).get index = actual := by
  change (DependentVector.ofFn (fun current =>
    match rows.get current with
    | some original => original
    | none => Step.Coframe.prepare metric density base parameter
        (normalizers.get current).val (rotations.get current).val
        (reading.coframeInitial current initial) none)).get index = actual
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get, retained]
  rfl

/-- The original quadratic coordinate product reassociates the same real normalizer and cached prefix. -/
private theorem coframe_product (parameter normalizer : Rational) (retained rotation : Canonical)
    (initial : Point Rational) :
    let first := Quadratic.multiply parameter retained ⟨initial.x, initial.y⟩
    let actual := (⟨rotation.re, rotation.im⟩ : Pair Rational parameter) * ⟨first.re, first.im⟩
    let common := Quadratic.multiply parameter
      (Quadratic.multiply parameter retained ((⟨normalizer, 0⟩ : Canonical) * rotation)) ⟨initial.x, initial.y⟩
    (⟨normalizer * actual.re, normalizer * actual.im⟩ : Point Rational) = ⟨common.re, common.im⟩ := by
  apply Point.ext <;>
    dsimp only [Quadratic.multiply, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.mul_re, Pair.mul_im] <;>
    ring1

/-- The retained physical column realizes the same chronological word in the actual varying coframe.

Every occurrence uses its saved scalar, original rotation map and physical
field. Genuine pointwise metric data supply the current inverse frame;
the normalized word remains distinct from the physical vector it realizes.
-/
theorem Fields.point {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : (normalizers.get index).val.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩))) :
    (fields.get index).horizontal.curve.denominatorAt time ≠ 0 ∧
      Point.Vector.transform frame.map.matrix
        ⟨((fields.get index).horizontal.curve.point time).re,
          ((fields.get index).horizontal.curve.point time).im⟩ =
        let common := Quadratic.multiply parameter (reading.point index time) ⟨initial.x, initial.y⟩
        (⟨common.re, common.im⟩ : Point Rational) := by
  let input : Point Rational := ⟨time, 0⟩
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have rotationDefined : (rotations.get index).val.Defined input := by
    rewrite [(rotations.get index).property]
    exact (preparations.get index).rationalMap_defined 0 input rotationDomain
  have rotationPoint := (congrArg (fun actual : RationalMap => actual.eval input)
    (rotations.get index).property).trans
      ((preparations.get index).rationalMap_eval 0 input rotationDomain)
  have actual := (fields.get index).point time baseDefined normalizerDefined rotationDefined
    data parameterMap frame densityOriginal densityDefined
  have coordinates := (congrArg (fun actual : RationalMap => actual.eval input)
    (fields.get index).coordinate.property).trans
      (Step.Coframe.coordinates_point parameter (normalizers.get index).val (rotations.get index).val
        (reading.coframeInitial index initial) input normalizerDefined rotationDefined)
  have word := (reading.entry index).values.point_of_scalar (normalizers.get index).val
    (normalizers.get index).property time normalizerDefined rotationDomain
  refine ⟨actual.1, actual.2.trans (coordinates.trans ?_)⟩
  rewrite [rotationPoint]
  change _ =
    let common := Quadratic.multiply parameter
      (Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
        ((reading.entry index).values.curve.point time)) ⟨initial.x, initial.y⟩
    (⟨common.re, common.im⟩ : Point Rational)
  rewrite [word.2]
  exact coframe_product parameter ((normalizers.get index).val.eval (Point.environment input))
    (reading.physicalPrefix index.val index.isLt.le) ((reading.entry index).values.rotation.point time) initial

/-- Each finite Newton occurrence starts at the same original saved coframe prefix.

The retained target and refinement equations derive the unit normalizer.
The original Cayley cache starts at its unit rotation. Their same stored
factor curve and actual inverse field therefore give this initial reading,
without an assumed physical initial-value or metric-preservation equation.
-/
theorem Fields.start {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank)
    (baseDefined : base.Defined ⟨(reading.entry index).interval.start, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨(reading.entry index).interval.start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨(reading.entry index).interval.start, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor =
      density.eval (Point.environment (base.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨(reading.entry index).interval.start, 0⟩)))
    (target : RationalFunction 2)
    (targetOriginal : target = Step.Coframe.normalizerTarget metric base data.form.matrix.a)
    (count : Nat)
    (normalizerOriginal : (normalizers.get index).val = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1))) :
    (fields.get index).horizontal.curve.denominatorAt (reading.entry index).interval.start ≠ 0 ∧
      Point.Vector.transform frame.map.matrix
        ⟨((fields.get index).horizontal.curve.point (reading.entry index).interval.start).re,
          ((fields.get index).horizontal.curve.point (reading.entry index).interval.start).im⟩ =
        reading.coframeInitial index initial := by
  have normalizerOne := Step.Coframe.normalizer_initial base (reading.entry index).interval.start baseDefined
    data target targetOriginal count (normalizers.get index).val normalizerOriginal
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt (reading.entry index).interval.start
    ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined factor.parameter_positive _ _ _
  have rotationOne : (reading.entry index).values.rotation.point (reading.entry index).interval.start = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_initial _ _ _
  have scalar := (reading.entry index).values.point_of_scalar (normalizers.get index).val
    (normalizers.get index).property (reading.entry index).interval.start normalizerOne.1 rotationDomain
  have factorOne : (reading.entry index).values.curve.point (reading.entry index).interval.start = 1 := by
    apply scalar.2.trans
    rewrite [normalizerOne.2, rotationOne]
    exact Gaussian.Basic.mul_one _
  have wordStart : reading.point index (reading.entry index).interval.start =
      reading.physicalPrefix index.val index.isLt.le := by
    change Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
      ((reading.entry index).values.curve.point (reading.entry index).interval.start) = _
    rewrite [factorOne]
    apply Gaussian.Basic.ext
    · change (reading.physicalPrefix index.val index.isLt.le).re * 1 -
        parameter * (reading.physicalPrefix index.val index.isLt.le).im * 0 = _
      ring1
    · change (reading.physicalPrefix index.val index.isLt.le).re * 0 +
        (reading.physicalPrefix index.val index.isLt.le).im * 1 = _
      ring1
  have actual := fields.point factor reading normalizers rotations initial index
    (reading.entry index).interval.start baseDefined normalizerOne.1 data parameterMap frame
    densityOriginal densityDefined
  refine ⟨actual.1, actual.2.trans ?_⟩
  rewrite [wordStart]
  rfl

/-- Adjacent retained physical fields meet at their genuine original finite-word endpoint.

The original interval chain identifies the same base time. The next finite
normalizer starts at one, and the already saved prefix recurrence supplies
its coframe input. The current original frame then recovers identical
physical vectors, retaining both original quotient domains and fields.
-/
theorem Fields.continuous {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial)
    (first last : Index bank) (adjacent : first.val + 1 = last.val) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (baseDefined : base.Defined ⟨(reading.entry last).interval.start, 0⟩)
    (firstDefined : (normalizers.get first).val.Defined
      (Point.environment (⟨(reading.entry first).interval.finish, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨(reading.entry last).interval.start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨(reading.entry last).interval.start, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor =
      density.eval (Point.environment (base.eval ⟨(reading.entry last).interval.start, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨(reading.entry last).interval.start, 0⟩)))
    (target : RationalFunction 2)
    (targetOriginal : target = Step.Coframe.normalizerTarget metric base data.form.matrix.a)
    (count : Nat)
    (normalizerOriginal : (normalizers.get last).val = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1))) :
    (fields.get first).horizontal.curve.denominatorAt (reading.entry first).interval.finish ≠ 0 ∧
      (fields.get last).horizontal.curve.denominatorAt (reading.entry last).interval.start ≠ 0 ∧
      (fields.get first).horizontal.curve.point (reading.entry first).interval.finish =
        (fields.get last).horizontal.curve.point (reading.entry last).interval.start := by
  have bound : first.val + 1 < bank.entries.length := adjacent.trans_lt last.isLt
  have meeting := chain.adjacent first.val (by rewrite [Map.length_map]; exact bound)
  rewrite [Map.getElem_map Entry.interval bank.entries first.val first.isLt _,
    Map.getElem_map Entry.interval bank.entries (first.val + 1) bound _] at meeting
  have sameIndex : (⟨first.val + 1, bound⟩ : Index bank) = last := Fin.ext adjacent
  change (reading.entry first).interval.finish = (reading.entry ⟨first.val + 1, bound⟩).interval.start at meeting
  rewrite [sameIndex] at meeting
  have domain := RationalFunction.defined_congr (normalizers.get first).val
    (Point.environment (⟨(reading.entry first).interval.finish, 0⟩ : Point Rational))
    (Point.environment (⟨(reading.entry last).interval.start, 0⟩ : Point Rational))
    (fun direction => congrArg (fun time : Rational => Point.environment (⟨time, 0⟩ : Point Rational) direction)
      meeting) firstDefined
  have firstPoint := fields.point factor reading normalizers rotations initial first
    (reading.entry last).interval.start baseDefined domain data parameterMap frame densityOriginal densityDefined
  have lastPoint := fields.start factor reading normalizers rotations initial last baseDefined
    data parameterMap frame densityOriginal densityDefined target targetOriginal count normalizerOriginal
  have word := (congrArg (fun time : Rational => reading.point first time) meeting.symm).trans
    (reading.point_finish first)
  have indices := reading.physicalPrefix_congr (first.val + 1) last.val first.isLt last.isLt.le adjacent
  have wordPoint := word.trans indices
  have framed := firstPoint.2.trans
    ((congrArg (fun coordinate : Canonical =>
      let actual := Quadratic.multiply parameter coordinate ⟨initial.x, initial.y⟩
      (⟨actual.re, actual.im⟩ : Point Rational)) wordPoint).trans lastPoint.2.symm)
  have recovered := congrArg (Point.Vector.transform frame.map.inverse.matrix) framed
  rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at recovered
  have samePoint := Gaussian.Basic.ext (congrArg Point.x recovered) (congrArg Point.y recovered)
  have pointAt := congrArg (fun time : Rational => (fields.get first).horizontal.curve.point time) meeting
  have denominatorAt := congrArg (fun time : Rational => (fields.get first).horizontal.curve.denominatorAt time) meeting
  exact ⟨fun zero => firstPoint.1 (denominatorAt.symm.trans zero), lastPoint.1, pointAt.trans samePoint⟩

/-- Each actual saved endpoint factor has the square norm of its same retained scalar row.

The original Cayley cache has unit norm. The actual normalizer map and
product-curve equations supply the factor reading; no conformal ratio or
prescribed endpoint norm is assumed.
-/
theorem Normalizers.factor_norm (reading : Path bank) (normalizers : Normalizers reading)
    (index : Index bank) (positive : 0 < parameter)
    (defined : (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))) :
    (⟨(reading.entry index).physical.re, (reading.entry index).physical.im⟩ : Pair Rational parameter).norm =
      (normalizers.get index).val.eval
        (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) ^ 2 := by
  have rotationDomain : (reading.entry index).values.rotation.denominatorAt (reading.entry
    index).interval.finish ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive _ _ _
  have scalar := (reading.entry index).values.point_of_scalar (normalizers.get index).val
    (normalizers.get index).property (reading.entry index).interval.finish defined rotationDomain
  have unit := (reading.entry index).quadratic_rotation_norm positive
  change (⟨((reading.entry index).values.curve.point (reading.entry index).interval.finish).re,
    ((reading.entry index).values.curve.point (reading.entry index).interval.finish).im⟩ :
      Pair Rational parameter).norm = _
  rewrite [scalar.2]
  calc
    _ = (normalizers.get index).val.eval
        (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) ^ 2 *
        (⟨(reading.entry index).rotation.re, (reading.entry index).rotation.im⟩ : Pair Rational parameter).norm := by
      dsimp only [Entry.rotation, Pair.norm, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
      ring1
    _ = _ := by rewrite [unit]; ring1

/-- Genuine positive finite normalizer readings certify nonzero norms of the original saved factor word.

The proof follows original list membership only to its retained bounded
occurrence. It constructs no runtime lookup, replay or inverse field.
-/
theorem Normalizers.reverse_cancel (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter) (actual : Cached.Reversal bank.cached)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))) :
    Quadratic.multiply parameter actual.product bank.cached.physicalProduct = 1 := by
  apply actual.cancel
  intro value member
  have present := bank.cached.physicalFactors_eq ▸ member
  rcases Map.mem_map.mp present with ⟨entry, retained, same⟩
  rcases Membership.getElem_of_mem retained with ⟨coordinate, bound, original⟩
  let index : Index bank := ⟨coordinate, bound⟩
  have source : reading.entry index = entry := original
  have factorOriginal := (congrArg Entry.physical source).trans same
  have normOriginal := normalizers.factor_norm reading index positive (defined index)
  have nonzero :
      (⟨(reading.entry index).physical.re, (reading.entry index).physical.im⟩ : Pair Rational parameter).norm ≠ 0 := by
    rewrite [normOriginal]
    exact ((Arithmetic.exact_rational_sq_pos (normalizerPositive index).ne').trans_eq (by ring1)).ne'
  intro zero
  apply nonzero
  exact (congrArg (fun factor : Canonical => (⟨factor.re, factor.im⟩ : Pair Rational parameter).norm)
    factorOriginal).trans zero

/-- The actual initial coframe operand has exactly the norm of its saved prefix times the original input norm. -/
theorem coframeInitial_norm (reading : Path bank) (index : Index bank) (initial : Point Rational) :
    (⟨(reading.coframeInitial index initial).x, (reading.coframeInitial index initial).y⟩ :
      Pair Rational parameter).norm =
      (⟨(reading.physicalPrefix index.val index.isLt.le).re,
        (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm *
          (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm := by
  change (⟨(Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
    ⟨initial.x, initial.y⟩).re,
      (Quadratic.multiply parameter (reading.physicalPrefix index.val index.isLt.le)
        ⟨initial.x, initial.y⟩).im⟩ : Pair Rational parameter).norm = _
  rewrite [Quadratic.multiply_pair, Pair.norm_mul]
  rfl

/-- Genuine scalar endpoint bounds pay every same saved chronological prefix norm.

The bound follows the original prefix recurrence, retaining the original
finite index and stored factors. Each factor norm comes from its actual
normalizer row and unit Cayley geometry, rather than a supplied transport
or metric-preservation bound.
-/
theorem Normalizers.prefix_norm_le (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter) (upper : Rational) (upperNonnegative : 0 ≤ upper)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (bounded : ∀ index : Index bank, (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) ^ 2 ≤ upper) :
    ∀ (count : Nat) (bound : count ≤ bank.entries.length),
      (⟨(reading.physicalPrefix count bound).re, (reading.physicalPrefix count bound).im⟩ :
        Pair Rational parameter).norm ≤ upper ^ count
  | 0, _ => by
      rewrite [reading.physicalPrefix_zero]
      change (1 : Rational) * 1 + parameter * 0 * 0 ≤ 1
      rewrite [show (1 : Rational) * 1 + parameter * 0 * 0 = 1 by ring1]
      exact Fraction.Order.Basic.le_refl _
  | count + 1, bound => by
      let index : Index bank := ⟨count, bound⟩
      have previousBound : count ≤ bank.entries.length := (Nat.le_succ count).trans bound
      have previous := normalizers.prefix_norm_le reading positive upper upperNonnegative defined bounded
        count previousBound
      have next := (normalizers.factor_norm reading index positive (defined index)).trans_le (bounded index)
      have recurrence := reading.physicalPrefix_succ index
      calc
        _ = (⟨(Quadratic.multiply parameter (reading.physicalPrefix count previousBound)
            (reading.entry index).physical).re,
          (Quadratic.multiply parameter (reading.physicalPrefix count previousBound)
            (reading.entry index).physical).im⟩ : Pair Rational parameter).norm :=
          congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational parameter).norm) recurrence
        _ = (⟨(reading.physicalPrefix count previousBound).re,
            (reading.physicalPrefix count previousBound).im⟩ : Pair Rational parameter).norm *
            (⟨(reading.entry index).physical.re, (reading.entry index).physical.im⟩ : Pair Rational
              parameter).norm := by
          rewrite [Quadratic.multiply_pair, Pair.norm_mul]
          rfl
        _ ≤ upper ^ count * upper := Arithmetic.mul_le_mul_direct previous next
          (Pair.norm_nonneg positive.le _) (Arithmetic.pow_nonneg_direct upperNonnegative count)
        _ = _ := (pow_succ upper count).symm

/-- Original scalar payments bound the actual finite physical field in its varying pointwise metric.

The same saved prefix norm bounds accumulated amplification, and the current
scalar bounds this occurrence. The actual retained coframe is used at the
query point; no constant metric, desired metric preservation or supplied
field estimate defines the construction.
-/
theorem Fields.metric_le {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank) (time : Rational)
    (upper : Rational) (upperNonnegative : 0 ≤ upper)
    (endpointDefined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (endpointBound : ∀ index : Index bank, (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) ^ 2 ≤ upper)
    (currentUpper : Rational)
    (currentBound : (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 ≤
      currentUpper)
    (baseDefined : base.Defined ⟨time, 0⟩)
    (normalizerDefined : (normalizers.get index).val.Defined (Point.environment (⟨time, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩))) :
    data.form.matrix.a * data.form.quadrance
      ⟨((fields.get index).horizontal.curve.point time).re,
        ((fields.get index).horizontal.curve.point time).im⟩ ≤
      (currentUpper * upper ^ index.val) * (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm := by
  have mapOriginal : (rotations.get index).val =
      ((preparations.get index).cast (reading.entry index).values.rotation_eq).rationalMap 0 :=
    (rotations.get index).property.trans
      ((preparations.get index).rationalMap_cast (reading.entry index).values.rotation_eq 0).symm
  have actual := (fields.get index).metric factor (normalizers.get index).val
    (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
    ((preparations.get index).cast (reading.entry index).values.rotation_eq) (rotations.get index).val mapOriginal
    (reading.coframeInitial index initial) time baseDefined normalizerDefined data parameterMap frame
    densityOriginal densityDefined
  have prefixBound := normalizers.prefix_norm_le reading factor.parameter_positive upper upperNonnegative
    endpointDefined endpointBound index.val index.isLt.le
  have currentNonnegative := (Arithmetic.sq_nonneg_direct
    ((normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)))).trans currentBound
  have productBound := Arithmetic.mul_le_mul_direct currentBound prefixBound
    (Pair.norm_nonneg factor.parameter_positive.le _) currentNonnegative
  rewrite [reading.coframeInitial_norm index initial] at actual
  apply actual.trans_le
  calc
    _ = ((normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 *
        (⟨(reading.physicalPrefix index.val index.isLt.le).re,
          (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm) *
          (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm := (mul_assoc _ _ _).symm
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct productBound
      (Pair.norm_nonneg factor.parameter_positive.le _)

/-- The first retained finite-Newton field starts at its original native vector through the genuine initial coframe. -/
theorem Fields.initial {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations)
    (first : Index bank) (firstZero : first.val = 0)
    (baseDefined : base.Defined ⟨(reading.entry first).interval.start, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨(reading.entry first).interval.start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨(reading.entry first).interval.start, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor =
      density.eval (Point.environment (base.eval ⟨(reading.entry first).interval.start, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨(reading.entry first).interval.start, 0⟩)))
    (target : RationalFunction 2)
    (targetOriginal : target = Step.Coframe.normalizerTarget metric base data.form.matrix.a)
    (count : Nat)
    (normalizerOriginal : (normalizers.get first).val = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)))
    (vector : Point Rational)
    (fields : Fields reading metric density normalizers rotations (Point.Vector.transform frame.map.matrix vector)) :
    (fields.get first).horizontal.curve.denominatorAt (reading.entry first).interval.start ≠ 0 ∧
      (fields.get first).horizontal.curve.point (reading.entry first).interval.start = ⟨vector.x, vector.y⟩ := by
  have actual := fields.start factor reading normalizers rotations (Point.Vector.transform frame.map.matrix vector)
    first baseDefined data parameterMap frame densityOriginal densityDefined target targetOriginal count
      normalizerOriginal
  have before := reading.physicalPrefix_congr first.val 0 first.isLt.le (Nat.zero_le _) firstZero
  have initialPoint : reading.coframeInitial first (Point.Vector.transform frame.map.matrix vector) =
      Point.Vector.transform frame.map.matrix vector := by
    dsimp only [coframeInitial]
    rewrite [before, reading.physicalPrefix_zero]
    apply Point.ext
    · change 1 * (Point.Vector.transform frame.map.matrix vector).x -
        parameter * 0 * (Point.Vector.transform frame.map.matrix vector).y = _
      ring1
    · change 1 * (Point.Vector.transform frame.map.matrix vector).y +
        0 * (Point.Vector.transform frame.map.matrix vector).x = _
      ring1
  have framed := actual.2.trans initialPoint
  have recovered := congrArg (Point.Vector.transform frame.map.inverse.matrix) framed
  rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at recovered
  exact ⟨actual.1, Gaussian.Basic.ext (congrArg Point.x recovered) (congrArg Point.y recovered)⟩

/-- The same computed coordinate product cancellation recovers an arbitrary original coframe vector. -/
private theorem coordinate_action_cancel (parameter : Rational) (before after value : Canonical)
    (original : Quadratic.multiply parameter before after = 1) :
    Quadratic.multiply parameter before (Quadratic.multiply parameter after value) = value := by
  have first := congrArg Gaussian.Basic.re original
  have last := congrArg Gaussian.Basic.im original
  change before.re * after.re - parameter * before.im * after.im = 1 at first
  change before.re * after.im + before.im * after.re = 0 at last
  apply Gaussian.Basic.ext
  · change before.re * (after.re * value.re - parameter * after.im * value.im) -
      parameter * before.im * (after.re * value.im + after.im * value.re) = value.re
    calc
      _ = (before.re * after.re - parameter * before.im * after.im) * value.re -
          parameter * (before.re * after.im + before.im * after.re) * value.im := by ring1
      _ = _ := by rewrite [first, last]; ring1
  · change before.re * (after.re * value.im + after.im * value.re) +
      before.im * (after.re * value.re - parameter * after.im * value.im) = value.im
    calc
      _ = (before.re * after.re - parameter * before.im * after.im) * value.im +
          (before.re * after.im + before.im * after.re) * value.re := by ring1
      _ = _ := by rewrite [first, last]; ring1

/-- Reversing the actual saved factors recovers the same original coframe input.

The genuine positive normalizer readings certify the inverses. This result
uses the retained forward word and its computed reversal, not an independently
recomputed backward Newton word.
-/
theorem Normalizers.reverse_action (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter) (actual : Cached.Reversal bank.cached)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))) (value : Canonical) :
    Quadratic.multiply parameter actual.product (Quadratic.multiply parameter bank.cached.physicalProduct value)
      = value :=
  coordinate_action_cancel parameter actual.product bank.cached.physicalProduct value
    (normalizers.reverse_cancel reading positive actual defined normalizerPositive)

/-- The computed reverse factor word recovers the original input from the genuine physical endpoint coframe.

The original chain locates that endpoint in the same bounded last occurrence.
Its actual quotient domain and varying metric frame supply the physical
reading; no endpoint transport equality or desired inverse map is assumed.
-/
theorem Fields.reverse_endpoint {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank)
    (last : index.val + 1 = bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (actual : Cached.Reversal bank.cached)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (normalizerPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (baseDefined : base.Defined ⟨finish, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨finish, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨finish, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨finish, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨finish, 0⟩))) :
    (fields.get index).horizontal.curve.denominatorAt finish ≠ 0 ∧
      Quadratic.multiply parameter actual.product
        (let current := Point.Vector.transform frame.map.matrix
          ⟨((fields.get index).horizontal.curve.point finish).re,
            ((fields.get index).horizontal.curve.point finish).im⟩;
          (⟨current.x, current.y⟩ : Canonical)) = ⟨initial.x, initial.y⟩ := by
  have endpoint := chain.last_finish index.val (by rewrite [Map.length_map]; exact index.isLt)
    (by rewrite [Map.length_map]; exact last)
  rewrite [Map.getElem_map Entry.interval bank.entries index.val index.isLt _] at endpoint
  change (reading.entry index).interval.finish = finish at endpoint
  have domain := RationalFunction.defined_congr (normalizers.get index).val
    (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
    (Point.environment (⟨finish, 0⟩ : Point Rational))
    (fun direction => congrArg (fun time : Rational => Point.environment (⟨time, 0⟩ : Point Rational) direction)
      endpoint) (defined index)
  have current := fields.point factor reading normalizers rotations initial index finish baseDefined domain
    data parameterMap frame densityOriginal densityDefined
  have lastWord := reading.quadratic_endpoint index last start finish chain
  have framed := current.2.trans
    (congrArg (fun coordinate : Canonical =>
      let value := Quadratic.multiply parameter coordinate ⟨initial.x, initial.y⟩
      (⟨value.re, value.im⟩ : Point Rational)) lastWord)
  refine ⟨current.1, ?_⟩
  have point := congrArg (fun value : Point Rational => (⟨value.x, value.y⟩ : Canonical)) framed
  dsimp only at point ⊢
  rewrite [point]
  exact normalizers.reverse_action reading factor.parameter_positive actual defined normalizerPositive _

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.List
open Purelib.Algebra
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Integration.Partition (Interval)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}
  {firstNormalizerFamily secondNormalizerFamily : Rational → RationalMap}
  {firstBank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) firstNormalizerFamily}
  {secondBank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) secondNormalizerFamily}

/-- The same saved terminal coordinate product acts on the retained initial coframe vector. -/
@[expose] def coframeEndpoint (_reading : Path bank) (initial : Point Rational) : Point Rational :=
  let coordinate := Quadratic.multiply parameter bank.cached.physicalProduct ⟨initial.x, initial.y⟩
  ⟨coordinate.re, coordinate.im⟩

/-- The actual terminal coframe norm is the saved product norm times the original input norm. -/
theorem coframeEndpoint_norm (reading : Path bank) (initial : Point Rational) :
    (⟨(reading.coframeEndpoint initial).x, (reading.coframeEndpoint initial).y⟩ : Pair Rational parameter).norm =
      (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ : Pair Rational parameter).norm *
        (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm := by
  change (⟨(Quadratic.multiply parameter bank.cached.physicalProduct ⟨initial.x, initial.y⟩).re,
    (Quadratic.multiply parameter bank.cached.physicalProduct ⟨initial.x, initial.y⟩).im⟩ :
      Pair Rational parameter).norm = _
  rewrite [Quadratic.multiply_pair, Pair.norm_mul]
  rfl

/-- The retained final physical field realizes its same saved word product in the actual endpoint frame.

The interval chain identifies the original last occurrence. The same scalar,
rotation, field and quotient-domain caches remain operands; the endpoint
frame belongs to the genuine varying metric rather than a fixed face form.
-/
theorem Fields.endpoint {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations) (initial : Point Rational)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank)
    (last : index.val + 1 = bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (baseDefined : base.Defined ⟨finish, 0⟩)
    (normalizerDefined : (normalizers.get index).val.Defined (Point.environment (⟨finish, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨finish, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨finish, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨finish, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨finish, 0⟩))) :
    (fields.get index).horizontal.curve.denominatorAt finish ≠ 0 ∧
      Point.Vector.transform frame.map.matrix
        ⟨((fields.get index).horizontal.curve.point finish).re,
          ((fields.get index).horizontal.curve.point finish).im⟩ = reading.coframeEndpoint initial := by
  have actual := fields.point factor reading normalizers rotations initial index finish baseDefined
    normalizerDefined data parameterMap frame densityOriginal densityDefined
  refine ⟨actual.1, actual.2.trans ?_⟩
  rewrite [reading.quadratic_endpoint index last start finish chain]
  rfl

/-- Two original saved physical words meet when the second adopts the first terminal coframe input.

The first interval chain and the second finite normalizer determine the same
join. Both physical curves retain their own caches and quotient domains;
the actual common metric frame derives native endpoint agreement.
-/
theorem Fields.join {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (left : Path firstBank) (right : Path secondBank)
    (leftNormalizers : Normalizers left) (rightNormalizers : Normalizers right)
    {leftPreparations : Preparations left} {rightPreparations : Preparations right}
    (leftRotations : Rotations left leftPreparations) (rightRotations : Rotations right rightPreparations)
    (initial : Point Rational)
    (leftFields : Fields left metric density leftNormalizers leftRotations initial)
    (rightFields : Fields right metric density rightNormalizers rightRotations (left.coframeEndpoint initial))
    (last : Index firstBank) (lastOriginal : last.val + 1 = firstBank.entries.length)
    (first : Index secondBank) (firstZero : first.val = 0) (start : Rational)
    (chain : Interval.Chain start (right.entry first).interval.start (firstBank.entries.map Entry.interval))
    (baseDefined : base.Defined ⟨(right.entry first).interval.start, 0⟩)
    (leftDefined : (leftNormalizers.get last).val.Defined
      (Point.environment (⟨(right.entry first).interval.start, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨(right.entry first).interval.start, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨(right.entry first).interval.start, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor =
      density.eval (Point.environment (base.eval ⟨(right.entry first).interval.start, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨(right.entry first).interval.start, 0⟩)))
    (target : RationalFunction 2)
    (targetOriginal : target = Step.Coframe.normalizerTarget metric base data.form.matrix.a)
    (count : Nat)
    (normalizerOriginal : (rightNormalizers.get first).val = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1))) :
    (left.entry last).interval.finish = (right.entry first).interval.start ∧
      (leftFields.get last).horizontal.curve.denominatorAt (left.entry last).interval.finish ≠ 0 ∧
      (rightFields.get first).horizontal.curve.denominatorAt (right.entry first).interval.start ≠ 0 ∧
      (leftFields.get last).horizontal.curve.point (left.entry last).interval.finish =
        (rightFields.get first).horizontal.curve.point (right.entry first).interval.start := by
  have before := leftFields.endpoint factor left leftNormalizers leftRotations initial last lastOriginal start
    (right.entry first).interval.start chain baseDefined leftDefined data parameterMap frame
    densityOriginal densityDefined
  have after := rightFields.start factor right rightNormalizers rightRotations (left.coframeEndpoint initial)
    first baseDefined data parameterMap frame densityOriginal densityDefined target targetOriginal count
    normalizerOriginal
  have prefixOriginal := right.physicalPrefix_congr first.val 0 first.isLt.le (Nat.zero_le _) firstZero
  have inputOriginal : right.coframeInitial first (left.coframeEndpoint initial) = left.coframeEndpoint initial := by
    dsimp only [coframeInitial]
    rewrite [prefixOriginal, right.physicalPrefix_zero]
    apply Point.ext
    · change 1 * _ - parameter * 0 * _ = _; ring1
    · change 1 * _ + 0 * _ = _; ring1
  have framed := before.2.trans (inputOriginal.symm.trans after.2.symm)
  have recovered := congrArg (Point.Vector.transform frame.map.inverse.matrix) framed
  rewrite [Point.Vector.transform_inverse_after, Point.Vector.transform_inverse_after] at recovered
  have endpoint := chain.last_finish last.val (by rewrite [Map.length_map]; exact last.isLt)
    (by rewrite [Map.length_map]; exact lastOriginal)
  rewrite [Map.getElem_map Entry.interval firstBank.entries last.val last.isLt _] at endpoint
  change (left.entry last).interval.finish = (right.entry first).interval.start at endpoint
  refine ⟨endpoint, ?_, after.1, ?_⟩
  · exact fun zero => before.1 ((congrArg
      (fun time => (leftFields.get last).horizontal.curve.denominatorAt time) endpoint).symm.trans zero)
  · exact (congrArg (fun time => (leftFields.get last).horizontal.curve.point time) endpoint).trans
      (Gaussian.Basic.ext (congrArg Point.x recovered) (congrArg Point.y recovered))

/-- The saved coordinate actions compose without refolding either original factor list. -/
theorem coframeEndpoint_compose (left : Path firstBank) (right : Path secondBank) (initial : Point Rational) :
    right.coframeEndpoint (left.coframeEndpoint initial) =
      let coordinate := Quadratic.multiply parameter
        (Quadratic.multiply parameter secondBank.cached.physicalProduct firstBank.cached.physicalProduct)
        ⟨initial.x, initial.y⟩
      (⟨coordinate.re, coordinate.im⟩ : Point Rational) := by
  apply Point.ext <;> dsimp only [coframeEndpoint, Quadratic.multiply,
    Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- The second retained endpoint realizes the ordered two-word product in its genuine final frame. -/
theorem Fields.compose_endpoint {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (left : Path firstBank) (right : Path secondBank)
    (rightNormalizers : Normalizers right) {rightPreparations : Preparations right}
    (rightRotations : Rotations right rightPreparations) (initial : Point Rational)
    (rightFields : Fields right metric density rightNormalizers rightRotations (left.coframeEndpoint initial))
    (last : Index secondBank) (lastOriginal : last.val + 1 = secondBank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (secondBank.entries.map Entry.interval))
    (baseDefined : base.Defined ⟨finish, 0⟩)
    (normalizerDefined : (rightNormalizers.get last).val.Defined
      (Point.environment (⟨finish, 0⟩ : Point Rational)))
    {admitted : metric.Admitted (base.eval ⟨finish, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨finish, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨finish, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨finish, 0⟩))) :
    (rightFields.get last).horizontal.curve.denominatorAt finish ≠ 0 ∧
      Point.Vector.transform frame.map.matrix
        ⟨((rightFields.get last).horizontal.curve.point finish).re,
          ((rightFields.get last).horizontal.curve.point finish).im⟩ =
        let coordinate := Quadratic.multiply parameter
          (Quadratic.multiply parameter secondBank.cached.physicalProduct firstBank.cached.physicalProduct)
          ⟨initial.x, initial.y⟩
        (⟨coordinate.re, coordinate.im⟩ : Point Rational) := by
  have actual := rightFields.endpoint factor right rightNormalizers rightRotations (left.coframeEndpoint initial)
    last lastOriginal start finish chain baseDefined normalizerDefined data parameterMap frame
    densityOriginal densityDefined
  exact ⟨actual.1, actual.2.trans (coframeEndpoint_compose left right initial)⟩

/-- Original consecutive scalar increments telescope through the existing finite sum. -/
private theorem metric_telescope : ∀ count (energy : Fin (count + 1) → Rational)
    (budget : Fin count → Rational),
    (∀ index, 0 ≤ energy index.succ - energy index.castSucc ∧
      energy index.succ - energy index.castSucc ≤ budget index) →
    0 ≤ energy (Fin.last count) - energy 0 ∧
      energy (Fin.last count) - energy 0 ≤ FiniteSum.Fin.sumFin budget
  | 0, energy, _, _ => by
      change 0 ≤ energy 0 - energy 0 ∧ energy 0 - energy 0 ≤ 0
      rewrite [show energy 0 - energy 0 = 0 by ring1]
      exact ⟨Fraction.Order.Basic.le_refl _, Fraction.Order.Basic.le_refl _⟩
  | count + 1, energy, budget, paid => by
      have tail := metric_telescope count (fun index => energy index.succ)
        (fun index => budget index.succ) (fun index => paid index.succ)
      have first := paid 0
      have nonnegative := Arithmetic.add_le_add_direct first.1 tail.1
      have upper := Arithmetic.add_le_add_direct first.2 tail.2
      have reading : energy (Fin.last (count + 1)) - energy 0 =
          (energy 1 - energy 0) + (energy (Fin.last (count + 1)) - energy 1) := by ring1
      rewrite [Purelib.Algebra.FiniteSum.Fin.sumFin_succ]
      exact ⟨(show 0 + 0 = (0 : Rational) by ring1).symm.trans_le
        (nonnegative.trans_eq reading.symm), reading.trans_le upper⟩

/-- A retained scalar residual gives the corresponding upper bound on its same square. -/
private theorem square_le_of_residual (value target budget : Rational) (paid : value - target ≤ budget) :
    value ≤ target + budget := by
  have translated := Arithmetic.add_le_add_direct paid (Fraction.Order.Basic.le_refl target)
  exact (show value = (value - target) + target by ring1).trans_le (translated.trans_eq (by ring1))

/-- The same positive coefficient recovers an unweighted metric reading from its actual weighted value. -/
private theorem metric_division (a value next : Rational) (positive : 0 < a) (original : a * value = next) :
    value = next / a := by
  apply Fraction.Field.mul_right_cancel_of_ne positive.ne'
  rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  exact (show value * a = a * value by ring1).trans original

/-- Scalar endpoint weight recurrences retain the original common input factor. -/
private theorem metric_weight (normalizer before after weight : Rational)
    (original : after = before * normalizer) : normalizer * (before * weight) = after * weight := by
  rewrite [original]
  ring1

/-- A genuine starting frame identifies the initial coframe norm with its original metric quadrance. -/
private theorem initial_metric_norm {form : Gram Rational}
    {parameterMap : Pair.ParameterMap Rational form.determinant parameter}
    (frame : Gram.Frame form parameterMap (⟨1, 0⟩ : Point Rational)) (initial vector : Point Rational)
    (original : initial = Point.Vector.transform frame.map.matrix vector) :
    (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm = form.matrix.a * form.quadrance vector := by
  have reading := frame.pairing vector vector
  have quadrance : frame.quadrance = form.matrix.a := by
    rewrite [frame.quadrance_eq]
    dsimp only [Gram.quadrance, Gram.pairing]
    ring1
  rewrite [quadrance] at reading
  rewrite [original]
  exact reading

/-- Genuine finite Newton payments bound the actual whole-word unweighted metric error.

The supplied endpoint table reads each original interval's start and finish.
The same retained metric datums, frames, normalizers, targets and refinement
certificates pay each physical row. Their increments telescope through the
existing finite sum; saved prefix bounds pay the original coframe weights.
No metric-preservation or physical-field error is supplied as a premise.
-/
theorem Fields.metric_error_le {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations)
    (times : Fin (bank.entries.length + 1) → Rational)
    (starts : ∀ index : Index bank, times index.castSucc = (reading.entry index).interval.start)
    (finishes : ∀ index : Index bank, times index.succ = (reading.entry index).interval.finish)
    (baseDefined : ∀ index, base.Defined ⟨times index, 0⟩)
    (admitted : ∀ index, metric.Admitted (base.eval ⟨times index, 0⟩))
    (data : (index : Fin (bank.entries.length + 1)) →
      Field.Differential metric (base.eval ⟨times index, 0⟩) (admitted index))
    (parameterMaps : (index : Fin (bank.entries.length + 1)) →
      Pair.ParameterMap Rational (data index).form.determinant parameter)
    (frames : (index : Fin (bank.entries.length + 1)) →
      Gram.Frame (data index).form (parameterMaps index) (⟨1, 0⟩ : Point Rational))
    (densityOriginal : ∀ index, (parameterMaps index).factor =
      density.eval (Point.environment (base.eval ⟨times index, 0⟩)))
    (densityDefined : ∀ index, density.Defined (Point.environment (base.eval ⟨times index, 0⟩)))
    (targets : Index bank → RationalFunction 2)
    (targetOriginal : ∀ index, targets index =
      Step.Coframe.normalizerTarget metric base (data index.castSucc).form.matrix.a)
    (counts : Index bank → Nat) (residualBudgets defectBudgets : Index bank → Rational)
    (paid : ∀ index, RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨times index.succ, 0⟩ : Point Rational)) (targets index)
      (normalizers.get index).val (residualBudgets index) (defectBudgets index))
    (floor : Rational) (floorPositive : 0 < floor)
    (floorBound : ∀ index : Index bank, floor ≤ (data index.succ).form.matrix.a)
    (upper : Rational) (upperNonnegative : 0 ≤ upper)
    (targetBound : ∀ index, (targets index).eval
      (Point.environment (⟨times index.succ, 0⟩ : Point Rational)) +
        quarterRadius (residualBudgets index) (counts index) ≤ upper)
    (initial vector : Point Rational)
    (initialOriginal : initial = Point.Vector.transform (frames 0).map.matrix vector)
    (fields : Fields reading metric density normalizers rotations initial)
    (last : Index bank) (lastOriginal : last.val + 1 = bank.entries.length) :
    let weight := (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm
    let actual := (data (Fin.last bank.entries.length)).form.quadrance
      ⟨((fields.get last).horizontal.curve.point (times (Fin.last bank.entries.length))).re,
        ((fields.get last).horizontal.curve.point (times (Fin.last bank.entries.length))).im⟩
    0 ≤ actual - (data 0).form.quadrance vector ∧
      actual - (data 0).form.quadrance vector ≤
        FiniteSum.Fin.sumFin (fun index : Index bank =>
          ((upper ^ index.val * weight) / floor) * quarterRadius (residualBudgets index) (counts index)) := by
  let weight := (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm
  let energy (index : Fin (bank.entries.length + 1)) : Rational :=
    ((⟨(reading.physicalPrefix index.val (Nat.le_of_lt_succ index.isLt)).re,
      (reading.physicalPrefix index.val (Nat.le_of_lt_succ index.isLt)).im⟩ : Pair Rational parameter).norm *
        weight) / (data index).form.matrix.a
  have endpointDefined (index : Index bank) : (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) := by
    exact (finishes index) ▸ (paid index).1
  have endpointBound (index : Index bank) : (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) ^ 2 ≤ upper := by
    have actual := (square_le_of_residual _ _ _ (paid index).2.2.1.2).trans (targetBound index)
    exact (finishes index) ▸ actual
  have prefixPaid := normalizers.prefix_norm_le reading factor.parameter_positive upper upperNonnegative
    endpointDefined endpointBound
  have row (index : Index bank) :
      let value := (data index.succ).form.quadrance
        ⟨((fields.get index).horizontal.curve.point (times index.succ)).re,
          ((fields.get index).horizontal.curve.point (times index.succ)).im⟩
      value = energy index.succ ∧ 0 ≤ energy index.succ - energy index.castSucc ∧
        energy index.succ - energy index.castSucc ≤
          ((upper ^ index.val * weight) / floor) * quarterRadius (residualBudgets index) (counts index) := by
    have startOriginal := starts index
    have mapOriginal : (rotations.get index).val =
        ((preparations.get index).cast (reading.entry index).values.rotation_eq).rationalMap 0 :=
      (rotations.get index).property.trans
        ((preparations.get index).rationalMap_cast (reading.entry index).values.rotation_eq 0).symm
    have initialWeight := reading.coframeInitial_norm index initial
    have metricReading := (fields.get index).metric factor (normalizers.get index).val
      (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
      ((preparations.get index).cast (reading.entry index).values.rotation_eq) (rotations.get index).val mapOriginal
      (reading.coframeInitial index initial) (times index.succ) (baseDefined index.succ) (paid index).1
      (data index.succ) (parameterMaps index.succ) (frames index.succ)
      (densityOriginal index.succ) (densityDefined index.succ)
    have startCoefficient : metric.xx.eval (Point.environment (base.eval
        (⟨(reading.entry index).interval.start, 0⟩ : Point Rational))) = (data index.castSucc).form.matrix.a := by
      have coefficientReading := congrArg (fun form : Gram Rational => form.matrix.a)
        (data index.castSucc).form_eq
      exact (congrArg (fun time : Rational => metric.xx.eval
        (Point.environment (base.eval (⟨time, 0⟩ : Point Rational)))) startOriginal).symm.trans
          coefficientReading.symm
    have increment := (fields.get index).metric_error_le factor (normalizers.get index).val
      (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
      ((preparations.get index).cast (reading.entry index).values.rotation_eq) (rotations.get index).val mapOriginal
      (reading.coframeInitial index initial) (times index.succ) (baseDefined index.succ)
      (metric.xx.eval (Point.environment (base.eval (⟨(reading.entry index).interval.start, 0⟩ : Point Rational))))
      ((data index.castSucc).positive.1.trans_eq startCoefficient.symm) (targets index)
      ((targetOriginal index).trans (congrArg (Step.Coframe.normalizerTarget metric base) startCoefficient.symm))
      (counts index) (residualBudgets index) (defectBudgets index) (paid index)
      (data index.succ) (parameterMaps index.succ) (frames index.succ)
      (densityOriginal index.succ) (densityDefined index.succ) floor floorPositive (floorBound index)
    rewrite [startCoefficient] at increment
    have recurrence := reading.physicalPrefix_succ index
    have nextNorm := congrArg
      (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational parameter).norm) recurrence
    rewrite [Quadratic.multiply_pair, Pair.norm_mul] at nextNorm
    have factorNorm := normalizers.factor_norm reading index factor.parameter_positive (endpointDefined index)
    rewrite [factorNorm, ← finishes index] at nextNorm
    rewrite [initialWeight] at metricReading increment
    have currentReading := metric_division _ _ _ (data index.succ).positive.1
      (metricReading.trans (metric_weight _ _ _ weight nextNorm))
    change _ = energy index.succ at currentReading
    have prefixBound := Arithmetic.mul_le_mul_of_nonneg_right_direct
      (prefixPaid index.val index.isLt.le) (Pair.norm_nonneg factor.parameter_positive.le ⟨initial.x, initial.y⟩)
    have scaled := Arithmetic.mul_le_mul_of_nonneg_right_direct prefixBound
      (Fraction.Order.Field.inv_pos_direct floorPositive).le
    have budgetNonnegative := (paid index).2.2.1.1.trans (paid index).2.2.1.2
    have errorPaid := Arithmetic.mul_le_mul_of_nonneg_right_direct scaled budgetNonnegative
    rewrite [← Fraction.Field.div_eq_mul_inv_direct, ← Fraction.Field.div_eq_mul_inv_direct] at errorPaid
    refine ⟨currentReading, ?_, ?_⟩
    · exact currentReading ▸ increment.1
    · exact (currentReading ▸ increment.2).trans errorPaid
  have telescope := metric_telescope bank.entries.length energy
    (fun index : Index bank => ((upper ^ index.val * weight) / floor) *
      quarterRadius (residualBudgets index) (counts index)) (fun index => (row index).2)
  have lastIndex : last.succ = Fin.last bank.entries.length := Fin.ext lastOriginal
  have finalReading := (row last).1
  rewrite [lastIndex] at finalReading
  have initialWeight := initial_metric_norm (frames 0) initial vector initialOriginal
  have initialReading : energy 0 = (data 0).form.quadrance vector := by
    change ((⟨(reading.physicalPrefix 0 (Nat.zero_le _)).re,
      (reading.physicalPrefix 0 (Nat.zero_le _)).im⟩ : Pair Rational parameter).norm * weight) /
        (data 0).form.matrix.a = _
    rewrite [reading.physicalPrefix_zero]
    change ((1 * 1 + parameter * 0 * 0) * weight) / (data 0).form.matrix.a = _
    rewrite [show (1 : Rational) * 1 + parameter * 0 * 0 = 1 by ring1]
    rewrite [Fraction.Field.one_mul,
      show weight = (data 0).form.matrix.a * (data 0).form.quadrance vector from initialWeight]
    exact (metric_division _ _ _ (data 0).positive.1 rfl).symm
  rewrite [← finalReading, initialReading] at telescope
  exact telescope

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}

/-- Adopt a complete scalar row bank, otherwise project the same original materialized source maps once.

The shape certificate concerns each actual retained map. The missing branch
reads its original first coordinate without invoking the normalizer family;
the supplied complete branch returns before all entry/map projections.
-/
def Normalizers.ofValues (reading : Path bank)
    (real : ∀ index : Index bank,
      (reading.entry index).values.normalizerMap.val.y = RationalFunction.constant 0)
    (cached : Option (Normalizers reading) := none) : Normalizers reading :=
  match cached with
  | some actual => actual
  | none => DependentVector.ofFn fun index =>
      let retained := (reading.entry index).values.normalizerMap
      ⟨retained.val.x, retained.property.symm.trans (Point.ext rfl (real index))⟩

/-- A supplied complete scalar bank is returned before projections or construction. -/
theorem Normalizers.ofValues_some (reading : Path bank)
    (real : ∀ index : Index bank,
      (reading.entry index).values.normalizerMap.val.y = RationalFunction.constant 0)
    (actual : Normalizers reading) : ofValues reading real (some actual) = actual := by rfl

/-- The missing scalar bank projects only the same stored maps and retains their exact source equations. -/
theorem Normalizers.ofValues_none (reading : Path bank)
    (real : ∀ index : Index bank,
      (reading.entry index).values.normalizerMap.val.y = RationalFunction.constant 0) :
    ofValues reading real none = DependentVector.ofFn (fun index : Index bank =>
      let retained := (reading.entry index).values.normalizerMap
      (⟨retained.val.x, retained.property.symm.trans (Point.ext rfl (real index))⟩ :
        {value : RationalFunction 2 // normalizerFamily (reading.entry index).interval.start =
          ⟨value, RationalFunction.constant 0⟩})) := by rfl

/-- Each projected scalar cache is the actual stored source map's first rational-function operand. -/
theorem Normalizers.ofValues_get (reading : Path bank)
    (real : ∀ index : Index bank,
      (reading.entry index).values.normalizerMap.val.y = RationalFunction.constant 0) (index : Index bank) :
    ((ofValues reading real none).get index).val = (reading.entry index).values.normalizerMap.val.x := by
  have actual := DependentVector.ofFn_get (fun index : Index bank =>
    let retained := (reading.entry index).values.normalizerMap
    (⟨retained.val.x, retained.property.symm.trans (Point.ext rfl (real index))⟩ :
      {value : RationalFunction 2 // normalizerFamily (reading.entry index).interval.start =
        ⟨value, RationalFunction.constant 0⟩})) index
  exact congrArg Subtype.val actual

/-- Read the exact finite Newton construction from the original normalizer family at an occurrence start.

The family equation concerns the same retained starting coordinate and target. The scalar is the existing
normalizer cache; neither its producer nor any field, path or refinement is rerun.
-/
theorem Normalizers.refine_original (reading : Path bank) (normalizers : Normalizers reading)
    (index : Index bank) (target : RationalFunction 2) (count : Nat)
    (original : (normalizerFamily (reading.entry index).interval.start).x =
      RationalFunction.SquareRoot.refine target count
        (RationalFunction.SquareRoot.step target (RationalFunction.constant 1))) :
    (normalizers.get index).val = RationalFunction.SquareRoot.refine target count
      (RationalFunction.SquareRoot.step target (RationalFunction.constant 1)) := by
  exact (congrArg (fun map : RationalMap => map.x) (normalizers.get index).property).symm.trans original

/-- A preparation column retains each original rotation differential exactly. -/
abbrev Preparations.Original (reading : Path bank) :=
  {actual : Preparations reading // ∀ index, (actual.get index).differential =
    (reading.entry index).values.rotationDifferential}

/-- Adopt original preparation caches before constructing only missing original rotation rows.

Each missing row consumes its same stored rotation differential and
interval endpoints. Saved rows and whole columns carry their genuine
original-differential equations; no derivative or word entry is rebuilt.
-/
def Preparations.prepare (reading : Path bank)
    (rows : DependentVector (fun index : Index bank => Option
      {actual : Prepared (reading.entry index).values.rotation
        (reading.entry index).interval.start (reading.entry index).interval.finish //
          actual.differential = (reading.entry index).values.rotationDifferential}))
    (cached : Option (Preparations.Original reading)) : Preparations.Original reading :=
  match cached with
  | some actual => actual
  | none =>
    let row := fun index : Index bank =>
      match rows.get index with
      | some actual => actual
      | none => ⟨Prepared.ofDifferential (reading.entry index).values.rotationDifferential
          (reading.entry index).interval.start (reading.entry index).interval.finish, rfl⟩
    ⟨DependentVector.ofFn (fun index => (row index).val), by
      intro index
      rewrite (config := {transparency := .default}) [DependentVector.ofFn_get]
      exact (row index).property⟩

/-- A supplied whole original preparation column is adopted literally. -/
theorem Preparations.prepare_some (reading : Path bank)
    (rows : DependentVector (fun index : Index bank => Option
      {actual : Prepared (reading.entry index).values.rotation
        (reading.entry index).interval.start (reading.entry index).interval.finish //
          actual.differential = (reading.entry index).values.rotationDifferential}))
    (actual : Preparations.Original reading) : prepare reading rows (some actual) = actual := by rfl

/-- A supplied original preparation row is retained without running its producer. -/
theorem Preparations.prepare_row (reading : Path bank)
    (rows : DependentVector (fun index : Index bank => Option
      {actual : Prepared (reading.entry index).values.rotation
        (reading.entry index).interval.start (reading.entry index).interval.finish //
          actual.differential = (reading.entry index).values.rotationDifferential}))
    (index : Index bank)
    (actual : {value : Prepared (reading.entry index).values.rotation
      (reading.entry index).interval.start (reading.entry index).interval.finish //
        value.differential = (reading.entry index).values.rotationDifferential})
    (saved : rows.get index = some actual) : (prepare reading rows none).val.get index = actual.val := by
  change (DependentVector.ofFn (fun index : Index bank =>
    (match rows.get index with
      | some actual => actual
      | none => ⟨Prepared.ofDifferential (reading.entry index).values.rotationDifferential
          (reading.entry index).interval.start (reading.entry index).interval.finish, rfl⟩).val)).get index = actual.val
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get, saved]
  rfl

/-- Adopt saved rotation maps or materialize each missing map from its same original preparation.

Each row's existing exact map equation binds it to the supplied
preparation. The whole saved column is returned without reading rows;
missing rows convert only the corresponding retained preparation once.
-/
def Rotations.prepare (reading : Path bank) (preparations : Preparations reading)
    (rows : DependentVector (fun index : Index bank => Option
      {value : RationalMap // value = (preparations.get index).rationalMap 0}))
    (cached : Option (Rotations reading preparations)) : Rotations reading preparations :=
  match cached with
  | some actual => actual
  | none => DependentVector.ofFn fun index =>
      match rows.get index with
      | some actual => actual
      | none => ⟨(preparations.get index).rationalMap 0, rfl⟩

/-- A supplied whole rotation-map column is adopted literally. -/
theorem Rotations.prepare_some (reading : Path bank) (preparations : Preparations reading)
    (rows : DependentVector (fun index : Index bank => Option
      {value : RationalMap // value = (preparations.get index).rationalMap 0}))
    (actual : Rotations reading preparations) : prepare reading preparations rows (some actual) = actual := by rfl

/-- A supplied original rotation-map row is retained without running its producer. -/
theorem Rotations.prepare_row (reading : Path bank) (preparations : Preparations reading)
    (rows : DependentVector (fun index : Index bank => Option
      {value : RationalMap // value = (preparations.get index).rationalMap 0}))
    (index : Index bank) (actual : {value : RationalMap // value = (preparations.get index).rationalMap 0})
    (saved : rows.get index = some actual) : (prepare reading preparations rows none).get index = actual := by
  change (DependentVector.ofFn (fun index : Index bank =>
    match rows.get index with
    | some actual => actual
    | none => ⟨(preparations.get index).rationalMap 0, rfl⟩)).get index = actual
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get, saved]
  rfl

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}

/-- Real radial factors commute with the same original quadratic coordinate multiplication. -/
private theorem radial_product (parameter first last : Rational) (before after : Canonical) :
    Quadratic.multiply parameter ((⟨first, 0⟩ : Canonical) * before) ((⟨last, 0⟩ : Canonical) * after) =
      (⟨first * last, 0⟩ : Canonical) * Quadratic.multiply parameter before after := by
  apply Gaussian.Basic.ext <;>
    dsimp only [Quadratic.multiply, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1

/-- Every saved physical prefix is a positive real multiple of its same original rotation prefix.

The proof reads only the retained scalar rows and the two original prefix
recurrences. It constructs an explicit positive scalar witness, without a
new prefix bank or a conformal scale-ratio interpretation.
-/
theorem Normalizers.prefix_scale (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter)
    (defined : ∀ index : Index bank, (normalizers.get index).val.Defined
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)))
    (radialPositive : ∀ index : Index bank, 0 < (normalizers.get index).val.eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))) :
    ∀ (count : Nat) (bound : count ≤ bank.entries.length),
      ∃ factor : Rational, 0 < factor ∧ reading.physicalPrefix count bound =
        (⟨factor, 0⟩ : Canonical) * reading.rotationPrefix count bound
  | 0, _ => by
      refine ⟨1, by decide, ?_⟩
      rewrite [reading.physicalPrefix_zero, reading.rotationPrefix_fold]
      change (1 : Canonical) = (⟨1, 0⟩ : Canonical) * 1
      exact (Gaussian.Basic.mul_one _).symm
  | count + 1, bound => by
      let index : Index bank := ⟨count, bound⟩
      have previousBound : count ≤ bank.entries.length := (Nat.le_succ count).trans bound
      obtain ⟨factor, factorPositive, previous⟩ :=
        normalizers.prefix_scale reading positive defined radialPositive count previousBound
      let current := (normalizers.get index).val.eval
        (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
      have rotationDefined : (reading.entry index).values.rotation.denominatorAt
          (reading.entry index).interval.finish ≠ 0 := by
        rewrite [(reading.entry index).values.rotation_eq]
        exact Step.Gram.rotation_defined positive _ _ _
      have actual := (reading.entry index).values.point_of_scalar (normalizers.get index).val
        (normalizers.get index).property (reading.entry index).interval.finish (defined index) rotationDefined
      have actualFactor : (reading.entry index).physical =
          (⟨current, 0⟩ : Canonical) * (reading.entry index).rotation := actual.2
      refine ⟨factor * current, Arithmetic.mul_pos_direct factorPositive (radialPositive index), ?_⟩
      rewrite [reading.physicalPrefix_succ index, previous, actualFactor, reading.rotationPrefix_succ index]
      exact radial_product parameter factor current _ _

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

/-- The actual positive coefficient ratio converts one squared radial error into relative metric-energy growth. -/
private theorem radial_ratio_le (weight first last target square allowance : Rational)
    (weightNonnegative : 0 ≤ weight) (firstPositive : 0 < first) (lastPositive : 0 < last)
    (targetOriginal : target = last / first) (lower : target ≤ square) (upper : square ≤ target + allowance) :
    weight / first ≤ (weight * square) / last ∧
      (weight * square) / last ≤ (1 + allowance / target) * (weight / first) := by
  have targetPositive := targetOriginal.symm ▸ Field.div_pos_direct lastPositive firstPositive
  have ratio : target * first = last := by
    rewrite [targetOriginal]
    exact Fraction.Field.div_mul_cancel_of_ne last first firstPositive.ne'
  have baseScale : (weight / first) * last = weight * target := by
    rewrite [targetOriginal]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have allowanceScale : (1 + allowance / target) * target = target + allowance := by
    calc
      _ = target + (allowance / target) * target := by ring1
      _ = _ := congrArg (target + ·)
        (Fraction.Field.div_mul_cancel_of_ne allowance target targetPositive.ne')
  refine ⟨?_, ?_⟩
  · apply Field.div_le_div_of_cross firstPositive lastPositive
    have scalar := Arithmetic.mul_le_mul_of_nonneg_right_direct lower firstPositive.le
    rewrite [ratio] at scalar
    exact (Arithmetic.mul_le_mul_of_nonneg_left_direct scalar weightNonnegative).trans_eq (by ring1)
  · apply (Field.div_le_iff_pos lastPositive).mpr
    calc
      weight * square ≤ weight * (target + allowance) :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct upper weightNonnegative
      _ = weight * ((1 + allowance / target) * target) :=
        congrArg (weight * ·) allowanceScale.symm
      _ = (1 + allowance / target) * ((weight / first) * last) := by
        rewrite [baseScale]
        ring1
      _ = _ := by ring1

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}

/-- Small actual accumulated relative Newton errors uniformly bound the same saved metric-energy prefixes.

The coefficient ratios concern the original successive endpoint data.
Each retained normalizer supplies its genuine finite refinement certificate.
The existing scalar prefix theorem then bounds the original product energies,
including zero input weight, without a bound exponential in the cell count.
-/
theorem Normalizers.energy_le (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter)
    (coefficients : Fin (bank.entries.length + 1) → Rational)
    (coefficientPositive : ∀ index, 0 < coefficients index)
    (targets : Index bank → RationalFunction 2)
    (ratios : ∀ index, (targets index).eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) =
        coefficients index.succ / coefficients index.castSucc)
    (counts : Index bank → Nat) (residualBudgets defectBudgets : Index bank → Rational)
    (paid : ∀ index, RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
      (targets index) (normalizers.get index).val (residualBudgets index) (defectBudgets index))
    (weight : Rational) (weightNonnegative : 0 ≤ weight) :
    let errors := fun index : Nat => if bound : index < bank.entries.length then
      quarterRadius (residualBudgets ⟨index, bound⟩) (counts ⟨index, bound⟩) /
        (targets ⟨index, bound⟩).eval
          (Point.environment (⟨(reading.entry ⟨index, bound⟩).interval.finish, 0⟩ : Point Rational)) else 0
    let energy := fun index : Nat => if bound : index ≤ bank.entries.length then
      ((⟨(reading.physicalPrefix index bound).re, (reading.physicalPrefix index bound).im⟩ :
        Pair Rational parameter).norm * weight) / coefficients ⟨index, Nat.lt_succ_of_le bound⟩ else 0
    (∀ index, index ≤ bank.entries.length → Prefix.coordinateSum errors index ≤ 1 / 2) →
    ∀ index, index ≤ bank.entries.length →
      0 ≤ energy index - energy 0 ∧ energy index ≤ 2 * energy 0 ∧
        energy index - energy 0 ≤ 2 * energy 0 * Prefix.coordinateSum errors index := by
  intro errors energy small
  have energyNonnegative (index : Nat) (bound : index ≤ bank.entries.length) : 0 ≤ energy index := by
    dsimp only [energy]
    rewrite [dite_eq_left bound]
    exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct
      (Pair.norm_nonneg positive.le _) weightNonnegative) (coefficientPositive _).le
  have row (index : Nat) (bound : index < bank.entries.length) :
      energy index ≤ energy (index + 1) ∧ energy (index + 1) ≤ (1 + errors index) * energy index := by
    let current : Index bank := ⟨index, bound⟩
    have targetPositive : 0 < (targets current).eval
        (Point.environment (⟨(reading.entry current).interval.finish, 0⟩ : Point Rational)) :=
      (ratios current).symm ▸ Field.div_pos_direct (coefficientPositive current.succ)
        (coefficientPositive current.castSucc)
    have recurrence := congrArg (fun value : Canonical =>
      (⟨value.re, value.im⟩ : Pair Rational parameter).norm) (reading.physicalPrefix_succ current)
    rewrite [Quadratic.multiply_pair, Pair.norm_mul,
      normalizers.factor_norm reading current positive (paid current).1] at recurrence
    have allowance := square_le_of_residual _ _ _ (paid current).2.2.1.2
    have original := radial_ratio_le
      ((⟨(reading.physicalPrefix index bound.le).re,
        (reading.physicalPrefix index bound.le).im⟩ : Pair Rational parameter).norm * weight)
      (coefficients current.castSucc) (coefficients current.succ)
      ((targets current).eval
        (Point.environment (⟨(reading.entry current).interval.finish, 0⟩ : Point Rational)))
      ((normalizers.get current).val.eval
        (Point.environment (⟨(reading.entry current).interval.finish, 0⟩ : Point Rational)) ^ 2)
      (quarterRadius (residualBudgets current) (counts current))
      (Arithmetic.mul_nonneg_direct (Pair.norm_nonneg positive.le _) weightNonnegative)
      (coefficientPositive _) (coefficientPositive _) (ratios current)
      (Arithmetic.le_of_sub_nonneg_direct (paid current).2.2.1.1) allowance
    have currentBound : index ≤ bank.entries.length := bound.le
    have nextBound : index + 1 ≤ bank.entries.length := bound
    dsimp only [energy, errors]
    rewrite [dite_eq_left currentBound, dite_eq_left nextBound, dite_eq_left bound, recurrence]
    have scalar :
        ((⟨(reading.physicalPrefix index bound.le).re,
          (reading.physicalPrefix index bound.le).im⟩ : Pair Rational parameter).norm *
            (normalizers.get current).val.eval
              (Point.environment (⟨(reading.entry current).interval.finish, 0⟩ : Point Rational)) ^ 2 * weight) /
          coefficients current.succ =
        ((⟨(reading.physicalPrefix index bound.le).re,
          (reading.physicalPrefix index bound.le).im⟩ : Pair Rational parameter).norm * weight *
            (normalizers.get current).val.eval
              (Point.environment (⟨(reading.entry current).interval.finish, 0⟩ : Point Rational)) ^ 2) /
          coefficients current.succ := by
      exact congrArg (fun value : Rational => value / coefficients current.succ) (by ring1)
    exact ⟨original.1.trans_eq scalar.symm, scalar.trans_le original.2⟩
  have increments (index : Nat) (bound : index < bank.entries.length) : 0 ≤ errors index := by
    dsimp only [errors]
    rewrite [dite_eq_left bound]
    exact Field.div_nonneg_direct
      ((paid ⟨index, bound⟩).2.2.1.1.trans (paid ⟨index, bound⟩).2.2.1.2)
      (((ratios ⟨index, bound⟩).symm ▸ Field.div_pos_direct
        (coefficientPositive (⟨index, bound⟩ : Index bank).succ)
        (coefficientPositive (⟨index, bound⟩ : Index bank).castSucc)).le)
  have lower : ∀ index, index ≤ bank.entries.length → energy 0 ≤ energy index := by
    intro index
    induction index with
    | zero => intro _; exact Basic.le_refl _
    | succ index inductionHypothesis =>
        intro bound
        exact (inductionHypothesis ((Nat.le_succ index).trans bound)).trans (row index bound).1
  intro index bound
  have result := Prefix.growth_le energy errors (Prefix.coordinateSum errors) bank.entries.length
    (energyNonnegative 0 (Nat.zero_le _)) rfl
    (fun index _ => Prefix.coordinateSum_succ errors index) increments small
    (fun index within => (row index within).2) index bound
  exact ⟨Arithmetic.sub_nonneg_direct (lower index bound), result.2.2.1, result.2.2.2⟩

/-- Actual original endpoint metric data identify every retained target ratio. -/
private theorem target_ratios {metric : Field}
    (reading : Path bank) (times : Fin (bank.entries.length + 1) → Rational)
    (starts : ∀ index : Index bank, times index.castSucc = (reading.entry index).interval.start)
    (finishes : ∀ index : Index bank, times index.succ = (reading.entry index).interval.finish)
    (baseDefined : ∀ index, base.Defined ⟨times index, 0⟩)
    (admitted : ∀ index, metric.Admitted (base.eval ⟨times index, 0⟩))
    (data : (index : Fin (bank.entries.length + 1)) →
      Field.Differential metric (base.eval ⟨times index, 0⟩) (admitted index))
    (targets : Index bank → RationalFunction 2)
    (original : ∀ index, targets index =
      Step.Coframe.normalizerTarget metric base (data index.castSucc).form.matrix.a) (index : Index bank) :
    (targets index).eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) =
        (data index.succ).form.matrix.a / (data index.castSucc).form.matrix.a := by
  have before := congrArg (fun time : Rational => metric.xx.eval
    (Point.environment (base.eval (⟨time, 0⟩ : Point Rational)))) (starts index)
  have initial : metric.xx.eval
      (Point.environment (base.eval (⟨(reading.entry index).interval.start, 0⟩ : Point Rational))) =
      (data index.castSucc).form.matrix.a :=
    before.symm.trans (congrArg (fun form : Gram Rational => form.matrix.a) (data index.castSucc).form_eq).symm
  have after := congrArg (fun time : Rational => metric.xx.eval
    (Point.environment (base.eval (⟨time, 0⟩ : Point Rational)))) (finishes index)
  have final : metric.xx.eval
      (Point.environment (base.eval (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))) =
      (data index.succ).form.matrix.a :=
    after.symm.trans (congrArg (fun form : Gram Rational => form.matrix.a) (data index.succ).form_eq).symm
  have targetOriginal := (original index).trans
    (congrArg (Step.Coframe.normalizerTarget metric base) initial.symm)
  have reading := Step.Coframe.normalizerTarget_value metric base _ (targets index) targetOriginal
    ⟨(reading.entry index).interval.finish, 0⟩ ((finishes index) ▸ baseDefined index.succ)
    ((finishes index) ▸ (admitted index.succ).1) ((data index.castSucc).positive.1.trans_eq initial.symm).ne'
  rewrite [initial, final] at reading
  exact reading

/-- A small finite sum of genuine relative Newton errors pays the actual unweighted whole-field metric error.

The saved endpoint frames read the original varying metric. Original target
factories and finite refinement certificates derive the scalar energy
recurrence. The same completed physical field is read at its true final
endpoint, and the original initial vector remains explicit, including zero.
-/
theorem Fields.metric_error_of_small_sum {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations)
    (times : Fin (bank.entries.length + 1) → Rational)
    (starts : ∀ index : Index bank, times index.castSucc = (reading.entry index).interval.start)
    (finishes : ∀ index : Index bank, times index.succ = (reading.entry index).interval.finish)
    (baseDefined : ∀ index, base.Defined ⟨times index, 0⟩)
    (admitted : ∀ index, metric.Admitted (base.eval ⟨times index, 0⟩))
    (data : (index : Fin (bank.entries.length + 1)) →
      Field.Differential metric (base.eval ⟨times index, 0⟩) (admitted index))
    (parameterMaps : (index : Fin (bank.entries.length + 1)) →
      Pair.ParameterMap Rational (data index).form.determinant parameter)
    (frames : (index : Fin (bank.entries.length + 1)) →
      Gram.Frame (data index).form (parameterMaps index) (⟨1, 0⟩ : Point Rational))
    (densityOriginal : ∀ index, (parameterMaps index).factor =
      density.eval (Point.environment (base.eval ⟨times index, 0⟩)))
    (densityDefined : ∀ index, density.Defined (Point.environment (base.eval ⟨times index, 0⟩)))
    (targets : Index bank → RationalFunction 2)
    (targetOriginal : ∀ index, targets index =
      Step.Coframe.normalizerTarget metric base (data index.castSucc).form.matrix.a)
    (counts : Index bank → Nat) (residualBudgets defectBudgets : Index bank → Rational)
    (paid : ∀ index, RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
      (targets index) (normalizers.get index).val (residualBudgets index) (defectBudgets index))
    (initial vector : Point Rational)
    (initialOriginal : initial = Point.Vector.transform (frames 0).map.matrix vector)
    (fields : Fields reading metric density normalizers rotations initial)
    (last : Index bank) (lastOriginal : last.val + 1 = bank.entries.length) :
    let errors := fun index : Nat => if bound : index < bank.entries.length then
      quarterRadius (residualBudgets ⟨index, bound⟩) (counts ⟨index, bound⟩) /
        (targets ⟨index, bound⟩).eval
          (Point.environment (⟨(reading.entry ⟨index, bound⟩).interval.finish, 0⟩ : Point Rational)) else 0
    (∀ index, index ≤ bank.entries.length → Prefix.coordinateSum errors index ≤ 1 / 2) →
    let actual := (data (Fin.last bank.entries.length)).form.quadrance
      ⟨((fields.get last).horizontal.curve.point (times (Fin.last bank.entries.length))).re,
        ((fields.get last).horizontal.curve.point (times (Fin.last bank.entries.length))).im⟩
    let original := (data 0).form.quadrance vector
    0 ≤ actual - original ∧ actual ≤ 2 * original ∧
      actual - original ≤ 2 * original * Prefix.coordinateSum errors bank.entries.length := by
  intro errors small
  let weight := (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm
  let energy (index : Fin (bank.entries.length + 1)) : Rational :=
    ((⟨(reading.physicalPrefix index.val (Nat.le_of_lt_succ index.isLt)).re,
      (reading.physicalPrefix index.val (Nat.le_of_lt_succ index.isLt)).im⟩ : Pair Rational parameter).norm *
        weight) / (data index).form.matrix.a
  have result := normalizers.energy_le reading factor.parameter_positive
    (fun index => (data index).form.matrix.a) (fun index => (data index).positive.1)
    targets (target_ratios reading times starts finishes baseDefined admitted data targets targetOriginal)
    counts residualBudgets defectBudgets paid weight
    (Pair.norm_nonneg factor.parameter_positive.le ⟨initial.x, initial.y⟩)
    small bank.entries.length (Nat.le_refl _)
  dsimp only at result
  rewrite [dite_eq_left (Nat.le_refl bank.entries.length), dite_eq_left (Nat.zero_le bank.entries.length)] at result
  change 0 ≤ energy (Fin.last bank.entries.length) - energy 0 ∧
    energy (Fin.last bank.entries.length) ≤ 2 * energy 0 ∧
    energy (Fin.last bank.entries.length) - energy 0 ≤
      2 * energy 0 * Prefix.coordinateSum errors bank.entries.length at result
  have mapOriginal : (rotations.get last).val =
      ((preparations.get last).cast (reading.entry last).values.rotation_eq).rationalMap 0 :=
    (rotations.get last).property.trans
      ((preparations.get last).rationalMap_cast (reading.entry last).values.rotation_eq 0).symm
  have metricReading := (fields.get last).metric factor (normalizers.get last).val
    (coefficient (reading.entry last).interval.start) (reading.entry last).interval.start
    ((preparations.get last).cast (reading.entry last).values.rotation_eq) (rotations.get last).val mapOriginal
    (reading.coframeInitial last initial) (times last.succ) (baseDefined last.succ)
    ((finishes last).symm ▸ (paid last).1) (data last.succ) (parameterMaps last.succ) (frames last.succ)
    (densityOriginal last.succ) (densityDefined last.succ)
  rewrite [reading.coframeInitial_norm last initial] at metricReading
  have nextNorm := congrArg (fun value : Canonical =>
    (⟨value.re, value.im⟩ : Pair Rational parameter).norm) (reading.physicalPrefix_succ last)
  rewrite [Quadratic.multiply_pair, Pair.norm_mul,
    normalizers.factor_norm reading last factor.parameter_positive (paid last).1, ← finishes last] at nextNorm
  have finalReading := metric_division _ _ _ (data last.succ).positive.1
    (metricReading.trans (metric_weight _ _ _ weight nextNorm))
  change _ = energy last.succ at finalReading
  have lastIndex : last.succ = Fin.last bank.entries.length := Fin.ext lastOriginal
  rewrite [lastIndex] at finalReading
  have initialWeight := initial_metric_norm (frames 0) initial vector initialOriginal
  have initialReading : energy 0 = (data 0).form.quadrance vector := by
    change ((⟨(reading.physicalPrefix 0 (Nat.zero_le _)).re,
      (reading.physicalPrefix 0 (Nat.zero_le _)).im⟩ : Pair Rational parameter).norm * weight) /
        (data 0).form.matrix.a = _
    rewrite [reading.physicalPrefix_zero]
    change ((1 * 1 + parameter * 0 * 0) * weight) / (data 0).form.matrix.a = _
    rewrite [show (1 : Rational) * 1 + parameter * 0 * 0 = 1 by ring1, Fraction.Field.one_mul,
      show weight = (data 0).form.matrix.a * (data 0).form.quadrance vector from initialWeight]
    exact (metric_division _ _ _ (data 0).positive.1 rfl).symm
  rewrite [← finalReading, initialReading] at result
  exact result

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Algebra.FiniteSum
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)

variable {scalar : RationalFunction 2} {base : RationalMap}
  {path : RationalMap.Horizontal base 0} {source : path.curve.Differential}
  {coefficient : Rational → Rational} {parameter : Rational}
  {normalizerFamily : Rational → RationalMap}
  {bank : Bank scalar path source coefficient (Step.Gram.rotation parameter)
    (Quadratic.multiply parameter) normalizerFamily}

/-- The actual saved point norm reads its preceding prefix and same current scalar cache at any admitted time. -/
theorem Normalizers.point_norm (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter) (index : Index bank) (time : Rational)
    (defined : (normalizers.get index).val.Defined (Point.environment (⟨time, 0⟩ : Point Rational))) :
    (reading.entry index).values.curve.denominatorAt time ≠ 0 ∧
      (⟨(reading.point index time).re, (reading.point index time).im⟩ : Pair Rational parameter).norm =
        (⟨(reading.physicalPrefix index.val index.isLt.le).re,
          (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm *
          (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
  have rotationDefined : (reading.entry index).values.rotation.denominatorAt time ≠ 0 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_defined positive _ _ _
  have actual := (reading.entry index).values.point_of_scalar (normalizers.get index).val
    (normalizers.get index).property time defined rotationDefined
  have rotationUnit :
      (⟨((reading.entry index).values.rotation.point time).re,
        ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational parameter).norm = 1 := by
    rewrite [(reading.entry index).values.rotation_eq]
    exact Step.Gram.rotation_norm positive _ _ _
  have current :
      (⟨((reading.entry index).values.curve.point time).re,
        ((reading.entry index).values.curve.point time).im⟩ : Pair Rational parameter).norm =
        (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 := by
    rewrite [actual.2]
    calc
      _ = (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2 *
          (⟨((reading.entry index).values.rotation.point time).re,
            ((reading.entry index).values.rotation.point time).im⟩ : Pair Rational parameter).norm := by
        dsimp only [Pair.norm, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]
        ring1
      _ = _ := by rewrite [rotationUnit, Fraction.Field.mul_one_direct]; rfl
  refine ⟨actual.1, ?_⟩
  dsimp only [point]
  rewrite [Quadratic.multiply_pair, Pair.norm_mul, current]
  rfl

/-- The same finite prefix payment plus the current true Newton payment bounds an interior-time energy reading.

Earlier terms use their original saved endpoints; the selected current row
is read at the supplied actual time. Its original target ratio and refinement
certificate supply the extra relative increment. No shortened bank or
partial-step normalizer is constructed.
-/
theorem Normalizers.energy_at_le (reading : Path bank) (normalizers : Normalizers reading)
    (positive : 0 < parameter)
    (coefficients : Fin (bank.entries.length + 1) → Rational)
    (coefficientPositive : ∀ index, 0 < coefficients index)
    (targets : Index bank → RationalFunction 2)
    (ratios : ∀ index, (targets index).eval
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational)) =
        coefficients index.succ / coefficients index.castSucc)
    (counts : Index bank → Nat) (residualBudgets defectBudgets : Index bank → Rational)
    (paid : ∀ index, RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
      (targets index) (normalizers.get index).val (residualBudgets index) (defectBudgets index))
    (weight : Rational) (weightNonnegative : 0 ≤ weight)
    (index : Index bank) (time currentCoefficient : Rational) (currentPositive : 0 < currentCoefficient)
    (currentRatio : (targets index).eval (Point.environment (⟨time, 0⟩ : Point Rational)) =
      currentCoefficient / coefficients index.castSucc)
    (currentResidual currentDefect : Rational)
    (currentPaid : RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨time, 0⟩ : Point Rational)) (targets index) (normalizers.get index).val
      currentResidual currentDefect) :
    let errors := fun index : Nat => if bound : index < bank.entries.length then
      quarterRadius (residualBudgets ⟨index, bound⟩) (counts ⟨index, bound⟩) /
        (targets ⟨index, bound⟩).eval
          (Point.environment (⟨(reading.entry ⟨index, bound⟩).interval.finish, 0⟩ : Point Rational)) else 0
    let initialEnergy := weight / coefficients 0
    let actual := (⟨(reading.point index time).re, (reading.point index time).im⟩ :
      Pair Rational parameter).norm * weight / currentCoefficient
    let currentError := quarterRadius currentResidual (counts index) /
      (targets index).eval (Point.environment (⟨time, 0⟩ : Point Rational))
    (∀ position, position ≤ bank.entries.length → Prefix.coordinateSum errors position ≤ 1 / 2) →
    0 ≤ actual - initialEnergy ∧ actual - initialEnergy ≤
      2 * initialEnergy * (Prefix.coordinateSum errors index.val + currentError) := by
  intro errors initialEnergy actual currentError small
  let previous :=
    (⟨(reading.physicalPrefix index.val index.isLt.le).re,
      (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm * weight /
      coefficients index.castSucc
  have prefixPaid := normalizers.energy_le reading positive coefficients coefficientPositive targets ratios
    counts residualBudgets defectBudgets paid weight weightNonnegative small index.val index.isLt.le
  dsimp only at prefixPaid
  rewrite [dite_eq_left index.isLt.le, dite_eq_left (Nat.zero_le bank.entries.length),
    reading.physicalPrefix_zero] at prefixPaid
  have initialNorm : (⟨(1 : Canonical).re, (1 : Canonical).im⟩ : Pair Rational parameter).norm = 1 := by
    change (1 : Rational) * 1 + parameter * 0 * 0 = 1
    ring1
  rewrite [initialNorm, Fraction.Field.one_mul] at prefixPaid
  change 0 ≤ previous - initialEnergy ∧ previous ≤ 2 * initialEnergy ∧
    previous - initialEnergy ≤ 2 * initialEnergy * Prefix.coordinateSum errors index.val at prefixPaid
  have pointNorm := (normalizers.point_norm reading positive index time currentPaid.1).2
  have row := radial_ratio_le
    ((⟨(reading.physicalPrefix index.val index.isLt.le).re,
      (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm * weight)
    (coefficients index.castSucc) currentCoefficient
    ((targets index).eval (Point.environment (⟨time, 0⟩ : Point Rational)))
    ((normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2)
    (quarterRadius currentResidual (counts index))
    (Arithmetic.mul_nonneg_direct (Pair.norm_nonneg positive.le _) weightNonnegative)
    (coefficientPositive _) currentPositive currentRatio
    (Arithmetic.le_of_sub_nonneg_direct currentPaid.2.2.1.1)
    (square_le_of_residual _ _ _ currentPaid.2.2.1.2)
  have pointReading : actual =
      ((⟨(reading.physicalPrefix index.val index.isLt.le).re,
        (reading.physicalPrefix index.val index.isLt.le).im⟩ : Pair Rational parameter).norm * weight *
        (normalizers.get index).val.eval (Point.environment (⟨time, 0⟩ : Point Rational)) ^ 2) /
          currentCoefficient := by
    dsimp only [actual]
    rewrite [pointNorm]
    exact congrArg (fun value : Rational => value / currentCoefficient) (by ring1)
  change previous ≤ _ ∧ _ ≤ (1 + currentError) * previous at row
  rewrite [← pointReading] at row
  have errorNonnegative : 0 ≤ currentError := Field.div_nonneg_direct
    (currentPaid.2.2.1.1.trans currentPaid.2.2.1.2)
    ((currentRatio.symm ▸ Field.div_pos_direct currentPositive (coefficientPositive _)).le)
  have step := Arithmetic.add_le_add_direct row.2 (Basic.le_refl (-previous))
  have stepError : actual - previous ≤ currentError * previous := step.trans_eq (by ring1)
  have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct prefixPaid.2.1 errorNonnegative
  have combined := Arithmetic.add_le_add_direct prefixPaid.2.2 (stepError.trans upper)
  refine ⟨Arithmetic.sub_nonneg_direct
    ((Arithmetic.le_of_sub_nonneg_direct prefixPaid.1).trans row.1), ?_⟩
  exact (show actual - initialEnergy = (previous - initialEnergy) + (actual - previous) by ring1).trans_le
    (combined.trans_eq (by ring1))

/-- The same saved current physical row has its actual unweighted metric error paid at the supplied admitted time.

Genuine endpoint datums and target factories pay the preceding original
prefix. The retained current normalizer's true refinement certificate pays
its final partial increment. The actual varying frame identifies the same
physical vector; no partial bank, normalizer or field is prepared again.
-/
theorem Fields.metric_error_at_of_small_sum {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations)
    (times : Fin (bank.entries.length + 1) → Rational)
    (starts : ∀ index : Index bank, times index.castSucc = (reading.entry index).interval.start)
    (finishes : ∀ index : Index bank, times index.succ = (reading.entry index).interval.finish)
    (endpointDefined : ∀ index, base.Defined ⟨times index, 0⟩)
    (endpointAdmitted : ∀ index, metric.Admitted (base.eval ⟨times index, 0⟩))
    (endpointData : (index : Fin (bank.entries.length + 1)) →
      Field.Differential metric (base.eval ⟨times index, 0⟩) (endpointAdmitted index))
    (initialParameter : Pair.ParameterMap Rational (endpointData 0).form.determinant parameter)
    (initialFrame : Gram.Frame (endpointData 0).form initialParameter (⟨1, 0⟩ : Point Rational))
    (targets : Index bank → RationalFunction 2)
    (targetOriginal : ∀ index, targets index =
      Step.Coframe.normalizerTarget metric base (endpointData index.castSucc).form.matrix.a)
    (counts : Index bank → Nat) (residualBudgets defectBudgets : Index bank → Rational)
    (paid : ∀ index, RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
      (targets index) (normalizers.get index).val (residualBudgets index) (defectBudgets index))
    (initial vector : Point Rational)
    (initialOriginal : initial = Point.Vector.transform initialFrame.map.matrix vector)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩)))
    (currentResidual currentDefect : Rational)
    (currentPaid : RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨time, 0⟩ : Point Rational)) (targets index) (normalizers.get index).val
      currentResidual currentDefect) :
    let errors := fun position : Nat => if bound : position < bank.entries.length then
      quarterRadius (residualBudgets ⟨position, bound⟩) (counts ⟨position, bound⟩) /
        (targets ⟨position, bound⟩).eval
          (Point.environment (⟨(reading.entry ⟨position, bound⟩).interval.finish, 0⟩ : Point Rational)) else 0
    let currentError := quarterRadius currentResidual (counts index) /
      (targets index).eval (Point.environment (⟨time, 0⟩ : Point Rational))
    (∀ position, position ≤ bank.entries.length → Prefix.coordinateSum errors position ≤ 1 / 2) →
    let value := (fields.get index).horizontal.curve.point time
    let original := (endpointData 0).form.quadrance vector
    (fields.get index).horizontal.curve.denominatorAt time ≠ 0 ∧
      0 ≤ data.form.quadrance ⟨value.re, value.im⟩ - original ∧
      data.form.quadrance ⟨value.re, value.im⟩ - original ≤
        2 * original * (Prefix.coordinateSum errors index.val + currentError) := by
  intro errors currentError small
  let weight := (⟨initial.x, initial.y⟩ : Pair Rational parameter).norm
  have currentCoefficient : metric.xx.eval (Point.environment (base.eval ⟨time, 0⟩)) =
      data.form.matrix.a := (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have ratio := Step.Coframe.normalizerTarget_value metric base
    (endpointData index.castSucc).form.matrix.a (targets index) (targetOriginal index)
    ⟨time, 0⟩ baseDefined admitted.1 (endpointData index.castSucc).positive.1.ne'
  rewrite [currentCoefficient] at ratio
  have result := normalizers.energy_at_le reading factor.parameter_positive
    (fun position => (endpointData position).form.matrix.a) (fun position => (endpointData position).positive.1)
    targets (target_ratios reading times starts finishes endpointDefined endpointAdmitted endpointData
      targets targetOriginal) counts residualBudgets defectBudgets paid weight
    (Pair.norm_nonneg factor.parameter_positive.le ⟨initial.x, initial.y⟩) index time data.form.matrix.a
    data.positive.1 ratio currentResidual currentDefect currentPaid small
  have mapOriginal : (rotations.get index).val =
      ((preparations.get index).cast (reading.entry index).values.rotation_eq).rationalMap 0 :=
    (rotations.get index).property.trans
      ((preparations.get index).rationalMap_cast (reading.entry index).values.rotation_eq 0).symm
  have metricReading := (fields.get index).metric factor (normalizers.get index).val
    (coefficient (reading.entry index).interval.start) (reading.entry index).interval.start
    ((preparations.get index).cast (reading.entry index).values.rotation_eq) (rotations.get index).val mapOriginal
    (reading.coframeInitial index initial) time baseDefined currentPaid.1 data parameterMap frame
    densityOriginal densityDefined
  rewrite [reading.coframeInitial_norm index initial] at metricReading
  have pointNorm := (normalizers.point_norm reading factor.parameter_positive index time currentPaid.1).2
  have actualReading := metric_division _ _ _ data.positive.1
    (metricReading.trans (metric_weight _ _ _ weight pointNorm))
  have initialWeight := initial_metric_norm initialFrame initial vector initialOriginal
  have initialReading : weight / (endpointData 0).form.matrix.a =
      (endpointData 0).form.quadrance vector :=
    (metric_division _ _ _ (endpointData 0).positive.1 initialWeight.symm).symm
  rewrite [← actualReading, initialReading] at result
  have domain := (fields.point factor reading normalizers rotations initial index time baseDefined
    currentPaid.1 data parameterMap frame densityOriginal densityDefined).1
  exact ⟨domain, result⟩

/-- The same current field has an actual count times width squared metric payment.

The original scalar residual certificates retain their actual row widths
and initial coefficients. Their relative errors are bounded using both
endpoint floors. The finite prefix bound then supplies the small-sum payment
before reading the original current field and its genuine pointwise frame.
-/
theorem Fields.metric_error_at_of_width {metric : Field} {density : RationalFunction 2}
    (factor : Field.DeterminantFactor.Factorization metric parameter density)
    (reading : Path bank) (normalizers : Normalizers reading)
    {preparations : Preparations reading} (rotations : Rotations reading preparations)
    (times : Fin (bank.entries.length + 1) → Rational)
    (starts : ∀ index : Index bank, times index.castSucc = (reading.entry index).interval.start)
    (finishes : ∀ index : Index bank, times index.succ = (reading.entry index).interval.finish)
    (endpointDefined : ∀ index, base.Defined ⟨times index, 0⟩)
    (endpointAdmitted : ∀ index, metric.Admitted (base.eval ⟨times index, 0⟩))
    (endpointData : (index : Fin (bank.entries.length + 1)) →
      Field.Differential metric (base.eval ⟨times index, 0⟩) (endpointAdmitted index))
    (initialParameter : Pair.ParameterMap Rational (endpointData 0).form.determinant parameter)
    (initialFrame : Gram.Frame (endpointData 0).form initialParameter (⟨1, 0⟩ : Point Rational))
    (targets : Index bank → RationalFunction 2)
    (targetOriginal : ∀ index, targets index =
      Step.Coframe.normalizerTarget metric base (endpointData index.castSucc).form.matrix.a)
    (counts : Index bank → Nat) (coefficientScale : Rational) (scaleNonnegative : 0 ≤ coefficientScale)
    (defectBudgets : Index bank → Rational)
    (paid : ∀ index, RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨(reading.entry index).interval.finish, 0⟩ : Point Rational))
      (targets index) (normalizers.get index).val
      (((reading.entry index).interval.finish - (reading.entry index).interval.start) ^ 2 * coefficientScale /
        (4 * (endpointData index.castSucc).form.matrix.a ^ 2)) (defectBudgets index))
    (initial vector : Point Rational)
    (initialOriginal : initial = Point.Vector.transform initialFrame.map.matrix vector)
    (fields : Fields reading metric density normalizers rotations initial) (index : Index bank) (time : Rational)
    (baseDefined : base.Defined ⟨time, 0⟩)
    {admitted : metric.Admitted (base.eval ⟨time, 0⟩)}
    (data : Field.Differential metric (base.eval ⟨time, 0⟩) admitted)
    (parameterMap : Pair.ParameterMap Rational data.form.determinant parameter)
    (frame : Gram.Frame data.form parameterMap (⟨1, 0⟩ : Point Rational))
    (densityOriginal : parameterMap.factor = density.eval (Point.environment (base.eval ⟨time, 0⟩)))
    (densityDefined : density.Defined (Point.environment (base.eval ⟨time, 0⟩)))
    (currentDefect : Rational)
    (currentPaid : RationalFunction.SquareRoot.RefinementBounds (counts index) 0
      (Point.environment (⟨time, 0⟩ : Point Rational)) (targets index) (normalizers.get index).val
      ((time - (reading.entry index).interval.start) ^ 2 * coefficientScale /
        (4 * (endpointData index.castSucc).form.matrix.a ^ 2)) currentDefect)
    (floor width : Rational) (floorPositive : 0 < floor)
    (endpointFloor : ∀ position, floor ≤ (endpointData position).form.matrix.a)
    (currentFloor : floor ≤ data.form.matrix.a)
    (widths : ∀ position : Index bank,
      0 ≤ (reading.entry position).interval.finish - (reading.entry position).interval.start ∧
        (reading.entry position).interval.finish - (reading.entry position).interval.start ≤ width)
    (lower : (reading.entry index).interval.start ≤ time)
    (upper : time ≤ (reading.entry index).interval.finish)
    (small : (bank.entries.length : Rational) *
      (width ^ 2 * (coefficientScale / (4 * floor ^ 2))) ≤ 1 / 2) :
    let value := (fields.get index).horizontal.curve.point time
    let original := (endpointData 0).form.quadrance vector
    (fields.get index).horizontal.curve.denominatorAt time ≠ 0 ∧
      0 ≤ data.form.quadrance ⟨value.re, value.im⟩ - original ∧
      data.form.quadrance ⟨value.re, value.im⟩ - original ≤
        (bank.entries.length : Rational) *
          ((2 * original * (coefficientScale / (4 * floor ^ 2))) * width ^ 2) := by
  let radialScale := coefficientScale / (4 * floor ^ 2)
  let allowance := width ^ 2 * radialScale
  let residualBudgets := fun position : Index bank =>
    ((reading.entry position).interval.finish - (reading.entry position).interval.start) ^ 2 * coefficientScale /
      (4 * (endpointData position.castSucc).form.matrix.a ^ 2)
  let errors := fun position : Nat => if bound : position < bank.entries.length then
    quarterRadius (residualBudgets ⟨position, bound⟩) (counts ⟨position, bound⟩) /
      (targets ⟨position, bound⟩).eval
        (Point.environment (⟨(reading.entry ⟨position, bound⟩).interval.finish, 0⟩ : Point Rational)) else 0
  have denominatorNonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
    (Arithmetic.sq_nonneg_direct floor)
  have radialNonnegative : 0 ≤ radialScale := Field.div_nonneg_direct scaleNonnegative denominatorNonnegative
  have allowanceNonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct width) radialNonnegative
  have ratios := target_ratios reading times starts finishes endpointDefined endpointAdmitted endpointData
    targets targetOriginal
  have entryError (position : Index bank) :
      quarterRadius (residualBudgets position) (counts position) /
        (targets position).eval
          (Point.environment (⟨(reading.entry position).interval.finish, 0⟩ : Point Rational)) ≤ allowance := by
    rewrite [ratios position]
    have original := Step.Coframe.relative_seed_budget_le (endpointData position.castSucc).form.matrix.a
      (endpointData position.succ).form.matrix.a floor coefficientScale
      ((reading.entry position).interval.finish - (reading.entry position).interval.start) (counts position)
      (endpointData position.castSucc).positive.1 (endpointData position.succ).positive.1 floorPositive
      (endpointFloor position.castSucc) (endpointFloor position.succ) scaleNonnegative
    exact original.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.pow_le_pow_direct (widths position).1 (widths position).2 2) radialNonnegative)
  have prefixBound (position : Nat) (bound : position ≤ bank.entries.length) :
      Prefix.coordinateSum errors position ≤ (position : Rational) * allowance := by
    apply Prefix.coordinateSum_le_mul
    intro earlier within
    have actual : earlier < bank.entries.length := Nat.lt_of_lt_of_le within bound
    dsimp only [errors]
    rewrite [dite_eq_left actual]
    exact entryError ⟨earlier, actual⟩
  have partialSmall (position : Nat) (bound : position ≤ bank.entries.length) :
      Prefix.coordinateSum errors position ≤ 1 / 2 :=
    (prefixBound position bound).trans ((Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Fraction.Cast.Order.natCast_le_direct bound) allowanceNonnegative).trans small)
  have currentCoefficient : metric.xx.eval (Point.environment (base.eval ⟨time, 0⟩)) =
      data.form.matrix.a := (congrArg (fun form : Gram Rational => form.matrix.a) data.form_eq).symm
  have ratio := Step.Coframe.normalizerTarget_value metric base
    (endpointData index.castSucc).form.matrix.a (targets index) (targetOriginal index)
    ⟨time, 0⟩ baseDefined admitted.1 (endpointData index.castSucc).positive.1.ne'
  rewrite [currentCoefficient] at ratio
  let currentResidual := (time - (reading.entry index).interval.start) ^ 2 * coefficientScale /
    (4 * (endpointData index.castSucc).form.matrix.a ^ 2)
  let currentError := quarterRadius currentResidual (counts index) /
    (targets index).eval (Point.environment (⟨time, 0⟩ : Point Rational))
  have currentBound : currentError ≤ allowance := by
    dsimp only [currentError]
    rewrite [ratio]
    have original := Step.Coframe.relative_seed_budget_le (endpointData index.castSucc).form.matrix.a
      data.form.matrix.a floor coefficientScale (time - (reading.entry index).interval.start) (counts index)
      (endpointData index.castSucc).positive.1 data.positive.1 floorPositive
      (endpointFloor index.castSucc) currentFloor scaleNonnegative
    have bounded : time - (reading.entry index).interval.start ≤ width :=
      (Arithmetic.add_le_add_right_direct upper (-(reading.entry index).interval.start)).trans (widths index).2
    exact original.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct lower) bounded 2) radialNonnegative)
  have total := Arithmetic.add_le_add_direct (prefixBound index.val index.isLt.le) currentBound
  have countBound := Fraction.Cast.Order.natCast_le_direct (Nat.succ_le_of_lt index.isLt)
  change ((index.val + 1 : Nat) : Rational) ≤ (bank.entries.length : Rational) at countBound
  rewrite [Fraction.Cast.natCast_add_direct] at countBound
  change (index.val : Rational) + 1 ≤ (bank.entries.length : Rational) at countBound
  have sumBound : Prefix.coordinateSum errors index.val + currentError ≤
      (bank.entries.length : Rational) * allowance :=
    (total.trans_eq (by ring1)).trans
      (Arithmetic.mul_le_mul_of_nonneg_right_direct countBound allowanceNonnegative)
  have original := fields.metric_error_at_of_small_sum factor reading normalizers rotations times starts finishes
    endpointDefined endpointAdmitted endpointData initialParameter initialFrame targets targetOriginal counts
    residualBudgets defectBudgets paid initial vector initialOriginal index time baseDefined data parameterMap
    frame densityOriginal densityDefined currentResidual currentDefect currentPaid partialSmall
  have initialNonnegative := (endpointData 0).form.quadrance_nonneg (endpointData 0).positive vector
  have paidBound := Arithmetic.mul_le_mul_of_nonneg_left_direct sumBound
    (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) initialNonnegative)
  refine ⟨original.1, original.2.1, ?_⟩
  exact original.2.2.trans (paidBound.trans_eq (by dsimp only [allowance, radialScale]; ring1))

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

end
