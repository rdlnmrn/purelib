module
import Purelib.Data.Rat.Interval.Partition.Chain

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
public import Purelib.Integration.Partition.Interval.Reflection
public import Purelib.RationalFunctions.Curve.Scale
public import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Data.List.Map
import Purelib.Data.List.Reverse
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Reflected physical readings of original connection words

The backward reading preserves the original word and prefix bank. Its
distinct retained data are one terminal-product inverse, the actual
reflected source curve and differential, and each actual reflected physical
curve and differential. Exact dependent tuples retain their construction
equations; endpoint, tangent and connection laws are derived separately.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Integration.Partition (Interval)
open Purelib.Data.List

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {bank : Bank scale path source}

namespace Reversal

/-- The original rational curve and its same retained quotient differential form an exact dependent cache pair. -/
abbrev CurveData := Σ curve : RationalCurve, curve.Differential

/-- The backward bounded occurrence selects its same original occurrence in the exact reversed order. -/
@[expose] def originalIndex (index : Index bank) : Index bank := index.rev

/-- The actual reverse position uses the original inventory count and the supplied bounded occurrence. -/
theorem originalIndex_val (index : Index bank) :
    (originalIndex index).val = bank.entries.length - (index.val + 1) := by
  rfl

/-- Reversing an original bounded occurrence twice recovers that same original index and bound. -/
theorem originalIndex_originalIndex (index : Index bank) : originalIndex (originalIndex index) = index := by
  apply Fin.ext
  dsimp only [originalIndex, Fin.rev]
  have bound := index.isLt
  omega0

/-- Consecutive backward occurrences select consecutive original occurrences in the opposite order. -/
theorem originalIndex_next (index : Nat) (bound : index + 1 < bank.entries.length) :
    (originalIndex (⟨index + 1, bound⟩ : Index bank)).val + 1 =
      (originalIndex (⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩ : Index bank)).val := by
  change bank.entries.length - (index + 1 + 1) + 1 = bank.entries.length - (index + 1)
  omega0

/-- Actual reflected cache data retain the original word's finite physical occurrence count. -/
@[expose] def Data (bank : Bank scale path source) : Type :=
  Canonical × (CurveData × VectorData CurveData bank.entries.length)

/-- Construction equations bind reflected caches to the same original source, steps, prefixes and terminal product.

Only actual data-construction identities occur here. Initial value,
continuity, metric pairing, tangent and covariant derivative identities are
derived from these original owners and their genuine domains.
-/
@[expose] def Law (reading : Path bank) (parameter : DensePolynomial Canonical) (data : Data bank) : Prop :=
  data.1 = bank.cached.physicalProduct⁻¹ ∧
    data.2.1.1 = path.curve.precompose parameter ∧
    ∀ index : Index bank,
      (data.2.2 index).1 =
        ((reading.entry (originalIndex index)).values.curve.scale
          (data.1 * reading.physicalPrefix
            (originalIndex index).val (originalIndex index).isLt.le)).precompose parameter

end Reversal

/-- A reflected physical cache view indexed by the same original word, prefixes and supplied parameter polynomial.

The original step family freezes at its original starting times. This view
retains that family rather than rebuilding steps frozen at new backward
starting times. Its tuple owns only genuinely new reflected data.
-/
@[expose] def Reversal (reading : Path bank) (parameter : DensePolynomial Canonical) : Type :=
  { data : Reversal.Data bank // Reversal.Law reading parameter data }

namespace Reversal

variable {reading : Path bank} {parameter : DensePolynomial Canonical}

/-- Adopt actual supplied inverse, reflected source and reflected physical caches without rebuilding any owner. -/
@[expose] def ofCaches (inverse : Canonical) (sourceData : CurveData)
    (physical : VectorData CurveData bank.entries.length)
    (inverse_eq : inverse = bank.cached.physicalProduct⁻¹)
    (source_eq : sourceData.1 = path.curve.precompose parameter)
    (physical_eq : ∀ index : Index bank, (physical index).1 =
      ((reading.entry (originalIndex index)).values.curve.scale
        (inverse * reading.physicalPrefix
          (originalIndex index).val (originalIndex index).isLt.le)).precompose parameter) :
    Reversal reading parameter :=
  ⟨(inverse, sourceData, physical), inverse_eq, source_eq, physical_eq⟩

/-- Compute each actual reflected curve and quotient differential once from the original cached path.

The terminal inverse and supplied parameter polynomial are captured outside
the bounded entry producer. Every original prefix is read from its existing
cache; each new quotient curve and differential is materialized once in the
original structural vector container.
-/
def ofPath (reading : Path bank) (parameter : DensePolynomial Canonical) : Reversal reading parameter :=
  let inverse := bank.cached.physicalProduct⁻¹
  let sourceCurve := path.curve.precompose parameter
  let sourceData : CurveData := ⟨sourceCurve, RationalCurve.Differential.ofCurve sourceCurve⟩
  let count := bank.entries.length
  let physical := vectorOfFn (n := count) fun index : Fin count =>
    let original := Fin.rev (n := count) index
    let factor := inverse * reading.physicalPrefix original.val original.isLt.le
    let curve := ((reading.entry original).values.curve.scale factor).precompose parameter
    (⟨curve, RationalCurve.Differential.ofCurve curve⟩ : CurveData)
  ofCaches inverse sourceData physical rfl rfl (by
    intro index
    rewrite (config := {transparency := .default}) [vectorOfFn_apply]
    rfl)

/-- Read the actual retained inverse of the original word's terminal physical product. -/
@[expose] def inverse (reversed : Reversal reading parameter) : Canonical := reversed.val.1

/-- Read the exact retained source curve/differential pair for cache adoption. -/
@[expose] def sourceData (reversed : Reversal reading parameter) : CurveData := reversed.val.2.1

/-- Read the exact structural bank of reflected physical curve/differential pairs without rematerializing it. -/
@[expose] def physicalData (reversed : Reversal reading parameter) : VectorData CurveData bank.entries.length :=
  reversed.val.2.2

/-- Cache adoption retains the supplied inverse pointer exactly. -/
theorem ofCaches_inverse (inverse : Canonical) (sourceData : CurveData)
    (physical : VectorData CurveData bank.entries.length)
    (inverse_eq : inverse = bank.cached.physicalProduct⁻¹)
    (source_eq : sourceData.1 = path.curve.precompose parameter)
    (physical_eq : ∀ index : Index bank, (physical index).1 =
      ((reading.entry (originalIndex index)).values.curve.scale
        (inverse * reading.physicalPrefix
          (originalIndex index).val (originalIndex index).isLt.le)).precompose parameter) :
    (ofCaches inverse sourceData physical inverse_eq source_eq physical_eq).inverse = inverse := rfl

/-- Cache adoption retains the complete supplied source curve/differential pair exactly. -/
theorem ofCaches_sourceData (inverse : Canonical) (sourceData : CurveData)
    (physical : VectorData CurveData bank.entries.length)
    (inverse_eq : inverse = bank.cached.physicalProduct⁻¹)
    (source_eq : sourceData.1 = path.curve.precompose parameter)
    (physical_eq : ∀ index : Index bank, (physical index).1 =
      ((reading.entry (originalIndex index)).values.curve.scale
        (inverse * reading.physicalPrefix
          (originalIndex index).val (originalIndex index).isLt.le)).precompose parameter) :
    (ofCaches inverse sourceData physical inverse_eq source_eq physical_eq).sourceData = sourceData := rfl

/-- Cache adoption retains the complete supplied structural physical cache bank exactly. -/
theorem ofCaches_physicalData (inverse : Canonical) (sourceData : CurveData)
    (physical : VectorData CurveData bank.entries.length)
    (inverse_eq : inverse = bank.cached.physicalProduct⁻¹)
    (source_eq : sourceData.1 = path.curve.precompose parameter)
    (physical_eq : ∀ index : Index bank, (physical index).1 =
      ((reading.entry (originalIndex index)).values.curve.scale
        (inverse * reading.physicalPrefix
          (originalIndex index).val (originalIndex index).isLt.le)).precompose parameter) :
    (ofCaches inverse sourceData physical inverse_eq source_eq physical_eq).physicalData = physical := rfl

/-- Read the original reflected source curve cache. -/
@[expose] def sourceCurve (reversed : Reversal reading parameter) : RationalCurve := reversed.val.2.1.1

/-- Read the same original reflected source's actual quotient differential cache. -/
@[expose] def sourceDifferential (reversed : Reversal reading parameter) : reversed.sourceCurve.Differential :=
  reversed.val.2.1.2

/-- Select one actual reflected physical curve cache with its original occurrence index and bound. -/
@[expose] def curve (reversed : Reversal reading parameter) (index : Index bank) : RationalCurve :=
  (reversed.val.2.2 index).1

/-- Read that same actual reflected physical curve's retained quotient differential. -/
@[expose] def differential (reversed : Reversal reading parameter) (index : Index bank) :
    (reversed.curve index).Differential := (reversed.val.2.2 index).2

/-- The retained terminal inverse reads the original supplied product's actual Gaussian inverse. -/
theorem inverse_eq (reversed : Reversal reading parameter) :
    reversed.inverse = bank.cached.physicalProduct⁻¹ := reversed.property.1

/-- The retained reflected source has its actual original precomposition equation. -/
theorem source_eq (reversed : Reversal reading parameter) :
    reversed.sourceCurve = path.curve.precompose parameter := reversed.property.2.1

/-- Every retained reflected physical curve has its original step/prefix/parameter construction equation. -/
theorem curve_eq (reversed : Reversal reading parameter) (index : Index bank) :
    reversed.curve index =
      ((reading.entry (originalIndex index)).values.curve.scale
        (reversed.inverse * reading.physicalPrefix
          (originalIndex index).val (originalIndex index).isLt.le)).precompose parameter :=
  reversed.property.2.2 index

/-- Read the supplied reflected physical curve at the actual requested backward source time. -/
@[expose] def point (reversed : Reversal reading parameter) (index : Index bank) (time : Rational) : Canonical :=
  (reversed.curve index).point time

/-- Read its genuine retained quotient derivative rather than assigning a backward derivative. -/
@[expose] def tangent (reversed : Reversal reading parameter) (index : Index bank) (time : Rational) : Canonical :=
  (reversed.differential index).tangent time

/-- The affine reflection polynomial is the original line segment numerator with slope minus one. -/
def reflection (center : Rational) : DensePolynomial Canonical :=
  (Line.segment ⟨center, 0⟩ ⟨center - 1, 0⟩).numerator

/-- The original reflection numerator reads the actual reversed physical coordinate. -/
theorem reflection_eval (center time : Rational) :
    (reflection center).eval (Data.Gaussian.Cast.Path.ofCoordinate time) =
      Data.Gaussian.Cast.Path.ofCoordinate (center - time) := by
  dsimp only [reflection]
  change (Line.segment _ _).numeratorAt time = _
  rewrite [Line.segment_numerator]
  apply Data.Gaussian.Basic.ext <;> dsimp only [Data.Gaussian.Cast.Path.ofCoordinate] <;> ring1

/-- The same original reflection numerator's actual derivative is the constant minus one. -/
theorem reflection_derivative (center time : Rational) :
    (Derivative.derivative (reflection center)).eval (Data.Gaussian.Cast.Path.ofCoordinate time) = -1 := by
  dsimp only [reflection]
  rewrite [Line.segment_numerator_derivative]
  apply Data.Gaussian.Basic.ext <;> dsimp only [Data.Gaussian.Basic.sub_re,
    Data.Gaussian.Basic.sub_im, Data.Gaussian.Basic.neg_re,
    Data.Gaussian.Basic.neg_im, Data.Gaussian.Basic.one_re,
    Data.Gaussian.Basic.one_im] <;> ring1

/-- Actual polynomial reflection identifies the supplied reflected source with the same original physical path point. -/
theorem source_point (reversed : Reversal reading parameter) (center : Rational)
    (original : parameter = reflection center) (time : Rational) :
    reversed.sourceCurve.point time = path.curve.point (center - time) := by
  rewrite [reversed.source_eq]
  exact path.curve.point_precompose parameter time (center - time) (by
    rewrite [original, reflection_eval]
    rfl)

/-- The actual reflected source quotient differential reads the negative original velocity at the reflected time. -/
theorem source_tangent (reversed : Reversal reading parameter) (center : Rational)
    (original : parameter = reflection center) (time : Rational)
    (defined : path.curve.denominatorAt (center - time) ≠ 0) :
    reversed.sourceDifferential.tangent time = -source.tangent (center - time) := by
  let target := reversed.sourceDifferential.cast reversed.source_eq
  have actual := source.tangent_precompose parameter target time (center - time)
    (by rewrite [original, reflection_eval]; rfl) defined
  have derivative : (Derivative.derivative parameter).eval
      (Data.Gaussian.Cast.Path.ofCoordinate time) = -1 := by
    rewrite [original, reflection_derivative]
    rfl
  rewrite [derivative] at actual
  apply (reversed.sourceDifferential.cast_tangent reversed.source_eq time).symm.trans
  apply actual.trans
  apply Data.Gaussian.Basic.ext <;> simp only [Data.Gaussian.Basic.mul_re,
    Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.neg_re,
    Data.Gaussian.Basic.neg_im, Data.Gaussian.Basic.one_re,
    Data.Gaussian.Basic.one_im] <;> ring1

/-- Actual reflected physical points use the original step and prefix, normalized by the same terminal inverse cache. -/
theorem point_eq (reversed : Reversal reading parameter) (center : Rational)
    (original : parameter = reflection center) (index : Index bank) (time : Rational) :
    reversed.point index time = reversed.inverse * reading.point (originalIndex index) (center - time) := by
  dsimp only [point]
  rewrite [reversed.curve_eq, RationalCurve.point_precompose _ _ time (center - time)
    (by rewrite [original, reflection_eval]; rfl), RationalCurve.scale_point]
  exact Data.Gaussian.Basic.mul_assoc _ _ _

/-- The actual reflected physical quotient tangent is the negative original tangent with its same inverse prefix.

The target differential belongs to the retained reflected curve. The genuine
polynomial chain rule, constant-scaling rule and reflection derivative
derive the sign; no derivative relation is part of the cache invariant.
-/
theorem tangent_eq (reversed : Reversal reading parameter) (center : Rational)
    (original : parameter = reflection center) (index : Index bank) (time : Rational)
    (defined : (reading.entry (originalIndex index)).values.curve.denominatorAt (center - time) ≠ 0) :
    reversed.tangent index time = -(reversed.inverse * reading.tangent (originalIndex index) (center - time)) := by
  let factor := reversed.inverse * reading.physicalPrefix (originalIndex index).val (originalIndex index).isLt.le
  let scaled := (reading.entry (originalIndex index)).values.curve.scale factor
  let scaledDifferential := RationalCurve.Differential.ofCurve scaled
  let target := (reversed.differential index).cast (reversed.curve_eq index)
  have actual := scaledDifferential.tangent_precompose parameter target time (center - time)
    (by rewrite [original, reflection_eval]; rfl)
    ((reading.entry (originalIndex index)).values.curve.scale_defined factor _ defined)
  have scaling := (reading.entry (originalIndex index)).values.differential.tangent_scale
    factor scaledDifferential (center - time)
  have derivative : (Derivative.derivative parameter).eval
      (Data.Gaussian.Cast.Path.ofCoordinate time) = -1 := by
    rewrite [original, reflection_derivative]
    rfl
  rewrite [derivative, scaling] at actual
  apply ((reversed.differential index).cast_tangent (reversed.curve_eq index) time).symm.trans
  apply actual.trans
  change (reversed.inverse * reading.physicalPrefix (originalIndex index).val (originalIndex index).isLt.le *
    (reading.entry (originalIndex index)).values.differential.tangent (center - time)) * (-1) = _
  rewrite [Data.Gaussian.Basic.mul_assoc]
  dsimp only [Path.tangent]
  apply Data.Gaussian.Basic.ext <;> simp only [Data.Gaussian.Basic.mul_re,
    Data.Gaussian.Basic.mul_im, Data.Gaussian.Basic.neg_re,
    Data.Gaussian.Basic.neg_im, Data.Gaussian.Basic.one_re,
    Data.Gaussian.Basic.one_im] <;> ring1

/-- The actual backward interval reflects the same original bounded occurrence's two physical endpoints. -/
@[expose] def interval (_reversed : Reversal reading parameter) (center : Rational) (index : Index bank) : Interval :=
  Interval.reflection center (reading.entry (originalIndex index)).interval

/-- The actual interval inventory retains the original finite chain in its exact reversed occurrence order. -/
def intervals (_reversed : Reversal reading parameter) (center : Rational) : List Interval :=
  (bank.entries.map Entry.interval).reverse.map (Interval.reflection center)

/-- The original occurrence count is unchanged by actual interval reflection and reversal. -/
theorem intervals_length (reversed : Reversal reading parameter) (center : Rational) :
    (reversed.intervals center).length = bank.entries.length := by
  dsimp only [intervals]
  rewrite [Map.length_map, Reverse.length_reverse, Map.length_map]
  rfl

/-- The retained original endpoint chain derives the actual reversed physical chain. -/
theorem chain (reversed : Reversal reading parameter) (center start finish : Rational)
    (original : Interval.Chain start finish (bank.entries.map Entry.interval)) :
    Interval.Chain (center - finish) (center - start) (reversed.intervals center) :=
  original.reflection center

/-- The reflected interval at a bounded position belongs to that same actual reversed occurrence inventory. -/
theorem intervals_get (reversed : Reversal reading parameter) (center : Rational) (index : Index bank) :
    (reversed.intervals center)[index.val]'((reversed.intervals_length center).symm ▸ index.isLt) =
      reversed.interval center index := by
  have originalBound : index.val < (bank.entries.map Entry.interval).reverse.length := by
    rewrite [Reverse.length_reverse, Map.length_map]
    exact index.isLt
  dsimp only [intervals, interval, Path.entry]
  apply (Map.getElem_map (Interval.reflection center) _ index.val originalBound _).trans
  apply congrArg (Interval.reflection center)
  have reverseSelected : (bank.entries.map Entry.interval).length - (index.val + 1) <
      (bank.entries.map Entry.interval).length := by
    rewrite [Map.length_map]
    exact (originalIndex index).isLt
  apply (Reverse.getElem_reverse (bank.entries.map Entry.interval) index.val
    (by rewrite [Map.length_map]; exact index.isLt) originalBound reverseSelected).trans
  have scalar : (bank.entries.map Entry.interval).length - (index.val + 1) = (originalIndex index).val := by
    rewrite [Map.length_map, originalIndex_val]
    rfl
  apply (getElem_congr rfl scalar _).trans
  exact Map.getElem_map Entry.interval bank.entries (originalIndex index).val (originalIndex index).isLt _

/-- The actual two original occurrences selected in backward order share their same original physical endpoint. -/
private theorem original_meeting (reading : Path bank) (index : Nat) (bound : index + 1 < bank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval)) :
    (reading.entry (originalIndex (⟨index + 1, bound⟩ : Index bank))).interval.finish =
      (reading.entry (originalIndex
        (⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩ : Index bank))).interval.start := by
  let current : Index bank := ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
  let next : Index bank := ⟨index + 1, bound⟩
  have offset := originalIndex_next (bank := bank) index bound
  have nextBound : (originalIndex next).val + 1 < bank.entries.length := by
    rewrite [offset]
    exact (originalIndex current).isLt
  have actual := chain.adjacent (originalIndex next).val (by rewrite [Map.length_map]; exact nextBound)
  rewrite [Map.getElem_map Entry.interval bank.entries (originalIndex next).val (originalIndex next).isLt _,
    Map.getElem_map Entry.interval bank.entries ((originalIndex next).val + 1) nextBound _] at actual
  change (reading.entry (originalIndex next)).interval.finish =
    (reading.entry ⟨(originalIndex next).val + 1, nextBound⟩).interval.start at actual
  have same : (⟨(originalIndex next).val + 1, nextBound⟩ : Index bank) = originalIndex current :=
    Fin.ext offset
  exact actual.trans (congrArg (fun position : Index bank => (reading.entry position).interval.start) same)

/-- Adjacent actual reflected occurrences meet at the same backward physical time. -/
theorem interval_meeting (reversed : Reversal reading parameter) (center : Rational)
    (index : Nat) (bound : index + 1 < bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval)) :
    (reversed.interval center ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).finish =
      (reversed.interval center ⟨index + 1, bound⟩).start :=
  congrArg (center - ·) (original_meeting reading index bound start finish chain).symm

/-- Actual neighboring backward curve readings coincide at their same reflected interval endpoint.

The original chain determines the two selected physical endpoints. Original
start and finish laws identify their retained prefixes; the actual reversed
index equation then identifies those same stored prefix readings.
-/
theorem continuous (reversed : Reversal reading parameter) (center : Rational)
    (original : parameter = reflection center) (index : Nat) (bound : index + 1 < bank.entries.length)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (domain : Step.Domain scale map
      (reading.entry (originalIndex
        (⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩ : Index bank))).interval.start) :
    reversed.point ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
      (reversed.interval center ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).finish =
      reversed.point ⟨index + 1, bound⟩
        (reversed.interval center ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩).finish := by
  let current : Index bank := ⟨index, Nat.lt_trans (Nat.lt_succ_self index) bound⟩
  let next : Index bank := ⟨index + 1, bound⟩
  have meeting := original_meeting reading index bound start finish chain
  have timeEq : center - (reversed.interval center current).finish =
      (reading.entry (originalIndex current)).interval.start := by
    dsimp only [interval, Interval.reflection]
    ring1
  change reversed.point current (reversed.interval center current).finish =
    reversed.point next (reversed.interval center current).finish
  rewrite [reversed.point_eq center original, reversed.point_eq center original, timeEq,
    reading.point_start _ domain, ← meeting, reading.point_finish]
  apply congrArg (reversed.inverse * ·)
  exact reading.physicalPrefix_congr (originalIndex current).val ((originalIndex next).val + 1)
    (originalIndex current).isLt.le (originalIndex next).isLt (originalIndex_next index bound).symm

/-- The first actual backward reading is the identity at the original physical finish point. -/
theorem initial (reversed : Reversal reading parameter) (start finish : Rational)
    (original : parameter = reflection (start + finish)) (nonempty : 0 < bank.entries.length)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) : reversed.point ⟨0, nonempty⟩ start = 1 := by
  have last : (originalIndex (⟨0, nonempty⟩ : Index bank)).val + 1 = bank.entries.length := by
    rewrite (config := {transparency := .default}) [originalIndex_val]
    change bank.entries.length - (0 + 1) + 1 = bank.entries.length
    omega0
  have timeEq : start + finish - start = finish := by ring1
  rewrite (config := {transparency := .default}) [reversed.point_eq (start + finish) original, timeEq,
    reading.endpoint _ last start finish chain, reversed.inverse_eq]
  exact Canonical.inv_mul_cancel _ (reading.terminal_nonzero _ last start finish chain
    startDomain finishDomain domains)

/-- The final actual backward reading is the retained inverse of the same original physical endpoint product. -/
theorem endpoint (reversed : Reversal reading parameter) (index : Index bank)
    (last : index.val + 1 = bank.entries.length) (start finish : Rational)
    (original : parameter = reflection (start + finish))
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (domain : Step.Domain scale map start) : reversed.point index finish = reversed.inverse := by
  have nonempty : 0 < bank.entries.length := Nat.zero_lt_of_lt index.isLt
  have first : originalIndex index = (⟨0, nonempty⟩ : Index bank) := by
    apply Fin.ext
    rewrite [originalIndex_val]
    change bank.entries.length - (index.val + 1) = 0
    exact Nat.sub_eq_zero_of_le (Nat.le_of_eq last.symm)
  have timeEq : start + finish - finish = start := by ring1
  rewrite [reversed.point_eq (start + finish) original, timeEq, first,
    reading.initial nonempty start finish chain domain, Data.Gaussian.Basic.mul_one]
  rfl

/-- The actual terminal inverse has exactly the metric normalization from original finish back to original start. -/
theorem inverse_quadrance (reversed : Reversal reading parameter) (last : Index bank)
    (last_eq : last.val + 1 = bank.entries.length) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * reversed.inverse.normSq =
      (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 := by
  have nonzero := reading.terminal_nonzero last last_eq start finish chain startDomain finishDomain domains
  have measured := reading.point_quadrance last start finish finish chain startDomain finishDomain domains
  rewrite [reading.endpoint last last_eq start finish chain] at measured
  have normNonzero : bank.cached.physicalProduct.normSq ≠ 0 :=
    fun zero => nonzero ((Canonical.normSq_eq_zero _).mp zero)
  rewrite [reversed.inverse_eq, Canonical.normSq_inv _ nonzero]
  calc
    _ = ((scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
        bank.cached.physicalProduct.normSq) * bank.cached.physicalProduct.normSq⁻¹ :=
      congrArg (· * bank.cached.physicalProduct.normSq⁻¹) measured.symm
    _ = (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
        (bank.cached.physicalProduct.normSq * bank.cached.physicalProduct.normSq⁻¹) := by ring1
    _ = _ := by
      rewrite [Fraction.Field.mul_inv_cancel _ normNonzero]
      ring1

/-- Every actual reflected physical curve preserves the original metric measured from its true backward start. -/
theorem point_quadrance (reversed : Reversal reading parameter) (index last : Index bank)
    (last_eq : last.val + 1 = bank.entries.length) (start finish time : Rational)
    (original : parameter = reflection (start + finish))
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domain : Step.Domain scale map (start + finish - time))
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (scale.eval (Point.environment (map.eval ⟨start + finish - time, 0⟩))) ^ 2 *
      (reversed.point index time).normSq =
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 := by
  rewrite [reversed.point_eq (start + finish) original, Canonical.normSq_mul]
  calc
    _ = reversed.inverse.normSq *
        ((scale.eval (Point.environment (map.eval ⟨start + finish - time, 0⟩))) ^ 2 *
          (reading.point (originalIndex index) (start + finish - time)).normSq) := by ring1
    _ = reversed.inverse.normSq * (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 :=
      congrArg (reversed.inverse.normSq * ·)
        (reading.point_quadrance (originalIndex index) start finish (start + finish - time)
          chain startDomain domain domains)
    _ = _ := (Fraction.Field.mul_comm _ _).trans
      (reversed.inverse_quadrance last last_eq start finish chain startDomain finishDomain domains)

/-- Actual reflected transport preserves the pairing of two original vectors in the same physical metric.

The actual backward initial metric is the original finish metric. Its exact
normalization follows from the retained original terminal product and the
genuine reflected physical curves.
-/
theorem pairing (reversed : Reversal reading parameter) (index last : Index bank)
    (last_eq : last.val + 1 = bank.entries.length) (start finish time : Rational)
    (original : parameter = reflection (start + finish)) (first second : Canonical)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domain : Step.Domain scale map (start + finish - time))
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    ((Field.conformal (RationalFunction.mul scale scale)).formAt
      (map.eval ⟨start + finish - time, 0⟩)).pairing
      ⟨(reversed.point index time * first).re, (reversed.point index time * first).im⟩
      ⟨(reversed.point index time * second).re, (reversed.point index time * second).im⟩ =
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
          (first.re * second.re + first.im * second.im) := by
  rewrite [Field.Conformal.formAt, RationalFunction.eval_mul]
  dsimp only [Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
  simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im]
  calc
    _ = ((scale.eval (Point.environment (map.eval ⟨start + finish - time, 0⟩))) ^ 2 *
        (reversed.point index time).normSq) * (first.re * second.re + first.im * second.im) := by
      dsimp only [Canonical.normSq]
      ring1
    _ = _ := congrArg (fun value : Rational => value * (first.re * second.re + first.im * second.im))
      (reversed.point_quadrance index last last_eq start finish time original chain
        startDomain finishDomain domain domains)

/-- Read the actual backward connection derivative from the retained reflected source and physical quotient tangents.

The numeric connection is supplied at the original chart's actual reflected
point. No metric, connection, source curve, physical curve or differential
is constructed by this reader.
-/
@[expose] def defect (reversed : Reversal reading parameter) (center : Rational) (index : Index bank) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨center - time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale))
      (map.eval ⟨center - time, 0⟩) admitted} (connection : Connection data) : Point Rational :=
  let velocity := reversed.sourceDifferential.tangent time
  let position := reversed.point index time
  let derivative := reversed.tangent index time
  connection.covariantDerivative ⟨velocity.re, velocity.im⟩
    ⟨position.re, position.im⟩ ⟨derivative.re, derivative.im⟩

/-- The actual backward residual is the negative original covariant residual with its same cached terminal inverse.

Both the true source velocity and physical quotient tangent reverse sign.
The actual square-conformal connection matrix derives the stated action at
the same physical chart point, with all original connection caches retained.
-/
theorem defect_eq (reversed : Reversal reading parameter) (center : Rational)
    (original : parameter = reflection center) (index : Index bank) (time : Rational)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨center - time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale))
      (map.eval ⟨center - time, 0⟩) admitted} (connection : Connection data)
    (domain : Step.Domain scale map (center - time)) :
    reversed.defect center index time connection =
      let actual := reading.defect (originalIndex index) (center - time) connection
      let result := -(reversed.inverse * (⟨actual.x, actual.y⟩ : Canonical))
      (⟨result.re, result.im⟩ : Point Rational) := by
  dsimp only [defect]
  rewrite [reversed.source_tangent center original time (path.defined _ domain.1),
    reversed.point_eq center original,
    reversed.tangent_eq center original _ _
      ((reading.entry (originalIndex index)).values.defined _ domain.1 domain.2.1 domain.2.2.ne')]
  change connection.covariantDerivative
    ⟨(-source.tangent (center - time)).re, (-source.tangent (center - time)).im⟩
    ⟨(reversed.inverse * reading.point (originalIndex index) (center - time)).re,
      (reversed.inverse * reading.point (originalIndex index) (center - time)).im⟩
    ⟨(-(reversed.inverse * reading.tangent (originalIndex index) (center - time))).re,
      (-(reversed.inverse * reading.tangent (originalIndex index) (center - time))).im⟩ =
      let actual := connection.covariantDerivative
        ⟨(source.tangent (center - time)).re, (source.tangent (center - time)).im⟩
        ⟨(reading.point (originalIndex index) (center - time)).re,
          (reading.point (originalIndex index) (center - time)).im⟩
        ⟨(reading.tangent (originalIndex index) (center - time)).re,
          (reading.tangent (originalIndex index) (center - time)).im⟩
      let result := -(reversed.inverse * (⟨actual.x, actual.y⟩ : Canonical))
      (⟨result.re, result.im⟩ : Point Rational)
  dsimp only [Connection.covariantDerivative]
  rewrite [Conformal.Square.along connection _ domain.2.1 domain.2.2.ne',
    Conformal.Square.along connection _ domain.2.1 domain.2.2.ne']
  dsimp only [Conformal.Square.variation, Conformal.Square.angular]
  simp only [Data.Gaussian.Basic.mul_re, Data.Gaussian.Basic.mul_im,
    Data.Gaussian.Basic.neg_re, Data.Gaussian.Basic.neg_im, Fraction.Field.div_eq_mul_inv_direct]
  apply Point.ext <;> ring1

end Reversal

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
