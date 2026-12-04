module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path.Reversal
public import Purelib.Integration.Partition.Interval.Coverage
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map

/-!
# Actual time locations in retained forward and reflected transport paths

Locations select bounded original entries from their supplied chain. Forward
and reflected readers consume those same occurrence indices and retained
prefix/curve/differential caches. Reflected selection scans a separately
retained reversed entry list, without constructing an interval list.

At a shared endpoint the first occurrence in the supplied order is selected.
The forward and backward selectors can therefore choose different original
sides. Their tangents are read at those actual sides; no equality between
oppositely selected seam derivatives is asserted.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Data.List
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
  {bank : Bank scale path source}

/-- A time location retains the actual original bank entry, interval projection and physical time bounds. -/
@[expose] def Location (bank : Bank scale path source) (time : Rational) : Type :=
  Interval.Location bank.entries Entry.interval time

/-- Locate an admitted physical time in the same original retained forward occurrence inventory.

An exact seam belongs to the earliest finishing occurrence in this supplied
order. The chain and global bounds are evidence only; execution scans the
original entry spine and its actual rational finishing coordinates.
-/
def locate (_reading : Path bank) (start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (nonempty : 0 < bank.entries.length) (lower : start ≤ time) (upper : time ≤ finish) :
    Location bank time :=
  Interval.Chain.locate Entry.interval time bank.entries start finish chain nonempty lower upper

/-- The actual forward scan selects the earliest original containing occurrence with its retained bounded coordinate. -/
theorem locate_earliest (reading : Path bank) (start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (nonempty : 0 < bank.entries.length) (lower : start ≤ time) (upper : time ≤ finish) :
    (reading.locate start finish time chain nonempty lower upper).Earliest :=
  Interval.Chain.locate_earliest Entry.interval time bank.entries start finish chain nonempty lower upper

/-- A retained first-entry equation certifies the deterministic forward seam selection without reducing caches. -/
theorem locate_head (reading : Path bank) (start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (nonempty : 0 < bank.entries.length) (lower : start ≤ time) (upper : time ≤ finish)
    (head : Entry scale path source) (remaining : List (Entry scale path source))
    (original : bank.entries = head :: remaining) (inside : time ≤ head.interval.finish) :
    (reading.locate start finish time chain nonempty lower upper).index.val = 0 :=
  Interval.Chain.locate_head Entry.interval time bank.entries head remaining original start finish
    chain nonempty lower upper inside

/-- Read the retained forward prefix and physical curve at the same selected original time occurrence. -/
@[expose] def pointAt (reading : Path bank) {time : Rational} (location : Location bank time) : Canonical :=
  reading.point location.index time

/-- Read the actual selected original quotient tangent with its same retained physical prefix. -/
@[expose] def tangentAt (reading : Path bank) {time : Rational} (location : Location bank time) : Canonical :=
  reading.tangent location.index time

/-- Transporting the same original bank identity retains its actual prefix/location point reading. -/
theorem pointAt_transport (reading : Path bank) {time : Rational} (location : Location bank time)
    {target : Bank scale path source} (original : bank = target) :
    (original ▸ reading).pointAt (original ▸ location) = reading.pointAt location := by
  cases original
  rfl

/-- The forward selected reading uses the exact original entry pointer retained by its time location. -/
theorem location_entry (reading : Path bank) {time : Rational} (location : Location bank time) :
    location.entry = reading.entry location.index := rfl

/-- The actual selected physical reading preserves its original metric units at the admitted physical time. -/
theorem pointAt_quadrance (reading : Path bank) {time : Rational} (location : Location bank time)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (domain : Step.Domain scale map time)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (scale.eval (Point.environment (map.eval ⟨time, 0⟩))) ^ 2 * (reading.pointAt location).normSq =
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 :=
  reading.point_quadrance location.index start finish time chain startDomain domain domains

/-- Read the selected original covariant residual using its supplied numeric connection cache. -/
@[expose] def defectAt (reading : Path bank) {time : Rational} (location : Location bank time)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) : Point Rational :=
  reading.defect location.index time connection

/-- The selected genuine covariant residual is the same retained prefix times its actual original step residual. -/
theorem defectAt_eq (reading : Path bank) {time : Rational} (location : Location bank time)
    {admitted : (Field.conformal (RationalFunction.mul scale scale)).Admitted (map.eval ⟨time, 0⟩)}
    {data : Field.Differential (Field.conformal (RationalFunction.mul scale scale)) (map.eval ⟨time, 0⟩) admitted}
    (connection : Connection data) (domain : Step.Domain scale map time) :
    reading.defectAt location connection =
      let actual := location.entry.values.defect source time connection
      let result := reading.physicalPrefix location.index.val location.index.isLt.le *
        (⟨actual.x, actual.y⟩ : Canonical)
      (⟨result.re, result.im⟩ : Point Rational) :=
  reading.defect_eq location.index time connection domain

namespace Reversal

variable {reading : Path bank} {parameter : DensePolynomial Canonical}

/-- Retain the original entries in backward occurrence order once, independently of all later time readers. -/
def entries (_reversed : Reversal reading parameter) : List (Entry scale path source) := bank.entries.reverse

/-- The backward original-entry cache is exactly the original retained bank's reversed occurrence inventory. -/
theorem entries_eq (reversed : Reversal reading parameter) : reversed.entries = bank.entries.reverse :=
  Eq.trans (show reversed.entries = bank.entries.reverse from rfl) (Eq.refl _)

/-- A reflected location retains the supplied actual original entry inventory and reflected interval projection. -/
@[expose] def Location (entries : List (Entry scale path source)) (center time : Rational) : Type :=
  Interval.Location entries (fun entry => Interval.reflection center entry.interval) time

/-- Transport the same retained backward position to the original bank's actual finite occurrence bound. -/
@[expose] def locationIndex {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) : Index bank :=
  ⟨location.index.val, by
    have lengths : entries.length = bank.entries.length :=
      (congrArg List.length original).trans (Reverse.length_reverse bank.entries)
    exact Nat.lt_of_lt_of_le location.index.isLt lengths.le⟩

/-- The backward finite-index adapter preserves the exact original selected natural position. -/
theorem locationIndex_val {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) :
    (locationIndex location original).val = location.index.val := rfl

/-- The selected backward entry is the actual original entry at its reversed bounded occurrence coordinate. -/
theorem location_entry {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) :
    location.entry = reading.entry (originalIndex (locationIndex location original)) := by
  dsimp only [Interval.Location.entry]
  apply (getElem_congr original rfl _).trans
  let index := locationIndex location original
  have bound : index.val < bank.entries.reverse.length := by
    rewrite [Reverse.length_reverse]
    exact index.isLt
  have selected : bank.entries.length - (index.val + 1) < bank.entries.length :=
    (originalIndex index).isLt
  apply (Reverse.getElem_reverse bank.entries index.val index.isLt bound selected).trans
  exact getElem_congr rfl (originalIndex_val index).symm _

/-- The reflected time location supplies genuine membership in the exact selected cached backward interval. -/
theorem location_bounds (reversed : Reversal reading parameter)
    {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) :
    (reversed.interval center (locationIndex location original)).start ≤ time ∧
      time ≤ (reversed.interval center (locationIndex location original)).finish := by
  have lower := location.lower
  have upper := location.upper
  rewrite [location_entry location original] at lower upper
  exact ⟨lower, upper⟩

/-- The same actual reflected selection maps back into its selected original physical occurrence. -/
theorem location_original_bounds (reversed : Reversal reading parameter)
    {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) :
    (reading.entry (originalIndex (locationIndex location original))).interval.start ≤ center - time ∧
      center - time ≤ (reading.entry (originalIndex (locationIndex location original))).interval.finish :=
  Interval.reflection_bounds center _ time (reversed.location_bounds location original).1
    (reversed.location_bounds location original).2

/-- Locate a reflected physical time in the supplied retained backward entry inventory.

The supplied original inventory equation is erased. Execution scans only
that entry list, computing its reflected finishing scalar on demand. No
mapped interval inventory, prefix, curve or differential is constructed.
-/
def locate (_reversed : Reversal reading parameter) (entries : List (Entry scale path source))
    (original : entries = bank.entries.reverse) (center start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (nonempty : 0 < entries.length) (lower : center - finish ≤ time) (upper : time ≤ center - start) :
    Location entries center time :=
  have actualChain : Interval.Chain (center - finish) (center - start)
      (entries.map (fun entry => Interval.reflection center entry.interval)) := by
    rewrite [original]
    change Interval.Chain (center - finish) (center - start)
      (bank.entries.reverse.map (Interval.reflection center ∘ Entry.interval))
    rewrite [← Map.map_map (Interval.reflection center) Entry.interval,
      Reverse.map_reverse Entry.interval bank.entries]
    exact chain.reflection center
  @Interval.Chain.locate (Entry scale path source)
    (fun entry => Interval.reflection center entry.interval) time entries
    (center - finish) (center - start) actualChain nonempty lower upper

/-- The same retained backward first-entry equation certifies selection at an actual reflected seam. -/
theorem locate_head (reversed : Reversal reading parameter) (entries : List (Entry scale path source))
    (original : entries = bank.entries.reverse) (center start finish time : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (nonempty : 0 < entries.length) (lower : center - finish ≤ time) (upper : time ≤ center - start)
    (head : Entry scale path source) (remaining : List (Entry scale path source))
    (inventory : entries = head :: remaining)
    (inside : time ≤ (Interval.reflection center head.interval).finish) :
    (locationIndex (reversed.locate entries original center start finish time chain nonempty lower upper)
      original).val = 0 :=
  Interval.Chain.locate_head (fun entry => Interval.reflection center entry.interval) time entries
    head remaining inventory (center - finish) (center - start) _ nonempty lower upper inside

/-- Read the actual selected reflected quotient curve using the same retained original backward position. -/
@[expose] def pointAt (reversed : Reversal reading parameter)
    {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) : Canonical :=
  reversed.point (locationIndex location original) time

/-- Read the actual selected reflected quotient derivative, without equating derivatives from different seam sides. -/
@[expose] def tangentAt (reversed : Reversal reading parameter)
    {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse) : Canonical :=
  reversed.tangent (locationIndex location original) time

/-- The selected backward position is the original same-occurrence reading times the same retained endpoint inverse. -/
theorem pointAt_eq (reversed : Reversal reading parameter)
    {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse)
    (parameter_eq : parameter = reflection center) :
    reversed.pointAt location original = reversed.inverse *
      reading.point (originalIndex (locationIndex location original)) (center - time) :=
  reversed.point_eq center parameter_eq (locationIndex location original) time

/-- The selected backward derivative is the signed original derivative at that same actual selected original side. -/
theorem tangentAt_eq (reversed : Reversal reading parameter)
    {entries : List (Entry scale path source)} {center time : Rational}
    (location : Location entries center time) (original : entries = bank.entries.reverse)
    (parameter_eq : parameter = reflection center)
    (domain : (reading.entry (originalIndex (locationIndex location original))).values.curve.denominatorAt
      (center - time) ≠ 0) :
    reversed.tangentAt location original = -(reversed.inverse *
      reading.tangent (originalIndex (locationIndex location original)) (center - time)) :=
  reversed.tangent_eq center parameter_eq (locationIndex location original) time domain

end Reversal

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Path
