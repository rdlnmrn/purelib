module

public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Table
public import Purelib.Approximation.Gaussian.Name.Sampling
public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Sampling
import Purelib.Data.List.Map

/-! # Equal-index source readings of persistent finite CCL tables -/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.CCL.Table.TableCursor

open Purelib.Data
open Purelib.Approximation.Gaussian
open Cursor.Basic (ChannelCursor)
open Purelib.Data.Rat.Fraction (Rational)

/-- Read the witness of each cursor's original source state, in table order. -/
@[expose] def originReadings (table : TableCursor) : List Gaussian.Basic.Canonical :=
  table.entries.map ChannelCursor.originReading

/-- Start each original coherent channel on its native sampling trajectory at the shared index. -/
@[expose] def atSampleIndex (channels : List CoherentNamed) (stage : Nat) : TableCursor :=
  ⟨channels.map fun channel => ChannelCursor.atSampleIndex channel stage⟩

/-- The ordered original channels read their canonical samples at exactly the same index. -/
theorem atSampleIndex_readings (channels : List CoherentNamed) (stage : Nat) :
    (atSampleIndex channels stage).originReadings =
      channels.map (fun channel => (Name.Sampling.approximation channel.name).sample stage) := by
  induction channels with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons _) ih

/-- Start the cursors of explicit sample programs directly at their common input index. -/
@[expose] def atApproximationIndex (sources : List Sequence.ApproximationData) (stage : Nat) : TableCursor :=
  ⟨sources.map fun source => ChannelCursor.atState (CoherentNamed.ofApproximation source) stage⟩

/-- The actual cursor origins carry precisely the supplied programs' equal-index readings. -/
theorem atApproximationIndex_readings (sources : List Sequence.ApproximationData) (stage : Nat) :
    (atApproximationIndex sources stage).originReadings = sources.map (fun source => source.sample stage) := by
  induction sources with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons _) ih

/-- Further bit and accuracy requests retain the same ordered source readings, including repeated entries. -/
theorem request_originReadings (table : TableCursor) (target : Rational) (positive : 0 < target) (bits : Nat) :
    (table.request target positive bits).originReadings = table.originReadings := by
  simp only [originReadings, request, List.Map.map_map, Function.comp_def, ChannelCursor.request, -eq_self, -iff_self]
  rfl

end Purelib.Approximation.Gaussian.Name.Coherent.CCL.Table.TableCursor
end
