module

public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic
public import Purelib.Approximation.Gaussian.Sequence.SamplePrefix
import Purelib.Approximation.Gaussian.Process.Sampling

/-! # Persistent cursors at original sample indices -/

public section
namespace Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic.ChannelCursor

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian

/-- The actual process witness at the retained cursor origin. -/
@[expose] def originReading (entry : ChannelCursor) : Canonical :=
  (entry.channel.name.process.witness entry.rootState).val

/-- The center of the original process ball used by a homogeneous chart. -/
@[expose] def originCenter (entry : ChannelCursor) : Canonical :=
  (entry.channel.name.process.ball entry.rootState).center

/-- Start a named channel at the corresponding state on its original canonical sampling trajectory. -/
@[expose] def atSampleIndex (channel : CoherentNamed) (stage : Nat) : ChannelCursor :=
  atState channel (Process.Sampling.stateAt channel.name.process channel.name.state stage)

/-- Start an original approximation at a saved sample, with its original fallback on all other indices. -/
@[expose] def ofSavedSample (source : Sequence.ApproximationData) (entry : Sequence.SamplePrefix.Entry source) :
    ChannelCursor :=
  let cache := Sequence.SamplePrefix.ofEntries source [entry]
  atState (CoherentNamed.ofApproximation cache.view) entry.index

/-- The witness at the saved origin consumes the retained observation. -/
theorem ofSavedSample_origin (source : Sequence.ApproximationData) (entry : Sequence.SamplePrefix.Entry source) :
    (ofSavedSample source entry).originReading = entry.value :=
  Sequence.SamplePrefix.read_head entry []

/-- The saved cursor witness agrees with the original program at the unchanged index. -/
theorem ofSavedSample_source (source : Sequence.ApproximationData) (entry : Sequence.SamplePrefix.Entry source) :
    (ofSavedSample source entry).originReading = source.sample entry.index :=
  (ofSavedSample_origin source entry).trans entry.value_eq

/-- The center read by a projective chart is the same saved finite observation. -/
theorem ofSavedSample_center (source : Sequence.ApproximationData) (entry : Sequence.SamplePrefix.Entry source) :
    (ofSavedSample source entry).originCenter = (ofSavedSample source entry).originReading := rfl

/-- Sampling the saved channel at any native request index agrees with the original named program. -/
theorem ofSavedSample_named (source : Sequence.ApproximationData) (entry : Sequence.SamplePrefix.Entry source)
    (index : Nat) : (Name.Sampling.approximation (ofSavedSample source entry).channel.name).sample index =
      (Name.Sampling.approximation source.toNamed).sample index :=
  (Sequence.SamplePrefix.ofEntries source [entry]).named_sample index

end Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic.ChannelCursor
end
