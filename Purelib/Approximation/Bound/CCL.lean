module

public import Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Request
public import Purelib.Approximation.Gaussian.Process.RationalBound
import Purelib.Approximation.Bound.Operational
import Purelib.Data.CCL.Encoding.Parser.State
import Purelib.Data.CCL.Progressive.Cursor.Request
import Purelib.Data.CCL.Transducer.Machine.Committed
import Purelib.Data.CCL.Transducer.Mode.Semantics
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Geometry.Projective.Line.Matrix

/-! # Real-axis CCL cursors on retained rational bounds -/

namespace Purelib.Approximation.BoundProcess

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CCL.Cursor.Basic (ChannelCursor)
open Purelib.Data.CCL
open Purelib.Data.CCL.Encoding.Parser
open Purelib.Data.CCL.Transducer.Mode.Semantics
open Purelib.Data.Gaussian
open Purelib.Geometry.Projective

/-- Start a coherent CCL cursor on a supplied state of an overlapping rational bound process.

Every Gaussian refinement uses the original positive-width request at its retained state.
The channel starts at the given state, which is also the root for every later parser certificate. -/
@[expose] public def toChannelCursor (bounds : BoundProcess) (overlap : bounds.Coherent) (state : bounds.State) :
    ChannelCursor :=
  ChannelCursor.initial ⟨⟨Process.RationalBound.toProcess bounds, state⟩, Process.RationalBound.coherent bounds overlap⟩

/-- Every admitted tail of a persistent cursor reconstructs a real point inside its original rational interval.

This applies after any sequence of bit and accuracy requests on that state. The witness is the rational
coordinate itself, together with interval containment and its exact homogeneous readback. -/
public theorem represents_bound (bounds : BoundProcess) {state : bounds.State}
    (cursor : Progressive.Cursor.Request.State (Process.RationalBound.toProcess bounds) state)
    {tail : Basic.Canonical} (possible : SemanticMode.possible cursor.machine.mode tail) :
    ∃ x, (bounds.bound state).Contains x ∧
      (Line.Matrix.act (State.parse (Transducer.Machine.committed cursor.machine)).matrix
        (SemanticMode.parserTail cursor.machine.mode tail)).Equivalent
        (Line.Proj.affine (RationalEmbedding.realPoint x)) := by
  obtain ⟨point, admitted, same⟩ := cursor.exact.exact possible
  obtain ⟨x, inside, rfl⟩ := admitted
  exact ⟨x, inside, same⟩

end Purelib.Approximation.BoundProcess
