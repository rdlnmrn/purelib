module

public import Purelib.Integration.Path.Primitive
public import Purelib.Integration.Path.Cancellation
public import Purelib.Integration.Program.Gaussian.Reversal
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map

/-!
# Original primitive-path parameter reversal

Each original edge program supplies its genuine coefficient and cell-parameter
reversal. Original endpoint presentations remain indices; overlaps transport
only the endpoint certificates and retain the exact reversed program bank.
-/

public section

namespace Purelib.Integration.Path.Primitive

open Purelib
open Approximation.Gaussian
open Approximation.Gaussian.Name.Coherent
open Purelib.Integration.Program.Gaussian
open Data.List

/-- Swapping the two original primitive endpoints negates their operational difference. -/
def primitiveDifference_reverse (start finish : CoherentNamed) :
    Equivalence.NamedEquivalent (primitiveDifference finish start).name
      (CoherentNamed.neg (primitiveDifference start finish)).name :=
  Coherent.Additive.equivalent_neg_of_add_zero _ _
    ((primitiveDifference_compose start finish start).trans (primitiveDifference_self_zero start))

namespace PrimitiveEdge

/-- Reverse an original primitive edge using the actual parameter-reversed original program.

The constructor retains both original endpoint names in opposite order. The
original program's stagewise coefficient reversal and operational output
cancellation prove its new endpoint difference.
-/
@[expose] def reverseParameter {start finish : CoherentNamed} (edge : PrimitiveEdge start finish) :
    PrimitiveEdge finish start where
  program := edge.program.reverseParameter
  integral_eq_difference :=
    (Cancellation.BoundaryPair.ofProgramReversal edge.program
      (Basic.RefinementProgram.ReversalModels.ofParameter edge.program)).reverse_eq_neg.trans
      ((Coherent.Additive.coherentNeg_respects _ _ edge.integral_eq_difference).trans
        (primitiveDifference_reverse start finish).symm)

/-- The reversed primitive edge adopts the exact genuine reversal of its original program. -/
theorem reverseParameter_program {start finish : CoherentNamed} (edge : PrimitiveEdge start finish) :
    edge.reverseParameter.program = edge.program.reverseParameter := rfl

end PrimitiveEdge

namespace PrimitivePath

/-- Append a supplied original edge through an operationally identified joining endpoint.

The original edge program is retained literally, including when the left path
is empty. In that case only its starting endpoint certificate is transported;
no extra zero program or replacement endpoint owner is introduced.
-/
@[expose] def appendEdge {start finish rightStart rightFinish : CoherentNamed}
    (path : PrimitivePath start finish) (edge : PrimitiveEdge rightStart rightFinish)
    (shared : Equivalence.NamedEquivalent finish.name rightStart.name) : PrimitivePath start rightFinish :=
  match path with
  | .nil value =>
      .cons (edge.changeEndpoints value rightFinish shared.symm (Equivalence.NamedEquivalent.refl _))
        (.nil rightFinish)
  | .cons head tail => .cons head (tail.appendEdge edge shared)
  | .overlap head tail relation => .overlap head (tail.appendEdge edge shared) relation

/-- Appending through an operational overlap retains both original program lists exactly. -/
theorem appendEdge_programs : {start finish rightStart rightFinish : CoherentNamed} →
    (path : PrimitivePath start finish) → (edge : PrimitiveEdge rightStart rightFinish) →
    (shared : Equivalence.NamedEquivalent finish.name rightStart.name) →
      (path.appendEdge edge shared).programs = path.programs ++ [edge.program]
  | _, _, _, _, .nil _, _, _ => rfl
  | _, _, _, _, .cons head tail, edge, shared =>
      congrArg (List.cons head.program) (tail.appendEdge_programs edge shared)
  | _, _, _, _, .overlap head tail _, edge, shared =>
      congrArg (List.cons head.program) (tail.appendEdge_programs edge shared)

/-- Reverse the original primitive path, including every original edge occurrence and operational overlap.

Each edge uses its genuine unit-parameter reversal. Reversing an overlap swaps
its two original endpoint presentations; the append operation adopts those
same reversed edge programs without recalculating their source models.
-/
@[expose] def reverseParameter : {start finish : CoherentNamed} →
    PrimitivePath start finish → PrimitivePath finish start
  | _, _, .nil value => .nil value
  | _, _, .cons head tail => tail.reverseParameter.appendEdge head.reverseParameter
      (Equivalence.NamedEquivalent.refl _)
  | _, _, .overlap head tail shared => tail.reverseParameter.appendEdge head.reverseParameter shared.symm

/-- The reversed primitive path retains precisely the reversed original word of genuinely reversed programs. -/
theorem reverseParameter_programs : {start finish : CoherentNamed} →
    (path : PrimitivePath start finish) →
      path.reverseParameter.programs = path.programs.reverse.map Basic.RefinementProgram.reverseParameter
  | _, _, .nil _ => rfl
  | _, _, .cons head tail => by
      rw [reverseParameter, appendEdge_programs, reverseParameter_programs tail]
      rw [programs, Reverse.reverse_cons, Map.map_append]
      rfl
  | _, _, .overlap head tail _ => by
      rw [reverseParameter, appendEdge_programs, reverseParameter_programs tail]
      rw [programs, Reverse.reverse_cons, Map.map_append]
      rfl

/-- Two supplied original primitive paths with opposite endpoint owners have opposite operational integrals.

Both supplied paths retain their actual programs. Their original endpoint
FTC certificates and the original endpoint-difference cancellation identify
the reverse path's output without constructing a replacement path.
-/
def integralSum_reverse_endpoints {start finish : CoherentNamed}
    (path : PrimitivePath start finish) (reverse : PrimitivePath finish start) :
    Equivalence.NamedEquivalent reverse.integralSum.name (CoherentNamed.neg path.integralSum).name :=
  reverse.integralSum_eq_difference.trans
    ((primitiveDifference_reverse start finish).trans
      (Coherent.Additive.coherentNeg_respects _ _ path.integralSum_eq_difference.symm))

/-- The actual parameter-reversed source path has the negative original operational integral. -/
def reverseParameter_integralSum {start finish : CoherentNamed} (path : PrimitivePath start finish) :
    Equivalence.NamedEquivalent path.reverseParameter.integralSum.name (CoherentNamed.neg path.integralSum).name :=
  path.integralSum_reverse_endpoints path.reverseParameter

/-- Reversed source-program stage readings negate the original stage readings in reverse order. -/
theorem reverseParameter_samples {start finish : CoherentNamed} (path : PrimitivePath start finish) (depth : Nat) :
    path.reverseParameter.programs.map (fun program => (program.model depth).integralSample) =
      (path.programs.map (fun program => (program.model depth).integralSample)).reverse.map
        (fun sample => -sample) := by
  rw [reverseParameter_programs, Map.map_map, ← Reverse.map_reverse, Map.map_map]
  apply Map.map_congr_left
  intro program _member
  exact program.reverseParameter_integralSample depth

end PrimitivePath

end Purelib.Integration.Path.Primitive

end
