module

public import Purelib.Data.Fin.Bijection.Cycle
import Purelib.Data.Gaussian.Norm.Nonzero
import Purelib.Data.Nat.Positive
import Purelib.RootIsolation.Power.Unit.Circuit.Vertex
import Purelib.RootIsolation.Progressive.Chamber.Cycle.Divisibility
public import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
import Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Return
import Purelib.RootIsolation.Progressive.Power.Unit.Frame
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex
import Purelib.Geometry.Gaussian.UnitCircle.Quarter
import Purelib.RootIsolation.Progressive.Chamber.Frame
import Purelib.RootIsolation.Progressive.Chamber.Path.Transport

open Purelib.RootIsolation.Power.Unit

open Purelib

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Finite monodromy for `Z^d - w`

This file specializes finite owner monodromy to the displayed power family.
The first layer records the exact off-zero Bézout identity.  It is uniform in
the displayed positive degree and uses only finite dense-polynomial
calculations:

`-w⁻¹ (Z^d-w) + (w⁻¹ d⁻¹ Z) (Z^d-w)' = 1`.

The later layers use that identity to carry every owner around one explicit
rational circuit of the parameter and to calculate the resulting finite
permutation.
-/

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy

open Purelib.Data.Gaussian

/-- Headline finite monodromy theorem for `Z^d-w`: the explicitly computed
rational unit circuit permutes the `d` isolated owner boxes in one cycle.
Every ingredient is a bounded rational calculation; in particular, the
returned-lift winding used to exclude a shorter orbit is constructed by the
finite sign-event scanner above. -/
theorem unitCircuitMonodromy_isSingleCycle
    (degree : Data.Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    Data.Fin.Bijection.IsSingleCycle
      (Progressive.Power.Unit.Circuit.Loop.unitCircuitLoop degree degreeAtLeastTwo).monodromy := open Purelib.Data in by
  apply Progressive.Chamber.Cycle.Divisibility.monodromy_isSingleCycle_of_returnWinding degree
    (loop := Progressive.Power.Unit.Circuit.Loop.unitCircuitLoop degree degreeAtLeastTwo)
  · unfold Geometry.Gaussian.UnitCircle.Basic.UnitVertex.frame
    exact Progressive.Power.Unit.Frame.robustChamberFrame_degree
      (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one
        (Circuit.Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0).unit)
      (Circuit.Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0).unit
      degree degreeAtLeastTwo
  · intro index circuits _circuitsPositive returned
    exact Progressive.Power.Unit.Circuit.Return.unitCircuitReturnWindingCertificate degree degreeAtLeastTwo
      index circuits returned
end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy

end

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy

open Purelib.Data
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation

/-- The original power circuit's frame has the supplied power degree. -/
theorem frame_degree (degree : Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    ((Circuit.Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0).frame
      degree degreeAtLeastTwo).degree = degree.value := by
  unfold UnitVertex.frame
  exact Progressive.Power.Unit.Frame.robustChamberFrame_degree
    (Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one
      (Circuit.Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0).unit)
    (Circuit.Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0).unit
    degree degreeAtLeastTwo

/-- Every original circuit-start owner box is the same degree-indexed robust Newton box at the exact unit parameter.

The circuit's first vertex is exactly one. Its original frame-degree
transport preserves the same finite index; exact parameter congruence
identifies the retained Newton boxes and their original ownership.
-/
theorem frame_owner_box (degree : Nat.Positive.RootDegree) (atLeastTwo : 2 ≤ degree.value) (index : Fin degree.value) :
    (((Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0).frame degree atLeastTwo).owner
      (Fin.cast (frame_degree degree atLeastTwo).symm index)).box =
        Power.Unit.Box.unitRobustBox (by decide : (1 : Gaussian.Basic.Canonical) ≠ 0)
          (by decide : Gaussian.Norm.Basic.normSq (1 : Gaussian.Basic.Canonical) = 1) degree atLeastTwo index := by
  let vertex := Circuit.Vertex.unitCircuitVertex .first degree atLeastTwo 0
  let nonzero := Gaussian.Norm.Nonzero.nonzero_of_normSq_eq_one vertex.unit
  have original := Progressive.Power.Unit.Frame.robustChamberFrame_owner_box nonzero vertex.unit degree atLeastTwo
    (Fin.cast (frame_degree degree atLeastTwo).symm index)
  have indices : Fin.cast (Progressive.Power.Unit.Frame.robustChamberFrame_degree nonzero vertex.unit degree atLeastTwo)
      (Fin.cast (frame_degree degree atLeastTwo).symm index) = index := Fin.ext rfl
  rw [indices] at original
  exact original.trans (Power.Unit.Box.congr_parameter nonzero (by decide) vertex.unit (by decide)
    degree atLeastTwo index (Power.Unit.Circuit.Point.first_zero degree atLeastTwo))

/-- Reindex the actual closed power-circuit permutation by its original power degree.

The retained maps are those of the certified chamber loop. The frame-degree
equality transports their bounds without choosing a new sheet labelling. -/
@[expose] def permutation (degree : Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value) :
    Fin.Bijection degree.value degree.value :=
  Fin.Bijection.reindex (frame_degree degree degreeAtLeastTwo)
    (Loop.unitCircuitLoop degree degreeAtLeastTwo).monodromy

/-- The reindexed permutation of the original closed power circuit is a single cycle. -/
theorem permutation_isSingleCycle (degree : Nat.Positive.RootDegree)
    (degreeAtLeastTwo : 2 ≤ degree.value) : Fin.Bijection.IsSingleCycle (permutation degree degreeAtLeastTwo) :=
  (unitCircuitMonodromy_isSingleCycle degree degreeAtLeastTwo).reindex
    (frame_degree degree degreeAtLeastTwo)

/-- The reindexed forward action is the same original circuit owner transport. -/
theorem permutation_forward (degree : Nat.Positive.RootDegree) (degreeAtLeastTwo : 2 ≤ degree.value)
    (index : Fin ((Circuit.Vertex.unitCircuitVertex .first degree degreeAtLeastTwo 0).frame
      degree degreeAtLeastTwo).degree) :
    (permutation degree degreeAtLeastTwo).forward (Fin.cast (frame_degree degree degreeAtLeastTwo) index) =
      Fin.cast (frame_degree degree degreeAtLeastTwo)
        ((Loop.unitCircuitLoop degree degreeAtLeastTwo).monodromy.forward index) :=
  Fin.Bijection.reindex_forward (frame_degree degree degreeAtLeastTwo) _ index

end Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Monodromy
