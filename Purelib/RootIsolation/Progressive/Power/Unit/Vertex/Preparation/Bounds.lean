module

public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Preparation
import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Box.Residual
public import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Nat.Positive

/-!
# Containment of original prepared unit-vertex readings and anchors

Both readbacks use the same saved robust root entry and its whole original
owner identity. Actual geometric readings and rational anchors remain distinct.
-/

public section

namespace Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex.Prepared

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Sign
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Approximation.Gaussian

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

/-- A supplied robust root's actual geometric sample lies in the same original robust owner box.

The output and its retained certified program share the original initial
track. Their pointwise sample readback transports containment without
preparing another root or replacing the original owner.
-/
theorem output_inside {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) (stage : Nat) :
    (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index).Contains
      ((saved.robustRoots.get index).output.val.sample stage) := by
  let entry := saved.robustRoots.get index
  have sampleRead : entry.output.val.sample stage = entry.program.approximation.sample stage :=
    congrArg (fun output : Geometric.GeometricApproximation => output.sample stage) entry.output.property
  have inside := Eq.mpr (congrArg entry.owned.2.val.initial.box.Contains sampleRead)
    (entry.program.sample_initial_inside stage)
  exact Eq.mp (congrArg (fun box : Box => box.Contains (entry.output.val.sample stage))
    (Progressive.Power.Unit.Frame.Preparation.OwnerTrack.initial_box_original entry.owned)) inside

/-- The same saved robust owner's rational anchor lies in its original indexed box.

The complete original owner equality identifies the supplied rational
anchor. This is box membership, not an exact root equation for that anchor.
-/
theorem anchor_inside {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) :
    (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index).Contains
      ((saved.robustRoots.get index).owned.1.owner.owner.box.anchor) := by
  let owner := (saved.robustRoots.get index).owned.1.owner
  let box := Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index
  have read : owner.owner.box.anchor = box.anchor := congrArg (fun actual => actual.box.anchor) owner.owner_eq
  exact Eq.mpr (congrArg box.Contains read) box.contains_anchor

/-- Every saved robust observation has endpoint correction two under the same common factor at an axis vertex.

The actual retained output supplies its original indexed box membership at
every stage. The parameter coordinate squares concern that same vertex;
no root preparation or stream replacement enters the correction.
-/
theorem output_common_correction {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) (stage : Nat)
    (realSquare : (((⟨1, 1⟩ : Canonical) * vertex.value).re) ^ 2 = (1 : Rational))
    (imaginarySquare : (((⟨1, 1⟩ : Canonical) * vertex.value).im) ^ 2 = (1 : Rational)) :
    CauchyComparison.vertexHomotopyCorrection2
      ((⟨1, 1⟩ : Canonical) * (saved.robustRoots.get index).output.val.sample stage ^ degree.value)
      ((⟨1, 1⟩ : Canonical) * vertex.value) = 2 :=
  Power.Unit.Box.Residual.unitRobustBox_common_correction
    (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index
    (saved.output_inside index stage) realSquare imaginarySquare

end Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex.Prepared

end
