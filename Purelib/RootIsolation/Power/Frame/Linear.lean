module

public import Purelib.RootIsolation.Power.Frame
public import Purelib.RootIsolation.Power.Track.Linear
import Purelib.RootIsolation.Power.Track.Value
import Purelib.Riemann.RootContinuation.RootOwnerFrames
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Vector.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Approximation.Gaussian.Equivalence

/-! The actual degree-one power track supplies a complete original frame.
The original occurrence and root program remain the saved owner; arbitrary
query tracks are classified through their same radicand comparisons. The
singleton index law supplies only the final index distinction.
-/

public section

namespace Purelib.RootIsolation.Power.Frame

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Power
open Purelib.Polynomial.Power.Gaussian (rootPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Actual indices at a retained degree-one value have the same bounded natural coordinate. -/
private theorem index_eq_of_degree_one {degree : RootDegree} (one : degree.value = 1)
    (first second : Fin degree.value) : first = second := by
  have firstBound : first.val < 1 := Eq.mp (congrArg (fun count => first.val < count) one) first.isLt
  have secondBound : second.val < 1 := Eq.mp (congrArg (fun count => second.val < count) one) second.isLt
  have firstZero : first.val = 0 := Nat.le_antisymm (Nat.le_of_lt_succ firstBound) (Nat.zero_le _)
  have secondZero : second.val = 0 := Nat.le_antisymm (Nat.le_of_lt_succ secondBound) (Nat.zero_le _)
  exact Fin.ext (firstZero.trans secondZero.symm)

/-- Materialize the actual automatically constructed linear power occurrence in the original frame vector.

The track, its original coefficient-square ambient and its occurrence are
prepared before the vector callback. The same positive RootDegree value
supplies the vector length; no supplied track or replacement owner is used.
-/
def ownersOfDegreeOne (parameter : Canonical) (degree : RootDegree) (one : degree.value = 1) :
    Data.Vector (Occurrence parameter degree) degree.value :=
  let track := Track.ofDegreeOne parameter degree one
  let ambient := largeSquareBox (rootPolynomial parameter degree)
  let owner : Occurrence parameter degree := ⟨ambient, track⟩
  Vector.Basic.vectorOfFn (fun _ => owner)

/-- Each retained degree-one vector entry is its same automatically constructed original power occurrence. -/
theorem ownersOfDegreeOne_eq (parameter : Canonical) (degree : RootDegree) (one : degree.value = 1)
    (index : Fin degree.value) :
    ownersOfDegreeOne parameter degree one index =
      ⟨largeSquareBox (rootPolynomial parameter degree), Track.ofDegreeOne parameter degree one⟩ := by
  unfold ownersOfDegreeOne
  exact Vector.Basic.vectorOfFn_apply _ index

/-- Construct the original complete occurrence frame from its actual automatic degree-one power track.

The retained target's operational comparison to the exact radicand is
prepared before classification queries. Every queried original track uses
its own root-to-radicand comparison, preserving both actual programs and
independent observation clocks. Index uniqueness does not replace those
comparisons or the retained winding geometry.
-/
def ofDegreeOne {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (one : degree.value = 1) : Frame nonzero degree :=
  let owners := ownersOfDegreeOne parameter degree one
  let index : Fin degree.value := ⟨0, degree.positive⟩
  let target := owners index
  let targetToParameter : NamedEquivalent (target.value nonzero).name (Name.Basic.Named.exact parameter) :=
    Track.root_equivalent_parameter_of_degree_one nonzero target.2 one
  { owners := owners
    distinguish := fun first second _ => index_eq_of_degree_one one first second
    select := fun query =>
      let queryToParameter := Track.root_equivalent_parameter_of_degree_one nonzero query.2 one
      ⟨index, queryToParameter.trans targetToParameter.symm⟩ }

/-- The automatic degree-one frame retains the exact original track and ambient at every actual index. -/
theorem ofDegreeOne_owner {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (one : degree.value = 1) (index : Fin degree.value) :
    (ofDegreeOne nonzero degree one).owners index =
      ⟨largeSquareBox (rootPolynomial parameter degree), Track.ofDegreeOne parameter degree one⟩ := by
  unfold ofDegreeOne
  exact ownersOfDegreeOne_eq parameter degree one index

/-- The original degree-one frame satisfies initial-box separation on its distinct actual indices. -/
theorem ofDegreeOne_separated {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (one : degree.value = 1) : InitialSeparated (ofDegreeOne nonzero degree one) := by
  intro first second different
  exact (different (index_eq_of_degree_one one first second)).elim

/-- The actual degree-one frame keeps each retained initial box within its original coefficient square.

The scalar initial-box readback transports the original automatic track's
own ambient refinement. The owner vector, track and polynomial indices are
unchanged; no separately prepared isolation square is compared or rebuilt.
-/
theorem ofDegreeOne_supported {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (one : degree.value = 1) : Supported (ofDegreeOne nonzero degree one) := by
  intro index
  have boxRead := congrArg (fun owner : Occurrence parameter degree => owner.2.initial.box)
    (ofDegreeOne_owner nonzero degree one index)
  exact Eq.mpr (congrArg (fun box => box.Refines (largeSquareBox (rootPolynomial parameter degree))) boxRead)
    (Track.ofDegreeOne parameter degree one).initial.refinesAmbient

namespace Realization

/-- Retain the original nonzero radicand and its actual automatically constructed degree-one frame.

The original Frame.Realization carrier stores that same frame together
with its initial separation and coefficient-square support. Both are the
proved laws of its actual track bank, without a caller occurrence or
higher-degree isolation premise.
-/
def ofDegreeOne {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (one : degree.value = 1) : Realization parameter degree :=
  let frame := Frame.ofDegreeOne nonzero degree one
  ⟨nonzero, frame, Frame.ofDegreeOne_separated nonzero degree one, Frame.ofDegreeOne_supported nonzero degree one⟩

/-- The degree-one realization retains the same automatically constructed original frame. -/
theorem ofDegreeOne_frame {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (one : degree.value = 1) :
    (ofDegreeOne nonzero degree one).2.val = Frame.ofDegreeOne nonzero degree one := by
  unfold ofDegreeOne
  rfl

/-- Construct the original complete frame realization for every positive retained power degree.

The degree-one case uses its actual automatic linear track and classifier.
The higher case calls the unchanged original isolation factory with its
proved degree bound, retaining the complete original result payload.
-/
def ofPositiveParameter {parameter : Canonical} (nonzero : parameter ≠ 0) (degree : RootDegree) :
    Realization parameter degree :=
  if two : 2 ≤ degree.value then ofParameter nonzero degree two
  else ofDegreeOne nonzero degree
    (Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge two)) degree.positive)

/-- The positive-degree factory retains the complete original higher-degree realization when that branch applies. -/
theorem ofPositiveParameter_eq_of_two {parameter : Canonical} (nonzero : parameter ≠ 0)
    (degree : RootDegree) (two : 2 ≤ degree.value) :
    ofPositiveParameter nonzero degree = ofParameter nonzero degree two := by
  unfold ofPositiveParameter
  rewrite [dite_eq_left two]
  rfl

end Realization

end Purelib.RootIsolation.Power.Frame
