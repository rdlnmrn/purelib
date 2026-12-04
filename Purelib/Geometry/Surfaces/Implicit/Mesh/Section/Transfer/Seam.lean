module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Target
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Seam
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.AffineCut.Triangle
import Purelib.Tactic.Ring

/-! # Original common-mesh edges carried by the target mate bank -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open AffineCut (Coordinates segmentPoint)

variable {box : Box} {nextInput : SectionInput box} {equation : Sparse Rational 3}
  {vertices faces : Nat} {original : Stokes.Triangulation vertices faces}
  {originalPoints : Fin vertices → Vector3 Rational}
  {stage : AffineCut.Stage original originalPoints}
  {next : Prepared nextInput equation}
  {images : TargetImages stage next}
  {nextProposal : MeshProposal next.flat.source}

/-- The exact original target face assigned to the given common-mesh corner's child. -/
@[expose] public def cornerFace (bank : TargetBank images) (corner : Corner stage.owner) :
    Fin next.flat.faceCount :=
  (bank.get corner.face).1.index

/-- Read the retained target coordinates of an actual common-mesh corner in its assigned target face. -/
public def cornerRow (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (corner : Corner stage.owner) :=
  ((bank.get corner.face).2.rowsIn (index := bank.cornerFace corner) rfl (ready corner.face)) corner.position


/-- The corner row's original weight is the same weight in the retained corner inspection. -/
public theorem cornerRow_weight (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (corner : Corner stage.owner) (coordinate : Fin 3) :
    (bank.cornerRow ready corner).val.val coordinate =
      (((bank.get corner.face).2.corners.get corner.position).get (ready corner.face corner.position)).val.val
        coordinate :=
  (bank.get corner.face).2.rowsIn_weight rfl (ready corner.face) corner.position coordinate

set_option genInjectivity false in
/-- The outcome on an actual paired common-mesh edge using the two retained target assignments. -/
public inductive PairedOutcome (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) (pair : Fin stage.owner.internalEdges.length) where
  /-- Both sides are assigned to the same original target face. -/
  | within (same : bank.cornerFace (stage.incidence.corner (.interior pair false)) =
      bank.cornerFace (stage.incidence.corner (.interior pair true)))
  /-- The two distinct original target faces retain the exact mate-interval check on this pair. -/
  | across
      (different : bank.cornerFace (stage.incidence.corner (.interior pair false)) ≠
        bank.cornerFace (stage.incidence.corner (.interior pair true)))
      (attempt : let first := stage.incidence.corner (.interior pair false)
        let last := stage.incidence.corner (.interior pair true)
        TargetSeam.Outcome rightMesh (bank.cornerFace first) (bank.cornerFace last)
          (bank.cornerRow ready first).val.val (bank.cornerRow ready first.next).val.val
          (bank.cornerRow ready last).val.val (bank.cornerRow ready last.next).val.val)

/-- Inspect a real paired common-mesh edge without recomputing its transfers or inverse row coordinates. -/
public def inspectPair (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) (pair : Fin stage.owner.internalEdges.length) :
    PairedOutcome bank ready rightMesh pair :=
  let first := stage.incidence.corner (.interior pair false)
  let last := stage.incidence.corner (.interior pair true)
  if same : bank.cornerFace first = bank.cornerFace last then .within same
  else .across same
    (TargetSeam.inspect rightMesh (bank.cornerFace first) (bank.cornerFace last)
      (bank.cornerRow ready first).val.val (bank.cornerRow ready first.next).val.val
      (bank.cornerRow ready last).val.val (bank.cornerRow ready last.next).val.val)

/-- Keep one original within-face or across-face observation for every actual paired source edge. -/
public abbrev PairBank (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) :=
  DependentVector fun pair : Fin stage.owner.internalEdges.length => PairedOutcome bank ready rightMesh pair

/-- Materialize the original occurrence-indexed bank of within-face and across-face projected edges. -/
public def inspectPairs (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) : PairBank bank ready rightMesh :=
  DependentVector.ofFn (bank.inspectPair ready rightMesh)

/-- A crossing projected edge agrees at every reversed parameter of its two original occurrences.

The actual transferred spatial endpoints are used on both sides. The
checked directed target intervals agree by the retained target mate.
-/
public theorem across_points_eq (bank : TargetBank images) (ready : ∀ child, bank.Located child)
    (rightMesh : SectionMesh nextProposal) (pair : Fin stage.owner.internalEdges.length)
    (interval : let first := stage.incidence.corner (.interior pair false)
      let last := stage.incidence.corner (.interior pair true)
      TargetSeam.Interval rightMesh (bank.cornerFace first) (bank.cornerFace last)
        (bank.cornerRow ready first).val.val (bank.cornerRow ready first.next).val.val
        (bank.cornerRow ready last).val.val (bank.cornerRow ready last.next).val.val)
    (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    let first := stage.incidence.corner (.interior pair false)
    let last := stage.incidence.corner (.interior pair true)
    let target := fun (corner : Corner stage.owner) =>
      images.corner corner
    segmentPoint (target first) (target first.next) parameter =
      segmentPoint (target last) (target last.next) (1 - parameter) := by
  let first := stage.incidence.corner (.interior pair false)
  let last := stage.incidence.corner (.interior pair true)
  have otherLower : 0 ≤ 1 - parameter := Arithmetic.sub_nonneg_direct upper
  have otherUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  let firstWeights := TargetSeam.interpolate (bank.cornerRow ready first).val.val
    (bank.cornerRow ready first.next).val.val parameter
  let lastWeights := TargetSeam.interpolate (bank.cornerRow ready last).val.val
    (bank.cornerRow ready last.next).val.val (1 - parameter)
  have leftPosition := (next.linearPosition_coordinates (bank.cornerFace first) firstWeights).trans
    (Coordinates.segment_position (bank.cornerRow ready first) (bank.cornerRow ready first.next) parameter lower upper)
  have rightPosition := (next.linearPosition_coordinates (bank.cornerFace last) lastWeights).trans
    (Coordinates.segment_position (bank.cornerRow ready last) (bank.cornerRow ready last.next) (1 - parameter)
      otherLower otherUpper)
  exact leftPosition.symm.trans ((interval.point_eq parameter).trans rightPosition)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.TargetBank
