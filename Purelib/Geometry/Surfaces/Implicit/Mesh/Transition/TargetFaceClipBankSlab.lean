module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFaceClipBankSeam
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.AxisSlab
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Uniqueness and exact incidence of target hits in a sampled-axis slab -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover.Hit

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (SegmentSlopes)
open SectionVolume

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {right : Prepared input equation} {chart : Box} {axis : Fin 3} {increasing : Bool}
  {leftQuery rightQuery : Vector3 Rational} {leftCount rightCount : Nat}
  {leftCandidates : Fin leftCount → Fin right.flat.faceCount}
  {rightCandidates : Fin rightCount → Fin right.flat.faceCount}

/-- Equal common chart coordinates give equal readings off the original axis. -/
private theorem transverse_coordinate {first last : Vector3 Rational} (same : axisTag axis first = axisTag axis last)
    (coordinate : Fin 3) (off : coordinate ≠ axis) :
    spatialCoordinate first coordinate = spatialCoordinate last coordinate := by
  rcases graphAxes_complete axis coordinate with left | right | normal
  · rw [left]
    exact congrArg Canonical.re same
  · rw [right]
    exact congrArg Canonical.im same
  · exact (off normal).elim

/-- On the ordered original chord between two hits, slab admission provides positivity of the whole retained walk. -/
private theorem agreesOrdered (initial : Hit leftQuery right axis leftCandidates)
    (final : Hit rightQuery right axis rightCandidates)
    (ready : ∀ cell, AxisSlab.CellReady right.sections chart axis increasing cell)
    (subbox : chart.Refines box)
    (insideFirst : chart.Contains (spatialCoordinate initial.position))
    (insideLast : chart.Contains (spatialCoordinate final.position))
    (transverse : axisTag axis leftQuery = axisTag axis rightQuery)
    (ordered : AxisSlab.Ordered increasing (spatialCoordinate initial.position axis)
      (spatialCoordinate final.position axis)) : initial.position = final.position := by
  let first := spatialCoordinate initial.position
  let last := spatialCoordinate final.position
  let clock : Interval := ⟨0, 1, by decide +kernel⟩
  let within : 0 ≤ clock.lower ∧ clock.upper ≤ 1 := ⟨Basic.le_refl _, Basic.le_refl _⟩
  let split := input.partition.splitSegment right.proper first last (subbox.contains insideFirst)
    (subbox.contains insideLast) clock (by decide +kernel) within
  let slopes := SegmentSlopes.build right.sections split right.proper
  have fixed (coordinate : Fin 3) (off : coordinate ≠ axis) : first coordinate = last coordinate :=
    transverse_coordinate (initial.transverse.trans (transverse.trans final.transverse.symm)) coordinate off
  have monotone := AxisSlab.positiveOn right.proper ready slopes insideFirst insideLast within fixed ordered
  refine initial.agreesOn final slopes monotone (earlier := 0) (later := 1)
    (by decide +kernel) (by decide +kernel) (fun coordinate => ?_) (fun coordinate => ?_)
  · change first coordinate = first coordinate + (last coordinate - first coordinate) * 0
    ring1
  · change last coordinate = first coordinate + (last coordinate - first coordinate) * 1
    ring1

/-- Original target hits in the same accepted slab are unique on their common ambient axis.

The caller supplies the one finite slab receipt and the two actual
chart memberships. In the only potentially distinct case, the original
ordered segment walk is built between the two points and the checked
slab proves strict positivity on every original piece of that walk.
-/
public theorem agreesIn (initial : Hit leftQuery right axis leftCandidates)
    (final : Hit rightQuery right axis rightCandidates)
    (ready : ∀ cell, AxisSlab.CellReady right.sections chart axis increasing cell)
    (subbox : chart.Refines box)
    (insideFirst : chart.Contains (spatialCoordinate initial.position))
    (insideLast : chart.Contains (spatialCoordinate final.position))
    (transverse : axisTag axis leftQuery = axisTag axis rightQuery) : initial.position = final.position := by
  let first := spatialCoordinate initial.position
  let last := spatialCoordinate final.position
  by_cases equal : first axis = last axis
  · have read (coordinate : Fin 3) : first coordinate = last coordinate := by
      by_cases normal : coordinate = axis
      · rw [normal]
        exact equal
      · exact transverse_coordinate (initial.transverse.trans (transverse.trans final.transverse.symm))
          coordinate normal
    exact Vector3.ext (read 0) (read 1) (read 2)
  · by_cases earlier : first axis ≤ last axis
    · have strict := lt_of_le_of_ne earlier equal
      cases increasing
      · exact (final.agreesOrdered initial ready subbox insideLast insideFirst transverse.symm strict).symm
      · exact initial.agreesOrdered final ready subbox insideFirst insideLast transverse strict
    · have strict := Arithmetic.lt_of_not_ge_direct earlier
      cases increasing
      · exact initial.agreesOrdered final ready subbox insideFirst insideLast transverse strict
      · exact (final.agreesOrdered initial ready subbox insideLast insideFirst transverse.symm strict).symm

/-- Distinct original hits in the same accepted slab identify their actual common vertex or opposite edge. -/
public theorem compatibleIn {proposal : MeshProposal right.flat.source} (mesh : SectionMesh proposal)
    (initial : Hit leftQuery right axis leftCandidates) (final : Hit rightQuery right axis rightCandidates)
    (distinct : initial.face ≠ final.face) (firstSupport : FaceSupport initial.coordinates.val.val)
    (lastSupport : FaceSupport final.coordinates.val.val)
    (ready : ∀ cell, AxisSlab.CellReady right.sections chart axis increasing cell)
    (subbox : chart.Refines box)
    (insideFirst : chart.Contains (spatialCoordinate initial.position))
    (insideLast : chart.Contains (spatialCoordinate final.position))
    (transverse : axisTag axis leftQuery = axisTag axis rightQuery) :
    firstSupport.Compatible mesh initial.face final.face lastSupport :=
  (FaceSupport.compatible_iff_point_eq mesh distinct initial.coordinates final.coordinates firstSupport
    lastSupport).mpr (initial.agreesIn final ready subbox insideFirst insideLast transverse)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.AxisFaceCover.Hit
