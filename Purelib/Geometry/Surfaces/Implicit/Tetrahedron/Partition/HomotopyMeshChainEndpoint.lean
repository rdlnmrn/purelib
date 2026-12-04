module

public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyMeshChain
import Purelib.Data.List.Search
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.Homotopy

/-! # Attach exact nonzero clock samples to the checked phase chain -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.PhaseMeshes

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {sourcePartition targetPartition : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation sourcePartition} {target : SectionVolume equation targetPartition}
  {shared : CommonRefinement sourcePartition targetPartition} {saved : Samples source target shared}
  {proper : box.Proper} {phases : PhaseMeshes saved proper}

/-- Locate an actual original phase interval containing a closed unit time.

The result identifies an original index of the retained finite clock
partition, with the exact coordinate inside that indexed interval.
-/
public def intervalAt (phases : PhaseMeshes saved proper) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    { index : Fin phases.clocks.intervals.length // (phases.clocks.intervals.get index).lower ≤ time ∧
      time ≤ (phases.clocks.intervals.get index).upper } := by
  let found := phases.clocks.locate time inside
  let selected := phases.clocks.intervalPosition found.interval found.member
  let occurrence := selected.val
  have same : (phases.clocks.intervals.get occurrence.index) = found.interval :=
    occurrence.entry_eq.symm.trans
      (phases.clocks.intervalOccurrence_entry_eq found.interval found.member occurrence)
  refine ⟨occurrence.index, ?_⟩
  rw [same]
  exact found.inside

namespace Chain.Agreement

variable {chain : phases.Chain}

/-- Attach an already ready original mesh at any exact unit clock to its checked phase.

Both meshes use their own retained sample inventory. Nonzero endpoint
readings exclude any clock event at the query itself. The original
closed interval then gives identical signs up to the checked midpoint.
-/
public def attach (agreement : Chain.Agreement chain) {time : Rational} {sample : AtTime saved time}
    {attempt : AtTime.MeshCheck sample proper} (endpoint : AtTime.RetainedMesh attempt)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    { index : Fin phases.clocks.intervals.length //
      endpoint.mesh.euler = (agreement.meshAt index).mesh.euler } := by
  let selected := phases.intervalAt time inside
  let interval := phases.clocks.intervals.get selected.val
  let middleTime := sampleTime interval
  let middle := agreement.meshAt selected.val
  have member : interval ∈ saved.clocks.intervals := by
    rw [← phases.clocks_eq]
    exact List.get_mem _ _
  have endpointNonzero (vertex : Fin saved.ambient.proposal.count) : saved.valueAt time vertex ≠ 0 :=
    (sample.value_eq vertex) ▸ endpoint.nonzero vertex
  have middleNonzero (vertex : Fin saved.ambient.proposal.count) : saved.valueAt middleTime vertex ≠ 0 :=
    ((saved.atTime middleTime).value_eq vertex) ▸ middle.nonzero vertex
  have stable : ∀ vertex, saved.signAt time vertex = saved.signAt middleTime vertex := by
    by_cases ordered : time ≤ middleTime
    · exact saved.signAt_eq_on_closed member ordered selected.property.1 (sampleTime_inside interval).2.le
        endpointNonzero middleNonzero
    · intro vertex
      exact (saved.signAt_eq_on_closed member (Arithmetic.lt_of_not_ge_direct ordered).le
        (sampleTime_inside interval).1.le selected.property.2 middleNonzero endpointNonzero vertex).symm
  exact ⟨selected.val, AtTime.meshEuler_eq endpoint.built middle.built stable endpoint.mesh middle.mesh⟩

/-- A fully checked phase chain proves equality of any two retained ready unit-time mesh Euler counts. -/
public theorem endpointEuler_eq (agreement : Chain.Agreement chain)
    {early late : Rational} {initial : AtTime saved early} {final : AtTime saved late}
    {before : AtTime.MeshCheck initial proper} {after : AtTime.MeshCheck final proper}
    (first : AtTime.RetainedMesh before) (last : AtTime.RetainedMesh after)
    (earlier : 0 ≤ early ∧ early ≤ 1) (later : 0 ≤ late ∧ late ≤ 1) :
    first.mesh.euler = last.mesh.euler :=
  let start := agreement.attach first earlier
  let finish := agreement.attach last later
  start.property.trans ((agreement.euler_eq start.val finish.val).trans finish.property.symm)

end Chain.Agreement

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.PhaseMeshes
