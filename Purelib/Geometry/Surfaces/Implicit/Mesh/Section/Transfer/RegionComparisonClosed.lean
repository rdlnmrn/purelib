module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.AffineCut.Common.Complete
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.Direction
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RegionComparisonSweep
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RepairInventory

/-! # Compare two checked closed meshes of the same original polynomial equation -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open RightFacetSweep (State Trace transferFuel)

variable {box : Box} {input nextInput : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {next : Prepared nextInput equation} {nextProposal : MeshProposal next.flat.source}

set_option genInjectivity false in
/-- The actual common source refinement and bounded repair trace over the original target mesh subdivision.

The initial projection bank has the exact common-cut endpoint. The
right-cut allowance counts original source faces, target faces and
target tetrahedra. The retained terminal certificate excludes exhausting it.
-/
public structure ProjectionRun (mesh : SectionMesh proposal) (next : Prepared nextInput equation)
    (direction : Fin prepared.flat.faceCount → Fin 3 → Rational) where
  /-- The retained common cut of the source mesh over both ambient partitions. -/
  common : Completed mesh nextInput.partition
  /-- The initial right-facet transfer state built from the common-cut endpoint. -/
  start : State (mesh := mesh) next common.shared direction
  /-- The initial transfer state keeps the exact common-cut endpoint stage. -/
  start_stage : start.stage = (common.trace.result common.start).1
  /-- The completed right-facet repair trace within the computed transfer fuel. -/
  trace : Trace start
    (transferFuel prepared.flat.faceCount next.flat.faceCount (nextInput.partition.leaves.length * 6))
  /-- The retained terminal certificate does not exhaust the transfer fuel. -/
  notExhausted : ¬ (trace.result start).2.2.Exhausted

/-- Carry both completed cuts into a checked comparison using explicit original source directions.

The terminal result retains an actual projection, gluing, or target
placement obstruction when one occurs. A successful placement adds
the checked coverage, signed patch, target tiling and source link comparison.
-/
public def compareUsing (mesh : SectionMesh proposal) (rightMesh : SectionMesh nextProposal)
    (direction : Fin prepared.flat.faceCount → Fin 3 → Rational) :
    (run : ProjectionRun mesh next direction) ×
      Trace.ComparisonAt (next := next) mesh rightMesh run.common.shared direction :=
  let common := complete mesh nextInput.partition
  let located := common.trace.result common.start
  let start := State.start (next := next) located.1 located.2.2.1 common.allLocated direction
  let unique : start.stage.planes.Nodup :=
    (congrArg (fun stage => stage.planes)
      (State.start_stage located.1 located.2.2.1 common.allLocated direction)).symm ▸
        complete_final_unique mesh nextInput.partition
  let trace := RightFacetSweep.complete start unique
  let run : ProjectionRun mesh next direction :=
    ⟨common, start, State.start_stage located.1 located.2.2.1 common.allLocated direction, trace.val, trace.property⟩
  ⟨run, trace.val.compare rightMesh⟩

/-- Compare the original checked meshes with a computed rational transverse direction for each source face. -/
public def compareClosed (mesh : SectionMesh proposal) (rightMesh : SectionMesh nextProposal) :
    (directions : ProjectionDirections prepared next) ×
      (run : ProjectionRun mesh next directions.direction) ×
        Trace.ComparisonAt (next := next) mesh rightMesh run.common.shared directions.direction :=
  let directions := prepared.prepareProjectionDirections next
  ⟨directions, compareUsing mesh rightMesh directions.direction⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut
