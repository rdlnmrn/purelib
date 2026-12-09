module

public import Purelib.Topology.Surface.Boundary.NormalFormArea
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
import Purelib.Topology.Surface.Word.Pairing
import Purelib.Topology.Surface.Word.PhysicalMatrixContraction

/-! # Normal-form handle area on a complete original closed cut -/

namespace Purelib.Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeListArea)
open Purelib.Topology.Surface.Boundary (NormalFormArea)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Word
open PhysicalMatrixContraction (contract_eq_twice_paired)

variable {source target : Nat} {labels : Fin source → Fin target} {edges : List (OrientedEdge source)}

/-- The complete closed cut area is twice its retained normal-form handle area plus its closed correction.

Every slot belongs to the same complete side pairing. The normal form
uses the original integral matrix and the evaluated primitive increments
come from the original area sample.
-/
public theorem closedCut_handleArea_eq
    {retained : ClosedCutWord labels edges} (normal : retained.Normalization)
    {primitive : Fin source → PrimitivePoint} {anchor : Fin source}
    (sample : AreaSample retained.word primitive (primitive anchor))
    (evaluated : NormalFormArea normal.2.normal sample.values)
    (closed : PathEndpoints OrientedEdge.start OrientedEdge.finish edges anchor anchor) :
    edgeListArea primitive edges = 2 * evaluated.area + sample.closedCorrection := by
  have allPaired (index : Fin retained.word.alphabet.count)
      (physical : retained.word.alphabet.oneSided index = true) :
      sample.values index = PrimitivePoint.zero :=
    Bool.noConfusion ((retained.oneSided_false index).symm.trans physical)
  have handles : Pairing.contract (fun row column => normal.1.paired row column) sample.values =
      evaluated.area := evaluated.contract_eq
  rw [sample.closed_area_eq closed, contract_eq_twice_paired normal.1 sample.values allPaired, handles]

end Purelib.Topology.Surface.Cut.WordArea.CutBoundaryWord.AreaSample
