module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
public import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.Data.Fin.Bijection.Path
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Polygon.Stokes
import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates.Transport
public import Purelib.RootIsolation.Power.Mesh.Exterior.Words.Prefix
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Coordinates.Comparison
import Purelib.Topology.Chain.PathBoundary.Prefix
import Purelib.Topology.Chain.PathBoundary
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.List.Map
import Init.Data.List.Sublist

open Purelib.RootIsolation

/-! Original signed occurrence samples compare to the actual endpoint
fibres of their same retained fine subdivision. Support, containment,
initial frame agreement and prefix labels are derived from the supplied
subdivision and original cache-retention invariant. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Geometry
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Riemann.Branches

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {oldDepth newDepth : Nat} {source : Refinement cells oldDepth} {fine : Refinement cells newDepth}

namespace Exteriors.Occurrence.Subdivision

variable {exteriors : Exteriors source} {fineExteriors : Exteriors fine}
  {occurrence : exteriors.Occurrence} {extra : Nat} {sheet : Fin degree.value}
  {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}

/-- The same retained fine edge list and supplied actual parameter interval list have equal extents. -/
theorem intervals_length (prepared : Subdivision fineExteriors occurrence extra sheet intervals) :
    prepared.edges.length = intervals.length :=
  (Map.length_map (fun edge : OrientedEdge (fine.mesh occurrence.face).vertices.count =>
    ((fine.mesh occurrence.face).vertices.coordinate edge.start,
      (fine.mesh occurrence.face).vertices.coordinate edge.finish)) prepared.edges).symm.trans
    ((congrArg List.length prepared.coordinates).trans
      ((congrArg List.length prepared.parameter_word).trans
        (Map.length_map (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
          (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
            Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter)) intervals)))

/-- Read the same original signed move entry at a saved child position.

The bounded edge index is transported through the original stored length
identity. The move and reversal flag are read from the retained word;
no move lookup, subdivision or classification is run again.
-/
@[expose] def selected (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :=
  prepared.2.val.1.entries[index.val]'
    (index.isLt.trans_eq (EdgeBank.Exterior.LiftedWord.entries_length prepared.2.val))

/-- Read a child's saved bounded occurrence in its original fine exterior. -/
@[expose] def exteriorPosition (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) : Fin (fineExteriors.get occurrence.face).entries.length :=
  prepared.2.val.1.exteriorPosition (Fin.cast (EdgeBank.Exterior.LiftedWord.entries_length prepared.2.val) index)

/-- The fine exterior position gives the complete same selected signed move. -/
theorem selected_eq_entryAt (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :
    prepared.selected index = (fineExteriors.get occurrence.face).entryAt (prepared.exteriorPosition index) :=
  prepared.2.val.1.entryAt_exteriorPosition
    (Fin.cast (EdgeBank.Exterior.LiftedWord.entries_length prepared.2.val) index)

/-- The same selected move belongs to the retained fine move bank. -/
theorem selected_member (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :
    (prepared.selected index).1 ∈ (fine.moves occurrence.face).entries :=
  prepared.2.val.1.bank_member (prepared.selected index) (List.getElem_mem _)

/-- Read a child's incoming sheet from its same actual retained start vertex. -/
@[expose] def incoming (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) : Fin degree.value :=
  (fine.mesh occurrence.face).vertices.sheet (prepared.edges[index.val]'index.isLt).start

/-- The retained incoming sheet is the original coordinate-prefix action at that child.

Only the fixed sheet projection is applied to the existing endpoint law.
No prefix is re-evaluated to produce the incoming numerical label.
-/
theorem incoming_eq (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) :
    prepared.incoming index =
      (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
        (fine.moves occurrence.face).entries) (prepared.keys.take index.val)).forward sheet := by
  have endpoints := prepared.2.val.getElem_endpoints index
  exact (congrArg (fine.mesh occurrence.face).vertices.sheet endpoints.1).trans
    ((fine.mesh occurrence.face).vertices.sheet_index _ _ _)

/-- Interpolate the actual original parameter interval of the same saved child. -/
@[expose] def localParameter (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) (time : Data.Rat.Fraction.Rational) : Data.Rat.Fraction.Rational :=
  let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
  interval.left.parameter + time * (interval.right.parameter - interval.left.parameter)

/-- Every unit local child time is a unit parameter on the same original coarse occurrence. -/
theorem localParameter_inside (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) {time : Data.Rat.Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ prepared.localParameter index time ∧ prepared.localParameter index time ≤ 1 := by
  let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
  exact Box.coordinate_between interval.left.inside interval.right.inside unit

/-- The actual selected fine program uses exactly its original coarse affine point at the interpolated time.

The signed key comes from the same retained word and original interval.
The scalar affine composition changes only the parameter; it does not
replace either move entry or any point/sample cache.
-/
theorem selected_point (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (index : Fin prepared.edges.length) (time : Data.Rat.Fraction.Rational) :
    (prepared.selected index).1.signedPoint (prepared.selected index).2 time =
      occurrence.point (prepared.localParameter index time) := by
  let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
  let parameters := fun current : ClearSheetContinuation.Subdivision.ParameterEdge =>
    (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) current.left.parameter,
      Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) current.right.parameter)
  have intervalBound : index.val < intervals.length := index.isLt.trans_eq prepared.intervals_length
  have keyBound : index.val < prepared.keys.length :=
    intervalBound.trans_eq ((Map.length_map parameters intervals).symm.trans
      (congrArg List.length prepared.parameter_word).symm)
  have mappedBound : index.val < (intervals.map parameters).length :=
    intervalBound.trans_eq (Map.length_map parameters intervals).symm
  have intervalRead : prepared.keys[index.val]'keyBound = parameters interval :=
    (getElem_congr prepared.parameter_word (Eq.refl index.val) keyBound).trans
      (Map.getElem_map parameters intervals index.val intervalBound mappedBound)
  have selectedKey : EdgeBank.signedKey (prepared.selected index).1 (prepared.selected index).2 =
      prepared.keys[index.val]'keyBound := prepared.2.val.getElem_key index
  have points := congrArg (fun key : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical =>
    Affine.line key.1 (key.2 - key.1) time) (selectedKey.trans intervalRead)
  exact ((prepared.selected index).1.signedPoint_eq (prepared.selected index).2 time).trans
    (points.trans ((Affine.line_between occurrence.key.1 occurrence.key.2
      interval.left.parameter interval.right.parameter time).trans
      (occurrence.point_eq (prepared.localParameter index time)).symm))

/-- The exact original signed samples at one retained fine edge endpoint.

False selects its original left endpoint and true its original right
endpoint. The original ParameterEdge supplies the unit proof; the sample
itself remains an actual value supplied from its retained inverse cache.
-/
@[expose] def EndpointSamples (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (coordinates : Occurrence.Coordinates occurrence) (index : Fin prepared.edges.length)
    (finish : Bool) : Type 1 :=
  let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
  let endpoint := if finish then interval.right else interval.left
  Occurrence.Samples occurrence coordinates sheet endpoint.parameter endpoint.inside

/-- Every actual displayed fine key is supported by its same retained complete move bank. -/
private theorem key_supported (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ prepared.keys) :
    ∃ actual ∈ (fine.moves occurrence.face).entries, actual.key = key ∨ actual.key.swap = key := by
  have mapped : key ∈ prepared.2.val.1.entries.map
      (fun selected => EdgeBank.signedKey selected.1 selected.2) :=
    prepared.2.val.1.keys_eq.symm ▸ member
  refine Exists.elim (Map.mem_map.mp mapped) ?_
  intro selected retained
  refine ⟨selected.1, prepared.2.val.1.bank_member selected retained.1, ?_⟩
  cases reversed : selected.2 with
  | false =>
      exact Or.inl ((congrArg (EdgeBank.signedKey selected.1) reversed).symm.trans retained.2)
  | true =>
      exact Or.inr ((congrArg (EdgeBank.signedKey selected.1) reversed).symm.trans retained.2)

/-- Every actual fine key retains both original unit parameters on the same signed coarse occurrence. -/
private theorem key_contained (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (key : PreparedBoxBoundary.Edge) (member : key ∈ prepared.keys) :
    (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.1 = occurrence.point parameter) ∧
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.2 = occurrence.point parameter) := by
  have mapped : key ∈ intervals.map (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
      (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
        Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter)) :=
    prepared.parameter_word ▸ member
  refine Exists.elim (Map.mem_map.mp mapped) ?_
  intro interval retained
  exact ⟨⟨interval.left.parameter, interval.left.inside,
    (congrArg Prod.fst retained.2).symm.trans (occurrence.point_eq interval.left.parameter).symm⟩,
    ⟨interval.right.parameter, interval.right.inside,
      (congrArg Prod.snd retained.2).symm.trans (occurrence.point_eq interval.right.parameter).symm⟩⟩

/-- A retained signed endpoint program agrees with the actual fine endpoint root at its propagated prefix label.

The original inverse bank and sample are supplied as values. The fine
edge, parameter endpoint and prefix all come from the same retained
subdivision. Original cache retention supplies the initial frame and
positive-edge anchor; no caller support, path, sheet or geometric
comparison certificate is needed.
-/
def equivalent_at_endpoint (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (retains : Retains source fine) (coordinates : Occurrence.Coordinates occurrence)
    (index : Fin prepared.edges.length) (finish : Bool)
    (retained : EndpointSamples prepared coordinates index finish) :
    let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
    let endpoint := if finish then interval.right else interval.left
    NamedEquivalent (Occurrence.Samples.value (inside := endpoint.inside) retained).name
      ((fine.mesh occurrence.face).vertices.value
        (if finish then (prepared.edges[index.val]'index.isLt).finish
          else (prepared.edges[index.val]'index.isLt).start)).name := by
  let savedMesh := source.mesh occurrence.face
  let savedFineMesh := fine.mesh occurrence.face
  let originalBank := source.moves occurrence.face
  let fineBank := fine.moves occurrence.face
  let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
  let endpoint := if finish then interval.right else interval.left
  let edge := prepared.edges[index.val]'index.isLt
  let vertex := if finish then edge.finish else edge.start
  let count := if finish then index.val + 1 else index.val
  let pathEdges := prepared.keys.take count
  let point := occurrence.point endpoint.parameter
  let selected := prepared.2.val.1.entries[index.val]'
    (index.isLt.trans_eq prepared.2.val.entries_length)
  have keyBound : index.val < prepared.keys.length :=
    (index.isLt.trans_eq prepared.intervals_length).trans_eq
      ((Map.length_map (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
        (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
          Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter))
          intervals).symm.trans (congrArg List.length prepared.parameter_word).symm)
  have mappedBound : index.val < (intervals.map
      (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
        (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
          Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter))).length :=
    (index.isLt.trans_eq prepared.intervals_length).trans_eq
      (Map.length_map (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
        (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
          Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter))
        intervals).symm
  have intervalRead : prepared.keys[index.val]'keyBound =
      (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
        Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter) :=
    (getElem_congr prepared.parameter_word (Eq.refl index.val) keyBound).trans
      (Map.getElem_map
        (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
          (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
            Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter))
        intervals index.val (index.isLt.trans_eq prepared.intervals_length) mappedBound)
  have pointRead : (if finish then (prepared.keys[index.val]'keyBound).2
      else (prepared.keys[index.val]'keyBound).1) = point := by
    cases finish with
    | false => exact (congrArg Prod.fst intervalRead).trans (occurrence.point_eq interval.left.parameter).symm
    | true => exact (congrArg Prod.snd intervalRead).trans (occurrence.point_eq interval.right.parameter).symm
  have wholePath : PathEndpoints Prod.fst Prod.snd prepared.keys occurrence.key.1 occurrence.key.2 :=
    prepared.keys_eq.symm ▸ PreparedBoxBoundary.descendants_endpoints extra occurrence.key
      (PreparedBoxBoundary.boundaryEdges_axis oldDepth _ occurrence.boundary_member)
  have path : PathEndpoints Prod.fst Prod.snd pathEdges occurrence.key.1 point := by
    cases finish with
    | false => exact (wholePath.take_before index.val keyBound).castFinish pointRead
    | true => exact (wholePath.take_through index.val keyBound).castFinish pointRead
  have supported : ∀ key ∈ pathEdges,
      ∃ actual ∈ fineBank.entries, actual.key = key ∨ actual.key.swap = key := by
    intro key member
    exact prepared.key_supported key (List.mem_of_mem_take member)
  have contained : ∀ key ∈ pathEdges,
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.1 = occurrence.point parameter) ∧
      (∃ parameter, (0 ≤ parameter ∧ parameter ≤ 1) ∧ key.2 = occurrence.point parameter) := by
    intro key member
    exact prepared.key_contained key (List.mem_of_mem_take member)
  have anchorMember : occurrence.entry.1.first ∈ savedFineMesh.vertices.coordinates := by
    refine Exists.elim (retains occurrence.face occurrence.entry.1.first occurrence.entry.1.firstMember) ?_
    intro member _same
    exact member
  have firstMember : occurrence.key.1 ∈ savedFineMesh.vertices.coordinates := by
    refine Exists.elim (retains occurrence.face occurrence.key.1
      (occurrence.entry.1.signedFirstMember occurrence.entry.2)) ?_
    intro member _same
    exact member
  have firstSame : savedFineMesh.vertices.cachedAt occurrence.key.1 firstMember =
      savedMesh.vertices.cachedAt occurrence.key.1
        (occurrence.entry.1.signedFirstMember occurrence.entry.2) := by
    refine Exists.elim (retains occurrence.face occurrence.key.1
      (occurrence.entry.1.signedFirstMember occurrence.entry.2)) ?_
    intro _member same
    exact same
  have selectedKey := prepared.2.val.getElem_key index
  have selectedPoint : (if finish then (EdgeBank.signedKey selected.1 selected.2).2
      else (EdgeBank.signedKey selected.1 selected.2).1) = point := by
    cases finish with
    | false => exact (congrArg Prod.fst selectedKey).trans pointRead
    | true => exact (congrArg Prod.snd selectedKey).trans pointRead
  have selectedMember : (if finish then (EdgeBank.signedKey selected.1 selected.2).2
      else (EdgeBank.signedKey selected.1 selected.2).1) ∈ savedFineMesh.vertices.coordinates := by
    cases finish with
    | false => exact selected.1.signedFirstMember selected.2
    | true => exact selected.1.signedLastMember selected.2
  have lastMember : point ∈ savedFineMesh.vertices.coordinates :=
    Eq.mp (congrArg (fun point => point ∈ savedFineMesh.vertices.coordinates) selectedPoint) selectedMember
  let compared := EdgeBank.Entry.SignedSamples.equivalent_of_path
    (mesh := savedMesh) (otherMesh := savedFineMesh)
    originalBank occurrence.entry.1 occurrence.bank_member coordinates occurrence.entry.2 sheet
    endpoint.parameter endpoint.inside retained fineBank anchorMember firstMember lastMember
    pathEdges path supported contained
      (congrArg (fun cache => (cache.2.frame : Power.Frame
        (savedMesh.vertices.cachedAt occurrence.key.1
          (occurrence.entry.1.signedFirstMember occurrence.entry.2)).2.original.1 degree)) firstSame)
  have originalValues := prepared.2.val.getElem_values index
  have outputRead : (savedFineMesh.vertices.value vertex).name =
      (savedFineMesh.vertices.valueAt point lastMember
        ((Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 fineBank.entries)
          pathEdges).forward sheet)).name := by
    cases finish with
    | false =>
        exact congrArg (fun value : CoherentNamed => value.name)
          ((congrArg Prod.fst originalValues).trans
            (savedFineMesh.vertices.valueAt_congr selectedPoint _ lastMember _))
    | true =>
        exact congrArg (fun value : CoherentNamed => value.name)
          ((congrArg Prod.snd originalValues).trans
            (savedFineMesh.vertices.valueAt_congr selectedPoint _ lastMember _))
  exact compared.transport (Eq.refl _) outputRead.symm

/-- The positive source of a retained signed lift is its original source sheet before reversal. -/
private theorem positive_source_vertex
    {polynomial : Polynomial.Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {degree : Nat.Positive.RootDegree}
    {cell : Polynomial.Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Polynomial.Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Power.Frame.Preparation.Region.Budget cell clearance degree}
    {mesh : Power.Frame.Preparation.Region.Budget.Mesh budget}
    (entry : EdgeBank.Entry mesh.vertices) (reversed : Bool) (sheet : Fin degree.value) :
    (if reversed then (entry.indexedEdge reversed sheet).finish else (entry.indexedEdge reversed sheet).start) =
      mesh.vertices.index entry.first entry.firstMember (entry.sourceSheet reversed sheet) := by
  cases reversed <;> rfl

/-- The positive source point is the same retained signed endpoint at its selected endpoint parameter. -/
private theorem positive_source_point
    {polynomial : Polynomial.Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    {degree : Nat.Positive.RootDegree}
    {cell : Polynomial.Geometry.Grid.ClearGrid.Cell polynomial ambient}
    {clearance : Polynomial.Clearance.Box.Region.RegionClearance polynomial cell.box}
    {budget : Power.Frame.Preparation.Region.Budget cell clearance degree}
    {mesh : Power.Frame.Preparation.Region.Budget.Mesh budget}
    (entry : EdgeBank.Entry mesh.vertices) (reversed : Bool) :
    entry.signedPoint reversed (if reversed then 1 else 0) = entry.first := by
  cases reversed with
  | false => exact entry.point_zero
  | true =>
      change entry.point (1 - 1) = entry.first
      exact (congrArg entry.point
        (show (1 : Data.Rat.Fraction.Rational) - 1 = 0 by ring1)).trans entry.point_zero

/-- Saved programs agree at every local time of the same retained fine signed child.

One already saved original endpoint sample identifies the actual fine
positive source label; its endpoint is determined by the retained reversal
flag. Both interior programs and inverse banks remain actual supplied
values. A single internally prepared query-point fibre is only a common
comparison witness and replaces neither saved output or point cache.
-/
def equivalent_at_local_time
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (retains : Retains source fine) (coordinates : Occurrence.Coordinates occurrence)
    (index : Fin prepared.edges.length) (time : Data.Rat.Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (anchorSamples : EndpointSamples prepared coordinates index (prepared.selected index).2)
    (retained : Occurrence.Samples occurrence coordinates sheet
      (prepared.localParameter index time) (prepared.localParameter_inside index unit))
    (fineCoordinates : EdgeBank.Entry.Coordinates (fine.mesh occurrence.face) (prepared.selected index).1)
    (fineRetained : EdgeBank.Entry.SignedSamples
      ((cells.get occurrence.face).budget.withDepthFloor (cells.get occurrence.face).comparison.floor
        |>.withDepthFloor newDepth)
      (fine.mesh occurrence.face) (fine.moves occurrence.face)
      (prepared.selected index).1 (prepared.selected_member index) fineCoordinates
      (prepared.selected index).2 (prepared.incoming index) time unit) :
    NamedEquivalent
      (Occurrence.Samples.value (inside := prepared.localParameter_inside index unit) retained).name
      (EdgeBank.Entry.Samples.value
        (inside := EdgeBank.Entry.orientedTime_inside (prepared.selected index).2 unit) fineRetained).name := by
  let old := source.mesh occurrence.face
  let current := fine.mesh occurrence.face
  let oldBudget := (cells.get occurrence.face).budget.withDepthFloor
    (cells.get occurrence.face).comparison.floor |>.withDepthFloor oldDepth
  let fineBudget := (cells.get occurrence.face).budget.withDepthFloor
    (cells.get occurrence.face).comparison.floor |>.withDepthFloor newDepth
  let original := occurrence.entry.1
  let selected := prepared.selected index
  let interval := intervals[index.val]'(index.isLt.trans_eq prepared.intervals_length)
  let endpoint := if selected.2 then interval.right else interval.left
  let oldIndex := original.sourceSheet occurrence.entry.2 sheet
  let fineIndex := selected.1.sourceSheet selected.2 (prepared.incoming index)
  let anchor := (old.vertices.cachedAt original.first original.firstMember).2
  let fineAnchor := (current.vertices.cachedAt selected.1.first selected.1.firstMember).2
  have small (parameter : Data.Rat.Fraction.Rational) (inside : 0 ≤ parameter ∧ parameter ≤ 1) :
      Gaussian.Norm.Basic.normSq
        (curve.polynomial.eval original.first - curve.polynomial.eval (occurrence.point parameter)) <
          oldBudget.data.bound := by
    refine Exists.elim ((source.moves occurrence.face).entry_supported occurrence.bank_member) ?_
    intro leaf support
    exact oldBudget.leaf_movement_small support.1 support.2.1
      (Box.contains_line support.2.1 support.2.2
        (EdgeBank.Entry.orientedTime_inside occurrence.entry.2 inside))
  have anchorClock : prepared.localParameter index (if selected.2 then 1 else 0) = endpoint.parameter := by
    change interval.left.parameter +
        (if selected.2 then 1 else 0) * (interval.right.parameter - interval.left.parameter) =
      (if selected.2 then interval.right else interval.left).parameter
    cases reversed : selected.2 with
    | false =>
        rewrite [ite_eq_right (show (false : Bool) ≠ true by decide),
          ite_eq_right (show (false : Bool) ≠ true by decide)]
        ring1
    | true =>
        rewrite [ite_eq_left (Eq.refl true), ite_eq_left (Eq.refl true)]
        ring1
  have anchorPoint : occurrence.point endpoint.parameter = selected.1.first :=
    (congrArg occurrence.point anchorClock.symm).trans
      ((prepared.selected_point index (if selected.2 then 1 else 0)).symm.trans
        (positive_source_point selected.1 selected.2))
  let firstMove := Power.Frame.Move.ofFrames current.atLeastTwo anchor.frame fineAnchor.frame
    anchor.separated (fun label => by
      rewrite [anchor.bound label]
      exact (congrArg (fun point : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
        (curve.polynomial.eval original.first - curve.polynomial.eval point)) anchorPoint).symm.trans_lt
          (small endpoint.parameter endpoint.inside))
  have anchorConstant (stage : Nat) :
      (EdgeBank.Entry.Samples.displacement
        (bank := source.moves occurrence.face) (member := occurrence.bank_member)
        (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2 endpoint.inside) anchorSamples).sample stage =
        curve.polynomial.eval selected.1.first - curve.polynomial.eval original.first :=
    (EdgeBank.Entry.Samples.displacement_sample
      (bank := source.moves occurrence.face) (member := occurrence.bank_member)
      (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2 endpoint.inside) anchorSamples stage).trans
      (congrArg (fun point : Gaussian.Basic.Canonical =>
        curve.polynomial.eval point - curve.polynomial.eval original.first) anchorPoint)
  let firstCompared := coordinates.move_equivalent firstMove oldIndex
    (EdgeBank.Entry.Samples.original
      (bank := source.moves occurrence.face) (member := occurrence.bank_member)
      (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2 endpoint.inside) anchorSamples) anchorConstant
    ⟨Occurrence.Samples.geometric (inside := endpoint.inside) anchorSamples,
      EdgeBank.Entry.Samples.geometric_eq
        (bank := source.moves occurrence.face) (member := occurrence.bank_member)
        (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2 endpoint.inside) anchorSamples⟩
  let endpointCompared := prepared.equivalent_at_endpoint retains coordinates index selected.2 anchorSamples
  have edgeRead : prepared.edges[index.val]'index.isLt =
      selected.1.indexedEdge selected.2 (prepared.incoming index) :=
    (prepared.2.val.getElem index).trans
      (congrArg (selected.1.indexedEdge selected.2) (prepared.incoming_eq index).symm)
  have positiveVertex :
      (if selected.2 then (prepared.edges[index.val]'index.isLt).finish
        else (prepared.edges[index.val]'index.isLt).start) =
      current.vertices.index selected.1.first selected.1.firstMember fineIndex :=
    (congrArg (fun edge : OrientedEdge current.vertices.count =>
      if selected.2 then edge.finish else edge.start) edgeRead).trans
        (positive_source_vertex selected.1 selected.2 (prepared.incoming index))
  have endpointValue :
      (current.vertices.value (if selected.2 then (prepared.edges[index.val]'index.isLt).finish
        else (prepared.edges[index.val]'index.isLt).start)).name =
      ((fineAnchor.frame.owners fineIndex).value fineAnchor.original.1).name :=
    congrArg (fun value : CoherentNamed => value.name)
      ((congrArg current.vertices.value positiveVertex).trans
        (current.vertices.value_index selected.1.first selected.1.firstMember fineIndex))
  have incoming : firstMove.targetIndex oldIndex = fineIndex :=
    fineAnchor.frame.distinguish _ _
      (firstCompared.symm.trans (endpointCompared.transport (Eq.refl _) endpointValue))
  let point := selected.1.signedPoint selected.2 time
  have pointRead : point = occurrence.point (prepared.localParameter index time) :=
    prepared.selected_point index time
  have pointInside := selected.1.point_inside (fine.moves occurrence.face)
    (prepared.selected_member index) (EdgeBank.Entry.orientedTime_inside selected.2 unit)
  let query := fineBudget.fibreAt point pointInside current.atLeastTwo
  let lastMove := Power.Frame.Move.ofFrames current.atLeastTwo fineAnchor.frame query.frame
    fineAnchor.separated (fun label => by
      rewrite [fineAnchor.bound label]
      refine Exists.elim ((fine.moves occurrence.face).entry_supported (prepared.selected_member index)) ?_
      intro leaf support
      exact fineBudget.leaf_movement_small support.1 support.2.1
        (Box.contains_line support.2.1 support.2.2 (EdgeBank.Entry.orientedTime_inside selected.2 unit)))
  let direct := Power.Frame.Move.ofFrames current.atLeastTwo anchor.frame query.frame
    anchor.separated (fun label => by
      rewrite [anchor.bound label]
      exact (congrArg (fun target : Gaussian.Basic.Canonical => Gaussian.Norm.Basic.normSq
        (curve.polynomial.eval original.first - curve.polynomial.eval target)) pointRead).trans_lt
          (small (prepared.localParameter index time) (prepared.localParameter_inside index unit)))
  have targetInside := original.point_inside (source.moves occurrence.face) occurrence.bank_member
    (EdgeBank.Entry.orientedTime_inside occurrence.entry.2 (prepared.localParameter_inside index unit))
  have targetLower := (oldBudget.parameterLower (occurrence.point (prepared.localParameter index time))
    targetInside).trans_eq (congrArg (fun target : Gaussian.Basic.Canonical =>
      Gaussian.Norm.Basic.normSq (curve.polynomial.eval target)) pointRead.symm)
  have sourceUpper := fineBudget.parameterUpper original.first
    (old.vertices.cachedAt original.first original.firstMember).1
  have middleUpper := oldBudget.parameterUpper selected.1.first
    (current.vertices.cachedAt selected.1.first selected.1.firstMember).1
  have originalConstant (stage : Nat) :
      (EdgeBank.Entry.Samples.displacement
        (bank := source.moves occurrence.face) (member := occurrence.bank_member)
        (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2
          (prepared.localParameter_inside index unit)) retained).sample stage =
        curve.polynomial.eval point - curve.polynomial.eval original.first :=
    (EdgeBank.Entry.Samples.displacement_sample
      (bank := source.moves occurrence.face) (member := occurrence.bank_member)
      (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2
        (prepared.localParameter_inside index unit)) retained stage).trans
      (congrArg (fun target : Gaussian.Basic.Canonical =>
        curve.polynomial.eval target - curve.polynomial.eval original.first) pointRead.symm)
  exact Power.Frame.Preparation.Segment.Budget.FibreAt.Coordinates.equivalent_after_move
    anchor fineAnchor query coordinates fineCoordinates oldIndex fineIndex
    (EdgeBank.Entry.Samples.original
      (bank := source.moves occurrence.face) (member := occurrence.bank_member)
      (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2
        (prepared.localParameter_inside index unit)) retained)
    (EdgeBank.Entry.Samples.original
      (bank := fine.moves occurrence.face) (member := prepared.selected_member index)
      (inside := EdgeBank.Entry.orientedTime_inside selected.2 unit) fineRetained)
    ⟨Occurrence.Samples.geometric (inside := prepared.localParameter_inside index unit) retained,
      EdgeBank.Entry.Samples.geometric_eq
        (bank := source.moves occurrence.face) (member := occurrence.bank_member)
        (inside := EdgeBank.Entry.orientedTime_inside occurrence.entry.2
          (prepared.localParameter_inside index unit)) retained⟩
    ⟨EdgeBank.Entry.Samples.geometric
        (bank := fine.moves occurrence.face) (member := prepared.selected_member index)
        (inside := EdgeBank.Entry.orientedTime_inside selected.2 unit) fineRetained,
      EdgeBank.Entry.Samples.geometric_eq
        (bank := fine.moves occurrence.face) (member := prepared.selected_member index)
        (inside := EdgeBank.Entry.orientedTime_inside selected.2 unit) fineRetained⟩
    originalConstant (EdgeBank.Entry.Samples.displacement_sample
      (bank := fine.moves occurrence.face) (member := prepared.selected_member index)
      (inside := EdgeBank.Entry.orientedTime_inside selected.2 unit) fineRetained)
    firstMove lastMove direct incoming targetLower sourceUpper middleUpper

end Exteriors.Occurrence.Subdivision

end PuncturedFaces.CellMeshes.Refinement

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
