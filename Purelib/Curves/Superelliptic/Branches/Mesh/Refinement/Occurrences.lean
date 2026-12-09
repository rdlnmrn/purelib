module

public import Purelib.Curves.Superelliptic.Branches.Holes.Lift
public import Purelib.RootIsolation.Power.Mesh.Exterior.Words
import Purelib.Geometry.Rational.Affine.Subdivision
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Data.Nat.Subtraction
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes

/-! Each saved signed coarse occurrence determines an ordered word in the
actual retained fine exterior. The same original source sheet is propagated
through the fine cached moves, and both old endpoint fibres are retained.
No coarse triangle host is recast as a fine triangle occurrence. -/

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

/-- A strict retained coordinate inequality rules out equality without a generic ordered-ring instance. -/
private theorem ne_of_strict {first last : Data.Rat.Fraction.Rational} (less : first < last) : first ≠ last := by
  intro same
  exact less.2 (same ▸ Data.Rat.Fraction.Order.Basic.le_refl first)

/-- A retained original leaf side has the same final sheet after its complete signed fine lookup word. -/
private theorem side_matching (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {leaf : Box} (member : leaf ∈ PreparedBoxPartitions.cells oldDepth (faces.regularAt index).cell.box)
    {key : PreparedBoxBoundary.Edge} (side : PreparedBoxBoundary.Side leaf key) (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries)
      (PreparedBoxBoundary.descendants (newDepth - oldDepth) key)).forward sheet =
      (EdgeBank.lookup key.1 key.2 (source.moves index).entries).forward sheet := by
  have proper := PreparedBoxPartitions.cells_proper oldDepth (faces.regularAt index).cell.box_proper member
  let evaluate := fun keys : List PreparedBoxBoundary.Edge =>
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries) keys).forward sheet
  rcases side with same | same | same | same
  · cases same
    exact (congrArg evaluate (PreparedBoxBoundary.descendants_of_horizontal (newDepth - oldDepth)
      (Box.Gaussian.Corners.lowerLeft leaf, Box.Gaussian.Corners.lowerRight leaf) rfl)).trans
      ((refines.horizontal_word index member false sheet).trans
        ((source.moves index).along_horizontal 0 leaf.xLower leaf.xUpper leaf.yLower sheet).symm)
  · cases same
    exact (congrArg evaluate (PreparedBoxBoundary.descendants_of_not_horizontal (newDepth - oldDepth)
      (Box.Gaussian.Corners.lowerRight leaf, Box.Gaussian.Corners.upperRight leaf)
      (ne_of_strict proper.2))).trans
      ((refines.vertical_word index member true sheet).trans
        ((source.moves index).along_vertical 0 leaf.xUpper leaf.yLower leaf.yUpper sheet).symm)
  · cases same
    have signed := (PreparedBoxBoundary.descendants_of_horizontal (newDepth - oldDepth)
      (Box.Gaussian.Corners.upperRight leaf, Box.Gaussian.Corners.upperLeft leaf) rfl).trans
      (PreparedBoxBoundary.horizontalEdges_swap (newDepth - oldDepth) leaf.xLower leaf.xUpper leaf.yUpper)
    have original : Fin.Bijection.Same
        (EdgeBank.lookup (⟨leaf.xLower, leaf.yUpper⟩ : Gaussian.Basic.Canonical)
          (⟨leaf.xUpper, leaf.yUpper⟩ : Gaussian.Basic.Canonical) (source.moves index).entries)
        ((source.moves index).horizontal leaf.xLower leaf.xUpper leaf.yUpper) :=
      fun label => (source.moves index).along_horizontal 0 leaf.xLower leaf.xUpper leaf.yUpper label
    exact (congrArg evaluate signed).trans ((refines.horizontal_reverse_word index member true sheet).trans
      ((Fin.Bijection.Basic.reverse_same original sheet).symm.trans
        (EdgeBank.lookup_opposite (⟨leaf.xLower, leaf.yUpper⟩ : Gaussian.Basic.Canonical)
          (⟨leaf.xUpper, leaf.yUpper⟩ : Gaussian.Basic.Canonical) (source.moves index).entries sheet).symm))
  · cases same
    have signed := (PreparedBoxBoundary.descendants_of_not_horizontal (newDepth - oldDepth)
      (Box.Gaussian.Corners.upperLeft leaf, Box.Gaussian.Corners.lowerLeft leaf)
      (Ne.symm (ne_of_strict proper.2))).trans
      (PreparedBoxBoundary.verticalEdges_swap (newDepth - oldDepth) leaf.xLower leaf.yLower leaf.yUpper)
    have original : Fin.Bijection.Same
        (EdgeBank.lookup (⟨leaf.xLower, leaf.yLower⟩ : Gaussian.Basic.Canonical)
          (⟨leaf.xLower, leaf.yUpper⟩ : Gaussian.Basic.Canonical) (source.moves index).entries)
        ((source.moves index).vertical leaf.xLower leaf.yLower leaf.yUpper) :=
      fun label => (source.moves index).along_vertical 0 leaf.xLower leaf.yLower leaf.yUpper label
    exact (congrArg evaluate signed).trans ((refines.vertical_reverse_word index member false sheet).trans
      ((Fin.Bijection.Basic.reverse_same original sheet).symm.trans
        (EdgeBank.lookup_opposite (⟨leaf.xLower, leaf.yLower⟩ : Gaussian.Basic.Canonical)
          (⟨leaf.xLower, leaf.yUpper⟩ : Gaussian.Basic.Canonical) (source.moves index).entries sheet).symm))

/-- Every signed original boundary occurrence retains its final sheet along its fine descendant word. -/
theorem RefinesSides.boundary_matching (refines : RefinesSides source fine) (index : Fin faces.regulars.length)
    {key : PreparedBoxBoundary.Edge}
    (member : key ∈ PreparedBoxBoundary.boundaryEdges oldDepth (faces.regularAt index).cell.box)
    (sheet : Fin degree.value) :
    (Fin.Bijection.along (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries)
      (PreparedBoxBoundary.descendants (newDepth - oldDepth) key)).forward sheet =
      (EdgeBank.lookup key.1 key.2 (source.moves index).entries).forward sheet := by
  refine Exists.elim (PreparedBoxBoundary.boundaryEdges_supported oldDepth _ member) ?_
  intro leaf supported
  rcases supported.2 with side | reversed
  · exact side_matching refines index supported.1 side sheet
  · let step := fun edge : PreparedBoxBoundary.Edge => EdgeBank.lookup edge.1 edge.2 (fine.moves index).entries
    let word := PreparedBoxBoundary.descendants (newDepth - oldDepth) key.swap
    have axis := reversed.axis
    have twice : key.swap.swap = key := by cases key; rfl
    have signed : PreparedBoxBoundary.descendants (newDepth - oldDepth) key =
        PreparedBoxBoundary.reverseEdges word :=
      (congrArg (PreparedBoxBoundary.descendants (newDepth - oldDepth)) twice.symm).trans
        (PreparedBoxBoundary.descendants_swap (newDepth - oldDepth) key.swap axis)
    have inverse := Fin.Bijection.along_reverse_map step Prod.swap word
      (fun edge _included label => EdgeBank.lookup_opposite edge.1 edge.2 (fine.moves index).entries label) sheet
    have same : Fin.Bijection.Same (Fin.Bijection.along step word)
        (EdgeBank.lookup key.2 key.1 (source.moves index).entries) :=
      fun label => side_matching refines index supported.1 reversed label
    exact (congrArg (fun word => (Fin.Bijection.along step word).forward sheet) signed).trans
      (inverse.trans ((Fin.Bijection.Basic.reverse_same same sheet).trans
        (EdgeBank.lookup_opposite key.2 key.1 (source.moves index).entries sheet).symm))

namespace Exteriors.Occurrence

variable {exteriors : Exteriors source}

/-- The actual coordinate word and its complete original-sheet propagation specification. -/
@[expose] def SubdivisionSpec (occurrence : exteriors.Occurrence) (extra : Nat)
    (keys : List PreparedBoxBoundary.Edge) : Prop :=
  keys = PreparedBoxBoundary.descendants extra occurrence.key ∧
    ∀ label : Fin degree.value,
      (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries)
        keys).forward label = (EdgeBank.signedMatching occurrence.entry.1 occurrence.entry.2).forward label

/-- An original occurrence's actual fine coordinate word, cached locations, signed entries and indexed lift.

This exact tuple retains the existing exterior and lift owners. The same
original occurrence and source sheet remain its parents; both the displayed
word and lifted word are value fields, so clients read them without
repeating dyadic generation, occurrence lookup or sheet lifting.
-/
@[expose] def Subdivision (fineExteriors : Exteriors fine) (occurrence : exteriors.Occurrence)
    (extra : Nat) (sheet : Fin degree.value)
    (intervals : List ClearSheetContinuation.Subdivision.ParameterEdge) : Type 1 :=
  (keys : List PreparedBoxBoundary.Edge) ×
    {_word : (fineExteriors.get occurrence.face).LiftedWord keys sheet //
      keys = intervals.map (fun interval =>
        (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
          Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter)) ∧
      SubdivisionSpec (fine := fine) occurrence extra keys}

/-- Materialize the descendants of one saved signed occurrence in its actual retained fine exterior.

The extra depth and original parameter intervals are supplied as actual
retained values with their exact original readbacks. Fine key membership
and sheet propagation follow from the original occurrence and existing
RefinesSides invariant. There is one map of those intervals, one ordered
location pass, and one original liftEntries call, with no mesh, root or
program-bank reconstruction.
-/
def prepareSubdivision (fineExteriors : Exteriors fine) (refines : RefinesSides source fine)
    (occurrence : exteriors.Occurrence) (extra : Nat) (extra_eq : extra = newDepth - oldDepth)
    (sheet : Fin degree.value) (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (left_eq : left.parameter = 0) (right_eq : right.parameter = 1)
    (intervals : List ClearSheetContinuation.Subdivision.ParameterEdge)
    (intervals_eq : intervals = ClearSheetContinuation.Subdivision.dyadicEdges extra left right) :
    Subdivision fineExteriors occurrence extra sheet intervals :=
  let key := occurrence.key
  let first := key.1
  let direction := key.2 - first
  let keys := intervals.map (fun interval =>
    (Affine.line first direction interval.left.parameter,
      Affine.line first direction interval.right.parameter))
  let exterior := fineExteriors.get occurrence.face
  have keys_eq : keys = PreparedBoxBoundary.descendants extra occurrence.key :=
    (congrArg (List.map (fun interval : ClearSheetContinuation.Subdivision.ParameterEdge =>
      (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
        Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter)))
      intervals_eq).trans
      (Affine.dyadicEdges_axis occurrence.key.1 occurrence.key.2
        (PreparedBoxBoundary.boundaryEdges_axis oldDepth _ occurrence.boundary_member)
        extra left right left_eq right_eq)
  have total : oldDepth + extra = newDepth :=
    (congrArg (oldDepth + ·) extra_eq).trans (Nat.Subtraction.add_sub_of_le refines.1)
  have covered : ∀ key ∈ keys, key ∈ PreparedBoxBoundary.boundaryEdges
      (((cells.get occurrence.face).budget.withDepthFloor (cells.get occurrence.face).comparison.floor
        |>.withDepthFloor newDepth).depth) (faces.regularAt occurrence.face).cell.box := by
    intro key member
    have original := PreparedBoxBoundary.descendants_boundary_mem oldDepth extra
      (faces.regularAt occurrence.face).cell.box (faces.regularAt occurrence.face).cell.box_proper
      occurrence.boundary_member (keys_eq ▸ member)
    exact Eq.mp (congrArg (fun depth => key ∈ PreparedBoxBoundary.boundaryEdges depth
      (faces.regularAt occurrence.face).cell.box) (total.trans (fine.depth_eq occurrence.face).symm)) original
  let word := exterior.liftWord keys covered sheet
  have specification : SubdivisionSpec (fine := fine) occurrence extra keys := by
    refine ⟨keys_eq, ?_⟩
    intro label
    let evaluate := fun keys : List PreparedBoxBoundary.Edge => (Fin.Bijection.along
      (fun edge => EdgeBank.lookup edge.1 edge.2 (fine.moves occurrence.face).entries) keys).forward label
    have depthWord := congrArg (fun depth => evaluate
      (PreparedBoxBoundary.descendants depth occurrence.key)) extra_eq
    exact (congrArg evaluate keys_eq).trans (depthWord.trans
      ((refines.boundary_matching occurrence.face occurrence.boundary_member label).trans
        (occurrence.matching_lookup label)))
  ⟨keys, word, rfl, specification⟩

namespace Subdivision

/-- Read the same cached coordinate descendants. -/
@[expose] def keys {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals) := prepared.1

/-- Read the same cached indexed fine edges. -/
@[expose] def edges {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals) :
    List (OrientedEdge (fine.mesh occurrence.face).vertices.count) := prepared.2.val.edges

/-- The stored coordinate word is exactly the original signed edge's ordered descendants. -/
theorem keys_eq {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals) :
    prepared.keys = PreparedBoxBoundary.descendants extra occurrence.key := prepared.2.property.2.1

/-- The cached keys use the supplied actual interval records at their original affine parameters. -/
theorem parameter_word {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals) :
    prepared.keys = intervals.map (fun interval =>
      (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.left.parameter,
        Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) interval.right.parameter)) :=
  prepared.2.property.1

/-- The original cached signed move gives the exact final source-sheet label of the fine word. -/
theorem matching {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (label : Fin degree.value) :
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2 (fine.moves occurrence.face).entries)
      prepared.keys).forward label = (EdgeBank.signedMatching occurrence.entry.1 occurrence.entry.2).forward label :=
  prepared.2.property.2.2 label

/-- The actual fine indexed edges erase to the same retained original coordinate descendants. -/
theorem coordinates {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals) :
    prepared.edges.map (fun edge => ((fine.mesh occurrence.face).vertices.coordinate edge.start,
      (fine.mesh occurrence.face).vertices.coordinate edge.finish)) = prepared.keys := prepared.2.val.coordinates

/-- Every retained fine indexed descendant belongs to the same actual fine exterior. -/
theorem edge_mem {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (edge : OrientedEdge (fine.mesh occurrence.face).vertices.count) (member : edge ∈ prepared.edges) :
    edge ∈ (fineExteriors.get occurrence.face).edges := prepared.2.val.edge_mem edge member

/-- The fine word retains its old occurrence's two coordinates, sheet labels and complete endpoint fibres.

The membership witnesses are derived internally from the actual Retains
invariant. The coordinates are the old signed occurrence's endpoints, but
the vertex indices belong to the actual fine mesh rather than a recast
coarse host or copied endpoint bank.
-/
theorem endpoints {fineExteriors : Exteriors fine} {occurrence : exteriors.Occurrence}
    {extra : Nat} {sheet : Fin degree.value} {intervals : List ClearSheetContinuation.Subdivision.ParameterEdge}
    (prepared : Subdivision fineExteriors occurrence extra sheet intervals)
    (retains : Retains source fine) :
    ∃ firstMember : occurrence.key.1 ∈ (fine.mesh occurrence.face).vertices.coordinates,
    ∃ lastMember : occurrence.key.2 ∈ (fine.mesh occurrence.face).vertices.coordinates,
      PathEndpoints OrientedEdge.start OrientedEdge.finish prepared.edges
        ((fine.mesh occurrence.face).vertices.index occurrence.key.1 firstMember sheet)
        ((fine.mesh occurrence.face).vertices.index occurrence.key.2 lastMember
          ((EdgeBank.signedMatching occurrence.entry.1 occurrence.entry.2).forward sheet)) ∧
      (fine.mesh occurrence.face).vertices.cachedAt occurrence.key.1 firstMember =
        (source.mesh occurrence.face).vertices.cachedAt occurrence.key.1
          (occurrence.entry.1.signedFirstMember occurrence.entry.2) ∧
      (fine.mesh occurrence.face).vertices.cachedAt occurrence.key.2 lastMember =
        (source.mesh occurrence.face).vertices.cachedAt occurrence.key.2
          (occurrence.entry.1.signedLastMember occurrence.entry.2) := by
  refine Exists.elim (retains occurrence.face occurrence.key.1
    (occurrence.entry.1.signedFirstMember occurrence.entry.2)) ?_
  intro firstMember firstSame
  refine Exists.elim (retains occurrence.face occurrence.key.2
    (occurrence.entry.1.signedLastMember occurrence.entry.2)) ?_
  intro lastMember lastSame
  have axis := PreparedBoxBoundary.boundaryEdges_axis oldDepth _ occurrence.boundary_member
  have path : PathEndpoints Prod.fst Prod.snd prepared.keys occurrence.key.1 occurrence.key.2 :=
    prepared.keys_eq.symm ▸ PreparedBoxBoundary.descendants_endpoints extra occurrence.key axis
  have lifted := prepared.2.val.endpoints occurrence.key.1 occurrence.key.2 firstMember lastMember path
  have finish := congrArg ((fine.mesh occurrence.face).vertices.index occurrence.key.2 lastMember)
    (prepared.matching sheet)
  exact ⟨firstMember, lastMember, lifted.castFinish finish, firstSame, lastSame⟩

end Subdivision

end Exteriors.Occurrence

end PuncturedFaces.CellMeshes.Refinement

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.LiftedOccurrence

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edgeBank : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edgeBank}
  {refined : Refinement cells} {exteriors : Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {boundary : exteriors.HoleBoundary neighbors hole} {newDepth : Nat} {fine : Refinement cells newDepth}

/-- Subdivide the same original lifted hole source at its retained actual incoming sheet.

The coarse occurrence and its source sheet are read directly from the saved
source. The returned edges belong to the actual finer ordinary-cell exterior;
no coarse host or common-bank vertex index is reused as a fine index.
-/
def prepareSubdivision (source : boundary.LiftedOccurrence identified)
    (fineExteriors : Exteriors fine) (refines : RefinesSides refined fine)
    (extra : Nat) (extra_eq : extra = newDepth - cells.depth)
    (left right : ClearSheetContinuation.Subdivision.Endpoint)
    (left_eq : left.parameter = 0) (right_eq : right.parameter = 1)
    (intervals : List ClearSheetContinuation.Subdivision.ParameterEdge)
    (intervals_eq : intervals = ClearSheetContinuation.Subdivision.dyadicEdges extra left right) :
    Exteriors.Occurrence.Subdivision fineExteriors (boundary.occurrence source.position) extra source.sheet intervals :=
  Exteriors.Occurrence.prepareSubdivision fineExteriors refines
    (boundary.occurrence source.position) extra extra_eq source.sheet left right left_eq right_eq intervals intervals_eq

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.LiftedOccurrence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
