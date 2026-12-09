module

import Purelib.Curves.Superelliptic.Branches.Perimeter.BottomJunction
public import Purelib.Curves.Superelliptic.Branches.Perimeter
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
import Purelib.Curves.Superelliptic.Branches.Perimeter.BottomSources
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.List.OfFn.Basic
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # The original mapped bottom vertex at the paid vertical entrance -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid.Walks
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The actual first signed bottom source starts at the retained corner entering the vertical branch path.

Both the common vertex and the corner retain the exact sheet paid by the
original backwards horizontal leg. The occurrence is the first native
child of the clipped bottom word, with its original affine coordinate.
-/
public theorem bottomJunction_vertex (perimeter : attached.Perimeter)
    (branch : Fin curve.polynomial.natDegree) (path : domains.val.BranchFramePath branch)
    (path_eq : path = domains.val.prepareBranchFramePath branch) (seed bottomRight : Fin sheets)
    (paid : (prepared.edges.along (domains.val.frame.axes.horizontal domains.val.bank.ambient.yLower
      domains.val.frame.yLower)).forward seed = bottomRight) :
    let bank := domains.val.bank
    let depth := prepared.cells.depth + fine.1
    let width := 2 ^ depth
    let sources := attached.2.1
    let arriving := (prepared.edges.along path.1).forward bottomRight
    ∃ row : Fin sources.entries.length,
      let source := sources.sourceIndex width rfl row ⟨0, Nat.two_pow_pos depth⟩
      let corner := sources.firstCorner perimeter.regulars row
      let native := fineRealized.identified.occurrenceEdge (attached.2.2.get source)
        ((perimeter.incoming.values source).forward seed)
      source.val = width * bank.grid.xIntervals.length - (path.1.reverse.refinedKeys depth).length ∧
      corner.point = point (bank.cell branch).box.xLower bank.ambient.yLower ∧
      native.start = fineRealized.identified.cellMap corner.face (corner.index arriving) := by
  let bank := domains.val.bank
  let depth := prepared.cells.depth + fine.1
  let width := 2 ^ depth
  let sources := attached.2.1
  let occurring := attached.2.2
  let identified := fineRealized.identified
  let vertices := fineRealized.vertices
  let incoming := perimeter.incoming
  let arriving := (prepared.edges.along path.1).forward bottomRight
  let meeting := point (bank.cell branch).box.xLower bank.ambient.yLower
  let rightPoint := point bank.ambient.xUpper bank.ambient.yLower
  let keys := path.1.reverse.refinedKeys depth
  let offset := width * bank.grid.xIntervals.length - keys.length
  have geometry : PathEndpoints Prod.fst Prod.snd keys meeting rightPoint := path.1.reverse.refinedKeys_endpoints depth
  have distinct : meeting ≠ rightPoint := fun same =>
    ((bank.cell branch).box.x_valid.trans_lt (domains.val.hole_interior branch).right).2
      (congrArg Canonical.re same).symm.le
  have positive : 0 < keys.length := by
    cases read : keys with
    | nil =>
        have empty : PathEndpoints Prod.fst Prod.snd [] meeting rightPoint :=
          Eq.mp (congrArg (fun word => PathEndpoints Prod.fst Prod.snd word meeting rightPoint) read) geometry
        exact (distinct empty.nil_eq).elim
    | cons head tail => exact Nat.zero_lt_succ tail.length
  let first : Fin keys.length := ⟨0, positive⟩
  let selected := attached.bottomSource branch path path_eq keys rfl offset rfl first
  have selectedAddress : selected.val.val = offset :=
    (attached.bottomSource_address branch path path_eq keys rfl offset rfl first).trans (Nat.add_zero _)
  obtain ⟨row, address, _, sheet⟩ := perimeter.bottomJunction_source branch path path_eq seed bottomRight paid
  let child : Fin width := ⟨0, Nat.two_pow_pos depth⟩
  let source := sources.sourceIndex width rfl row child
  let corner := sources.firstCorner perimeter.regulars row
  let native := identified.occurrenceEdge (occurring.get source) ((incoming.values source).forward seed)
  have sameSource : source = selected.val := Fin.ext (address.trans selectedAddress.symm)
  have sameKey : (occurring.get source).key = keys[first.val]'first.isLt :=
    (congrArg (fun index => (occurring.get index).key) sameSource).trans selected.property
  let word := perimeter.words.get row
  let move := fun selected : EdgeBank.Entry (fine.2.val.mesh (perimeter.regulars.get row).val).vertices × Bool =>
    EdgeBank.signedMatching selected.1 selected.2
  let nativeAt := fun localIndex : Fin width => identified.occurrenceEdge
    (occurring.get (sources.sourceIndex width rfl row localIndex))
    ((Bijection.along move (word.located.entries.take localIndex.val)).forward (corner.label arriving))
  have exactPath := word.source_endpoints occurring arriving
  have size : 0 < (List.ofFn nativeAt).length := (Nat.two_pow_pos depth).trans_eq OfFn.Basic.length_ofFn.symm
  have initial := exactPath.get_first ⟨0, size⟩ rfl
  have firstEdge := congrArg OrientedEdge.start (OfFn.Basic.getElem_ofFn nativeAt child size)
  have atCorner : (nativeAt child).start = identified.cellMap corner.face (corner.index arriving) :=
    firstEdge.symm.trans initial
  have startEdge : native.start = (nativeAt child).start :=
    congrArg (fun label => (identified.occurrenceEdge (occurring.get source) label).start) sheet
  have owner := startEdge.trans atCorner
  have rootPoint : vertices.coordinate native.start = meeting :=
    (congrArg Prod.fst (identified.occurrenceEdge_coordinates (occurring.get source)
      ((incoming.values source).forward seed))).trans
        ((congrArg Prod.fst sameKey).trans (geometry.get_first first rfl))
  have cornerPoint : corner.point = vertices.coordinate (identified.cellMap corner.face (corner.index arriving)) :=
    (corner.index_coordinate arriving).symm.trans (identified.cellMap_coordinate corner.face (corner.index arriving))
  exact ⟨row, address, cornerPoint.trans ((congrArg vertices.coordinate owner).symm.trans rootPoint), owner⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
