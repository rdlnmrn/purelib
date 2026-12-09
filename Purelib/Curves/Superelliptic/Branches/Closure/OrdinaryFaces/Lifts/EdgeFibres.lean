module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts.Edges
import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.LiftsEdges.Readbacks
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.Rat.Fraction

/-! # Complete directed edge fibres from the compact ordinary faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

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
  {perimeter : attached.Perimeter}

/-- Enumerate the original compact lifts of a directed base side in the original sheet order. -/
@[expose] public def compactOrdinaryEdgeFibre (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (side : Fin 3) :
    List (OrientedEdge closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length) :=
  let compact := compactClosure closed
  List.ofFn fun sheet => (compact.faces (compactLiftedFace closed coordinates cell leaf half sheet)).edge side

/-- The actual directed fibre is duplicate-free and has exactly one entry per original sheet. -/
public theorem compactOrdinaryEdgeFibre_count (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (side : Fin 3) :
    let fibre := compactOrdinaryEdgeFibre closed coordinates cell leaf half side
    fibre.Nodup ∧ fibre.length = sheets :=
  ⟨OfFn.Nodup.nodup_ofFn_of_injective (compactLiftedEdge_injective closed coordinates cell leaf half side),
    OfFn.Basic.length_ofFn⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
