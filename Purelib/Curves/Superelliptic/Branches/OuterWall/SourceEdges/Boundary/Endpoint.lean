module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Boundary
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.CollarFilling.OuterWall.Host
import Purelib.Data.Fin.Product.Code

/-! # The exact ordinary vertex at the selected positive cap finish -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin.Product
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveBoundary (TriangleEdgeOwner)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- The cap fan located at the original signed hole occurrence has its same native start as the outer finish.

The retained cap host supplies the exact reversed ordinary edge. The
stored annular row and side identify its finish with the same finer
child's initial common-bank vertex, including the original local sheet.
-/
public theorem boundaryOuterFinish_eq (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (position : Fin (caps.boundaries.get (Fin.cast caps.counts.count_eq family)).keys.length)
    (label : Fin sheets) (located : BoundaryOuterSide caps family position label) :
    let hole := Fin.cast caps.counts.count_eq family
    let boundary := caps.boundaries.get hole
    let geometry := (saved.2.2.get hole).geometry
    let polygon := geometry.polygon
    let collar := geometry.collar
    let cap := caps.get hole
    let outer := cap.subdivisionTail
    let index := located.2.val.1
    let fan := located.2.val.2
    let entry := BoundaryCurve.OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      outer.indexed.val outer.indexed.property (Code.encode index fan.rev)
    entry.commonEndpoint outer.spatial outer.words fineRealized.identified false =
      (fineRealized.identified.occurrenceEdge (boundary.occurrence position) label).start := by
  intro hole boundary geometry polygon collar cap outer index fan entry
  let native := fineRealized.identified.occurrenceEdge (boundary.occurrence position) label
  let vertex := entry.commonEndpoint outer.spatial outer.words fineRealized.identified false
  let inject : Fin fineRealized.vertices.count → Fin (fineRealized.vertices.count + caps.counts.total) :=
    Fin.castAdd caps.counts.total
  have finishRead : ((cap.indexed.faces (cap.annularIndex index fan.castSucc)).edge 0).finish = inject vertex :=
    PreparedCapAt.fan_outer_finish geometry cap fine.2.property.1 index fan
  have hostRead : ((cap.indexed.faces (cap.annularIndex index fan.castSucc)).edge 0).finish = inject native.start :=
    boundaryOuterSide_finish caps family position label located
  have equal : inject vertex = inject native.start := finishRead.symm.trans hostRead
  exact Fin.ext (congrArg (fun v : Fin (fineRealized.vertices.count + caps.counts.total) => v.val) equal)

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
