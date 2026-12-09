module

public import Purelib.Curves.Superelliptic.Branches.Attachment
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.StartLift
import Purelib.Data.Fin.Family.Prefix

/-! # Original global label of each mapped cap row corner -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The same finite block identity transports the local input of a saved family lift. -/
private theorem lift_block_read {shared count : Nat} {sizes : Nat → Nat} {first last : Fin count}
    (same : first = last) (input : Fin (shared + sizes first.val)) :
    ∃ target : Fin (shared + sizes last.val),
      Fin.Family.lift shared count sizes first input = Fin.Family.lift shared count sizes last target := by
  cases same
  exact ⟨input, rfl⟩

/-- Every original cap corner comes through the saved lift of its same original family. -/
public theorem row_start_lift (family : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps family).length) (side : Fin 3) :
    let shared := fineRealized.vertices.count
    let counts := caps.counts
    ∃ input : Fin (shared + counts.sizes family.val),
      (((rowIndexed fineRealized caps family).triangulation.faces face).edge side).start =
        Fin.cast (congrArg (Nat.add shared) counts.total_eq.symm)
          (Fin.Family.lift shared counts.count counts.sizes family input) := by
  let counts := caps.counts
  let shared := fineRealized.vertices.count
  let corner := (((rowIndexed fineRealized caps family).triangulation.faces face).edge side).start
  let promote := Fin.cast (congrArg (Nat.add shared) counts.total_eq.symm)
  change ∃ input : Fin (shared + counts.sizes family.val),
    corner = promote (Fin.Family.lift shared counts.count counts.sizes family input)
  let hole := Fin.cast counts.count_eq family
  let block := Fin.cast counts.count_eq.symm hole
  let row := saved.2.2.get hole
  let path := row.geometry.retainedPath
  let polygon := row.geometry.polygon
  let collar := row.geometry.collar
  let cap := caps.get hole
  obtain ⟨input, reading⟩ := PreparedCapAt.edge_start_lift
    (path := path) (polygon := polygon) (collar := collar) cap face side
  have blockRead : block = family := Fin.ext rfl
  obtain ⟨native, same⟩ := lift_block_read blockRead input
  exact ⟨native, reading.trans (congrArg promote same)⟩

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
