module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Location
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.OuterPath

/-! # The inner-to-outer route of an actual attached fan contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The route stays on the same cap row and fan retained by the mixed outer side lookup. -/
@[expose] public def OuterSideLocation.RouteQuery
    {capFamily : Fin caps.counts.count} {capFace : Fin (rowTriangles fineRealized caps capFamily).length}
    {capSide : Fin 3} (located : caps.OuterSideLocation capFamily capFace capSide)
    (inward outward : {time : Rational // 0 ≤ time ∧ time ≤ 1})
    (part : Fin 3) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 2 :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let savedRow := saved.2.2.get hole
  let cap := caps.get hole
  AnnularQuery.InnerToOuterQuery savedRow.geometry cap located.val.1 located.val.2 inward outward part time unit

/-- Prepare the actual attached cap query on the same located fan and retained row. -/
public def OuterSideLocation.prepareRouteQuery
    {capFamily : Fin caps.counts.count} {capFace : Fin (rowTriangles fineRealized caps capFamily).length}
    {capSide : Fin 3} (located : caps.OuterSideLocation capFamily capFace capSide)
    (inward outward : {time : Rational // 0 ≤ time ∧ time ≤ 1})
    (part : Fin 3) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    located.RouteQuery inward outward part time unit :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let savedRow := saved.2.2.get hole
  let cap := caps.get hole
  AnnularQuery.prepareInnerToOuter savedRow.geometry cap located.val.1 located.val.2 inward outward part time unit

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
