module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Route
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.InnerBoundary.Pole

/-! # Join the branch pole to the route of its retained outer-side contact -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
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
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The original pole path to the retained outer-side route's inward clock.

The same located fan fixes the native row for the interior filling path
and all of its later annular queries.
-/
public abbrev OuterSideLocation.PolePath
    {capFamily : Fin caps.counts.count} {capFace : Fin (rowTriangles fineRealized caps capFamily).length}
    {capSide : Fin 3} (located : caps.OuterSideLocation capFamily capFace capSide)
    (inward : Rational) : Type :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  PoleToInnerBoundary G cap located.val.1 inward

/-- Lead from the true pole to the exact inward point of this retained cap contact. -/
public def OuterSideLocation.preparePolePath
    {capFamily : Fin caps.counts.count} {capFace : Fin (rowTriangles fineRealized caps capFamily).length}
    {capSide : Fin 3} (located : caps.OuterSideLocation capFamily capFace capSide)
    (inward : Rational) (unit : 0 ≤ inward ∧ inward ≤ 1)
    (atLeastTwo : 2 ≤ sheets) : OuterSideLocation.PolePath located inward :=
  let hole := Fin.cast caps.counts.count_eq capFamily
  let G := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  preparePoleToInnerBoundary G cap located.val.1 inward unit atLeastTwo

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
