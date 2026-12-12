module

public import Purelib.Curves.Superelliptic.Branches.OuterWall.SourceEdges.Boundary
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.BranchPath
public import Purelib.Curves.Superelliptic.Branches.Mesh.Sides.Words
import Purelib.Polynomial.Geometry.Grid.CellBoundary.Sides

/-! # The original cap-side host of the paid branch anchor -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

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

/-- The paid local label at the first original signed finer hole occurrence.

The actual frame path transports the original global sheet. The first
occurrence's own regular face and directed side specify its local
starting corner, using the same retained grid-to-cell comparison.
-/
public def anchorLocalLabel (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (path :
      let hole := Fin.cast caps.counts.count_eq family
      domains.val.BranchFramePath (prepared.faces.holes[hole.val]'hole.isLt).index)
    (frameSheet : Fin sheets) : Fin sheets :=
  let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq family)
  let first := firstWallPosition caps family
  let occurrence := boundary.occurrence first
  let side := GridSide.edgeSide occurrence.key
  let corner := Side.startCorner fine.2.val occurrence.face side
  let paid := (Framed.BranchFramePath.matching (framed := domains.val) (frames := prepared.frames)
    prepared.edges path).forward frameSheet
  corner.label paid

/-- The retained label is the original oriented start corner's classification of the paid frame sheet. -/
public theorem anchorLocalLabel_eq (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (path :
      let hole := Fin.cast caps.counts.count_eq family
      domains.val.BranchFramePath (prepared.faces.holes[hole.val]'hole.isLt).index)
    (frameSheet : Fin sheets) :
    let boundary := caps.boundaries.get (Fin.cast caps.counts.count_eq family)
    let occurrence := boundary.occurrence (firstWallPosition caps family)
    let corner := Side.startCorner fine.2.val occurrence.face (GridSide.edgeSide occurrence.key)
    let paid := (Framed.BranchFramePath.matching (framed := domains.val) (frames := prepared.frames)
      prepared.edges path).forward frameSheet
    anchorLocalLabel caps family path frameSheet = corner.label paid :=
  by unfold anchorLocalLabel; rfl

/-- Select the positive native cap side whose finish is the paid left-wall entrance.

The first signed hole occurrence and the actual frame-path sheet determine
the exact cap host and its original annular row and fan. The cap's
positive edge traverses the original inward edge in reverse.
-/
public def prepareAnchorOuterSide (caps : Caps saved fine fineRealized)
    (family : Fin caps.counts.count)
    (path :
      let hole := Fin.cast caps.counts.count_eq family
      domains.val.BranchFramePath (prepared.faces.holes[hole.val]'hole.isLt).index)
    (frameSheet : Fin sheets) :
    BoundaryOuterSide caps family (firstWallPosition caps family) (anchorLocalLabel caps family path frameSheet) :=
  let localSheet := anchorLocalLabel caps family path frameSheet
  prepareBoundaryOuterSide caps family (firstWallPosition caps family) localSheet

end LiftedMeshes.VertexPreparation.Collars.Caps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
