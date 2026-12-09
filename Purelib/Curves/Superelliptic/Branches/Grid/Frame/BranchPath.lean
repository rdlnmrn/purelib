module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame
public import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.Geometry.Rational.Box.Sample
public import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.Polynomial.Geometry.Grid.CellBoundary

/-! # The retained grid path from the lower-right frame corner to an original branch -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid
open Purelib.RootIsolation.Power.Grid

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- The two original grid walks from the lower-right frame corner to the branch cell's anchor.

The first walk follows the retained bottom line, then the second takes
the original grid line through the branch cell's left side. Their shared
vertex retains the branch's horizontal position on the actual frame.
-/
@[expose] public def BranchFramePath (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) :=
  let bank := framed.bank
  let cell := bank.cell branch
  let meeting := point cell.box.xLower bank.ambient.yLower
  Walks.Walk bank.grid (point bank.ambient.xUpper bank.ambient.yLower) meeting ×
    Walks.Walk bank.grid meeting cell.box.anchor

/-- Prepare both portions on the same retained framed grid and original branch cell.

The original cell's anchor is a retained grid vertex. The supplied frame
gives the initial vertex and bottom line, and the original signed axis
walks retain every intermediate grid interval of the two portions.
-/
public def prepareBranchFramePath (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) : framed.BranchFramePath branch :=
  let bank := framed.bank
  let cell := bank.cell branch
  let frame := framed.frame
  have member := cell.anchor_mem (bank.cell_mem branch)
  ⟨Walks.horizontalWalk bank.grid bank.ambient.xUpper cell.box.xLower bank.ambient.yLower
      frame.xUpper member.1 frame.yLower,
    Walks.verticalWalk bank.grid cell.box.xLower bank.ambient.yLower cell.box.yLower
      member.1 frame.yLower member.2⟩

/-- The prepared route uses the original bottom grid walk as its first portion. -/
public theorem prepareBranchFramePath_bottom (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) :
    (framed.prepareBranchFramePath branch).1 =
      Walks.horizontalWalk framed.bank.grid framed.bank.ambient.xUpper (framed.bank.cell branch).box.xLower
        framed.bank.ambient.yLower framed.frame.xUpper
        ((framed.bank.cell branch).anchor_mem (framed.bank.cell_mem branch)).1 framed.frame.yLower := (rfl)

/-- The prepared route uses the original left-side vertical grid walk as its second portion. -/
public theorem prepareBranchFramePath_vertical (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) :
    (framed.prepareBranchFramePath branch).2 =
      Walks.verticalWalk framed.bank.grid (framed.bank.cell branch).box.xLower framed.bank.ambient.yLower
        (framed.bank.cell branch).box.yLower
        ((framed.bank.cell branch).anchor_mem (framed.bank.cell_mem branch)).1 framed.frame.yLower
        ((framed.bank.cell branch).anchor_mem (framed.bank.cell_mem branch)).2 := (rfl)

namespace BranchFramePath

/-- Compose the actual frame matchings along both retained signed portions of the branch route.

The input label belongs to the original lower-right grid frame.
The output label belongs to the actual branch-cell anchor frame.
-/
public def matching {framed : Framed original} {branch : Fin curve.polynomial.natDegree}
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (path : framed.BranchFramePath branch) : Purelib.Data.Fin.Bijection sheets sheets :=
  edges.along (path.1.append path.2)

/-- The retained connector matching is the action of the original two signed walks in order. -/
public theorem matching_eq {framed : Framed original} {branch : Fin curve.polynomial.natDegree}
    {frames : FrameBank framed.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
    (edges : EdgeBank frames) (path : framed.BranchFramePath branch) :
    path.matching edges = edges.along (path.1.append path.2) := (rfl)

end BranchFramePath

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
