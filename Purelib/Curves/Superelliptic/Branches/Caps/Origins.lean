module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.Punctures.BranchIndices
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin
public import Purelib.Geometry.Rational.Polygon.Ear.Filling.Location
import Purelib.Curves.Superelliptic.Branches.Collars

/-! # Native branch poles of the original saved cap family -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon.Collar
  (SeparatedBalancedPreparation)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- A location belongs to the original cap at the retained branch hole. -/
@[expose] public def OriginLocation (caps : Caps saved fine fineRealized)
    (hole : Fin prepared.faces.holes.length) : Type :=
  (caps.get hole).subdivisionTail.fillingTail.inner.2.val.1.Location (0 : Canonical)

/-- Locate an original polynomial branch pole in its actual retained cap.

The original grid lookup selects the cap by its checked branch label.
The located point retains that bounded hole and the native inner triangle
of the same stored cap, with its exact two affine parameters at zero.
-/
public def locateBranchOrigin (caps : Caps saved fine fineRealized) (branch : Fin curve.polynomial.natDegree)
    (atLeastTwo : 2 ≤ sheets) :
    (selected : {hole : Fin prepared.faces.holes.length // prepared.faces.branchIndex hole = branch}) ×
      caps.OriginLocation selected.val :=
  let selected := prepared.faces.locateBranchHole branch
  let row := saved.2.2.get selected.val
  let cap := caps.get selected.val
  ⟨selected, SeparatedBalancedPreparation.locateOrigin row.geometry cap atLeastTwo⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
