module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
public import Purelib.Curves.Superelliptic.Branches.Collars.Refinement
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # Fixed-slope cap supports through the original paid collar and common-depth construction -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {slope reserve : Fin curve.polynomial.natDegree → Rational}

/-- The original selected collar payment and its actual shared Model geometry.

The physical cap is chosen before the mesh. The original slope, reserve
and common model-depth inputs remain indices of that same paid geometry.
-/
@[expose] public def FixedSlopeGeometry (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    (realized : prepared.VertexPreparation) (start : Nat) (requested : Rational)
    (slope reserve : Fin curve.polynomial.natDegree → Rational) (current modelStart minimum : Nat) : Type _ :=
  (saved : EnergyCollars realized frame.paidAt start requested slope reserve) ×
  (scalars : ModelScalars prepared) ×
    {geometry : ModelGeometry saved.val scalars current modelStart // minimum ≤ geometry.1.val.1}

set_option cleanup.letToHave false in
/-- Prepare the same physical collars, reserves and common refinement at the frame's fixed selected caps.

The saved payments are read from the frame, so the original selected
collar builder and the at-least Model geometry builder see the same
physical caps and keep their original energy and depth witnesses.
-/
public def prepareFixedSlopeGeometry (frame : FixedSlopeFrame original)
    (prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (start : Nat) (requested : Rational) (positive : 0 < requested) (current modelStart minimum : Nat)
    (slope reserve : Fin curve.polynomial.natDegree → Rational)
    (slopeNonnegative : ∀ branch, 0 ≤ slope branch) (reservePositive : ∀ branch, 0 < reserve branch) :
    FixedSlopeGeometry frame realized start requested slope reserve current modelStart minimum :=
  let saved := prepareCollarsAtCapsForEnergy frame.domains prepared realized frame.paidAt
    start requested positive slope reserve slopeNonnegative reservePositive
  let scalars := prepareModelScalars prepared curve.polynomial rfl
  let geometry := prepareModelGeometryAtLeast prepared realized saved.val scalars atLeastTwo current modelStart minimum
  ⟨saved, scalars, geometry⟩

/-- The actual installed collar cap retains its half-width gap to the saved fixed model support. -/
public theorem fixedSlope_radius_bound (saved : EnergyCollars realized frame.paidAt start requested slope reserve)
    (hole : Fin prepared.faces.holes.length) :
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    (saved.val.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius := by
  intro branch
  have physical := (saved.property hole).1
  exact (congrArg (fun cap : Cap neighborhoods branch => cap.radius * 2) physical).trans_le
    (frame.paidAt_radius_bound branch)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
