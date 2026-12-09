module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # From the original branch grid to fixed-slope values at the paid cap corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Data.Rat
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)

namespace LiftedMeshes.VertexPreparation.Collars

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {coefficients : GaussianVector curve.differentialDimension}

namespace FixedSlopeCornerFamily

set_option cleanup.letToHave false in
/-- The retained lifted ordinary meshes over the fixed-slope branch frame's bank. -/
@[expose] public def Prepared (frame : FixedSlopeFrame original) : Type 2 :=
  LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩

set_option cleanup.letToHave false in
/-- The retained ordinary vertex bank realization of the fixed-slope ordinary meshes. -/
@[expose] public def Realized {frame : FixedSlopeFrame original} (prepared : Prepared frame) : Type 2 :=
  prepared.VertexPreparation

set_option cleanup.letToHave false in
/-- The retained fixed-slope collar geometry at the requested budgets. -/
@[expose] public def Geometry (frame : FixedSlopeFrame original) {prepared : Prepared frame}
    (realized : Realized prepared) (start : Nat) (requested : Fraction.Rational)
    (slope reserve : Fin curve.polynomial.natDegree → Fraction.Rational)
    (current modelStart minimum : Nat) : Type _ :=
  FixedSlopeGeometry frame realized start requested slope reserve current modelStart minimum

set_option cleanup.letToHave false in
/-- The retained finite primitive corner tables of the installed fixed-slope caps. -/
@[expose] public def Tables (frame : FixedSlopeFrame original) {prepared : Prepared frame}
    {realized : Realized prepared} {start : Nat} {requested : Fraction.Rational}
    {slope reserve : Fin curve.polynomial.natDegree → Fraction.Rational}
    {current modelStart minimum : Nat}
    (geometry : Geometry frame realized start requested slope reserve current modelStart minimum)
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat) : Type _ :=
  Caps.FixedSlopeTables frame geometry.2.2.val.2.2.1 rows sampleStage depth

end FixedSlopeCornerFamily

section FixedSlopeCornerFamilyMetadata

attribute [local irreducible] FixedSlopeFrame FixedSlopeCornerFamily.Prepared
  FixedSlopeCornerFamily.Realized FixedSlopeCornerFamily.Geometry FixedSlopeCornerFamily.Tables

set_option genInjectivity false in
set_option cleanup.letToHave false in
/-- Original ordinary Model geometry paired with the coherent corner readings of its installed caps.

The earlier branch frame supplies each physical cap and fixed support.
The same retained ordinary lift, vertex bank and paid common refinement
index the saved cap queries and their shared finite primitive values.
-/
public structure FixedSlopeCornerFamily (original : BranchGrid neighborhoods higher)
    (rows : curve.RowPolynomials coefficients) (start : Nat) (requested : Fraction.Rational)
    (slope reserve : Fin curve.polynomial.natDegree → Fraction.Rational)
    (current modelStart minimum sampleStage depth : Nat) where
  /-- The retained fixed-slope branch frame supplying physical caps and supports. -/
  frame : FixedSlopeFrame original
  /-- The retained lifted ordinary meshes over the framed branch bank. -/
  prepared : FixedSlopeCornerFamily.Prepared frame
  /-- The retained ordinary vertex bank realization. -/
  realized : FixedSlopeCornerFamily.Realized prepared
  /-- The retained fixed-slope collar geometry at the requested budgets. -/
  geometry : FixedSlopeCornerFamily.Geometry frame realized start requested slope reserve
    current modelStart minimum
  /-- The retained finite primitive corner tables of the installed caps. -/
  tables : FixedSlopeCornerFamily.Tables frame geometry rows sampleStage depth

end FixedSlopeCornerFamilyMetadata

set_option cleanup.letToHave false in
/-- Prepare the lifted ordinary meshes over a retained fixed-slope frame without dependent let capture. -/
private def prepareFixedSlopeMeshes (frame : FixedSlopeFrame original) (atLeastTwo : 2 ≤ sheets) :
    FixedSlopeCornerFamily.Prepared frame :=
  let bank := frame.domains.val.bank
  LiftedMeshes.ofBank bank bank.ambient rfl ⟨sheets, neighborhoods.sheetsPositive⟩ rfl atLeastTwo

set_option cleanup.letToHave false in
/-- Evaluate and pack the cap corner tables from already prepared fixed-slope geometry. -/
private def assembleFixedSlopeCornerFamily (frame : FixedSlopeFrame original)
    (prepared : FixedSlopeCornerFamily.Prepared frame) (realized : FixedSlopeCornerFamily.Realized prepared)
    (rows : curve.RowPolynomials coefficients) (start : Nat) (requested : Fraction.Rational)
    (slope reserve : Fin curve.polynomial.natDegree → Fraction.Rational)
    (current modelStart minimum sampleStage depth : Nat)
    (geometry : FixedSlopeCornerFamily.Geometry frame realized start requested slope reserve
      current modelStart minimum) :
    FixedSlopeCornerFamily original rows start requested slope reserve
      current modelStart minimum sampleStage depth :=
  let caps := geometry.2.2.val.2.2.1
  let tables := caps.prepareFixedSlopeTables frame (fixedSlope_radius_bound geometry.1) rows sampleStage depth
  ⟨frame, prepared, realized, geometry, tables⟩

set_option cleanup.letToHave false in
/-- Choose the fixed supports, prepare the actual delayed collars, and read their original corners.

The original grid is framed on the saved physical caps before any lifted
mesh or collar is built. The same requested accuracy and branch energy
budgets feed the original collar constructor; model and observation
stages independently index the saved values.
-/
public def prepareFixedSlopeCornerFamily (original : BranchGrid neighborhoods higher)
    (rows : curve.RowPolynomials coefficients) (atLeastTwo : 2 ≤ sheets)
    (start : Nat) (requested : Fraction.Rational) (positive : 0 < requested)
    (slope reserve : Fin curve.polynomial.natDegree → Fraction.Rational)
    (slopeNonnegative : ∀ branch, 0 ≤ slope branch) (reservePositive : ∀ branch, 0 < reserve branch)
    (current modelStart minimum sampleStage depth : Nat) :
    FixedSlopeCornerFamily original rows start requested slope reserve
      current modelStart minimum sampleStage depth :=
  let frame := Framed.prepareFixedSlopeFrame original
  let prepared := prepareFixedSlopeMeshes frame atLeastTwo
  let realized := prepared.prepareVertices
  let geometry := prepareFixedSlopeGeometry frame prepared realized atLeastTwo start requested positive
    current modelStart minimum slope reserve slopeNonnegative reservePositive
  assembleFixedSlopeCornerFamily frame prepared realized rows start requested slope reserve
    current modelStart minimum sampleStage depth geometry

end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
