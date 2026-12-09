module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope.Observe
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.ContactsCapFixedSlope.Native

/-! # Choose and sample one paid observation stage for the original fixed-slope caps -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps


variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {coefficients : GaussianVector curve.differentialDimension}

set_option cleanup.letToHave false in
/-- The original physical caps fit the retained fixed-slope supports.

Each installed cap retains its own smaller physical radius and uses
the fixed support of its original branch.
-/
@[expose] public def FixedSlopeSupportRadii (frame : FixedSlopeFrame original)
    (saved : realized.Collars start requested squareAt) : Prop :=
  ∀ hole : Fin prepared.faces.holes.length,
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius

set_option cleanup.letToHave false in
/-- The paid observation stage and its original fixed-slope cap corner table. -/
@[expose] public def FixedSlopeContactSelection (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (depth : Nat) (target : Fraction.Rational) : Type _ :=
    (stage : Nat) × {tables : FixedSlopeTables frame caps rows stage depth //
      ∀ hole : Fin prepared.faces.holes.length, tables.OuterRowsPaid hole target}

set_option cleanup.letToHave false in
/-- Select the common cap stage and sample the original corner table once.

The retained primitives and their zero values pay the original annular
row comparisons, then evaluate the original corner queries on the same
support after the common stage has been selected.
-/
public def prepareFixedSlopeContactTables
    (caps : Caps saved fine fineRealized) (radiusBound : FixedSlopeSupportRadii frame saved)
    (rows : curve.RowPolynomials coefficients) (depth firstStart lastStart floor : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    FixedSlopeContactSelection (frame := frame) caps rows depth target :=
  let paid := prepareFixedSlopeContactPayments frame caps rows depth firstStart lastStart target positive
  let stage := paid.stage floor
  ⟨stage, paid.observeAt radiusBound floor stage (Nat.le_refl _)⟩

set_option cleanup.letToHave false in
/-- The selected observation stage retains the supplied lower bound. -/
public theorem prepareFixedSlopeContactTables_floor_le
    (caps : Caps saved fine fineRealized) (radiusBound : FixedSlopeSupportRadii frame saved)
    (rows : curve.RowPolynomials coefficients) (depth firstStart lastStart floor : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    floor ≤ (prepareFixedSlopeContactTables (frame := frame) caps radiusBound rows depth firstStart lastStart
      floor target positive).1 :=
  (prepareFixedSlopeContactPayments frame caps rows depth firstStart lastStart target positive).floor_le_stage floor

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
