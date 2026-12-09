module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBankFixedSlope.Payments
import Purelib.Data.Vector.Dependent
import Purelib.Data.Nat.Order

/-! # A fixed-slope cap family's retained comparisons before observation -/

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

open Collar.SeparatedBalancedPreparation (FaceQuery)
open Collar.SeparatedBalancedPreparation.FaceQuery.CornerBank (FixedSlopeOuterPayments prepareFixedSlopeOuterPayments)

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
/-- The primitive and outer comparisons attached to one original cap in the family. -/
@[expose] public def FixedSlopeContactRowPayment (frame : FixedSlopeFrame original)
    {caps : Caps saved fine fineRealized} (banks : caps.CornerBanks) (rows : curve.RowPolynomials coefficients)
    (depth firstStart lastStart : Nat) (target : Fraction.Rational)
    (hole : Fin prepared.faces.holes.length) : Type _ :=
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support
  FixedSlopeOuterPayments geometry cap (banks.get hole) support rows depth firstStart lastStart target

/-- Original cap corner queries and their two-sided row comparisons on fixed supports.

Each hole retains one finite primitive, its evaluation at zero, and
the rows paid using the slope of that same primitive.
-/
@[expose] public def FixedSlopeContactPayments (frame : FixedSlopeFrame original) (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (depth firstStart lastStart : Nat)
    (target : Fraction.Rational) : Type _ :=
  (banks : caps.CornerBanks) ×
    DependentVector (FixedSlopeContactRowPayment frame banks rows depth firstStart lastStart target)

set_option cleanup.letToHave false in
/-- Prepare and retain one primitive and all actual comparison rows at every original cap. -/
public def prepareFixedSlopeContactPayments (frame : FixedSlopeFrame original) (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (depth firstStart lastStart : Nat)
    (target : Fraction.Rational) (positive : 0 < target) :
    FixedSlopeContactPayments frame caps rows depth firstStart lastStart target := by
  let banks := caps.prepareCornerBanks
  let entry (hole : Fin prepared.faces.holes.length) :
      FixedSlopeContactRowPayment frame banks rows depth firstStart lastStart target hole :=
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let support := (frame.get (prepared.faces.holes[hole.val]'hole.isLt).index).support
    prepareFixedSlopeOuterPayments geometry cap (banks.get hole) support rows depth firstStart lastStart target positive
  exact ⟨banks, DependentVector.ofFn entry⟩

namespace FixedSlopeContactPayments

variable {caps : Caps saved fine fineRealized} {rows : curve.RowPolynomials coefficients}
  {depth firstStart lastStart : Nat} {target : Fraction.Rational}

/-- Read the comparisons and primitive of the original indexed cap. -/
public def get (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    (hole : Fin prepared.faces.holes.length) :
    FixedSlopeContactRowPayment frame paid.1 rows depth firstStart lastStart target hole :=
  paid.2.get hole

/-- Read the original cap's stage from its retained comparison rows. -/
private def rowStage {banks : caps.CornerBanks} (hole : Fin prepared.faces.holes.length)
    (entry : FixedSlopeContactRowPayment frame banks rows depth firstStart lastStart target hole) : Nat :=
  FixedSlopeOuterPayments.stage (saved.2.2.get hole).geometry (caps.get hole) entry 0

/-- Choose one stage above the requested floor and all original comparison indices. -/
public def stage (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    (floor : Nat) : Nat :=
  max floor (DependentVector.maximum rowStage paid.2)

/-- The common observation stage respects the requested lower bound. -/
public theorem floor_le_stage (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    (floor : Nat) : floor ≤ paid.stage floor :=
  Nat.Order.le_max_left _ _

/-- Every retained original cap comparison bank lies at or below the common stage. -/
public theorem stage_at_le (paid : FixedSlopeContactPayments frame caps rows depth firstStart lastStart target)
    (floor : Nat) (hole : Fin prepared.faces.holes.length) :
    FixedSlopeOuterPayments.stage (saved.2.2.get hole).geometry (caps.get hole) (paid.get hole) 0 ≤
      paid.stage floor :=
  (DependentVector.get_le_maximum rowStage paid.2 hole).trans (Nat.Order.le_max_right _ _)

end FixedSlopeContactPayments

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
