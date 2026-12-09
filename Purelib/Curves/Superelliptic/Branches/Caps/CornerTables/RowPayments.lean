module

public import Purelib.Curves.Superelliptic.Branches.Caps.CornerQueries
public import Purelib.Curves.Superelliptic.Branches.Caps.Primitives
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.RowSeam.Payments
import Purelib.Data.Nat.Order

/-! # Paid observation stages of the original branch cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {squareAt : Fin prepared.faces.holes.length → Purelib.Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

set_option cleanup.letToHave false in
/-- The retained slope and original row payments of one cap, using its fixed primitive and queries. -/
@[expose] public def PrimitiveRowPayment {caps : Caps saved fine fineRealized}
    (primitives : caps.BranchPrimitives rows stage) (corners : caps.CornerBanks)
    (target : Fraction.Rational) (hole : Fin prepared.faces.holes.length) : Type 1 :=
  let geometry := (saved.2.2.get hole).geometry
  let overlaps := (saved.2.2.get hole).overlaps
  let cap := caps.get hole
  let entry := primitives.get hole
  let queries := (corners.get hole).queries geometry cap
  (slope : {value : Fraction.Rational // value = denseLipschitzBound entry.primitive.value overlaps.cap.box}) ×
    FaceQuery.RowOuterPayments geometry cap queries stage stage (target / slope.val)

/-- The original cap family retains its per-cap slopes and signed row comparisons. -/
@[expose] public def PrimitiveRowPayments {caps : Caps saved fine fineRealized}
    (primitives : caps.BranchPrimitives rows stage) (corners : caps.CornerBanks)
    (target : Fraction.Rational) : Type 2 :=
  DependentVector (PrimitiveRowPayment primitives corners target)

set_option cleanup.letToHave false in
/-- Prepare the signed comparisons once for every saved annular row of every original cap. -/
public def preparePrimitiveRowPayments (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (corners : caps.CornerBanks)
    (target : Fraction.Rational) (positive : 0 < target) :
    PrimitiveRowPayments primitives corners target :=
  let count := caps.counts.count
  let count_eq := caps.counts.count_eq
  let entries := DependentVector.ofFn (size := count) fun index =>
    let hole := Fin.cast count_eq index
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := (corners.get hole).queries geometry cap
    FaceQuery.preparePrimitiveRowOuterPayments geometry cap (model := entry.model)
      entry.primitive queries stage stage target positive
  DependentVector.cast count_eq entries

namespace PrimitiveRowPayments

variable {caps : Caps saved fine fineRealized}
    {primitives : caps.BranchPrimitives rows stage} {corners : caps.CornerBanks}
    {target : Fraction.Rational}

/-- Read the already prepared payment at its original hole. -/
public def get (payments : PrimitiveRowPayments primitives corners target)
    (hole : Fin prepared.faces.holes.length) : PrimitiveRowPayment primitives corners target hole :=
  DependentVector.get payments hole

set_option cleanup.letToHave false in
/-- Select a single cap observation stage at or above each retained row-comparison stage and the floor. -/
public def sampleStage (payments : PrimitiveRowPayments primitives corners target) (floor : Nat) : Nat :=
  max floor (DependentVector.maximum (fun _ payment => payment.2.stage floor) payments)

set_option cleanup.letToHave false in
/-- Each original cap's shared row stage is bounded by the common observation stage. -/
public theorem rowStage_le_sampleStage (payments : PrimitiveRowPayments primitives corners target)
    (floor : Nat) (hole : Fin prepared.faces.holes.length) :
    (payments.get hole).2.stage floor ≤ payments.sampleStage floor := by
  let weight (index : Fin prepared.faces.holes.length)
      (payment : PrimitiveRowPayment primitives corners target index) :=
    payment.2.stage floor
  exact (DependentVector.get_le_maximum weight payments hole).trans (Nat.Order.le_max_right floor _)

/-- The common observation stage includes the supplied base floor. -/
public theorem floor_le_sampleStage (payments : PrimitiveRowPayments primitives corners target)
    (floor : Nat) : floor ≤ payments.sampleStage floor :=
  Nat.Order.le_max_left floor _

end PrimitiveRowPayments
end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
