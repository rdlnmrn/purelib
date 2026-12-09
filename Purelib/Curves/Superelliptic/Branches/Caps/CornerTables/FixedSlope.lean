module

public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank.FixedSlope
import Purelib.Data.Vector.Dependent

/-! # Fixed-slope primitive readings on the original cap corner family -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Framed (FixedSlopeFrame)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

namespace LiftedMeshes.VertexPreparation.Collars.Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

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
/-- A cap's original corner readings and centered values on its fixed support. -/
@[expose] public def FixedSlopeRow (frame : FixedSlopeFrame original) {caps : Caps saved fine fineRealized}
    (banks : caps.CornerBanks) (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat)
    (hole : Fin prepared.faces.holes.length) : Type _ :=
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let support := (frame.get branch).support
  (readings : FaceQuery.CornerBank.SupportedReadings geometry cap (banks.get hole) support sampleStage) ×
    support.CornerValues rows readings.val.val depth

/-- The original query banks and their coherent fixed-slope values at the supplied observation and model stages.

Each original hole keeps its parameter readings, model-domain certificates,
one finite primitive, and its three centered values at every native face.
-/
@[expose] public def FixedSlopeTables (frame : FixedSlopeFrame original) (caps : Caps saved fine fineRealized)
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat) : Type _ :=
  (banks : caps.CornerBanks) ×
    DependentVector (fun hole => FixedSlopeRow frame banks rows sampleStage depth hole)

/-- Read the primitive and corner observations at the original hole. -/
@[expose] public def FixedSlopeTables.get {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (hole : Fin prepared.faces.holes.length) :
    FixedSlopeRow frame tables.1 rows sampleStage depth hole :=
  DependentVector.get tables.2 hole

set_option cleanup.letToHave false in
/-- Evaluate every saved branch cap at its original corner addresses and shared finite primitive depth.

The original query table is prepared once. Each hole reads its actual
retained support and uses the certified physical radius to admit all its
stored observations into that support.
-/
public def prepareFixedSlopeTables (frame : FixedSlopeFrame original) (caps : Caps saved fine fineRealized)
    (radiusBound : ∀ hole,
      let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
      (saved.2.2.get hole).overlaps.cap.radius * 2 ≤ (frame.get branch).support.cap.radius)
    (rows : curve.RowPolynomials coefficients) (sampleStage depth : Nat) :
    FixedSlopeTables frame caps rows sampleStage depth := by
  let banks := caps.prepareCornerBanks
  let entries := DependentVector.ofFn (size := prepared.faces.holes.length) fun hole =>
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let support := (frame.get branch).support
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    FaceQuery.CornerBank.prepareFixedSlopeValues geometry cap (banks.get hole) support (radiusBound hole)
      rows sampleStage depth
  exact ⟨banks, entries⟩

/-- Read the saved centered values in the cap family and face order used by the attached boundary. -/
public def FixedSlopeTables.primitiveTables {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth) : caps.PrimitiveCornerTables :=
  DependentVector.ofFn (size := caps.counts.count) fun row =>
    (tables.get (Fin.cast caps.counts.count_eq row)).2.values

/-- The stored face of a materialized primitive row reads that same row's original entry. -/
private theorem get_materialized_face {count : Nat} {faces : Fin count → Nat}
    (entries : (row : Fin count) → Data.Vector (PrimitiveValues 3) (faces row))
    (row : Fin count) (face : Fin (faces row)) :
    ((DependentVector.ofFn entries).get row).get face = (entries row).get face :=
  congrArg (fun values : Data.Vector (PrimitiveValues 3) (faces row) => values.get face)
    (DependentVector.ofFn_get entries row)

set_option cleanup.letToHave false in
/-- The packed cap corner table reads the actual retained values of the original native face. -/
public theorem FixedSlopeTables.primitiveTables_get {caps : Caps saved fine fineRealized}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) :
    tables.primitiveTables.get row face =
      (tables.get (Fin.cast caps.counts.count_eq row)).2.values.get face :=
  (tables.primitiveTables.get_eq_row row face).trans
    (get_materialized_face (faces := fun index => (rowTriangles fineRealized caps index).length)
      (fun index => (tables.get (Fin.cast caps.counts.count_eq index)).2.values) row face)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
