module

public import Purelib.Curves.Superelliptic.Branches.Attachment
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerQueries
public import Purelib.Curves.Superelliptic.Branches.Caps.Primitives
public import Purelib.Data.Vector.Basic
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.Contacts

/-! # Retained primitive corner values of the original branch cap faces -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Polynomial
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

variable {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

variable {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage : Nat}

/-- The three stored values at each original face of every cap of the attached family.

Each row has the actual face count of its original cap. Its values are
indexed by native face and corner, independently of the packed face
positions in the attachment.
-/
@[expose] public def PrimitiveCornerTables (caps : Caps saved fine fineRealized) : Type 1 :=
  DependentVector fun row : Fin caps.counts.count =>
    Data.Vector (PrimitiveValues 3) (rowTriangles fineRealized caps row).length

/-- Materialize the original cap's three primitive readings on every native face.

Lookup of the original cap, primitive and corner-query bank happens
before iterating its faces. Every corner is evaluated from the stored
primitive using its original stationary query at the supplied observation stage.
-/
private def primitiveCornerRow (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) (row : Fin caps.counts.count) :
    Data.Vector (PrimitiveValues 3) (rowTriangles fineRealized caps row).length :=
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let entry := primitives.get hole
  let queries := cornerBanks.get hole
  vectorOfFn fun face => FaceQuery.cornerValuesAt geometry cap (model := entry.model) entry.primitive
    (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) sampleStage face

/-- Evaluate the stored cap primitives at one common independently paid observation stage.

The primitive and stationary query banks are supplied already prepared.
This table evaluates their actual corners once at the chosen stage.
-/
public def preparePrimitiveCornerTablesAt (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) : caps.PrimitiveCornerTables :=
  DependentVector.ofFn (size := caps.counts.count) (primitiveCornerRow caps primitives cornerBanks sampleStage)

/-- Evaluate the native corner table at the same stage as its stored branch models. -/
public def preparePrimitiveCornerTables (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks) :
    caps.PrimitiveCornerTables :=
  preparePrimitiveCornerTablesAt caps primitives cornerBanks stage

namespace PrimitiveCornerTables

variable {caps : Caps saved fine fineRealized}

/-- Read the three stored values of a native cap face in original corner order. -/
public def get (tables : caps.PrimitiveCornerTables) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) : PrimitiveValues 3 :=
  ((DependentVector.get tables row).get face)

/-- The cap table accessor reads its original stored face in the selected row. -/
public theorem get_eq_row (tables : caps.PrimitiveCornerTables) (row : Fin caps.counts.count)
    (face : Fin (rowTriangles fineRealized caps row).length) :
    tables.get row face = (DependentVector.get tables row).get face :=
  (rfl)

/-- The stored face values use the exact branch primitive at the supplied observation stage. -/
public theorem prepare_get_at (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (sampleStage : Nat) (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := cornerBanks.get hole
    (preparePrimitiveCornerTablesAt caps primitives cornerBanks sampleStage).get row face =
      FaceQuery.cornerValuesAt geometry cap (model := entry.model) entry.primitive
        (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) sampleStage face := by
  let read := primitiveCornerRow caps primitives cornerBanks sampleStage
  let rowRead := DependentVector.ofFn_get read row
  have faceRead := congrArg (fun values : Data.Vector (PrimitiveValues 3)
    (rowTriangles fineRealized caps row).length => values.get face) rowRead
  exact faceRead.trans (vectorOfFn_apply _ face)

/-- The stored face values come from the exact original primitive and retained corner queries. -/
public theorem prepare_get (caps : Caps saved fine fineRealized)
    (primitives : caps.BranchPrimitives rows stage) (cornerBanks : caps.CornerBanks)
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length) :
    let hole := Fin.cast caps.counts.count_eq row
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let entry := primitives.get hole
    let queries := cornerBanks.get hole
    (preparePrimitiveCornerTables caps primitives cornerBanks).get row face =
      FaceQuery.cornerValues geometry cap (model := entry.model) entry.primitive
        (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) face := by
  let hole := Fin.cast caps.counts.count_eq row
  let geometry := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let entry := primitives.get hole
  let queries := cornerBanks.get hole
  exact (prepare_get_at caps primitives cornerBanks stage row face).trans
    (FaceQuery.cornerValues_at_model_stage geometry cap (model := entry.model) entry.primitive
      (fun face corner => FaceQuery.CornerBank.queries geometry cap queries face corner) face).symm

end PrimitiveCornerTables

end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
