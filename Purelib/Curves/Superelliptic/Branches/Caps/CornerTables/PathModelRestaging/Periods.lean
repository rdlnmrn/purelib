module

import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.PathModel.Restaging
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.PathModel
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.RowPayments
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
public import Purelib.Topology.Surface.DiskClosure.NativePaths.Refinement.Sources

/-! # Paid period stages of the original installed branch caps -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_pos)
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : realized.Collars start requested squareAt} {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {modelIndex : Nat}

/-- The original paid branch rows, selected observation, and exact installed corner table at one stage. -/
public abbrev PeriodStage (primitives : caps.BranchPrimitives rows modelIndex)
    (corners : caps.CornerBanks) (index floor : Nat) :=
  (paid : PrimitiveRowPayments primitives corners (quarterRadius 1 index)) ×
  (observation : { stage : Nat // stage = paid.sampleStage floor }) ×
  { values : caps.PrimitiveCornerTables //
    values = preparePrimitiveCornerTablesAt caps primitives corners observation.val }

/-- Pay the original branch rows and materialize their corner table at one retained observation. -/
public def preparePeriodStage (primitives : caps.BranchPrimitives rows modelIndex)
    (corners : caps.CornerBanks) (index floor : Nat) : PeriodStage primitives corners index floor :=
  let paid := preparePrimitiveRowPayments caps primitives corners (quarterRadius 1 index)
    (quarterRadius_pos (by decide) index)
  let observation := paid.sampleStage floor
  let values := preparePrimitiveCornerTablesAt caps primitives corners observation
  ⟨paid, ⟨observation, rfl⟩, ⟨values, rfl⟩⟩

variable (branches : (stage : Nat) → caps.BranchPrimitives rows stage) (corners : caps.CornerBanks)
  {modelStage floor : Nat → Nat}
  (saved : (index : Nat) → PeriodStage (branches (modelStage index)) corners index (floor index))

/-- An original directed branch source reads the saved corner table at every exact stage.

The installed row selects its original face. The two ordered corner
slots use the same retained model and paid observation as the table.
Each stage also retains the original signed path model identity.
-/
public abbrev PeriodSource (row : Fin caps.counts.count)
    (edge : SourceEdge (rowTriangles fineRealized caps row).length) :=
  { program : RefinementProgram // ∀ index, (program.model index).aggregateAllowance = 0 ∧
    (program.model index).integralSample = edge.increment (fun face => (saved index).2.2.val.get row face) ∧
    program.model index = sourcePathModelAt caps (branches (modelStage index)) corners
      (saved index).2.1.val row edge }

/-- Build the original signed cap source program using its stored branch stages and support. -/
public def preparePeriodSource (modelFloor : ∀ index, index ≤ modelStage index)
    (observationFloor : ∀ index, index ≤ floor index)
    (row : Fin caps.counts.count) (edge : SourceEdge (rowTriangles fineRealized caps row).length)
    (support : Box) :
    let physical := (collars.2.2.get (Fin.cast caps.counts.count_eq row)).overlaps.cap
    physical.box.StrictInterior support → physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
      PeriodSource branches corners saved row edge := by
  intro physical strict gap
  let observation (index : Nat) := (saved index).2.1.val
  have paidFloor (index : Nat) : index ≤ observation index :=
    ((observationFloor index).trans ((saved index).1.floor_le_sampleStage (floor index))).trans_eq
      (saved index).2.1.property.symm
  let source := prepareSourceRefinementAt caps branches corners modelStage observation modelFloor paidFloor
    row edge support strict gap
  refine ⟨source.val, fun index => ⟨(source.property index).2, ?_, (source.property index).1⟩⟩
  have original := congrArg PathModel.integralSample (source.property index).1
  have sample := sourcePathModelAt_integral caps (branches (modelStage index)) corners (observation index) row edge
  let increment (values : caps.PrimitiveCornerTables) := edge.increment (fun face => values.get row face)
  have read := congrArg increment (saved index).2.2.property
  exact original.trans (sample.trans read.symm)

/-- Use the same paid branch observations and signed programs as the source family of one original cap row. -/
public def prepareChartSources (modelFloor : ∀ index, index ≤ modelStage index)
    (observationFloor : ∀ index, index ≤ floor index) (row : Fin caps.counts.count) (support : Box) :
    let physical := (collars.2.2.get (Fin.cast caps.counts.count_eq row)).overlaps.cap
    physical.box.StrictInterior support → physical.radius ≤ Box.Interior.strictBoxGap physical.box support →
      ChartSourceFamily (rowTriangles fineRealized caps row).length :=
  fun strict gap =>
    ⟨fun index face => (saved index).2.2.val.get row face,
      fun edge =>
        let source := preparePeriodSource branches corners saved modelFloor observationFloor row edge support strict gap
        ⟨source.val, fun index => ⟨(source.property index).1, (source.property index).2.1⟩⟩⟩

end LiftedMeshes.VertexPreparation.Collars.Caps.PrimitiveCornerTables
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
