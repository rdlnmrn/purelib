module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Refinement.Primitives
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Data.Vector.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Retained ordinary corner readings on the exact paid fine assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open PuncturedFaces.CellMeshes (InverseSources Refinement)
open PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafPrimitives)
open PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace LiftedMeshes

variable {initialDepth floor current start : Nat} {requested tolerance : Rational}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

/-- The mapped vertices, oriented incidence and original primitive readings on exactly the paid fine mesh.

The structural corner vector preserves every original assembled face and its
three ordered corner evaluations of the already materialized fine bank.
-/
public structure FineCornerValues (prepared : LiftedMeshes bank degree)
    {coarse : Refinement prepared.cells initialDepth}
    {sources : InverseSources prepared.cells savedPolynomial constants ceiling}
    {paid : InverseSources.EnergyPayments rows sources requested floor}
    (fine : paid.FinePrimitives coarse tolerance current start) where
  /-- The retained vertex preparation on the paid fine mesh. -/
  realized : prepared.VertexPreparation ⟨paid.refinementDepth initialDepth, fine.refined.val⟩
  /-- The retained oriented incidence assembly of the realized meshes. -/
  assembly : Incidence realized.meshes
  /-- The retained structural corner-value vector with its pointwise primitive readback. -/
  tableData : {table : Data.Vector (PrimitiveValues 3) assembly.count // ∀ index,
    table index = LeafPrimitives.cornerValues (rows := rows) fine.primitives assembly index}

/-- Assemble the original fine rows and read every original signed ordinary corner once.

The saved fine primitives and their mesh are passed in as values. The
existing vertex and incidence builders reuse those same fine rows.
-/
public def prepareFineCornerValues (prepared : LiftedMeshes bank degree)
    {coarse : Refinement prepared.cells initialDepth}
    {sources : InverseSources prepared.cells savedPolynomial constants ceiling}
    (paid : InverseSources.EnergyPayments rows sources requested floor)
    (fine : paid.FinePrimitives coarse tolerance current start) : prepared.FineCornerValues fine :=
  let original : (depth : Nat) × Refinement prepared.cells depth :=
    ⟨paid.refinementDepth initialDepth, fine.refined.val⟩
  let realized := prepared.prepareVertices original
  let assembly := realized.incidence
  let read := LeafPrimitives.cornerValues (rows := rows) fine.primitives assembly
  ⟨realized, assembly, ⟨vectorOfFn read, fun index => vectorOfFn_apply read index⟩⟩

end LiftedMeshes
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
