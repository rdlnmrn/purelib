module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Integration.Polynomial.Gaussian.Path.Allowance
import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Data.Rat.Fraction.Field

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Exact ordered polynomial cells from the original ordinary source corners -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Polynomial.Gaussian.Cell.Spatial (Coordinate Pullback)
open Purelib.Integration.Polynomial.Gaussian.Path.Basic (PathModel)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Surface.Sewing
open SewnPrimitiveContacts (SourceEdge)
open SewnPrimitiveFaces (corner)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

/-- Read the physical point of one original ordered source corner. -/
private def pointAt (assembly : Incidence meshes) (face : Fin assembly.count) (slot : Fin 3) : Canonical :=
  vertices.coordinate (corner (assembly.triangulation.faces face) slot)

/-- Integrate the saved ordinary polynomial along the same original directed source side.

The source face selects its stored cell, leaf and sheet. Both ordered
physical corners are read from the original assembly vertex bank.
The spatial pullback uses the complete saved reciprocal polynomial.
-/
public def sourcePathModel (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (edge : SourceEdge assembly.count) : PathModel :=
  let cell := (assembly.decode edge.source).1
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex edge.source)
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let coordinate := Coordinate.build
    (pointAt assembly edge.source edge.first) (pointAt assembly edge.source edge.last)
  let pullback := Pullback.build coordinate mixed.polynomial 0 (Data.Rat.Fraction.Order.Basic.le_refl 0)
  ⟨[pullback.model]⟩

/-- The directed side model reads the exact signed increment of the original ordinary corner table. -/
public theorem sourcePathModel_integral (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (edge : SourceEdge assembly.count) :
    (primitives.sourcePathModel assembly edge).integralSample =
      edge.increment (primitives.cornerValues assembly) := by
  let cell := (assembly.decode edge.source).1
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex edge.source)
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let coordinate := Coordinate.build
    (pointAt assembly edge.source edge.first) (pointAt assembly edge.source edge.last)
  let pullback := Pullback.build coordinate mixed.polynomial 0 (Data.Rat.Fraction.Order.Basic.le_refl 0)
  have firstRead := primitives.cornerValues_at assembly edge.source edge.first
  have lastRead := primitives.cornerValues_at assembly edge.source edge.last
  have first : primitives.cornerValues assembly edge.source edge.first =
      mixed.primitive.value.eval (pointAt assembly edge.source edge.first) := firstRead
  have last : primitives.cornerValues assembly edge.source edge.last =
      mixed.primitive.value.eval (pointAt assembly edge.source edge.last) := lastRead
  unfold sourcePathModel
  change (PathModel.mk [pullback.model]).integralSample =
    primitives.cornerValues assembly edge.source edge.last - primitives.cornerValues assembly edge.source edge.first
  exact (PathModel.singleton_integralSample pullback.model).trans
    ((pullback.integralSample_primitive mixed.primitive.value mixed.primitive.derivative_eq).trans
      (congrArg₂ (· - ·) last first).symm)

/-- The original polynomial pullback integrates its displayed source model exactly. -/
public theorem sourcePathModel_allowance (primitives : LeafPrimitives rows models stage)
    (assembly : Incidence meshes) (edge : SourceEdge assembly.count) :
    (primitives.sourcePathModel assembly edge).aggregateAllowance = 0 := by
  let cell := (assembly.decode edge.source).1
  let position := Mesh.Coordinates.decode (refined.mesh cell) (coordinates.get cell) (assembly.localIndex edge.source)
  let mixed := ((primitives.get cell).get position.1).get position.2.1
  let coordinate := Coordinate.build
    (pointAt assembly edge.source edge.first) (pointAt assembly edge.source edge.last)
  let pullback := Pullback.build coordinate mixed.polynomial 0 (Data.Rat.Fraction.Order.Basic.le_refl 0)
  unfold sourcePathModel
  change (PathModel.mk [pullback.model]).aggregateAllowance = 0
  exact (PathModel.singleton_aggregateAllowance pullback.model).trans
    (pullback.weightedAllowance_eq.trans (Data.Rat.Fraction.Field.mul_zero_direct _))

end PuncturedFaces.CellMeshes.Refinement.Coordinates.LeafPrimitives
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
