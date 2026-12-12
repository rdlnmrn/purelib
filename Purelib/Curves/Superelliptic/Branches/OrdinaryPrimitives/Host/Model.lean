module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
public import Purelib.Integration.Polynomial.Gaussian.Cell.Spatial
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # An integration cell on the original directed ordinary host -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Integration.Polynomial.Gaussian.Cell.Spatial (Coordinate Pullback)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open PuncturedFaces
open Power.Frame.Preparation.Region.Budget
open Mesh.EdgeBank.Exterior (LiftedWord)
open Purelib.Topology.Polygon

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells chosenDepth}
  {coordinates : CellMeshes.Refinement.Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {models : CellMeshes.Refinement.Coordinates.LeafModels coordinates sources current start}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

namespace LeafPrimitives

/-- Pull back the complete paid mixed coefficient on the original directed leaf segment.

The retained host supplies the two physical mesh coordinates and the
saved leaf and sheet of the same payment. The cell's coefficient is the
original polynomial pulled back along that exact affine segment.
-/
public def hostCell {stage : Nat} (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) {edge : Stokes.OrientedEdge (refined.mesh cell).vertices.count}
    (host : LiftedWord.HostEntry (refined.mesh cell) edge) :
    let point := (refined.mesh cell).vertices.coordinate
    let mixed := primitives.atHost cell host
    Pullback (Coordinate.build (point host.edge.start) (point host.edge.finish)) mixed.polynomial 0 :=
  let point := (refined.mesh cell).vertices.coordinate
  let mixed := primitives.atHost cell host
  Pullback.build (Coordinate.build (point host.edge.start) (point host.edge.finish)) mixed.polynomial 0
    (Purelib.Data.Rat.Fraction.Order.Basic.le_refl 0)

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
