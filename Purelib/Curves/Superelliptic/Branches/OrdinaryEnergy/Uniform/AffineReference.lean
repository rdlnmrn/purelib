module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform
import Purelib.Roots.Power.MeshCoords.AffineReference

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The actual mixed primitive's native two-face affine reference -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Mesh.Coordinates (FaceIndex encode decode_encode paired_affine_reference)

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {vertices : VertexBank refined} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Purelib.Integration.Energy

namespace LeafPrimitives

set_option cleanup.letToHave false in
/-- Pair the actual mixed reference energies of the two native halves on one retained sheet.

Both half indices decode to the very same primitive bank entry. Their
coordinate areas read the original box, and their density is the square
norm of that same mixed polynomial evaluated at its saved lower-left corner.
-/
public theorem nativeAffineReference_pair (primitives : LeafPrimitives rows models stage)
    (cell : Fin faces.regulars.length) (leaf : Fin (coordinates.get cell).count) (sheet : Fin degree.value) :
    let native := refined.mesh cell
    let bank := coordinates.get cell
    let retained := bank.leaf native leaf
    let mixed := ((primitives.get cell).get leaf).get sheet
    primitives.nativeAffineReference cell (encode native bank (leaf, sheet, 0)) +
      primitives.nativeAffineReference cell (encode native bank (leaf, sheet, 1)) =
      Box.Content.boxContent retained.1.val *
        normSq (mixed.polynomial.eval (Box.Gaussian.Corners.lowerLeft retained.1.val)) := by
  let native := refined.mesh cell
  let bank := coordinates.get cell
  let coefficient := (((primitives.get cell).get leaf).get sheet).polynomial
  let ref (half : Fin 2) :=
    let face := native.triangulation.faces (encode native bank (leaf, sheet, half))
    native.vertices.triangleArea face * normSq (coefficient.eval (native.vertices.coordinate face.first))
  have exactReference (half : Fin 2) :
      primitives.nativeAffineReference cell (encode native bank (leaf, sheet, half)) = ref half := by
    let position : FaceIndex bank := (leaf, sheet, half)
    let face := native.triangulation.faces (encode native bank position)
    let density (owner : FaceIndex bank) :=
      let mixed := ((primitives.get cell).get owner.1).get owner.2.1
      native.vertices.triangleArea face * normSq (mixed.polynomial.eval (native.vertices.coordinate face.first))
    have indexRead := decode_encode native bank position
    change density _ = density position
    exact congrArg density indexRead
  have paired := paired_affine_reference native bank leaf sheet coefficient
  calc
    _ = ref 0 + ref 1 := congrArg₂ (· + ·) (exactReference 0) (exactReference 1)
    _ = _ := paired

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
