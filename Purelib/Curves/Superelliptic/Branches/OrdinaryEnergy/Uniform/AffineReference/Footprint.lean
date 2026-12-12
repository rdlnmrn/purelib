module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReference
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
import Purelib.Algebra.FiniteSum.Fin

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The actual native affine references on a saved paid footprint -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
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

open Mesh.Coordinates (encode)

variable {coordinates : Coordinates refined} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start stage : Nat} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {models : LeafModels coordinates sources current start}

open Purelib.Integration.Energy

namespace LeafPrimitives

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetRow targetRow_box targetBox targetMove weighted_density_sum_le)
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {paidPolynomial : CoefficientPolynomial} {paidBox : Box}
  {primitive : DensePrimitive paidPolynomial paidBox} {center reading : Canonical} {radius epsilon : Rational}
  {saved : PreparedTriangle primitive center radius epsilon reading}

set_option cleanup.letToHave false in
/-- The actual native affine references on the saved coarse sheet dominate the same signed clipped footprint.

Each bounded column reads the fine pair of original triangles from the
actual retained primitive bank. The fine sheet is the target of the
coarse sheet's real frame move and is shared by both halves.
-/
public theorem footprint_affine_reference_lower (primitives : LeafPrimitives rows models stage)
    (selected : Fin faces.regulars.length)
    {coarseBudget : Budget (faces.regularAt selected).cell (faces.regularAt selected).clearance degree}
    {coarse : Mesh coarseBudget} (coarseCoordinates : Mesh.Coordinates coarse)
    (row : Fin coarseCoordinates.count) (sheet : Fin degree.value) (extra : Nat)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth = coarseBudget.depth + extra)
    (footprint : saved.DescendantFootprint coarse (refined.mesh selected) extra depthRead
      (Fin.cast coarseCoordinates.count_eq row))
    (lower : Rational) (lowerNonnegative : 0 ≤ lower)
    (paid : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index, 0 < footprint.weight index →
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        let point := Box.Gaussian.Corners.lowerLeft (bank.leaf fine leaf).1.val
        lower ≤ normSq ((((primitives.get selected).get leaf).get moved).polynomial.eval point)) :
    let fine := refined.mesh selected
    let bank := coordinates.get selected
    (lower / 256) * sumFin footprint.weight ≤ sumFin (fun index =>
      let leaf := targetRow footprint bank index
      let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
      primitives.nativeAffineReference selected (encode fine bank (leaf, moved, 0)) +
        primitives.nativeAffineReference selected (encode fine bank (leaf, moved, 1))) := by
  let fine := refined.mesh selected
  let bank := coordinates.get selected
  let rowAt (index : Fin footprint.1.val.length) := targetRow footprint bank index
  let sheetAt (index : Fin footprint.1.val.length) :=
    (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
  let density (index : Fin footprint.1.val.length) :=
    let point := Box.Gaussian.Corners.lowerLeft (bank.leaf fine (rowAt index)).1.val
    normSq ((((primitives.get selected).get (rowAt index)).get (sheetAt index)).polynomial.eval point)
  have lowerSum := weighted_density_sum_le footprint lower density lowerNonnegative
    (fun index => Gaussian.Norm.Basic.normSq_nonneg _) paid
  apply lowerSum.trans_eq
  apply sumFin_congr
  intro index
  have areaRead := congrArg Box.Content.boxContent (targetRow_box footprint bank index)
  exact ((congrArg (fun content => content * density index) areaRead).symm).trans
    (primitives.nativeAffineReference_pair selected (rowAt index) (sheetAt index)).symm

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
