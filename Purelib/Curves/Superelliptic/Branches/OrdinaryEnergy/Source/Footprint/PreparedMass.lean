module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.Sheets
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.OrdinaryLoss
import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.Footprint
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The original protected triangle mass in the full ordinary assembly -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Curve.RowPolynomials (FaceEvaluation)
open Curve.RowPolynomials.FaceEvaluation
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint (targetRow
  targetMove)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Mesh.Coordinates (firstRow)
open Purelib.Integration.Energy
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Topology.Surface.Sewing
open PrimitiveSewing (PrimitiveValues)

variable {coarseDepth chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {coarse : PuncturedFaces.CellMeshes.Refinement cells coarseDepth}
  {fine : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)

variable {exteriors : Exteriors fine} {sewing : exteriors.Sewing} {vertices : VertexBank fine}
  {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
  {coarseCoordinates : Coordinates coarse} {fineCoordinates : Coordinates fine}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {current start stage extra : Nat}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {floor : Nat}

variable {selected : Fin faces.regulars.length} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero
    ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor |>.withDepthFloor coarseDepth)
    (coarse.mesh selected) (coarseCoordinates.get selected)}
  {sourcePolynomial : CoefficientPolynomial} {sampledStage : Nat}
  {sampled : Sampling prepared sourcePolynomial sampledStage}
  {value : Value prepared sourcePolynomial sampled} {cap : Rational}
  {polynomial : CoefficientPolynomial} {whole localBox : Box} {primitive : DensePrimitive polynomial whole}
  {reading : Canonical} {radius epsilon : Rational}

set_option cleanup.letToHave false in
/-- The original protected child's signed mass pays the full ordinary footprint floor.

The original neighborhood locates the protected child in its saved
native leaf. The retained fine density gives both original face halves.
-/
public theorem LeafPrimitives.prepared_footprint_energy_lower
    (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    (saved : LeafTriangle primitive localBox prepared.point radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (readingPositive : 0 < normSq reading)
    (boxRead : localBox = Box.Square.Centered.Affine.centeredSquare prepared.point radius radiusPositive.le)
    (within : localBox.Refines neighborhood.box)
    (ordered : sources.depth ≤ chosenDepth)
    (paid : InverseSources.EnergyPayments rows sources (saved.2.affineLossRequest faces.regulars.length) floor)
    (ready : paid.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth fine fineCoordinates sources ordered current start) stage)
    (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra) :
    let coarseBank := coarseCoordinates.get selected
    let oldRow := firstRow (coarse.mesh selected) coarseBank
    let fineBank := fineCoordinates.get selected
    ∀ (footprint : saved.2.DescendantFootprint (coarse.mesh selected) (fine.mesh selected) extra depthRead
        (Fin.cast coarseBank.count_eq oldRow))
      (_density : ∀ index, 0 < footprint.weight index →
        let child := targetRow footprint fineBank index
        let moved := (targetMove coarseBank fineBank oldRow footprint index).targetIndex sampled.physicalSheet
        let point := Box.Gaussian.Corners.lowerLeft (fineBank.leaf (fine.mesh selected) child).1.val
        normSq reading / 4 ≤ normSq ((((primitives.get selected).get child).get moved).polynomial.eval point)),
      saved.2.affineFootprintFloor / 2 ≤ sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))) := by
  intro coarseBank oldRow fineBank footprint density
  have mass := LeafTriangle.descendant_footprint_area neighborhood saved (fine.mesh selected) extra depthRead
    radiusPositive epsilonPositive boxRead within footprint
  exact LeafPrimitives.footprint_ordinary_energy_lower (saved := saved.2) paid assembly ordered ready primitives
    (fun _ => true) table reads radiusPositive epsilonPositive readingPositive selected coarseBank oldRow
    sampled.physicalSheet extra depthRead footprint mass.1 density (fun _ _ => rfl)

set_option cleanup.letToHave false in
/-- The full ordinary energy of a paid positive footprint uses the actual signed mass of the protected child.

The original neighborhood locates that exact child in its native coarse
leaf. The fine density uses both retained halves on the original physical
sheet, and the original assembly keeps all of its ordinary faces.
-/
public theorem LeafPrimitives.prepared_footprint_energy_positive
    (neighborhood : Neighborhood prepared sourcePolynomial sampled value cap)
    (saved : LeafTriangle primitive localBox prepared.point radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (readingPositive : 0 < normSq reading)
    (boxRead : localBox = Box.Square.Centered.Affine.centeredSquare prepared.point radius radiusPositive.le)
    (within : localBox.Refines neighborhood.box)
    (ordered : sources.depth ≤ chosenDepth)
    (paid : InverseSources.EnergyPayments rows sources (saved.2.affineLossRequest faces.regulars.length) floor)
    (ready : paid.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth fine fineCoordinates sources ordered current start) stage)
    (assembly : Incidence meshes) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth =
      ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
        |>.withDepthFloor coarseDepth).depth + extra) :
    let coarseBank := coarseCoordinates.get selected
    let oldRow := firstRow (coarse.mesh selected) coarseBank
    let fineBank := fineCoordinates.get selected
    ∀ (footprint : saved.2.DescendantFootprint (coarse.mesh selected) (fine.mesh selected) extra depthRead
        (Fin.cast coarseBank.count_eq oldRow))
      (_density : ∀ index, 0 < footprint.weight index →
        let child := targetRow footprint fineBank index
        let moved := (targetMove coarseBank fineBank oldRow footprint index).targetIndex sampled.physicalSheet
        let point := Box.Gaussian.Corners.lowerLeft (fineBank.leaf (fine.mesh selected) child).1.val
        normSq reading / 4 ≤ normSq ((((primitives.get selected).get child).get moved).polynomial.eval point)),
      0 < sumFin (fun index =>
        let values := table index
        AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
          (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2))) := by
  intro coarseBank oldRow fineBank footprint density
  have lower := LeafPrimitives.prepared_footprint_energy_lower neighborhood saved radiusPositive epsilonPositive
    readingPositive boxRead within ordered paid ready primitives assembly table reads depthRead footprint density
  exact (Field.div_pos_direct (saved.2.affineFootprintFloor_positive radiusPositive epsilonPositive readingPositive)
    (by decide)).trans_le lower

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
