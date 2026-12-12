module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.Family
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Uniform.AffineReference.Ordinary
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Ordinary source energy paid by the saved affine footprint -/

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
open PrimitiveSewing (PrimitiveValues)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Mesh.Coordinates (encode)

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

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.PreparedTriangle.DescendantFootprint
  (targetRow targetMove)
open Purelib.Roots.Power.Frame.Preparation.Region (Budget)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)

variable {paidPolynomial : CoefficientPolynomial} {paidBox : Box}
  {primitive : DensePrimitive paidPolynomial paidBox} {center reading : Canonical} {radius epsilon : Rational}
  {saved : PreparedTriangle primitive center radius epsilon reading} {floor : Nat}

set_option cleanup.letToHave false in
/-- A source loss family below the half floor preserves that half on the exact prepared assembly.

Every native term uses the supplied original fine primitive bank. The
actual original source requests pay their losses before meshing, and
the retained corner table supplies all assembled signed contributions.
-/
public theorem affine_footprint_energy_lower_of_loss_bound {requested : Rational}
    (paid : InverseSources.EnergyPayments rows sources requested floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (lossBound : sumFin (fun _ : Fin faces.regulars.length => requested) ≤ saved.affineFootprintFloor / 2)
    (referencePaid : saved.affineFootprintFloor ≤ primitives.ordinaryAffineReference assembly keep) :
    saved.affineFootprintFloor / 2 ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  let loss := sumFin (fun _ : Fin faces.regulars.length => requested)
  let base := saved.affineFootprintFloor
  have two : (base / 2) + (base / 2) = base :=
    (show (base / 2) + (base / 2) = (base / 2) * 2 by ring1).trans
      (Rat.Fraction.Field.div_mul_cancel_of_ne _ _ (by decide))
  have recovered : base / 2 = base - base / 2 :=
    (show base / 2 = (base / 2 + base / 2) - base / 2 by ring1).trans
      (congrArg (fun total => total - base / 2) two)
  have raw := OrdinaryEnergyPayments.source_affine_energy_lower paid primitives assembly ordered ready keep table reads
    (fun cell leaf sheet => prepareLeafModels_source_bounds degree cells chosenDepth refined coordinates sources ordered
      current start cell leaf sheet)
  exact (recovered.trans_le (Arithmetic.sub_le_sub_left_direct lossBound base)).trans
    ((Arithmetic.sub_le_sub_right_direct referencePaid loss).trans raw)

set_option cleanup.letToHave false in
/-- Source-paid ordinary energy keeps at least half the affine floor on the exact prepared assembly.

Every native term uses the supplied original fine primitive bank. The
actual original source requests pay their losses before meshing, and
the retained corner table supplies all assembled signed contributions.
-/
public theorem affine_footprint_energy_lower
    (paid : InverseSources.EnergyPayments rows sources (saved.affineLossRequest faces.regulars.length) floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (readingPositive : 0 < normSq reading)
    (referencePaid : saved.affineFootprintFloor ≤ primitives.ordinaryAffineReference assembly keep) :
    saved.affineFootprintFloor / 2 ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) :=
  affine_footprint_energy_lower_of_loss_bound paid assembly ordered ready primitives keep table reads
    (saved.affineLossRequests_le radiusPositive epsilonPositive readingPositive faces.regulars.length) referencePaid

set_option cleanup.letToHave false in
/-- The actual retained ordinary mask keeps half of the affine floor when the saved loss fits its half share.

The original signed clipping mass and both retained halves yield the
reference floor. The selected source requests pay the ordinary losses.
-/
public theorem footprint_ordinary_energy_lower_of_loss_bound {requested : Rational}
    (paidLoss : InverseSources.EnergyPayments rows sources requested floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paidLoss.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (lossBound : sumFin (fun _ : Fin faces.regulars.length => requested) ≤ saved.affineFootprintFloor / 2)
    (selected : Fin faces.regulars.length)
    {coarseBudget : Budget (faces.regularAt selected).cell (faces.regularAt selected).clearance degree}
    {coarse : Mesh coarseBudget} (coarseCoordinates : Mesh.Coordinates coarse)
    (row : Fin coarseCoordinates.count) (sheet : Fin degree.value) (extra : Nat)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth = coarseBudget.depth + extra)
    (footprint : saved.DescendantFootprint coarse (refined.mesh selected) extra depthRead
      (Fin.cast coarseCoordinates.count_eq row))
    (mass : sumFin footprint.weight = saved.step ^ 2 / 2)
    (paid : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index, 0 < footprint.weight index →
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        let point := Box.Gaussian.Corners.lowerLeft (bank.leaf fine leaf).1.val
        normSq reading / 4 ≤ normSq ((((primitives.get selected).get leaf).get moved).polynomial.eval point))
    (retained : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index : Fin footprint.1.val.length, ∀ half : Fin 2,
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        keep (assembly.encode selected (encode fine bank (leaf, moved, half))) = true) :
    saved.affineFootprintFloor / 2 ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  have affinePaid := primitives.footprint_ordinary_affine_lower assembly keep selected coarseCoordinates row sheet
    extra depthRead footprint mass paid retained
  exact affine_footprint_energy_lower_of_loss_bound (saved := saved) paidLoss assembly ordered ready primitives
    keep table reads lossBound affinePaid

set_option cleanup.letToHave false in
/-- The actual retained ordinary mask keeps half of the saved affine footprint floor.

The original signed clipping mass and both retained halves yield the
reference floor. The selected source requests pay the ordinary losses.
-/
public theorem footprint_ordinary_energy_lower
    (paidLoss : InverseSources.EnergyPayments rows sources (saved.affineLossRequest faces.regulars.length) floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paidLoss.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (readingPositive : 0 < normSq reading)
    (selected : Fin faces.regulars.length)
    {coarseBudget : Budget (faces.regularAt selected).cell (faces.regularAt selected).clearance degree}
    {coarse : Mesh coarseBudget} (coarseCoordinates : Mesh.Coordinates coarse)
    (row : Fin coarseCoordinates.count) (sheet : Fin degree.value) (extra : Nat)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth = coarseBudget.depth + extra)
    (footprint : saved.DescendantFootprint coarse (refined.mesh selected) extra depthRead
      (Fin.cast coarseCoordinates.count_eq row))
    (mass : sumFin footprint.weight = saved.step ^ 2 / 2)
    (paid : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index, 0 < footprint.weight index →
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        let point := Box.Gaussian.Corners.lowerLeft (bank.leaf fine leaf).1.val
        normSq reading / 4 ≤ normSq ((((primitives.get selected).get leaf).get moved).polynomial.eval point))
    (retained : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index : Fin footprint.1.val.length, ∀ half : Fin 2,
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        keep (assembly.encode selected (encode fine bank (leaf, moved, half))) = true) :
    saved.affineFootprintFloor / 2 ≤ sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) :=
  footprint_ordinary_energy_lower_of_loss_bound paidLoss assembly ordered ready primitives keep table reads
    (saved.affineLossRequests_le radiusPositive epsilonPositive readingPositive faces.regulars.length) selected
    coarseCoordinates row sheet extra depthRead footprint mass paid retained

set_option cleanup.letToHave false in
/-- The actual retained ordinary mask has positive signed energy from the paid original footprint.

Both halves of every paid fine row remain in the same assembly. The
ordinary requests spend half the original affine floor across all
original regular sources.
-/
public theorem footprint_ordinary_energy_positive
    (paidLoss : InverseSources.EnergyPayments rows sources (saved.affineLossRequest faces.regulars.length) floor)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth) (ready : paidLoss.depth ≤ chosenDepth)
    (primitives : LeafPrimitives rows
      (prepareLeafModels degree cells chosenDepth refined coordinates sources ordered current start) stage)
    (keep : Fin assembly.count → Bool) (table : Fin assembly.count → PrimitiveValues 3)
    (reads : ∀ index, table index = primitives.cornerValues assembly index)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon) (readingPositive : 0 < normSq reading)
    (selected : Fin faces.regulars.length)
    {coarseBudget : Budget (faces.regularAt selected).cell (faces.regularAt selected).clearance degree}
    {coarse : Mesh coarseBudget} (coarseCoordinates : Mesh.Coordinates coarse)
    (row : Fin coarseCoordinates.count) (sheet : Fin degree.value) (extra : Nat)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth = coarseBudget.depth + extra)
    (footprint : saved.DescendantFootprint coarse (refined.mesh selected) extra depthRead
      (Fin.cast coarseCoordinates.count_eq row))
    (mass : sumFin footprint.weight = saved.step ^ 2 / 2)
    (paid : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index, 0 < footprint.weight index →
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        let point := Box.Gaussian.Corners.lowerLeft (bank.leaf fine leaf).1.val
        normSq reading / 4 ≤ normSq ((((primitives.get selected).get leaf).get moved).polynomial.eval point))
    (retained : let fine := refined.mesh selected
      let bank := coordinates.get selected
      ∀ index : Fin footprint.1.val.length, ∀ half : Fin 2,
        let leaf := targetRow footprint bank index
        let moved := (targetMove coarseCoordinates bank row footprint index).targetIndex sheet
        keep (assembly.encode selected (encode fine bank (leaf, moved, half))) = true) :
    0 < sumFin (fun index => if keep index then
      let values := table index
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (values 0))
        (Polygon.energyPrimitivePoint (values 1)) (Polygon.energyPrimitivePoint (values 2)) else 0) := by
  have lower := footprint_ordinary_energy_lower paidLoss assembly ordered ready primitives keep table reads
    radiusPositive epsilonPositive readingPositive selected coarseCoordinates row sheet extra depthRead footprint
    mass paid retained
  exact (Field.div_pos_direct (saved.affineFootprintFloor_positive radiusPositive epsilonPositive readingPositive)
    (by decide)).trans_le lower

end LeafPrimitives
end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
