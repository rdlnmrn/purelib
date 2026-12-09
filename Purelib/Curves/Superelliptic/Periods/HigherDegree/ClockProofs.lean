module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.UniformOrdinary
public import Purelib.Topology.Surface.BoundaryCaps.AttachmentFamily.Primitive.Energy

/-! # Small zero-unfolding transport lemmas for the higher-degree period assembly -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment.FamilyPreparation (cornerEnergy)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (ModelScalars)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors VertexBank)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements prepareLeafModels)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

/-- Explicit `< → ≤` on rationals without dot-notation `whnf`. -/
public theorem rat_le_of_lt {a b : Rational} (h : a < b) : a ≤ b := h.le

/-- Explicit transitivity of `≤` on rationals without dot-notation `whnf`. -/
public theorem rat_le_trans {a b c : Rational} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := h1.trans h2

/-- Transport `a ≤ b` across `b = c` without dependent `Eq.rec` motive synthesis. -/
public theorem rat_le_of_le_of_eq {a b c : Rational} (h1 : a ≤ b) (h2 : b = c) : a ≤ c := h2 ▸ h1

/-- `transportChartParameter` preserves the underlying `GeometricApproximation` identically. -/
public theorem transportChartParameter_val {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {c1 c2 : GaussianVector curve.differentialDimension}
    (r1 : curve.RowPolynomials c1) (r2 : curve.RowPolynomials c2) (start : Nat)
    {chart : Fin products.components.components.length}
    (p : ChartParameter (prepareReciprocals charts r1 start) chart) :
    (transportChartParameter r1 r2 start p).val = p.val := by
  unfold transportChartParameter
  rfl

/-- `cornerEnergy` agrees definitionally with `AffineTriangle.primitiveTriangleEnergy` on any table. -/
public theorem primitiveEnergy_sum_eq_cornerEnergy {n : Nat}
    (t : Fin n → Topology.Surface.Sewing.PrimitiveSewing.PrimitiveValues 3) :
    Algebra.FiniteSum.Fin.sumFin (fun index =>
      let values := t index
      Integration.Energy.AffineTriangle.primitiveTriangleEnergy
        (Integration.Energy.Polygon.energyPrimitivePoint (values 0))
        (Integration.Energy.Polygon.energyPrimitivePoint (values 1))
        (Integration.Energy.Polygon.energyPrimitivePoint (values 2))) =
      Algebra.FiniteSum.Fin.sumFin (fun index => cornerEnergy (t index)) := by
  unfold cornerEnergy
  rfl

/-- `DiskRimPreparation.signedEnergy` agrees with summing `cornerEnergy` over the saved disk table. -/
public theorem diskRim_signedEnergy_eq {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {c : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials c} {start : Nat}
    {retained : ReciprocalPreparation charts rows start}
    {chart : Fin products.components.components.length}
    {original count : Nat} {comp : Fin count}
    {word : List (Topology.Polygon.Stokes.OrientedEdge original)}
    {disk : Topology.Surface.Boundary.BoundaryCaps.Disk comp word}
    {rim : Fin word.length → ChartParameter retained chart}
    {obsStage modelStage : Nat}
    (d : retained.DiskRimPreparation chart disk rim obsStage modelStage) :
    d.signedEnergy = Algebra.FiniteSum.Fin.sumFin fun face => cornerEnergy (d.2.2.2.val face) := by
  unfold DiskRimPreparation.signedEnergy
  exact primitiveEnergy_sum_eq_cornerEnergy d.2.2.2.val

/-- Pure equality transport over free `LeafModels` variables without unfolding `prepareLeafModels`. -/
private theorem transport_ordinary_floor {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {scalars : ModelScalars prepared}
    {chosenDepth : Nat} {fine : Refinement prepared.cells chosenDepth}
    {fineCoords : Coordinates fine}
    {exteriors : Exteriors fine} {sewing : exteriors.Sewing}
    {vertices : VertexBank fine} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {c : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials c}
    {ordTol floor : Rational} {assembly : Exteriors.Sewing.Vertices.Meshes.Incidence meshes}
    {m1 m2 : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0}
    (hEq : m1 = m2)
    (hBase : ∀ (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) m2 ordTol)
      (ordPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows m2 ordPaid.stage),
      floor ≤ Algebra.FiniteSum.Fin.sumFin fun face => cornerEnergy (ordPrim.cornerValues assembly face))
    (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) m1 ordTol)
    (ordPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows m1 ordPaid.stage) :
    floor ≤ Algebra.FiniteSum.Fin.sumFin fun face => cornerEnergy (ordPrim.cornerValues assembly face) := by
  cases hEq
  exact hBase ordPaid ordPrim

/-- Transport `UniformOrdinaryFloor.ordinary_energy_lower` across `models = prepareLeafModels ...`. -/
public theorem ordinary_energy_lower_of_eq {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {scalars : ModelScalars prepared}
    (uniformOrdinary : UniformOrdinaryFloor prepared scalars)
    {chosenDepth : Nat} (depthReady : uniformOrdinary.minimumDepth ≤ chosenDepth)
    (fine : Refinement prepared.cells chosenDepth)
    (fineCoords : Coordinates fine)
    {exteriors : Exteriors fine} {sewing : exteriors.Sewing}
    {vertices : VertexBank fine} {identified : sewing.Vertices vertices} {meshes : identified.Meshes}
    {models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0}
    (hModels : models = prepareLeafModels ⟨sheets, neighborhoods.sheetsPositive⟩ prepared.cells
      chosenDepth fine fineCoords scalars.2.2 (uniformOrdinary.sources_le_minimum.trans depthReady) 0 0)
    {c : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials c)
    (nz : NonzeroGaussianVector c)
    (normGe : 1 ≤ LinearAlgebra.Gaussian.Norm.vector c)
    (unit : ∀ j, normSq (c j) ≤ 2)
    {ordTol : Rational} (hOrdLe : ordTol ≤ uniformOrdinary.tolerance)
    (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (ordPrim : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) rows models ordPaid.stage)
    (assembly : Exteriors.Sewing.Vertices.Meshes.Incidence meshes) :
    uniformOrdinary.ordinaryFloor ≤ Algebra.FiniteSum.Fin.sumFin fun face =>
      cornerEnergy (ordPrim.cornerValues assembly face) :=
  transport_ordinary_floor hModels
    (fun paid prim => rat_le_of_le_of_eq
      (uniformOrdinary.ordinary_energy_lower depthReady fine fineCoords rows nz normGe unit hOrdLe
        paid prim assembly (prim.cornerValues assembly) (fun _ => rfl))
      (primitiveEnergy_sum_eq_cornerEnergy (prim.cornerValues assembly)))
    ordPaid ordPrim

end Purelib.Curves.Superelliptic.Periods.HigherDegree
