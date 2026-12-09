module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Curves.Superelliptic.Branches.Collars.Refinement
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Periods.HigherDegree.CornerLinearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources

/-! # Ordinary and branch-cap corner-increment linearity helpers on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps ModelScalars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)

set_option cleanup.letToHave false in
/-- Linearity of ordinary corner increments on the closed cut. -/
public theorem freeCut_ordLinear {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {scalars : ModelScalars prepared}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement} (fineOrdered : scalars.2.2.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords scalars.2.2 0 0)
    (attached : FrameAttachment fineRealized caps)
    (ordTol : Nat → Rational)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    (s : Nat) (c : GaussianVector curve.differentialDimension)
    (f : Fin attached.1.val.assembly.count) (a b : Fin 3) :
    (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (curve.prepareRowPolynomials c) models (ordPaid s).stage).cornerValues attached.1.val.assembly f b -
      (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        (curve.prepareRowPolynomials c) models (ordPaid s).stage).cornerValues attached.1.val.assembly f a =
      sumFin fun j => c j *
        ((prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid s).stage).cornerValues attached.1.val.assembly f b -
         (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
          (basisRows curve j) models (ordPaid s).stage).cornerValues attached.1.val.assembly f a) :=
  ordinaryCorner_increment_linear
    (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (curve.prepareRowPolynomials c) models (ordPaid s).stage)
    (fun j => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve j) models (ordPaid s).stage)
    attached.1.val.assembly fineOrdered f a b

/-- `prepareFixedSlopeTablesOnBanks` retains the supplied `banks` in its first component. -/
private theorem prepareFixedSlopeTablesOnBanks_fst {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized) (banks : caps.CornerBanks)
    {coeffs : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coeffs) (sampleStage depth : Nat) :
    (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound rows sampleStage depth).1 = banks := by
  unfold prepareFixedSlopeTablesOnBanks
  rfl

set_option cleanup.letToHave false in
/-- Linearity of branch-cap corner increments on the closed cut. -/
public theorem freeCut_capLinear {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized) (banks : caps.CornerBanks)
    (capSample capDepth : Nat → Nat)
    (s : Nat) (c : GaussianVector curve.differentialDimension)
    (r : Fin caps.counts.count) (f : Fin (rowTriangles fineRealized caps r).length) (a b : Fin 3) :
    (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (curve.prepareRowPolynomials c)
      (capSample s) (capDepth s)).primitiveTables.get r f b -
      (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (curve.prepareRowPolynomials c)
        (capSample s) (capDepth s)).primitiveTables.get r f a =
      sumFin fun j => c j *
        ((prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (basisRows curve j)
          (capSample s) (capDepth s)).primitiveTables.get r f b -
         (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (basisRows curve j)
          (capSample s) (capDepth s)).primitiveTables.get r f a) :=
  capCorner_increment_linear
    (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (curve.prepareRowPolynomials c)
      (capSample s) (capDepth s))
    (fun j => prepareFixedSlopeTablesOnBanks frame caps banks radiusBound (basisRows curve j)
      (capSample s) (capDepth s))
    (fun j => (prepareFixedSlopeTablesOnBanks_fst frame radiusBound caps banks (basisRows curve j)
      (capSample s) (capDepth s)).trans
      (prepareFixedSlopeTablesOnBanks_fst frame radiusBound caps banks (curve.prepareRowPolynomials c)
        (capSample s) (capDepth s)).symm)
    r f a b

end Purelib.Curves.Superelliptic.Periods.HigherDegree
