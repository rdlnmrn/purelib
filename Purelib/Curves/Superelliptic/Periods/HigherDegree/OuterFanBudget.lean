module

import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.OuterWall.Primitive.Budget.Fan
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
import Purelib.Data.Gaussian.Norm.Basic

/-! # Transferring measured outer-fan increment bounds to `OuterFanBudget` -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed (FixedSlopeFrame)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
  (Caps)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {frame : FixedSlopeFrame original}
  {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

set_option cleanup.letToHave false in
/-- Transfer a single-cap measured increment bound to `OuterFanBudget` on the attached cap table. -/
public theorem outerFanBudget_of_host_increment
    (attached : AttachmentPreparation fineRealized caps)
    {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (capDepth sampleStage : Nat)
    (tables : FixedSlopeTables frame caps rows sampleStage capDepth)
    (ordinaryValues : Fin attached.assembly.count → PrimitiveValues 3)
    (capFamily : Fin caps.counts.count)
    (index : Fin (saved.2.2.get (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
    (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1))
    (hostVal : Canonical) (allowance : Rational) :
    let hole := Fin.cast caps.counts.count_eq capFamily
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let G := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    let support := (frame.get branch).support
    let capPrim := (support.prepareCornerPrimitive rows capDepth).1
    let face := cap.annularIndex index fan.castSucc
    let host := @Exteriors.HoleBoundary.CollarPreparation.outerFanHostSource
      sheets DegreeShape curve neighborhoods higher original frame.domains prepared.faces prepared.frames prepared.edges
      prepared.cells prepared.refined realized.sewn.1 saved.1 hole realized.sewn.2 realized.vertices
      realized.identified (saved.2.1.get hole) fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2
      fineRealized.vertices start requested (squareAt hole) fineRealized.identified caps.counts.count caps.counts.sizes
      caps.counts.total caps.counts.total_eq (Fin.cast caps.counts.count_eq.symm hole) (saved.2.2.get hole)
      (caps.counts.size_eq hole).symm cap index fan fineRealized.meshes attached.assembly
    let capInc :=
      capPrim.value.eval (FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap (tables.1.get hole) face 1) sampleStage) -
      capPrim.value.eval (FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap (tables.1.get hole) face 0) sampleStage)
    (tables.get hole).2.primitive = capPrim →
    host.increment ordinaryValues = hostVal →
    normSq (hostVal + capInc) ≤ allowance →
    OuterFanBudget attached ordinaryValues (fun row face => tables.primitiveTables.get row face)
      capFamily index fan allowance := by
  intro hole branch G cap support capPrim face host capInc primEq hostEq bound
  have mismatchEq := tables.outerFanMismatch_eq attached ordinaryValues capFamily index fan
  have primValEq : (tables.get hole).2.primitive.value = capPrim.value := congrArg DensePrimitive.value primEq
  have p1 := (tables.get hole).1.val.property face 1
  have p0 := (tables.get hole).1.val.property face 0
  have e1 : (tables.get hole).2.primitive.value.eval ((tables.get hole).1.val.val face 1) =
      capPrim.value.eval (FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap (tables.1.get hole) face 1) sampleStage) :=
    (congrArg (fun p : CoefficientPolynomial => p.eval ((tables.get hole).1.val.val face 1)) primValEq).trans
      (congrArg (fun z : Canonical => capPrim.value.eval z) p1)
  have e0 : (tables.get hole).2.primitive.value.eval ((tables.get hole).1.val.val face 0) =
      capPrim.value.eval (FaceQuery.chartParameter G cap
        (FaceQuery.CornerBank.queries G cap (tables.1.get hole) face 0) sampleStage) :=
    (congrArg (fun p : CoefficientPolynomial => p.eval ((tables.get hole).1.val.val face 0)) primValEq).trans
      (congrArg (fun z : Canonical => capPrim.value.eval z) p0)
  have nativeEq : (tables.get hole).2.values.get face 1 - (tables.get hole).2.values.get face 0 = capInc :=
    ((tables.get hole).2.increment_eq face 0 1).trans (congrArg₂ (· - ·) e1 e0)
  exact mismatchEq.trans_le ((congrArg normSq (congrArg₂ (· + ·) hostEq nativeEq)).trans_le bound)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
