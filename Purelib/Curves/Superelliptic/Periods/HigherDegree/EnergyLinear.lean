module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClosedLinearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts

/-! # Infinity-disk corner-increment linearity helper on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

set_option cleanup.letToHave false in
/-- Linearity of infinity-disk corner increments on the closed cut. -/
public theorem freeCut_diskLinear {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (diskObs diskModel : Nat → Nat)
    (s : Nat) (c : GaussianVector curve.differentialDimension)
    (r : Fin perimeter.decomposition.components.length) (f : Fin (closed.1.get r).1.length) (a b : Fin 3) :
    let sameMesh := congrArg meshOwnerAt sameOrdinary
    let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
    let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
      perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) rfl
    let rimAt {coeffs : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coeffs)
        (row : Fin perimeter.decomposition.components.length)
        (pos : Fin (perimeter.componentWordAt row).length) :
        CappedRimParameters (prepareReciprocals charts rows 3) perimeter row pos (chartAt row) :=
      let orig := refRim row pos
      ⟨orig.1, orig.2.1, transportChildRim refRows rows orig.2.2⟩
    let diskBankAt {coeffs : GaussianVector curve.differentialDimension}
        (rows : curve.RowPolynomials coeffs) (st : Nat) :=
      (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts rows 3)
        perimeter closed chartAt (rimAt rows) (diskObs st) (diskModel st)).val
    ((diskBankAt (curve.prepareRowPolynomials c) s).get r).2.2.2.val f b -
      ((diskBankAt (curve.prepareRowPolynomials c) s).get r).2.2.2.val f a =
      sumFin fun j => c j *
        (((diskBankAt (basisRows curve j) s).get r).2.2.2.val f b -
          ((diskBankAt (basisRows curve j) s).get r).2.2.2.val f a) := by
  intro sameMesh chartAt refRim rimAt diskBankAt
  exact diskBank_increment_linear charts (curve.prepareRowPolynomials c)
    (fun row => closed.1.get row) chartAt
    (fun row p => (rimAt (curve.prepareRowPolynomials c) row p).2.2.2.1)
    (fun j row p => (rimAt (basisRows curve j) row p).2.2.2.1)
    (fun j row p => transportChildRim_first_val_eq refRows (basisRows curve j)
      (curve.prepareRowPolynomials c) (refRim row p).2.2)
    (diskBankAt (curve.prepareRowPolynomials c) s)
    (fun j => diskBankAt (basisRows curve j) s)
    r f a b

end Purelib.Curves.Superelliptic.Periods.HigherDegree
