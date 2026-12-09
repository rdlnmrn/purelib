module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources
import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedge
import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFanDepth
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedgeClocks
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeCapContacts
import Purelib.Data.Fin.Cyclic.Successor

/-! # Finite-region (ordinary and branch-cap) dyadic wedge bounds for a pair of differentials -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate.DensePrimitive (dyadicTriangleBoundaryWedge)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes (PrimitivePoint triangleWedgeArea)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceContact SourceEdge)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (AttachmentPreparation FixedSlopeSupportRadii rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafPrimitives LeafRefinements)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

set_option cleanup.letToHave false in
/-- All finite-region (ordinary + cap + outer-fan) dyadic face and contact wedge bounds at a paid stage
(zero `BoundaryGrid`/`RootProducts`/`Perimeter`/`Closure`/`SinglePolygon`/`ContactBank` binders). -/
public theorem finiteRegion_sourceWedge
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    (collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    (radiusBound : FixedSlopeSupportRadii frame collars)
    (attached : AttachmentPreparation fineRealized caps)
    {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    {current modelStart : Nat}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      fineCoords sources current modelStart)
    (ordered : sources.depth ≤ prepared.cells.depth + fine.1)
    (internal : fineCoords.InternalContacts)
    {retained : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (exterior : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords retained)
    (banks : caps.CornerBanks)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    {ordTol : Rational} (ordTolPos : 0 < ordTol)
    (ordPaid : LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models ordTol)
    (firstOrd : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) firstRows models ordPaid.stage)
    (lastOrd : LeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) lastRows models ordPaid.stage)
    (capSample capDepth : Nat)
    (t : Rational) (htPos : 0 < t)
    (hOrdContact : ordTol ≤ (ordContactTolerance (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      models firstRows lastRows attached.assembly internal exterior t htPos).val)
    (hOrdTol : ordTol ≤ (prepareOuterFanWedgeSchedule frame collars caps models
      firstRows lastRows banks t htPos).ordTol)
    (hCapRef : capRefDepth frame firstRows lastRows t htPos ≤ capDepth)
    (hFanCap : (prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos).capDepth ≤
      capDepth)
    (hFanEnd : (prepareOuterFanWedgeSchedule frame collars caps models firstRows lastRows banks t htPos).endStage ≤
      capSample)
    (hCapGap : capRowGapStage frame caps banks firstRows lastRows t htPos ≤ capSample) :
    let leftTbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound firstRows capSample capDepth
    let rightTbl := prepareFixedSlopeTablesOnBanks frame caps banks radiusBound lastRows capSample capDepth
    let ordRead (f : Fin attached.assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial attached.assembly f).eval w, (lastOrd.facePolynomial attached.assembly f).eval w⟩
    let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
        (w : Canonical) : PrimitivePoint :=
      let hole := Fin.cast caps.counts.count_eq r
      ⟨(leftTbl.get hole).2.primitive.value.eval w, (rightTbl.get hole).2.primitive.value.eval w⟩
    let ordPt (f : Fin attached.assembly.count) (s : Fin 3) : Canonical :=
      fineRealized.vertices.coordinate (corner (attached.assembly.triangulation.faces f) s)
    let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
        Canonical :=
      let hole := Fin.cast caps.counts.count_eq r
      FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
        (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole) (banks.get hole) face s)
        capSample
    let dOrd := ordFaceDepth (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      models firstRows lastRows attached.assembly t htPos
    let dCap := capFaceAndRowDepth frame firstRows lastRows t htPos
    (∀ d, dOrd ≤ d → ∀ i : Fin attached.assembly.count,
      triangleWedgeArea ⟨firstOrd.cornerValues attached.assembly i 0, lastOrd.cornerValues attached.assembly i 0⟩
        ⟨firstOrd.cornerValues attached.assembly i 1, lastOrd.cornerValues attached.assembly i 1⟩
        ⟨firstOrd.cornerValues attached.assembly i 2, lastOrd.cornerValues attached.assembly i 2⟩ =
        triangleWedgeArea (ordRead i (ordPt i 0)) (ordRead i (ordPt i 1)) (ordRead i (ordPt i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (ordRead i) (ordPt i 0) (ordPt i 1) (ordPt i 2) d) ≤ t) ∧
    (∀ d, dCap ≤ d → ∀ (r : Fin caps.counts.count) (i : Fin (rowTriangles fineRealized caps r).length),
      triangleWedgeArea ⟨leftTbl.primitiveTables.get r i 0, rightTbl.primitiveTables.get r i 0⟩
        ⟨leftTbl.primitiveTables.get r i 1, rightTbl.primitiveTables.get r i 1⟩
        ⟨leftTbl.primitiveTables.get r i 2, rightTbl.primitiveTables.get r i 2⟩ =
        triangleWedgeArea (capRead r i (capPt r i 0)) (capRead r i (capPt r i 1)) (capRead r i (capPt r i 2)) ∧
      normSq (dyadicTriangleBoundaryWedge (capRead r i) (capPt r i 0) (capPt r i 1) (capPt r i 2) d) ≤ t) ∧
    (∀ d (c : SourceContact attached.assembly.triangulation.faces),
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      normSq (dyadicDefectOf ordRead ordPt d c.left + dyadicDefectOf ordRead ordPt d c.right) ≤ t) ∧
    (∀ d, dCap ≤ d → ∀ (c : SourceContact attached.family.attachment.indexed.faces),
      attached.assembly.count ≤ c.left.source.val → attached.assembly.count ≤ c.right.source.val →
      c.left.last = cyclicSuccessor (by decide) c.left.first ∧
        c.right.last = cyclicSuccessor (by decide) c.right.first →
      ∃ (row : Fin caps.counts.count) (e1 e2 : SourceEdge (rowTriangles fineRealized caps row).length),
        c.left = attached.family.embedSource (.inr ⟨row, e1⟩) ∧
        c.right = attached.family.embedSource (.inr ⟨row, e2⟩) ∧
        normSq (dyadicDefectOf (capRead row) (capPt row) d e1 +
          dyadicDefectOf (capRead row) (capPt row) d e2) ≤ t) ∧
    (∃ dFan : Nat, ∀ d, dFan ≤ d →
      ∀ (r : Fin caps.counts.count)
        (i : Fin (collars.2.2.get
          (Fin.cast caps.counts.count_eq r)).geometry.collar.count)
        (k : Fin ((caps.get (Fin.cast caps.counts.count_eq r)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq r
        let cap := caps.get hole
        normSq (dyadicDefectOf ordRead ordPt d ((collars.2.2.get hole).outerFanHostSource cap i k attached.assembly) +
          dyadicDefectOf (capRead r) (capPt r) d ⟨cap.annularIndex i k.castSucc, 0, 1⟩) ≤ t) := by
  intro leftTbl rightTbl ordRead capRead ordPt capPt dOrd dCap
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun d hD i => ordFace_wedge_readback (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      firstOrd lastOrd attached.assembly ordered t htPos d hD i
  · exact fun d hD r i => capFace_wedge_readback frame caps firstRows lastRows t htPos
      leftTbl rightTbl rfl hCapRef d hD r i
  · intro d c hCyc
    exact (congrArg (fun x => normSq x ≤ t)
      (congrArg₂ (· + ·) (dyadicDefectOf_eq ordRead ordPt d c.left)
        (dyadicDefectOf_eq ordRead ordPt d c.right))).mpr
      (ordContact_defect_le (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
        models firstRows lastRows attached.assembly ordered internal exterior t htPos ordTolPos hOrdContact
        ordPaid firstOrd lastOrd c hCyc d)
  · exact fun d hD c hOL hOR hCyc => capContacts_witness frame caps firstRows lastRows attached
      leftTbl rightTbl t htPos hCapRef hCapGap d hD c hOL hOR hCyc
  · exact outerFan_bound_of_depth frame caps attached.assembly models firstRows lastRows firstOrd lastOrd
      leftTbl rightTbl
      (fun h => congrArg (·.value)
        (prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound firstRows capSample capDepth h))
      (fun h => congrArg (·.value)
        (prepareFixedSlopeRowsOnBanks_primitive frame caps banks radiusBound lastRows capSample capDepth h))
      t (outerFanWedge_exists_depth frame collars caps models firstRows lastRows radiusBound attached ordered
        banks t htPos ordPaid ordTolPos firstOrd lastOrd capSample capDepth leftTbl.2 hOrdTol hFanCap hFanEnd)

end Purelib.Curves.Superelliptic.Periods.HigherDegree
