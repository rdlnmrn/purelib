module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFanContacts
public import Purelib.Curves.Superelliptic.Branches.OuterWall.FanChild.HostSource
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.OuterFanWedge
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SourceWedgeFaces
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces

/-! # Existential depth bridge for native-source outer-fan dyadic wedge bounds -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization
open Purelib.RootIsolation
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces (corner)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)

set_option cleanup.letToHave false in
/-- Convert an existential `PreparedCapOuterFanDefect` depth into the native-source `dyadicDefectOf` bound
needed by `finiteRegion_sourceWedge` (zero `Perimeter`/`Closure`/`Disk`/`SinglePolygon` binders). -/
public theorem outerFan_bound_of_depth
    {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {preparedMeshes : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : preparedMeshes.VertexPreparation}
    {collarStart : Nat} {collarRequest : Rational}
    {squareAt : Fin preparedMeshes.faces.holes.length → Box}
    {collars : Collars (domains := frame.domains) realized collarStart collarRequest squareAt}
    {fine : collars.Refinement}
    {fineRealized : preparedMeshes.VertexPreparation ⟨preparedMeshes.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    (assembly : BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
      fineRealized.meshes)
    {ordinaryCoordinates : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources preparedMeshes.cells ordinaryPolynomial constants ceiling}
    {current modelStart ordStage : Nat}
    (models : LeafModels (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      ordinaryCoordinates sources current modelStart)
    {firstCoeffs lastCoeffs : GaussianVector curve.differentialDimension}
    (firstRows : curve.RowPolynomials firstCoeffs) (lastRows : curve.RowPolynomials lastCoeffs)
    (firstOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) firstRows models ordStage)
    (lastOrd : LeafPrimitives (curve := curve) (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (refined := fine.2.val) (coordinates := ordinaryCoordinates) (sources := sources) lastRows models ordStage)
    {capSample capDepth : Nat}
    (leftTbl : FixedSlopeTables frame caps firstRows capSample capDepth)
    (rightTbl : FixedSlopeTables frame caps lastRows capSample capDepth)
    (hPrimL : ∀ hole : Fin preparedMeshes.faces.holes.length,
      (leftTbl.get hole).2.primitive.value =
        ((frame.get (preparedMeshes.faces.holes[hole.val]'hole.isLt).index).support.prepareCornerPrimitive
          firstRows capDepth).1.value)
    (hPrimR : ∀ hole : Fin preparedMeshes.faces.holes.length,
      (rightTbl.get hole).2.primitive.value =
        ((frame.get (preparedMeshes.faces.holes[hole.val]'hole.isLt).index).support.prepareCornerPrimitive
          lastRows capDepth).1.value)
    (t : Rational)
    (hFanDepth : ∃ d0 : Nat, ∀ d, d0 ≤ d →
      ∀ (capFamily : Fin caps.counts.count)
        (index : Fin (collars.2.2.get
          (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq capFamily
        let branch := (preparedMeshes.faces.holes[hole.val]'hole.isLt).index
        @PreparedCapOuterFanDefect sheets curve neighborhoods higher original frame.domains preparedMeshes.faces
          preparedMeshes.frames preparedMeshes.edges preparedMeshes.cells preparedMeshes.refined realized.sewn.1
          collars.1 hole realized.sewn.2 realized.vertices realized.identified (collars.2.1.get hole)
          (collars.2.2.get hole).continuations (collars.2.2.get hole).lift (collars.2.2.get hole).packet.1
          fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices
          (collars.2.2.get hole).packet.2 collarStart collarRequest (squareAt hole) (collars.2.2.get hole).overlaps
          fineRealized.identified caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
          (Fin.cast caps.counts.count_eq.symm hole) (collars.2.2.get hole).geometry
          (caps.counts.size_eq hole).symm (caps.get hole) ordinaryCoordinates ordinaryPolynomial constants ceiling
          sources current modelStart models firstCoeffs lastCoeffs firstRows lastRows (leftTbl.1.get hole) index fan
          (frame.get branch).1.val (frame.get branch).support ordStage firstOrd lastOrd capDepth capSample d t) :
    let ordRead (f : Fin assembly.count) (w : Canonical) : PrimitivePoint :=
      ⟨(firstOrd.facePolynomial assembly f).eval w, (lastOrd.facePolynomial assembly f).eval w⟩
    let capRead (r : Fin caps.counts.count) (_ : Fin (rowTriangles fineRealized caps r).length)
        (w : Canonical) : PrimitivePoint :=
      let hole := Fin.cast caps.counts.count_eq r
      ⟨(leftTbl.get hole).2.primitive.value.eval w, (rightTbl.get hole).2.primitive.value.eval w⟩
    let ordPt (f : Fin assembly.count) (s : Fin 3) : Canonical :=
      fineRealized.vertices.coordinate (corner (assembly.triangulation.faces f) s)
    let capPt (r : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps r).length) (s : Fin 3) :
        Canonical :=
      let hole := Fin.cast caps.counts.count_eq r
      FaceQuery.chartParameter (collars.2.2.get hole).geometry (caps.get hole)
        (FaceQuery.CornerBank.queries (collars.2.2.get hole).geometry (caps.get hole) (leftTbl.1.get hole) face s)
        capSample
    ∃ dFan : Nat, ∀ d, dFan ≤ d →
      ∀ (capFamily : Fin caps.counts.count)
        (index : Fin (collars.2.2.get
          (Fin.cast caps.counts.count_eq capFamily)).geometry.collar.count)
        (fan : Fin ((caps.get (Fin.cast caps.counts.count_eq capFamily)).interior + 1)),
        let hole := Fin.cast caps.counts.count_eq capFamily
        let cap := caps.get hole
        normSq (dyadicDefectOf ordRead ordPt d ((collars.2.2.get hole).outerFanHostSource cap index fan assembly) +
          dyadicDefectOf (capRead capFamily) (capPt capFamily) d ⟨cap.annularIndex index fan.castSucc, 0, 1⟩) ≤ t :=
  hFanDepth.elim fun dFan hdFan => ⟨dFan, fun d hD capFamily index fan =>
    let hole := Fin.cast caps.counts.count_eq capFamily
    let cap := caps.get hole
    let branch := (preparedMeshes.faces.holes[hole.val]'hole.isLt).index
    @outerFanNative_defect_le sheets curve neighborhoods higher original frame.domains preparedMeshes.faces
      preparedMeshes.frames preparedMeshes.edges preparedMeshes.cells preparedMeshes.refined realized.sewn.1
      collars.1 hole realized.sewn.2 realized.vertices realized.identified (collars.2.1.get hole)
      collarStart collarRequest (squareAt hole) (collars.2.2.get hole)
      fine.1 fine.2.val fineRealized.sewn.1 fineRealized.sewn.2 fineRealized.vertices fineRealized.identified
      fineRealized.meshes caps.counts.count caps.counts.sizes caps.counts.total caps.counts.total_eq
      (Fin.cast caps.counts.count_eq.symm hole) (caps.counts.size_eq hole).symm cap
      ordinaryCoordinates ordinaryPolynomial constants ceiling sources
      current modelStart ordStage capDepth capSample models firstCoeffs lastCoeffs
      firstRows lastRows firstOrd lastOrd assembly (leftTbl.1.get hole) index fan
      (frame.get branch).1.val (frame.get branch).support
      (leftTbl.get hole).2.primitive.value (rightTbl.get hole).2.primitive.value
      (hPrimL hole) (hPrimR hole) d t (hdFan d hD capFamily index fan)⟩

end Purelib.Curves.Superelliptic.Periods.HigherDegree
