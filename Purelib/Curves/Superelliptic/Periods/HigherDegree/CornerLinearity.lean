module

import Purelib.Curves.Superelliptic.Periods.HigherDegree.PatchLinearity
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.Linearity
public import Purelib.Curves.Superelliptic.Branches.Caps.CornerTables.FixedSlope
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.SourceCorners
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Host
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Tactic.Ring

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Chart-level corner-increment linearity over the holomorphic basis

Proves that primitive corner increments in ordinary leaf tables, fixed-slope
branch cap tables, and infinity disk rim preparations are exact linear
combinations of the corresponding standard-basis tables.
-/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib Purelib.Algebra.FiniteSum.Fin Purelib.Data Purelib.Geometry.Rational
  Purelib.Polynomial.Dense.Gaussian Purelib.Topology.Surface.Sewing
  Purelib.Curves.Superelliptic.Branches.Neighborhoods Purelib.Curves.Superelliptic.Charts.Infinity
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open BranchGrid (LiftedMeshes PuncturedFaces)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeTables rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafPrimitives)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle
open BranchOverlaps.ParameterPath.Polygon.Collar.SeparatedBalancedPreparation (FaceQuery)
open RootProducts RootProducts.ComponentCoordinates ReciprocalPreparation
open BoundaryGrid.ComponentPoint (ChartParameter)

/-- Scalar identity `0 = a - a` factored outside heavy dependent telescopes. -/
private theorem zero_eq_sub_self (a : Canonical) : (0 : Canonical) = a - a := by ring1

/-- Scalar identity `(a - c) - (b - c) = a - b` factored outside heavy dependent telescopes. -/
private theorem sub_sub_sub_cancel (a b c : Canonical) : (a - c) - (b - c) = a - b := by ring1

/-- Pick the three corner points of a disk rim face `(center, next, cur)`. -/
private def diskFacePoint (center nextPt curPt : Canonical) : Fin 3 → Canonical
  | ⟨0, _⟩ => center
  | ⟨1, _⟩ => nextPt
  | ⟨2, _⟩ => curPt

/-- Read a disk face slot as a centered polynomial evaluation. -/
private theorem diskSlot_eq (values : Fin 3 → Canonical) (poly : CoefficientPolynomial)
    (center nextPt curPt : Canonical)
    (h0 : values 0 = 0)
    (h1 : values 1 = poly.eval nextPt - poly.eval center)
    (h2 : values 2 = poly.eval curPt - poly.eval center) :
    ∀ slot : Fin 3, values slot = poly.eval (diskFacePoint center nextPt curPt slot) - poly.eval center
  | ⟨0, _⟩ => h0.trans (zero_eq_sub_self (poly.eval center))
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Containment of a disk face slot in a box. -/
private theorem diskSlot_in (box : Box) (center nextPt curPt : Canonical)
    (h0 : box.Contains center) (h1 : box.Contains nextPt) (h2 : box.Contains curPt) :
    ∀ slot : Fin 3, box.Contains (diskFacePoint center nextPt curPt slot)
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- Combine two shifted-evaluation equalities into an unshifted difference equality. -/
private theorem diff_eq_of_shifted {x y a b c : Canonical}
    (hx : x = a - c) (hy : y = b - c) : x - y = a - b :=
  (congrArg₂ (· - ·) hx hy).trans (sub_sub_sub_cancel a b c)

set_option cleanup.letToHave false in
/-- Ordinary `LeafPrimitives` corner increments are linear over the standard holomorphic basis. -/
public theorem ordinaryCorner_increment_linear {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
    {curve : Curve degree.value} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank}
    {frames : Roots.Power.Grid.FrameBank bank.grid degree}
    {edges : Roots.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth}
    {exteriors : Refinement.Exteriors refined} {sewing : exteriors.Sewing}
    {vertices : Refinement.VertexBank refined} {identified : sewing.Vertices vertices}
    {meshes : identified.Meshes} {coordinates : Refinement.Coordinates refined}
    {savedPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants degree}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
    {sources : InverseSources cells savedPolynomial constants ceiling}
    {current start stage : Nat}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {models : LeafModels coordinates sources current start}
    (primitives : LeafPrimitives rows models stage)
    (basisPrimitives : ∀ j, LeafPrimitives (basisRows curve j) models stage)
    (assembly : Incidence meshes) (ordered : sources.depth ≤ chosenDepth)
    (face : Fin assembly.count) (first last : Fin 3) :
    primitives.cornerValues assembly face last - primitives.cornerValues assembly face first =
      sumFin (fun j : Fin curve.differentialDimension =>
        coefficients j *
          ((basisPrimitives j).cornerValues assembly face last -
            (basisPrimitives j).cornerValues assembly face first)) := by
  let cell := (assembly.decode face).1
  let pos := Roots.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.decode
    (refined.mesh cell) (coordinates.get cell) (assembly.localIndex face)
  let prim := (((primitives.get cell).get pos.1).get pos.2.1)
  let bPrim (j : Fin curve.differentialDimension) := (((basisPrimitives j).get cell).get pos.1).get pos.2.1
  have firstIn := models.assembled_corner_inside assembly ordered face first
  have lastIn := models.assembled_corner_inside assembly ordered face last
  have modelEq (j : Fin curve.differentialDimension) :
      (bPrim j).model.value = prim.model.value :=
    (congrArg (fun m => m.value) (bPrim j).1.property).trans
      (congrArg (fun m => m.value) prim.1.property).symm
  have densityLinear (z : Canonical) :
      prim.polynomial.eval z =
        sumFin (fun j => coefficients j * (bPrim j).polynomial.eval z) := by
    rw [prim.polynomial_eq, Curve.RowPolynomials.reciprocalPolynomial_values]
    have ps := powerSum_eval_linear coefficients rows.val (fun j => (basisRows curve j).val)
      (fun row pt => rowPolynomial_eval_linear rows row pt) prim.model.value z
    refine ps.trans (sumFin_congr fun j => ?_)
    rw [(bPrim j).polynomial_eq, Curve.RowPolynomials.reciprocalPolynomial_values, modelEq j]
  rw [primitives.cornerValues_at assembly face last, primitives.cornerValues_at assembly face first]
  have lin := densePrimitive_increment_linear prim.primitive (fun j => (bPrim j).primitive)
    densityLinear firstIn lastIn
  refine lin.trans (sumFin_congr fun j => ?_)
  rw [(basisPrimitives j).cornerValues_at assembly face last,
    (basisPrimitives j).cornerValues_at assembly face first]
  rfl

set_option cleanup.letToHave false in
/-- Fixed-slope branch cap corner increments are linear over the standard holomorphic basis. -/
public theorem capCorner_increment_linear {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps saved fine fineRealized}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {sampleStage depth : Nat}
    (tables : FixedSlopeTables frame caps rows sampleStage depth)
    (basisTables : ∀ j, FixedSlopeTables frame caps (basisRows curve j) sampleStage depth)
    (sameBanks : ∀ j, (basisTables j).1 = tables.1)
    (row : Fin caps.counts.count) (face : Fin (rowTriangles fineRealized caps row).length)
    (first last : Fin 3) :
    tables.primitiveTables.get row face last - tables.primitiveTables.get row face first =
      sumFin (fun j : Fin curve.differentialDimension =>
        coefficients j *
          ((basisTables j).primitiveTables.get row face last -
            (basisTables j).primitiveTables.get row face first)) := by
  let hole := Fin.cast caps.counts.count_eq row
  let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
  let support := (frame.get branch).support
  let entry := tables.get hole
  let bEntry (j : Fin curve.differentialDimension) := (basisTables j).get hole
  let geom := (saved.2.2.get hole).geometry
  let cap := caps.get hole
  let query (slot : Fin 3) :=
    FaceQuery.CornerBank.queries geom cap (tables.1.get hole) face slot
  let pt (slot : Fin 3) :=
    FaceQuery.chartParameter geom cap (query slot) sampleStage
  have ptEq (slot : Fin 3) : entry.1.val.val.get face slot = pt slot := entry.1.val.property face slot
  have bPtEq (j : Fin curve.differentialDimension) (slot : Fin 3) :
      (bEntry j).1.val.val.get face slot = pt slot := by
    have h1 := (bEntry j).1.val.property face slot
    have h2 : FaceQuery.CornerBank.queries geom cap ((basisTables j).1.get hole) face slot = query slot :=
      congrArg (fun banks => FaceQuery.CornerBank.queries geom cap (banks.get hole) face slot) (sameBanks j)
    exact h1.trans (congrArg (fun q => FaceQuery.chartParameter geom cap q sampleStage) h2)
  have firstIn : support.cap.box.Contains (pt first) := ptEq first ▸ entry.1.property face first
  have lastIn : support.cap.box.Contains (pt last) := ptEq last ▸ entry.1.property face last
  have readDiff :
      tables.primitiveTables.get row face last - tables.primitiveTables.get row face first =
        entry.2.primitive.value.eval (pt last) - entry.2.primitive.value.eval (pt first) := by
    rw [tables.primitiveTables_get row face, entry.2.value_eq face last, entry.2.value_eq face first,
      ptEq last, ptEq first]
    exact sub_sub_sub_cancel _ _ _
  have bReadDiff (j : Fin curve.differentialDimension) :
      (basisTables j).primitiveTables.get row face last - (basisTables j).primitiveTables.get row face first =
        (bEntry j).2.primitive.value.eval (pt last) - (bEntry j).2.primitive.value.eval (pt first) := by
    rw [(basisTables j).primitiveTables_get row face, (bEntry j).2.value_eq face last,
      (bEntry j).2.value_eq face first, bPtEq j last, bPtEq j first]
    exact sub_sub_sub_cancel _ _ _
  rw [readDiff]
  have lin := densePrimitive_increment_linear entry.2.primitive (fun j => (bEntry j).2.primitive)
    (fun z => polynomialDensity_eval_linear rows support.anchor support.cap.neighborhoods.sheetsPositive
      (2 * depth) depth z) firstIn lastIn
  exact lin.trans (sumFin_congr fun j => congrArg (coefficients j * ·) (bReadDiff j).symm)

set_option cleanup.letToHave false in
/-- Infinity-disk corner increments are linear over the standard holomorphic basis. -/
public theorem diskCorner_increment_linear {sheets : Nat} {curve : Curve sheets}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients}
    {retained : ReciprocalPreparation charts rows 3}
    {basisRet : ∀ j, ReciprocalPreparation charts (basisRows curve j) 3}
    {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
    {disk : Disk component word} {chart : Fin products.components.components.length}
    {rim : Fin word.length → ChartParameter retained chart}
    {basisRim : ∀ j, Fin word.length → ChartParameter (basisRet j) chart}
    (sameRim : ∀ j pos, (basisRim j pos).val = (rim pos).val)
    {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (basisSaved : ∀ j, (basisRet j).DiskRimPreparation chart disk (basisRim j)
      observationStage modelStage)
    (sameInv : ∀ j, saved.2.2.1.1.val.model.value = (basisSaved j).2.2.1.1.val.model.value)
    (face : Fin disk.1.length) (first last : Fin 3) :
    saved.2.2.2.val face last - saved.2.2.2.val face first =
      sumFin (fun j : Fin curve.differentialDimension =>
        coefficients j * ((basisSaved j).2.2.2.val face last - (basisSaved j).2.2.2.val face first)) := by
  let box := (retained.seed chart).domain
  let center := charts.site.val.center
  let prim := saved.2.2.1.1.val.primitive
  let bOrig (j : Fin curve.differentialDimension) := (basisSaved j).2.2.1.1.val.primitive
  let bPrim (j : Fin curve.differentialDimension) := (bOrig j).onBox box
  have densityLinear (z : Canonical) :
      saved.2.2.1.1.val.polynomial.eval z =
        sumFin (fun j => coefficients j * (basisSaved j).2.2.1.1.val.polynomial.eval z) := by
    have hMain := congrArg (fun p : CoefficientPolynomial => p.eval z) saved.2.2.1.1.val.polynomial_eq
    have ps := powerSum_eval_linear coefficients retained.weighted.val
      (fun j => (basisRet j).weighted.val)
      (fun row pt => infinityRow_eval_linear retained.weighted (fun b => (basisRet b).weighted) row pt)
      saved.2.2.1.1.val.model.value z
    refine hMain.trans (ps.trans (sumFin_congr fun j => ?_))
    have hB := congrArg (fun p : CoefficientPolynomial => p.eval z) (basisSaved j).2.2.1.1.val.polynomial_eq
    have hInv := congrArg
      (fun inv : CoefficientPolynomial => (PowerSum.polynomial (basisRet j).weighted.val inv).eval z)
      (sameInv j)
    exact congrArg (coefficients j * ·) (hInv.trans hB.symm)
  let pos := Fin.cast disk.word_length face
  let nextFace := Fin.cast disk.word_length.symm
    (Data.Fin.Cyclic.Successor.cyclicSuccessor ((Nat.zero_le pos.val).trans_lt pos.isLt) pos)
  let pt := diskFacePoint center (saved.2.1.val nextFace).val (saved.2.1.val face).val
  have ptIn : ∀ slot : Fin 3, box.Contains (pt slot) :=
    diskSlot_in box center (saved.2.1.val nextFace).val (saved.2.1.val face).val
      (retained.seed chart).center_inside (saved.2.1.val nextFace).property (saved.2.1.val face).property
  have sameSample (j : Fin curve.differentialDimension) (idx : Fin disk.1.length) :
      ((basisSaved j).2.1.val idx).val = (saved.2.1.val idx).val :=
    ((basisSaved j).point_sample_eq idx).trans
      ((congrArg (fun p => p.sample observationStage)
        (sameRim j (Fin.cast disk.word_length idx))).trans (saved.point_sample_eq idx).symm)
  have savedSlot : ∀ slot : Fin 3,
      saved.2.2.2.val face slot = prim.value.eval (pt slot) - prim.value.eval center := by
    have fr := saved.face_readings face
    exact diskSlot_eq (saved.2.2.2.val face) prim.value center
      (saved.2.1.val nextFace).val (saved.2.1.val face).val
      fr.1 (fr.2.1.trans (saved.2.2.1.2.property nextFace)) (fr.2.2.trans (saved.2.2.1.2.property face))
  have basisSlot (j : Fin curve.differentialDimension) : ∀ slot : Fin 3,
      (basisSaved j).2.2.2.val face slot =
        (bOrig j).value.eval (pt slot) - (bOrig j).value.eval center := by
    have fr := (basisSaved j).face_readings face
    exact diskSlot_eq ((basisSaved j).2.2.2.val face) (bOrig j).value center
      (saved.2.1.val nextFace).val (saved.2.1.val face).val
      fr.1
      (fr.2.1.trans (((basisSaved j).2.2.1.2.property nextFace).trans
        (congrArg (fun p => (bOrig j).value.eval p - (bOrig j).value.eval center) (sameSample j nextFace))))
      (fr.2.2.trans (((basisSaved j).2.2.1.2.property face).trans
        (congrArg (fun p => (bOrig j).value.eval p - (bOrig j).value.eval center) (sameSample j face))))
  have readDiff :
      saved.2.2.2.val face last - saved.2.2.2.val face first =
        prim.value.eval (pt last) - prim.value.eval (pt first) :=
    diff_eq_of_shifted (savedSlot last) (savedSlot first)
  have bReadDiff (j : Fin curve.differentialDimension) :
      (basisSaved j).2.2.2.val face last - (basisSaved j).2.2.2.val face first =
        (bPrim j).value.eval (pt last) - (bPrim j).value.eval (pt first) :=
    (diff_eq_of_shifted (basisSlot j last) (basisSlot j first)).trans
      (congrArg (fun p : CoefficientPolynomial => p.eval (pt last) - p.eval (pt first))
        ((bOrig j).onBox_value box).symm)
  have lin := densePrimitive_increment_linear
    (coeffs := coefficients)
    (density := saved.2.2.1.1.val.polynomial)
    (basisDensities := fun j => (basisSaved j).2.2.1.1.val.polynomial)
    prim bPrim densityLinear (ptIn first) (ptIn last)
  exact readDiff.trans (lin.trans (sumFin_congr fun j => congrArg (coefficients j * ·) (bReadDiff j).symm))

end Purelib.Curves.Superelliptic.Periods.HigherDegree
