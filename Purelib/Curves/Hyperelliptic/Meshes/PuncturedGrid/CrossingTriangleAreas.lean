module
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Basic

import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.GlobalPerimeterIdentity
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingSamples
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingTotal
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborCrossingAgreement
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborPerimeterSums
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedFaceAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularExteriorRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularSideNeighbors
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingCornerBudget
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingCornerTotal
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Roots.SquareRoot.Grid.RootEdgeBank
import Purelib.Roots.SquareRoot.Grid.RootFrames
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LocalCornerFormula
import Mathlib.Algebra.Ring.Defs
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingCornerRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingPairSums
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.LiftedSides
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularLocalBoundaryRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TriangleCornerSources
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaceLocations
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborPerimeterSums.BranchCellBank.PuncturedFaces

public section

/-! The fixed-corner sum is an exact sum of the retained source triangle areas. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingTriangleAreas

open Purelib.Algebra
open Purelib.Curves
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic
open Purelib.Roots
open Purelib

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingSamples.HorizontalPrepared
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.CrossingSamples.VerticalPrepared

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CornerTriangleAreas.TriangleReadings
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NeighborPerimeterSums.BranchCellBank.PuncturedFaces.SideNeighbor

variable {genus : Nat} {curve : Basic.HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : Branches.BranchCellBank curve branches higher}
  {frames : SquareRoot.Grid.RootFrames bank.grid} {vertices : SquareRoot.Grid.LiftedVertices.VertexBank
    bank.grid} {edges : SquareRoot.Grid.RootEdgeBank frames}
  {faces : PuncturedFaces bank} {domains :
    Face.DomainBanks.FaceDomainBank frames faces.regulars}
  {cuts : RegularDomainMeshes.RegularMeshes.CommonCuts domains} {coarseDepth : Nat}
    {fixed : (sheet : Fin 2) → RegularDomainMeshes.RegularMeshes.Preflights domains
    sheet} {target : Fraction.Rational}
  {mesh : Meshes.GridLiftedMesh.LiftedMesh vertices edges faces}
  {firstPosition : Fin faces.regulars.length} {firstSheet : Fin 2}

variable {request : TwoSheetBilinearRequest.TwoSheetRequest (fun sheet =>
  RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
  target}

variable {i j : Fin genus} {firstParent secondParent : Fin 2} {tolerance : Fraction.Rational} {floor stage : Nat}
  {first : mesh.LocatedFace firstPosition firstSheet} {nextPosition : Fin faces.regulars.length}

attribute [local congr] FiniteSum.Fin.sumFin_congr

variable {cache : RegularDomainMeshes.RegularMeshes.Numerics domains stage}
/-- The original upper triangle area for a matched horizontal crossing, or zero for a separated outcome. -/
@[expose] def HorizontalOutcome.triangleArea (outcome :
  Matched.CrossingBank.HorizontalOutcome request first nextPosition)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
      Gaussian.Basic.Canonical :=
  match outcome with
  | .matched _ => CornerTriangleAreas.TriangleReadings.bilinearArea left right
    (mesh.triangleIndex firstPosition firstSheet true)
  | .separated _ => 0

/-- The normalized horizontal corner jump is the negative of its retained source triangle area. -/
theorem HorizontalOutcome.cornerJump_eq_triangleArea (outcome :
  Matched.CrossingBank.HorizontalOutcome request first nextPosition)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    outcome.cornerJump cache.normalize i j =
      -HorizontalOutcome.triangleArea outcome left right := by
  cases outcome with
  | matched joined =>
    exact CornerTriangleAreas.TriangleReadings.normalized_horizontal_jump left right
      firstPosition nextPosition firstSheet joined.crossing.next.sheet
  | separated obstruction => exact (neg_zero).symm

/-- The original lower triangle area for a matched vertical crossing, or zero for a separated outcome. -/
@[expose] def VerticalOutcome.triangleArea (outcome :
  Matched.CrossingBank.VerticalOutcome request first nextPosition)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
      Gaussian.Basic.Canonical :=
  match outcome with
  | .matched _ => CornerTriangleAreas.TriangleReadings.bilinearArea left right
    (mesh.triangleIndex firstPosition firstSheet false)
  | .separated _ => 0

/-- The normalized vertical corner jump is its retained source triangle area. -/
theorem VerticalOutcome.cornerJump_eq_triangleArea (outcome :
  Matched.CrossingBank.VerticalOutcome request first nextPosition)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    outcome.cornerJump cache.normalize i j =
      VerticalOutcome.triangleArea outcome left right := by
  cases outcome with
  | matched joined =>
    exact CornerTriangleAreas.TriangleReadings.normalized_vertical_jump left right
      firstPosition nextPosition firstSheet joined.crossing.next.sheet
  | separated obstruction => rfl

/-- The horizontal outcome selects exactly the original upper triangle when its two face boxes match. -/
theorem HorizontalOutcome.triangleArea_eq_if (outcome :
  Matched.CrossingBank.HorizontalOutcome request first nextPosition)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    HorizontalOutcome.triangleArea outcome left right =
      if Meshes.GridLiftedDualSteps.GridSide.Matches .top faces.regulars[firstPosition.val].cell.box
        faces.regulars[nextPosition.val].cell.box then
        CornerTriangleAreas.TriangleReadings.bilinearArea left right
          (mesh.triangleIndex firstPosition firstSheet true) else 0 := by
  cases outcome with
  | matched joined =>
    rw [ite_eq_left (NeighborCrossingAgreement.HorizontalCrossing.physical_match joined)];
      rfl
  | separated obstruction =>
      have different : ¬ Meshes.GridLiftedDualSteps.GridSide.Matches .top faces.regulars[firstPosition.val].cell.box
        faces.regulars[nextPosition.val].cell.box := by
        intro matching
        cases obstruction with
        | lower different => exact different matching.1
        | upper different => exact different matching.2.1
        | boundary different => exact different matching.2.2
      rw [ite_eq_right different]
      rfl

/-- The vertical outcome selects exactly the original lower triangle when its two face boxes match. -/
theorem VerticalOutcome.triangleArea_eq_if (outcome :
  Matched.CrossingBank.VerticalOutcome request first nextPosition)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    VerticalOutcome.triangleArea outcome left right =
      if Meshes.GridLiftedDualSteps.GridSide.Matches .right faces.regulars[firstPosition.val].cell.box
        faces.regulars[nextPosition.val].cell.box then
        CornerTriangleAreas.TriangleReadings.bilinearArea left right
          (mesh.triangleIndex firstPosition firstSheet false) else 0 := by
  cases outcome with
  | matched joined =>
    rw [ite_eq_left (NeighborCrossingAgreement.VerticalCrossing.physical_match joined)];
      rfl
  | separated obstruction =>
      have different : ¬ Meshes.GridLiftedDualSteps.GridSide.Matches .right faces.regulars[firstPosition.val].cell.box
        faces.regulars[nextPosition.val].cell.box := by
        intro matching
        cases obstruction with
        | lower different => exact different matching.1
        | upper different => exact different matching.2.1
        | boundary different => exact different matching.2.2
      rw [ite_eq_right different]
      rfl

/-- Actual source triangle occurrences selected by retained regular crossings. -/
@[expose] def CrossingBank.triangleArea (retained : Matched.CrossingBank
  request mesh)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
      Gaussian.Basic.Canonical :=
  FiniteSum.Fin.sumFin (fun a => FiniteSum.Fin.sumFin (fun b => FiniteSum.Fin.sumFin (fun c =>
    VerticalOutcome.triangleArea (((retained.vertical.get
      a).get b).get c) left right))) +
  FiniteSum.Fin.sumFin (fun a => FiniteSum.Fin.sumFin (fun b => FiniteSum.Fin.sumFin (fun c =>
    HorizontalOutcome.triangleArea (((retained.horizontal.get
      a).get b).get c) left right)))

/-- The complete normalized crossing-bank corner jump is the sum of its actual retained source triangle areas. -/
theorem CrossingBank.cornerJump_eq_triangleArea (retained :
  Matched.CrossingBank request mesh)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    retained.cornerJump cache.normalize i j =
      CrossingBank.triangleArea retained left right := by
  have vertical := FiniteSum.Fin.sumFin_congr (fun a =>
    FiniteSum.Fin.sumFin_congr (fun b => FiniteSum.Fin.sumFin_congr (fun c =>
      VerticalOutcome.cornerJump_eq_triangleArea
        (((retained.vertical.get a).get b).get c) left right)))
  have horizontal := FiniteSum.Fin.sumFin_congr (fun a =>
    FiniteSum.Fin.sumFin_congr (fun b => FiniteSum.Fin.sumFin_congr (fun c =>
      HorizontalOutcome.cornerJump_eq_triangleArea
        (((retained.horizontal.get a).get b).get c) left right)))
  unfold Matched.CrossingBank.cornerJump
    CrossingBank.triangleArea
  rw [vertical, horizontal]
  simp only [FiniteSum.Fin.sumFin_neg, -eq_self, -iff_self]
  ring1

/-- Sum the original triangle areas whose right or top neighbor is a regular face, preserving both sheets. -/
@[expose] def regularTriangleArea (neighbors : PuncturedFaces.NeighborBank faces)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
      Gaussian.Basic.Canonical :=
  FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun sheet =>
    SideNeighbor.regularValue
      (neighbors.entries.get position).right
      (CornerTriangleAreas.TriangleReadings.bilinearArea left right
      (mesh.triangleIndex position sheet false)) +
    SideNeighbor.regularValue
      (neighbors.entries.get position).top
      (CornerTriangleAreas.TriangleReadings.bilinearArea left right
      (mesh.triangleIndex position sheet true))))

/-- The crossing-bank triangle sum equals the original regular-neighbor triangle sum. -/
theorem CrossingBank.triangleArea_eq_regular (retained :
  Matched.CrossingBank request mesh)
    (neighbors : PuncturedFaces.NeighborBank faces)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    CrossingBank.triangleArea retained left right =
      CrossingTriangleAreas.regularTriangleArea neighbors left right := by
  have vertical := FiniteSum.Fin.sumFin_congr (fun a =>
    FiniteSum.Fin.sumFin_congr (fun b => FiniteSum.Fin.sumFin_congr (fun c =>
      VerticalOutcome.triangleArea_eq_if
        (((retained.vertical.get a).get b).get c) left right)))
  have horizontal := FiniteSum.Fin.sumFin_congr (fun a =>
    FiniteSum.Fin.sumFin_congr (fun b => FiniteSum.Fin.sumFin_congr (fun c =>
      HorizontalOutcome.triangleArea_eq_if
        (((retained.horizontal.get a).get b).get c) left right)))
  unfold CrossingBank.triangleArea
  rw [vertical, horizontal]
  have verticalMatch (a : Fin faces.regulars.length) (b : Fin 2) :=
    SideNeighbor.sum_matching
      (neighbors.entries.get a).right
      (CornerTriangleAreas.TriangleReadings.bilinearArea left right
        (mesh.triangleIndex a b false))
  have horizontalMatch (a : Fin faces.regulars.length) (b : Fin 2) :=
    SideNeighbor.sum_matching
      (neighbors.entries.get a).top
      (CornerTriangleAreas.TriangleReadings.bilinearArea left right
        (mesh.triangleIndex a b true))
  have verticalRows := FiniteSum.Fin.sumFin_congr (fun a =>
    FiniteSum.Fin.sumFin_congr (fun b =>
      (by simpa only [List.get_eq_getElem, -eq_self, -iff_self] using verticalMatch a b)))
  have horizontalRows := FiniteSum.Fin.sumFin_congr (fun a =>
    FiniteSum.Fin.sumFin_congr (fun b =>
      (by simpa only [List.get_eq_getElem, -eq_self, -iff_self] using horizontalMatch a b)))
  rw [verticalRows, horizontalRows]
  simp only [CrossingTriangleAreas.regularTriangleArea, FiniteSum.Fin.sumFin_add,
    -eq_self, -iff_self]
  rfl

/-- The complementary source triangles touch a hole or the outer frame. -/
@[expose] def physicalTriangleArea (neighbors : PuncturedFaces.NeighborBank faces)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
      Gaussian.Basic.Canonical :=
  FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun sheet =>
    SideNeighbor.physicalValue
      (neighbors.entries.get position).right
      (CornerTriangleAreas.TriangleReadings.bilinearArea left right
      (mesh.triangleIndex position sheet false)) +
    SideNeighbor.physicalValue
      (neighbors.entries.get position).top
      (CornerTriangleAreas.TriangleReadings.bilinearArea left right
      (mesh.triangleIndex position sheet true))))

/-- Sum both original triangle areas on every regular face and both sheets. -/
@[expose] def fullTriangleArea (left : TrianglePrimitiveReadings.TriangleReadings
  (cache.get i) mesh) (right : TrianglePrimitiveReadings.TriangleReadings (cache.get
  j) mesh) : Gaussian.Basic.Canonical :=
  FiniteSum.Fin.sumFin (fun position => FiniteSum.Fin.sumFin (fun sheet =>
    CornerTriangleAreas.TriangleReadings.bilinearArea left right (mesh.triangleIndex
      position sheet false) +
    CornerTriangleAreas.TriangleReadings.bilinearArea left right (mesh.triangleIndex
      position sheet true)))

/-- The complete original triangle sum partitions into regular-neighbor and physical-boundary triangle sums. -/
theorem fullTriangleArea_partition (neighbors : PuncturedFaces.NeighborBank faces)
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh) :
    CrossingTriangleAreas.fullTriangleArea left right =
      CrossingTriangleAreas.regularTriangleArea neighbors left right +
      CrossingTriangleAreas.physicalTriangleArea neighbors left right := by
  have equal := FiniteSum.Fin.sumFin_congr (fun position =>
    FiniteSum.Fin.sumFin_congr (fun sheet =>
      congrArg₂ (fun a b : Gaussian.Basic.Canonical => a + b)
        (SideNeighbor.value_split
          (neighbors.entries.get position).right
          (CornerTriangleAreas.TriangleReadings.bilinearArea left right
          (mesh.triangleIndex position sheet false)))
        (SideNeighbor.value_split
          (neighbors.entries.get position).top
          (CornerTriangleAreas.TriangleReadings.bilinearArea left right
          (mesh.triangleIndex position sheet true)))))
  unfold CrossingTriangleAreas.fullTriangleArea
  rw [equal]
  simp only [CrossingTriangleAreas.regularTriangleArea,
    CrossingTriangleAreas.physicalTriangleArea, FiniteSum.Fin.sumFin_add, -eq_self,
    -iff_self]
  ring1

/-- The retained local and corner requests pay the original local-total comparison with physical perimeters and actual
crossing triangles. -/
theorem CrossingRequests.TotalRequest.local_physical_triangle_paid
    (exterior : RegularExteriorRequest.ExteriorBoundaryRequest (fun sheet =>
      RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
      ((target / 4) / 4))
    {retained : Matched.CrossingBank exterior.prepared.energy mesh}
    (total : Matched.CrossingTotal.CrossingRequests.TotalRequest retained i j
      firstParent secondParent (((target / 4) / 4) / 4) floor)
    (corner : CrossingCornerBudget.CornerRequest fixed i j (target / 4))
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh)
    (samples : Matched.CrossingSamples.CrossingRequests.Samples total.allocated
      cache.normalize)
    (original : Matched.FacePerimeters (request :=
      exterior.prepared.energy) cache i j)
    (normalized : Matched.FacePerimeters (request :=
      exterior.prepared.energy) cache.normalize i j)
    (neighbors : PuncturedFaces.NeighborBank faces) (positive : 0 < target)
    (later : total.allocated.index ≤ stage) (cornerLater : corner.index ≤ stage) :
    Gaussian.Norm.Basic.normSq
      (NormalizedFaceAreas.FacePerimeters.localTotalSum original -
      GlobalPerimeterIdentity.FacePerimeters.physicalPerimeter normalized neighbors -
      CrossingBank.triangleArea retained left right) ≤ target
        := by
  rw [← CrossingBank.cornerJump_eq_triangleArea retained left
    right]
  exact LocalCornerFormula.CrossingRequests.TotalRequest.local_physical_corner_paid
    exterior total corner samples original normalized neighbors positive later cornerLater

/-- The complete original triangle comparison retains the physical perimeter minus its physical-boundary triangle
correction within the paid target. -/
theorem CrossingRequests.TotalRequest.local_full_triangle_paid
    (exterior : RegularExteriorRequest.ExteriorBoundaryRequest (fun sheet =>
      RegularDomainMeshes.RegularMeshes.build domains cuts sheet coarseDepth) fixed
      ((target / 4) / 4))
    {retained : Matched.CrossingBank exterior.prepared.energy mesh}
    (total : Matched.CrossingTotal.CrossingRequests.TotalRequest retained i j
      firstParent secondParent (((target / 4) / 4) / 4) floor)
    (corner : CrossingCornerBudget.CornerRequest fixed i j (target / 4))
    (left : TrianglePrimitiveReadings.TriangleReadings (cache.get i) mesh) (right :
      TrianglePrimitiveReadings.TriangleReadings (cache.get j) mesh)
    (samples : Matched.CrossingSamples.CrossingRequests.Samples total.allocated
      cache.normalize)
    (original : Matched.FacePerimeters (request :=
      exterior.prepared.energy) cache i j)
    (normalized : Matched.FacePerimeters (request :=
      exterior.prepared.energy) cache.normalize i j)
    (neighbors : PuncturedFaces.NeighborBank faces) (positive : 0 < target)
    (later : total.allocated.index ≤ stage) (cornerLater : corner.index ≤ stage) :
    Gaussian.Norm.Basic.normSq
      (NormalizedFaceAreas.FacePerimeters.localTotalSum original -
      CrossingTriangleAreas.fullTriangleArea left right -
      (GlobalPerimeterIdentity.FacePerimeters.physicalPerimeter normalized neighbors
        - CrossingTriangleAreas.physicalTriangleArea neighbors left right)) ≤ target
        := by
  have estimate :=
    CrossingRequests.TotalRequest.local_physical_triangle_paid
    exterior total corner left right samples original normalized neighbors positive later cornerLater
  rw [CrossingBank.triangleArea_eq_regular retained neighbors
    left right] at estimate
  have equal : NormalizedFaceAreas.FacePerimeters.localTotalSum original -
    CrossingTriangleAreas.fullTriangleArea left right -
      (GlobalPerimeterIdentity.FacePerimeters.physicalPerimeter normalized neighbors
        - CrossingTriangleAreas.physicalTriangleArea neighbors left right) =
      NormalizedFaceAreas.FacePerimeters.localTotalSum original -
        GlobalPerimeterIdentity.FacePerimeters.physicalPerimeter normalized neighbors
        - CrossingTriangleAreas.regularTriangleArea neighbors left right := by
    rw [CrossingTriangleAreas.fullTriangleArea_partition neighbors left right]
    ring1
  rw [equal]
  exact estimate

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CrossingTriangleAreas
