module
import Purelib.Data.Nat.Order
import Purelib.Data.List.Map
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.HoleRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Integration.Path.PairedAreaBlocks
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Polynomial.Geometry.Grid.Extension
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.WordObservations

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.BilinearHoleRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugatePolygonRequests
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaces
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib

open Purelib.Approximation.Rational.Budget

open Purelib.Curves.Hyperelliptic

open Purelib.Curves.Hyperelliptic.Branches

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugatePolygonRequests

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.BilinearHoleRequests

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude

open Purelib.Data.Rat

open Purelib.Integration.Path

open Purelib.Polynomial.Geometry.Grid

open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

open Purelib.Topology.Polygon

open Purelib.Topology.Polygon.Stokes

open Purelib.Topology.Surface.Sewing

public section

/-! The doubled original branch contour is compared to twice either
conjugate lap, retaining and paying the cross of the two lap totals. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ConjugateHoleRequests

open Purelib.Data

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank (FaceMagnitudeBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.BilinearHoleRequests (BilinearHoleRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.BilinearHoleRequests.BilinearHoleRequest (boundary)
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds.PrimitivePoint (Bounded area_bound)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues (edgeValuation orderedRoute
  orderedRoute_value)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_neg)
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base next : FramedPuncturedGrid curve branches
    higher}
  {lifted : LiftedPuncturedGrid base} {current : LiftedPuncturedGrid next}
    {bank : BasedBranchBank
    lifted}
  {included : Extension.CoordinateInclusion base.bank.grid next.bank.grid}
  {domains : FaceDomainBank current.frames
    next.faces.regulars} {leftDifferential rightDifferential :
    Differential genus}

namespace BilinearHoleRequest

/-- The paired edge-word total reads the conjugated first differential word value and the unchanged second word value.
-/
private theorem total_readback {count : Nat} (first second : OrientedEdge count → Gaussian.Basic.Canonical)
  (word : List (OrientedEdge count)) :
    PairedIncrementArea.total (word.map (fun edge => (⟨Gaussian.Basic.conj (first edge), second edge⟩ :
      Stokes.PrimitivePoint))) =
      ⟨Gaussian.Basic.conj (SewingRetraction.wordValue first word), SewingRetraction.wordValue second
        word⟩ := by
  induction word with
  | nil => rfl
  | cons edge rest ih =>
      change (⟨Gaussian.Basic.conj (first edge), second edge⟩ : Stokes.PrimitivePoint).add
        (PairedIncrementArea.total (rest.map _)) = _
      rw [ih]
      apply congrArg₂ PrimitivePoint.mk
      · exact (Gaussian.Basic.conj_add _ _).symm
      · rfl

/-- The actual indexed walk value obeys the paid face magnitude bound scaled by its squared edge count. -/
private theorem word_bound {differential : Differential genus} (fixed :
  FaceMagnitudeBank domains differential)
    {stage : Nat} {shared : FacePrimitiveBank differential stage domains} (readings :
      TriangleReadings shared current.mesh)
    (later : fixed.index ≤ stage) {start finish : Gaussian.Basic.Canonical} (walk : Walks.Walk next.bank.grid start
      finish) (sheet : Fin 2) :
    Gaussian.Norm.Basic.normSq (SewingRetraction.wordValue (CanonicalEdgeValues.edgeValuation current.mesh
      readings.values) (current.edges.indexedEdges current.vertices walk sheet)) ≤
      (walk.edgeCount : Rational)^2 * (4 * fixed.bound) := by
  let retainedMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh current.mesh) fixed later readings
  let observation := WordObservations.realize retainedMagnitude (current.edges.indexedEdges current.vertices walk sheet)
  have cached := observation.bounded
  change Gaussian.Norm.Basic.normSq observation.total ≤ observation.bound at cached
  rw [observation.total_readback, observation.bound_readback, WordObservations.BoundSpecification] at cached
  change Gaussian.Norm.Basic.normSq (SewingRetraction.wordValue (CanonicalEdgeValues.edgeValuation
    current.mesh readings.values) (current.edges.indexedEdges current.vertices walk sheet)) ≤
    ((current.edges.indexedEdges current.vertices walk sheet).length : Rational) ^ 2 * (4 * fixed.bound)
      at cached
  rw [current.edges.indexedEdges_length] at cached
  exact cached
/-- The retained two-differential resplit boundary magnitude ceiling is nonnegative. -/
private theorem magnitude_nonnegative (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential) (branch : BranchIsolation.Data.Index
      branches) :
    0 ≤ ((BilinearHoleRequest.boundary bank included branch).edgeCount : Rational)^2 * (4 * max leftFixed.bound
      rightFixed.bound) :=
  Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 2)
    (Arithmetic.mul_nonneg_direct (by decide) (leftFixed.nonnegative.trans
      (Basic.le_max_left _ _)))

variable {leftFixed : FaceMagnitudeBank domains
  leftDifferential} {rightFixed : FaceMagnitudeBank
  domains rightDifferential}
  {branch : BranchIsolation.Data.Index branches} {error :
    Rational}
section

/-- Two sheets have a positive literal finite bound. -/
local instance : NeZero (2 : Nat) := ⟨by decide +kernel⟩

/-- Twice either lap approximates the actual doubled contour. The two-sheet total pays its cross term; no zero-area
assertion is used. -/
theorem conjugate_accurate (request : BilinearHoleRequests.BilinearHoleRequest bank included leftFixed rightFixed branch
  error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank current.mesh) (rightReadings :
      TriangleReadings rightBank current.mesh)
    (later : request.index ≤ stage) (sheet : Fin 2) :
    let value := fun edge => (⟨Gaussian.Basic.conj (CanonicalEdgeValues.edgeValuation current.mesh
      leftReadings.values edge),
      CanonicalEdgeValues.edgeValuation current.mesh rightReadings.values edge⟩ : Stokes.PrimitivePoint)
    let walk := BilinearHoleRequest.boundary bank included branch
    let lap := PairedIncrementArea.area ((current.edges.indexedEdges current.vertices walk sheet).map value)
    Gaussian.Norm.Basic.normSq (lap + lap - PairedIncrementArea.area
      ((current.edges.indexedEdges current.vertices (walk.append walk) 0).map value)) ≤ error := by
  intro value walk lap
  have polygonLater := (Nat.Order.le_max_left _ _).trans later
  have totalLater := (Nat.Order.le_max_right _ _).trans later
  have fixedLater := request.polygons.fixed_later polygonLater
  have leftTotal := request.leftTotal.accurate leftReadings ((Nat.Order.le_max_left _ _).trans totalLater)
  have rightTotal := request.rightTotal.accurate rightReadings ((Nat.Order.le_max_right _ _).trans totalLater)
  let words := fun sheet => current.edges.indexedEdges current.vertices walk sheet
  let totals := fun sheet => PairedIncrementArea.total ((words sheet).map value)
  let areas := fun sheet => PairedIncrementArea.area ((words sheet).map value)
  have magnitudeNonnegative : 0 ≤ request.magnitude := request.magnitude_eq ▸
    magnitude_nonnegative
    leftFixed rightFixed branch
  have bounded : Bounded (totals 0) request.magnitude := by
    dsimp only [totals, value]
    rw [total_readback,
      request.magnitude_eq]
    constructor
    · rw [← Gaussian.Norm.Basic.normSq_eq_canonical,
        Gaussian.Norm.Basic.normSq_conj]
      exact (word_bound
        leftFixed leftReadings fixedLater.1 walk 0).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left leftFixed.bound
            rightFixed.bound) (by decide))
          (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 2))
    · rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact (word_bound
        rightFixed rightReadings fixedLater.2 walk 0).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right leftFixed.bound
            rightFixed.bound) (by decide))
          (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 2))
  have small : Bounded ((totals 0).add (totals 1)) request.totalTarget := by
    dsimp only [totals, value]
    rw [total_readback,
      total_readback]
    constructor
    · rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
      change Gaussian.Norm.Basic.normSq (Gaussian.Basic.conj _ +
        Gaussian.Basic.conj _) ≤ _
      rw [← Gaussian.Basic.conj_add, Gaussian.Norm.Basic.normSq_conj]
      exact leftTotal
    · rw [← Gaussian.Norm.Basic.normSq_eq_canonical]
      exact rightTotal
  have cross : Gaussian.Norm.Basic.normSq (Stokes.edgeArea (totals 0) (totals 1)) ≤ error / 4 := by
    have same : Stokes.edgeArea (totals 0) (totals 1) = Stokes.edgeArea (totals 0) ((totals 0).add (totals 1)) := by
      simp only [-eq_self, -iff_self, Stokes.edgeArea, PrimitivePoint.add]
      ring1
    rw [same]
    rw [Gaussian.Norm.Basic.normSq_eq_canonical]
    apply (PrimitivePoint.area_bound bounded small).trans
    rw [request.totalTarget_eq]
    exact Weighted.mul_allowance_le
      (Field.div_pos_direct request.positive (by decide : (0 : Rational) < 4)).le
      (Arithmetic.mul_nonneg_direct (by decide) magnitudeNonnegative)
  have opposite := PolygonRequest.conjugate_accurate request.polygons leftReadings rightReadings polygonLater (by
    decide)
  have either : ∀ sheet : Fin 2, Gaussian.Norm.Basic.normSq (areas sheet + areas sheet - (areas 0 + areas
    1)) ≤ error / 4 := by
    intro position
    refine Fin.cases_induction ?_ (fun next => ?_) position
    · change Gaussian.Norm.Basic.normSq (areas 0 + areas 0 - (areas 0 + areas 1)) ≤ error / 4
      rw [show areas 0 + areas 0 - (areas 0 + areas 1) = areas 0 - areas 1 by ring1]
      exact opposite
    · refine Fin.cases_induction ?_ (fun empty => Fin.elim0 empty) next
      change Gaussian.Norm.Basic.normSq (areas 1 + areas 1 - (areas 0 + areas 1)) ≤ error / 4
      rw [show areas 1 + areas 1 - (areas 0 + areas 1) = -(areas 0 - areas 1) by ring1,
        Gaussian.Norm.Basic.normSq_neg]
      exact opposite
  have double : current.edges.indexedEdges current.vertices (walk.append walk) 0 = words 0 ++ words 1 :=
    HoleRequests.resplit_hole_double_indexed bank included branch
  rw [double, List.Map.map_append, PairedAreaBlocks.area_append]
  change Gaussian.Norm.Basic.normSq (areas sheet + areas sheet - (areas 0 + areas 1 + Stokes.edgeArea
    (totals 0) (totals 1))) ≤ error
  rw [show areas sheet + areas sheet - (areas 0 + areas 1 + Stokes.edgeArea (totals 0) (totals 1)) =
    (areas sheet + areas sheet - (areas 0 + areas 1)) - Stokes.edgeArea (totals 0) (totals 1) by ring1]
  exact ((Gaussian.Norm.Bounds.normSq_sub_le_two _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (either sheet) cross) (by decide))).trans_eq
      ((by ring1 : 2 * (error / 4 + error / 4) = error / 4 * 4).trans (Fraction.Field.div_mul_cancel_of_ne _ _ (by
        decide)))

end

end BilinearHoleRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Inclusion.ConjugateHoleRequests
