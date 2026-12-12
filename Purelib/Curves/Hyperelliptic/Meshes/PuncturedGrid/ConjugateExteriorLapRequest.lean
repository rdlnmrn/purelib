module
import Purelib.Data.Fin
public import Purelib.Data.Nat.Order
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedBoundaryLoops
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Integration.Path.PairedAreaBlocks
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.WordObservations

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.LapRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugatePolygonRequests
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Polynomial.Dense.Basic
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedFaces
import Purelib.Curves.Hyperelliptic.Meshes.GridLiftedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Roots.SquareRoot.Grid.LiftedVertices
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Norm

public section

/-! Conjugate comparison of twice either exterior lap with the actual closed
components. Reuse the retained requests and pay the odd-degree cross term. -/
section

open Purelib
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugatePolygonRequests
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Polynomial.Geometry.Grid
open Purelib.Curves.Hyperelliptic.Meshes
open Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds
open Purelib.Topology.Polygon
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing

open Purelib.Data.List

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank (FaceMagnitudeBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.LapRequest (ExteriorLapRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkOccurrences (PairedWalk)
open Purelib.Topology.Polygon.Stokes (OrientedEdge PrimitivePoint edgeArea)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Sewing.SewingRetraction (wordValue)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues (edgeValuation orderedRoute
  orderedRoute_value)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_neg)
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base next : FramedPuncturedGrid curve branches
    higher}
  {current : LiftedPuncturedGrid next}
  {domains : FaceDomainBank current.frames
    next.faces.regulars} {leftDifferential rightDifferential :
    Differential genus}

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateExteriorLapRequest.ExteriorLapRequest

/-- The actual paired word total reads the conjugated first differential word value and the unchanged second word value.
-/
private theorem total_readback {count : Nat} (first second : OrientedEdge count → Canonical)
  (word : List (OrientedEdge count)) :
    PairedIncrementArea.total (word.map (fun edge => (⟨Data.Gaussian.Basic.conj (first edge), second edge⟩ :
      Stokes.PrimitivePoint))) =
      ⟨Data.Gaussian.Basic.conj (SewingRetraction.wordValue first word), SewingRetraction.wordValue second
        word⟩ := by
  induction word with
  | nil => rfl
  | cons edge rest ih =>
      change (⟨Data.Gaussian.Basic.conj (first edge), second edge⟩ : Stokes.PrimitivePoint).add
        (PairedIncrementArea.total (rest.map _)) = _
      rw [ih]
      apply congrArg₂ PrimitivePoint.mk
      · exact (Data.Gaussian.Basic.conj_add _ _).symm
      · rfl

/-- The actual indexed walk value obeys the paid magnitude bound scaled by its squared edge count. -/
private theorem word_bound {differential : Differential genus} (fixed :
  FaceMagnitudeBank domains differential)
    {stage : Nat} {shared : FacePrimitiveBank differential stage domains} (readings :
      TriangleReadings shared current.mesh)
    (later : fixed.index ≤ stage) {start finish : Canonical} (walk : Walks.Walk next.bank.grid start
      finish) (sheet : Fin 2) :
    Basic.normSq (SewingRetraction.wordValue (CanonicalEdgeValues.edgeValuation current.mesh
      readings.values) (current.edges.indexedEdges current.vertices walk sheet)) ≤
      (walk.edgeCount : Rational)^2 * (4 * fixed.bound) := by
  let retainedMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh current.mesh) fixed later readings
  let observation := WordObservations.realize retainedMagnitude (current.edges.indexedEdges current.vertices walk sheet)
  have cached := observation.bounded
  change Basic.normSq observation.total ≤ observation.bound at cached
  rw [observation.total_readback, observation.bound_readback, WordObservations.BoundSpecification] at cached
  change Basic.normSq (SewingRetraction.wordValue (CanonicalEdgeValues.edgeValuation
    current.mesh readings.values) (current.edges.indexedEdges current.vertices walk sheet)) ≤
    ((current.edges.indexedEdges current.vertices walk sheet).length : Rational) ^ 2 * (4 * fixed.bound)
      at cached
  rw [current.edges.indexedEdges_length] at cached
  exact cached
/-- The retained common exterior-lap magnitude ceiling is nonnegative. -/
private theorem magnitude_nonnegative (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential) :
    0 ≤ (next.bank.exterior.edgeCount : Rational)^2 * (4 * max leftFixed.bound rightFixed.bound) :=
  Arithmetic.mul_nonneg_direct (Arithmetic.pow_nonneg_direct
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 2)
    (Arithmetic.mul_nonneg_direct (by decide) (leftFixed.nonnegative.trans
      (Basic.le_max_left _ _)))

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateExteriorLapRequest.ExteriorLapRequest

variable {leftFixed : FaceMagnitudeBank domains
  leftDifferential} {rightFixed : FaceMagnitudeBank
  domains rightDifferential}
  {error : Rational}
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateExteriorLapRequest.ExteriorLapRequest

/-- Twice either lap approximates the actual doubled contour. The two-sheet total pays its cross term; no zero-area
assertion is used. -/
theorem conjugate_odd_accurate (request : LapRequest.ExteriorLapRequest leftFixed rightFixed error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank current.mesh) (rightReadings :
      TriangleReadings rightBank current.mesh)
    (later : request.index ≤ stage) (degree : curve.polynomial.natDegree = 2 * genus + 1) (sheet : Fin 2) :
    let value := fun edge => (⟨Data.Gaussian.Basic.conj (CanonicalEdgeValues.edgeValuation current.mesh
      leftReadings.values edge),
      CanonicalEdgeValues.edgeValuation current.mesh rightReadings.values edge⟩ : Stokes.PrimitivePoint)
    let walk := next.bank.exterior
    let lap := PairedIncrementArea.area ((current.edges.indexedEdges current.vertices walk sheet).map value)
    Basic.normSq (lap + lap - PairedIncrementArea.area
      ((current.edges.indexedEdges current.vertices (walk.append walk) 0).map value)) ≤ error := by
  intro value walk lap
  have polygonLater := (Data.Nat.Order.le_max_left _ _).trans later
  have totalLater := (Data.Nat.Order.le_max_right _ _).trans later
  have fixedLater := request.polygons.fixed_later polygonLater
  have leftTotal := request.leftTotal.accurate leftReadings ((Data.Nat.Order.le_max_left _ _).trans totalLater)
  have rightTotal := request.rightTotal.accurate rightReadings ((Data.Nat.Order.le_max_right _ _).trans totalLater)
  let words := fun sheet => current.edges.indexedEdges current.vertices walk sheet
  let totals := fun sheet => PairedIncrementArea.total ((words sheet).map value)
  let areas := fun sheet => PairedIncrementArea.area ((words sheet).map value)
  have magnitudeNonnegative : 0 ≤ request.magnitude := request.magnitude_eq ▸
    magnitude_nonnegative
    leftFixed rightFixed
  have bounded : PrimitivePoint.Bounded (totals 0) request.magnitude := by
    dsimp only [totals, value]
    rw [total_readback,
      request.magnitude_eq]
    constructor
    · have h := (Basic.normSq_conj _).trans_le
        ((word_bound leftFixed
          leftReadings fixedLater.1 walk 0).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left
            leftFixed.bound rightFixed.bound) (by decide))
          (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 2)))
      change Basic.LessEqual _ _ at h ⊢
      simp only [Basic.normSq_eq_canonical, -eq_self, -iff_self] at h
      convert h using 1
    · have h := (word_bound
        rightFixed rightReadings fixedLater.2 walk 0).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_right
            leftFixed.bound rightFixed.bound) (by decide))
          (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 2))
      change Basic.LessEqual _ _ at h ⊢
      simp only [Basic.normSq_eq_canonical, -eq_self, -iff_self] at h
      convert h using 1
  have oldBound {point : Canonical} {limit : Rational}
      (h : Canonical.normSq point ≤ limit) :
      Basic.normSq point ≤ limit := by
    change Basic.LessEqual _ _ at h ⊢
    simpa only [Basic.normSq_eq_canonical, -eq_self, -iff_self] using h
  have canonicalBound {point : Canonical} {limit : Rational}
      (h : Basic.normSq point ≤ limit) :
      Canonical.normSq point ≤ limit := by
    change Basic.LessEqual _ _ at h ⊢
    simpa only [Basic.normSq_eq_canonical, -eq_self, -iff_self] using h
  have small : PrimitivePoint.Bounded ((totals 0).add (totals 1)) request.totalTarget := by
    dsimp only [totals, value]
    rw [total_readback,
      total_readback]
    constructor
    · change Canonical.normSq (Data.Gaussian.Basic.conj _ +
        Data.Gaussian.Basic.conj _) ≤ _
      rw [← Data.Gaussian.Basic.conj_add]
      exact canonicalBound ((Basic.normSq_conj _).trans_le leftTotal)
    · exact canonicalBound rightTotal
  have cross : Basic.normSq (Stokes.edgeArea (totals 0) (totals 1)) ≤ error / 4 := by
    have same : Stokes.edgeArea (totals 0) (totals 1) = Stokes.edgeArea (totals 0) ((totals 0).add (totals 1)) := by
      simp only [Stokes.edgeArea, PrimitivePoint.add, -eq_self, -iff_self]
      ring1
    rw [same]
    apply oldBound
    apply (PrimitivePoint.area_bound bounded small).trans
    rw [request.totalTarget_eq]
    exact Weighted.mul_allowance_le
      (Field.div_pos_direct request.positive (by decide : (0 : Rational) < 4)).le
      (Arithmetic.mul_nonneg_direct (by decide) magnitudeNonnegative)
  have opposite := PolygonRequest.conjugate_accurate
    request.polygons leftReadings rightReadings polygonLater (by decide)
  have either : ∀ sheet : Fin 2, Basic.normSq (areas sheet + areas sheet - (areas 0 + areas
    1)) ≤ error / 4 := by
    refine Data.Fin.casesDependent ?_ (Data.Fin.casesDependent ?_ (fun empty => Fin.elim0 empty))
    · change Basic.normSq (areas 0 + areas 0 - (areas 0 + areas 1)) ≤ _
      rw [show areas 0 + areas 0 - (areas 0 + areas 1) = areas 0 - areas 1 by ring1]
      exact opposite
    · change Basic.normSq (areas 1 + areas 1 - (areas 0 + areas 1)) ≤ error / 4
      rw [show areas 1 + areas 1 - (areas 0 + areas 1) = -(areas 0 - areas 1) by ring1,
        Basic.normSq_neg]
      exact opposite
  have double : current.edges.indexedEdges current.vertices (walk.append walk) 0 = words 0 ++ words 1 :=
    (current.edges.indexedEdges_append current.vertices walk walk 0).trans
      (congrArg (fun rest => words 0 ++ rest)
        (congrArg (current.edges.indexedEdges current.vertices walk) (current.exterior_swap_odd degree 0)))
  rw [double, Map.map_append, PairedAreaBlocks.area_append]
  change Basic.normSq (areas sheet + areas sheet - (areas 0 + areas 1 + Stokes.edgeArea
    (totals 0) (totals 1))) ≤ error
  rw [show areas sheet + areas sheet - (areas 0 + areas 1 + Stokes.edgeArea (totals 0) (totals 1)) =
    (areas sheet + areas sheet - (areas 0 + areas 1)) - Stokes.edgeArea (totals 0) (totals 1) by ring1]
  exact ((Bounds.normSq_sub_le_two _ _).trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct (either sheet) cross) (by decide))).trans_eq
      ((by ring1 : 2 * (error / 4 + error / 4) = error / 4 * 4).trans (Fraction.Field.div_mul_cancel_of_ne _ _ (by
        decide)))

/-- Both degree shapes compare the same one-lap polygon with the literal closed exterior component list; no component
area is set to zero. -/
theorem conjugate_accurate (request : LapRequest.ExteriorLapRequest leftFixed rightFixed error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank current.mesh) (rightReadings :
      TriangleReadings rightBank current.mesh)
    (later : request.index ≤ stage) (sheet : Fin 2) :
    let value := fun edge => (⟨Data.Gaussian.Basic.conj (CanonicalEdgeValues.edgeValuation current.mesh
      leftReadings.values edge),
      CanonicalEdgeValues.edgeValuation current.mesh rightReadings.values edge⟩ : Stokes.PrimitivePoint)
    let area := fun word => PairedIncrementArea.area (word.map value)
    let lap := area (current.edges.indexedEdges current.vertices next.bank.exterior sheet)
    Basic.normSq (lap + lap - Sum.Basic.gaussianSum
      (current.exteriorBoundaries.map area)) ≤ error := by
  intro value area lap
  cases shape : curve.degreeShape with
  | odd degree =>
      have estimate :=
        conjugate_odd_accurate
        request leftReadings rightReadings later degree sheet
      simpa only [LiftedPuncturedGrid.exteriorBoundaries, shape, List.map_cons, List.map_nil,
        Sum.Basic.gaussianSum, add_zero, -eq_self, -iff_self] using estimate
  | even _ =>
      have opposite := PolygonRequest.conjugate_accurate
        request.polygons leftReadings rightReadings ((Data.Nat.Order.le_max_left _ _).trans later) (by decide)
      let areas := fun initial => area (current.edges.indexedEdges current.vertices next.bank.exterior initial)
      have quarter : error / 4 ≤ error := by
        apply (Field.div_le_iff_pos (by decide)).mpr
        exact (show error = error * 1 by ring1).le.trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 : Rational) ≤ 4)
            request.positive.le)
      have estimate : ∀ initial : Fin 2, Basic.normSq (areas initial + areas initial -
        (areas 0 + areas 1)) ≤ error := by
        refine Data.Fin.casesDependent ?_ (Data.Fin.casesDependent ?_ (fun empty => Fin.elim0 empty))
        · change Basic.normSq (areas 0 + areas 0 - (areas 0 + areas 1)) ≤ error
          rw [show areas 0 + areas 0 - (areas 0 + areas 1) = areas 0 - areas 1 by ring1]
          exact opposite.trans quarter
        · change Basic.normSq (areas 1 + areas 1 - (areas 0 + areas 1)) ≤ error
          rw [show areas 1 + areas 1 - (areas 0 + areas 1) = -(areas 0 - areas 1) by ring1,
            Basic.normSq_neg]
          exact opposite.trans quarter
      simpa only [LiftedPuncturedGrid.exteriorBoundaries, shape, List.map_cons, List.map_nil,
        Sum.Basic.gaussianSum, add_zero, -eq_self, -iff_self] using estimate sheet

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.ConjugateExteriorLapRequest.ExteriorLapRequest

end
