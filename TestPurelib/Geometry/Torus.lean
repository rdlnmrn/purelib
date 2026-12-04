module

public import TestPurelib.Topology.Surface.Torus
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Surfaces.Triangulation.Realization
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic

import Purelib.Geometry.Surfaces.Triangulation.Face.Isometry
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Holonomy
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Frame
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Rational.Polygon.Turning.Reversal
import Purelib.Polynomial.Dense.Rational.Pair.Path.Affine
import Purelib.Data.Vector.Dependent
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Examples.Geometry.Sphere.Reference
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Surfaces.Triangulation.Turning.Evaluation

/-!
# Intrinsic periodic rational torus

The original periodic grid owns all eighteen ordered triangles and their
paired occurrences. Each face has an actual oriented Euclidean local chart;
the metric checker verifies the original seam quadrances, including periodic
identifications. Its lifted geometric defect total is zero.
-/

namespace TestPurelib.Geometry.Torus

open TestPurelib.Topology
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression Seam)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat

/-- The original Euclidean local metric retained by every periodic torus face. -/
private def form : Gram Rational := Gram.ofCoefficients 1 0 1

/-- The first original triangle in each periodic cell has its positively oriented local coordinate bank. -/
private def firstPoints : VectorData (Point Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then ⟨1, 0⟩ else ⟨1, 1⟩

/-- The second original triangle uses the complementary positively oriented chart in the same unit cell. -/
private def secondPoints : VectorData (Point Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then ⟨0, 0⟩ else if position.val = 1 then ⟨1, 1⟩ else ⟨0, 1⟩

/-- Retain every original periodic face input in its unchanged original ordered occurrence bank. -/
public def inputs : VectorData FaceData 18 := vectorOfFn fun index =>
  if index.val % 2 = 0 then ⟨form, firstPoints⟩ else ⟨form, secondPoints⟩

/-- Each original periodic face passes its own actual metric preparation. -/
private theorem admitted (index : Fin 18) : (Face.prepare Surface.Torus.owner index (inputs index)).Accepted := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  by_cases even : index.val % 2 = 0
  · rewrite [ite_eq_left even]
    change True
    exact True.intro
  · rewrite [ite_eq_right even]
    change True
    exact True.intro

/-- Materialize every original face outcome once from its pointwise admission. -/
private def bank : FaceBank Surface.Torus.owner inputs := FaceBank.ofConditions Surface.Torus.owner inputs admitted

/-- Read the original edge quadrance from its local periodic triangle position. -/
private def quadrance (index : Fin 18) (position : Fin 3) : Rational :=
  if index.val % 2 = 0 then if position.val = 2 then 2 else 1 else if position.val = 0 then 2 else 1

/-- Every original face cache reads that same local coordinate quadrance. -/
private theorem cached_quadrance (index : Fin 18) (position : Fin 3) :
    (bank.get index).quadrances position = quadrance index position := by
  rewrite [(bank.get index).quadrance_readback]
  unfold inputs
  rewrite [vectorOfFn_apply]
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  by_cases even : index.val % 2 = 0
  · rewrite [ite_eq_left even]
    unfold quadrance
    rewrite [ite_eq_left even]
    rcases positions with first | second | third <;> cases ‹position = _› <;> decide
  · rewrite [ite_eq_right even]
    unfold quadrance
    rewrite [ite_eq_right even]
    rcases positions with first | second | third <;> cases ‹position = _› <;> decide

/-- The original paired occurrence tables identify equal local edge quadrances, including periodic seams. -/
private theorem table_matches : ∀ cell : Fin Surface.Torus.owner.internalEdges.length,
    quadrance (Surface.Torus.surface.incidence.corner (.interior cell false)).face
      (Surface.Torus.surface.incidence.corner (.interior cell false)).position =
    quadrance (Surface.Torus.surface.incidence.corner (.interior cell true)).face
      (Surface.Torus.surface.incidence.corner (.interior cell true)).position := by decide

/-- The original periodic paired occurrences have equal actual retained face-cache readings. -/
private theorem matched (cell : Fin Surface.Torus.owner.internalEdges.length) :
    Realization.MatchedEdge Surface.Torus.surface bank cell := by
  unfold Realization.MatchedEdge Realization.edgeQuadrance
  rewrite [cached_quadrance, cached_quadrance]
  exact table_matches cell

/-- Adopt the same original torus face bank and its actual periodic seam equalities. -/
public def realization : Realization Surface.Torus.surface inputs := Realization.ofBank bank matched

/-- The retained original torus realization is the same successful executable procedure result. -/
private theorem original_preparation : Realization.prepare Surface.Torus.surface inputs = .realization realization :=
  Realization.prepare_of_conditions admitted matched

/-- Each original periodic local face keeps the same Euclidean determinant. -/
private theorem parameter (index : Fin 18) : (inputs index).form.determinant = 1 := by
  unfold inputs
  rewrite [vectorOfFn_apply]
  split <;> decide

/-- Retain the original unit-factor bank for the common Gaussian parameter. -/
public def common : CommonParameter realization.bank 1 := CommonParameter.ofConstant (by decide) parameter

/-- The actual intrinsic torus defect total evaluates to the zero lift from its independent Euler count. -/
public theorem total_zero : (Expression.totalContribution (orders := Surface.Torus.orders)
      (realization := realization.bank)).evaluate common =
    Lifted.zero common.positive := by
  have original := common.gaussBonnet (CornerEnumeration.ofManifold Surface.Torus.surface)
  have count : Surface.Torus.owner.eulerCharacteristic = 0 := rfl
  rewrite [count] at original
  exact original

/-- The actual evaluated torus defect has zero signed winding. -/
public theorem total_winding :
    ((Expression.totalContribution (orders := Surface.Torus.orders)
      (realization := realization.bank)).evaluate common).winding = 0 :=
  congrArg Lifted.winding total_zero

/-- The original octahedral reference total has two signed complete turns.

Its own retained corner enumeration and independent Euler count determine the
whole geometric contribution of the original reference face bank.
-/
private theorem sphere_total :
    (Expression.totalContribution (orders := Octahedron.orders)
      (realization := Reference.realization.bank)).evaluate
        Reference.common =
      Lifted.integerTurns Reference.common.positive 2 := by
  have original := Reference.common.gaussBonnet
    Reference.enumeration
  rewrite [Octahedron.euler, Lifted.multiple_fullTurn] at original
  exact original

/-- The actual sphere and torus totals project to the same direction but retain distinct complete lifts. -/
example :
    let sphere := (Expression.totalContribution (orders := Octahedron.orders)
      (realization := Reference.realization.bank)).evaluate
        Reference.common
    let torus := (Expression.totalContribution (orders := Surface.Torus.orders)
      (realization := realization.bank)).evaluate common
    sphere.direction = torus.direction ∧ sphere.winding = 2 ∧ torus.winding = 0 ∧ sphere ≠ torus := by
  dsimp only
  constructor
  · rewrite [sphere_total, total_zero]
    rfl
  constructor
  · exact congrArg Lifted.winding sphere_total
  constructor
  · exact total_winding
  · intro same
    have count := congrArg Lifted.winding same
    rewrite [sphere_total, total_zero] at count
    exact (by decide : ¬(2 : Int) = 0) count

/-- Each original periodic seam constructs an oriented transition from its retained Euclidean edge caches. -/
private def seam (cell : Fin Surface.Torus.owner.internalEdges.length) : Seam common cell := Seam.ofCell common cell

end TestPurelib.Geometry.Torus

namespace TestPurelib.Geometry.Torus.VertexPaths

open TestPurelib.Topology
open Purelib.Topology.Surface.Triangulation (VertexLink Corner)
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Seam)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Lifted Direction)
open Purelib.Geometry.Rational.Plane.Turn.Path (value)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Triangulation (Incidence)
open Purelib.Geometry.Rational.Polygon.Turning (point vertexValue)
open Purelib.Geometry.Rational.Polygon.Turning (Chain)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)

/-- The retained outgoing axis at position zero in each original torus face. -/
def axes (face : Fin 18) : Point Rational := (realization.face face).triangle.edgeVectorAt 0

/-- Original face frames adopt each position-zero quadrance and the same common parameter map. -/
def frames : DependentVector fun face => Gram.Frame (inputs face).form (common.maps.get face) (axes face) :=
  DependentVector.ofFn fun face => common.frame ⟨face, 0⟩

/-- Materialize only the missing mapped corner segments of the original torus faces. -/
def segments : common.FrameSegments axes frames := common.frameSegments axes frames

/-- The actual original vertex-zero link retains its checked cyclic order. -/
theorem link : VertexLink Surface.Torus.surface.incidence 0 (Surface.Torus.orders 0) :=
  Surface.Torus.surface.links 0

/-- The original vertex-zero link is genuinely cyclic. -/
theorem closed : (Surface.Torus.orders 0).closed = true := by decide

/-- The original cut contains its six corners and five adjacency crossings. -/
def path := link.path

/-- The actual original seam bank retains all periodic paired edge transitions. -/
def seamBank : Seam.Bank common := Seam.Bank.ofCommon common

/-- The original cut word keeps the retained corner order and crossing witnesses. -/
def word := Seam.Word.ofPath (common := common) path

/-- Compute each missing forward prefix once in the structural original crossing accumulator. -/
def forward : Seam.Transport.Prefixes seamBank word := Seam.Transport.prefixes seamBank word (fun _ => none) none

/-- Compute only the missing inverse of each retained original prefix. -/
def backward : Seam.Transport.InversePrefixes seamBank word :=
  Seam.Transport.inversePrefixes seamBank word forward (fun _ => none) none

/-- Cache one genuine inverse-prefix frame multiplier per original cut occurrence. -/
def factors : VectorData (Pair Rational 1) (path.crossings.length + 1) := vectorOfFn fun index =>
  Seam.Transport.frameMultiplier seamBank frames (Seam.Transport.pathInverse seamBank path backward index)

/-- Each retained multiplier reads its original inverse transport and original face frames. -/
theorem factor_original (index : Fin (path.crossings.length + 1)) : factors index =
    Seam.Transport.frameMultiplier seamBank frames (Seam.Transport.pathInverse seamBank path backward index) :=
  vectorOfFn_apply _ index

/-- Actual retained frames and inverse isometries certify every cached multiplier nonzero. -/
theorem factor_nonzero (index : Fin (path.crossings.length + 1)) : factors index ≠ 0 := by
  rewrite [factor_original]
  exact Seam.Transport.frameMultiplier_nonzero seamBank frames
    (Seam.Transport.pathInverse seamBank path backward index)

/-- Select the original mapped polynomial at each original corner occurrence. -/
def sourceEdges : VectorData PolynomialEdge (path.crossings.length + 1) := vectorOfFn fun index =>
  (common.frameSegmentAt segments (path.cornerAt index)).edge

/-- The selected polynomial is exactly the same original mapped-segment edge. -/
theorem source_edge (index : Fin (path.crossings.length + 1)) : sourceEdges index =
    (common.frameSegmentAt segments (path.cornerAt index)).edge := vectorOfFn_apply _ index

/-- Adopt the original complete segment comparisons through their exact selected edge identities. -/
def sources : DependentVector fun index => Comparison (sourceEdges index) 1 := DependentVector.ofFn fun index =>
  (common.frameSegmentAt segments (path.cornerAt index)).comparison.cast (source_edge index).symm

/-- Source selection preserves every field of each original independent comparison. -/
theorem source_retained (index : Fin (path.crossings.length + 1)) :
    HEq (sources.get index) (common.frameSegmentAt segments (path.cornerAt index)).comparison := by
  unfold sources
  rewrite [DependentVector.ofFn_get]
  exact Comparison.cast_original _ _

/-- The same retained source scans cover their original whole unit interval. -/
theorem source_unit (index : Fin (path.crossings.length + 1)) :
    (sources.get index).interval.lower = 0 ∧ (sources.get index).interval.upper = 1 := by
  unfold sources
  rewrite [DependentVector.ofFn_get, Comparison.cast_interval]
  exact (common.frameSegmentAt segments (path.cornerAt index)).interval_unit

/-- Exact edge adoption preserves both independently cached endpoint directions. -/
theorem source_readings (index : Fin (path.crossings.length + 1)) :
    (sources.get index).traversal.initial.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.initial.direction ∧
    (sources.get index).traversal.terminal.direction =
      (common.frameSegmentAt segments (path.cornerAt index)).comparison.traversal.terminal.direction := by
  unfold sources
  rewrite [DependentVector.ofFn_get]
  exact ⟨Comparison.cast_initial_direction _ _, Comparison.cast_terminal_direction _ _⟩

/-- Cache the actual quadratic multiplication matrix of each retained inverse-prefix factor. -/
def matrices : VectorData (Matrix2 Rational) (path.crossings.length + 1) := vectorOfFn fun index =>
  ⟨(factors index).re, -1 * (factors index).im, (factors index).im, (factors index).re⟩

/-- Every original nonzero multiplier supplies a genuine invertible image matrix. -/
theorem matrix_invertible (index : Fin (path.crossings.length + 1)) : (matrices index).determinant ≠ 0 := by
  rewrite [matrices, vectorOfFn_apply]
  exact (Comparison.multiplier_determinant_pos common.positive (factors index) (factor_nonzero index)).ne'

/-- Cache each genuinely missing whole reflected image of the SAME original corner polynomial once. -/
def imageEdges : VectorData PolynomialEdge (path.crossings.length + 1) := vectorOfFn fun index =>
  ((sourceEdges index).affine 1 (-1) 0 1).linearImage (matrices index)

/-- The actual cached image coefficients preserve the full reflected original path and inverse-prefix action. -/
theorem image_whole (index : Fin (path.crossings.length + 1)) (time : Rational) :
    value (imageEdges index) 1 time = factors index * value (sourceEdges index) 1 (1 - time) := by
  rewrite [imageEdges, vectorOfFn_apply, matrices, vectorOfFn_apply]
  have actual := Comparison.linearImage_multiply (edge := (sourceEdges index).affine 1 (-1) 0 1)
    (factors index) time
  apply actual.trans
  apply congrArg (fun point : Pair Rational 1 => factors index * point)
  apply Pair.ext
  · change ((sourceEdges index).affine 1 (-1) 0 1).realPart.eval time = (sourceEdges index).realPart.eval (1 - time)
    rewrite [PolynomialEdge.affine_real]
    exact congrArg (sourceEdges index).realPart.eval (by ring1)
  · change ((sourceEdges index).affine 1 (-1) 0 1).imagPart.eval time = (sourceEdges index).imagPart.eval (1 - time)
    rewrite [PolynomialEdge.affine_imaginary]
    exact congrArg (sourceEdges index).imagPart.eval (by ring1)

/-- The supplied cached image starts at the original whole unit boundary. -/
theorem image_start (index : Fin (path.crossings.length + 1)) : (imageEdges index).start = 0 := by
  rewrite [imageEdges, vectorOfFn_apply]
  exact (((sourceEdges index).affine 1 (-1) 0 1).linearImage_endpoints (matrices index)).1

/-- The supplied cached image stops at the original whole unit boundary. -/
theorem image_stop (index : Fin (path.crossings.length + 1)) : (imageEdges index).stop = 1 := by
  rewrite [imageEdges, vectorOfFn_apply]
  exact (((sourceEdges index).affine 1 (-1) 0 1).linearImage_endpoints (matrices index)).2

/-- Reflection retains every original covered unit time, with its signed speed kept separately. -/
theorem image_mapped (index : Fin (path.crossings.length + 1)) (time : Rational)
    (inside : (⟨0, 1, by decide⟩ : Interval.Bounds).Contains time) :
    (sources.get index).interval.Contains (1 - time) := by
  change (sources.get index).interval.lower ≤ 1 - time ∧ 1 - time ≤ (sources.get index).interval.upper
  rewrite [(source_unit index).1, (source_unit index).2]
  exact ⟨Arithmetic.sub_nonneg_direct inside.2,
    Arithmetic.le_of_sub_nonneg_direct (inside.1.trans_eq (by ring1))⟩

/-- The actual cached whole image has the retained matrix's first coefficient row. -/
theorem image_real (index : Fin (path.crossings.length + 1)) (time : Rational) :
    (imageEdges index).realPart.eval time =
      (matrices index).a * (sourceEdges index).realPart.eval (1 - time) +
      (matrices index).b * (sourceEdges index).imagPart.eval (1 - time) := by
  have actual := congrArg (fun point : Pair Rational 1 => point.re) (image_whole index time)
  change (imageEdges index).realPart.eval time =
    (factors index).re * (sourceEdges index).realPart.eval (1 - time) -
      1 * (factors index).im * (sourceEdges index).imagPart.eval (1 - time) at actual
  rewrite [matrices, vectorOfFn_apply]
  exact actual.trans (by change _ = (factors index).re * (sourceEdges index).realPart.eval (1 - time) +
    (-1 * (factors index).im) * (sourceEdges index).imagPart.eval (1 - time); ring1)

/-- The actual cached whole image has the retained matrix's second coefficient row. -/
theorem image_imaginary (index : Fin (path.crossings.length + 1)) (time : Rational) :
    (imageEdges index).imagPart.eval time =
      (matrices index).c * (sourceEdges index).realPart.eval (1 - time) +
      (matrices index).d * (sourceEdges index).imagPart.eval (1 - time) := by
  have actual := congrArg (fun point : Pair Rational 1 => point.im) (image_whole index time)
  rewrite [matrices, vectorOfFn_apply]
  exact actual.trans (by change (factors index).re * (sourceEdges index).imagPart.eval (1 - time) +
    (factors index).im * (sourceEdges index).realPart.eval (1 - time) = _; ring1)

/-- Scan each missing cached reflected polynomial using its original source clearance and genuine inverse factor. -/
def images : DependentVector fun index => Comparison (imageEdges index) 1 := DependentVector.ofFn fun index =>
  (sources.get index).compareReflectedImageOfValues (matrices index) (matrix_invertible index)
    (imageEdges index) ⟨0, 1, by decide⟩ 1 (image_start index).symm (image_stop index).symm
    (image_mapped index) (fun time _ => image_real index time) (fun time _ => image_imaginary index time) (by decide)

/-- The independent image scanner keeps its complete original whole interval. -/
theorem image_unit (index : Fin (path.crossings.length + 1)) :
    (images.get index).interval.lower = 0 ∧ (images.get index).interval.upper = 1 := by
  unfold images
  rewrite [DependentVector.ofFn_get, Comparison.compareReflectedImageOfValues_interval]
  exact ⟨rfl, rfl⟩

/-- The actual image traversal is the inverse full lift of its retained original corner scan. -/
theorem image_turn (index : Fin (path.crossings.length + 1)) :
    (images.get index).traversal.turn = (sources.get index).traversal.turn.inverse := by
  have actual := Comparison.reflected_multiply_readings (sources.get index) (images.get index)
    (by rewrite [(image_unit index).1, (image_unit index).2]; decide) 1
    (by rewrite [(image_unit index).1, (source_unit index).2]; decide)
    (by rewrite [(image_unit index).2, (source_unit index).1]; decide)
    (factors index) (factor_nonzero index) (fun time _ => image_whole index time)
  exact actual.2.2.1

/-- The included forty-five-degree ray is normalized in the same original Gaussian parameter. -/
def eighth : Lifted 1 := Lifted.positiveTurn common.positive (Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide))

/-- The included quarter-turn ray retains the same original Gaussian parameter. -/
def quarter : Lifted 1 := Lifted.positiveTurn common.positive (Direction.ofPair (⟨0, 1⟩ : Pair Rational 1) (by decide))

/-- Each actual original torus corner reads its true angle from the unchanged local metric cache. -/
theorem corner_value (index : Fin (path.crossings.length + 1)) : common.corner (path.cornerAt index) =
    if index.val = 1 ∨ index.val = 4 then quarter else eighth := by
  have finite : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 :=
    (by decide : ∀ selected : Fin 6, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨
      selected = 4 ∨ selected = 5) index
  rcases finite with h | h | h | h | h | h
  all_goals cases h
  all_goals apply common.corner_eq_of_pair
  all_goals rfl

/-- The adopted original scanner reads the same full original corner lift. -/
theorem source_turn (index : Fin (path.crossings.length + 1)) :
    (sources.get index).traversal.turn = common.corner (path.cornerAt index) := by
  unfold sources
  rewrite [DependentVector.ofFn_get, Comparison.cast_turn]
  exact common.frameSegmentAt_turn segments (path.cornerAt index)

/-- The three-eighths projected direction is retained for a closed scalar composition. -/
def threeEighths : Lifted 1 := Lifted.positiveTurn common.positive
  (Direction.ofPair (⟨-1, 1⟩ : Pair Rational 1) (by decide))

/-- The five-eighths projected direction is retained for a closed scalar composition. -/
def fiveEighths : Lifted 1 := Lifted.positiveTurn common.positive
  (Direction.ofPair (⟨-1, -1⟩ : Pair Rational 1) (by decide))

/-- The seven-eighths projected direction is retained for a closed scalar composition. -/
def sevenEighths : Lifted 1 := Lifted.positiveTurn common.positive
  (Direction.ofPair (⟨1, -1⟩ : Pair Rational 1) (by decide))

/-- The actual normalized quarter and eighth directions compose with their computed zero carry. -/
theorem quarter_eighth : Lifted.compose quarter eighth = threeEighths := by
  apply Lifted.ext
  · apply Direction.ext
    rfl
  · rfl

/-- The actual three-eighths prefix reaches the negative-real ray with its computed carry. -/
theorem eighth_three : Lifted.compose eighth threeEighths = Lifted.halfTurn common.positive := by
  apply Lifted.ext
  · apply Direction.ext
    rfl
  · rfl

/-- The actual half-turn prefix reaches five eighths with its computed carry. -/
theorem eighth_half : Lifted.compose eighth (Lifted.halfTurn common.positive) = fiveEighths := by
  apply Lifted.ext
  · apply Direction.ext
    rfl
  · rfl

/-- The actual five-eighths prefix reaches seven eighths with its computed carry. -/
theorem quarter_five : Lifted.compose quarter fiveEighths = sevenEighths := by
  apply Lifted.ext
  · apply Direction.ext
    rfl
  · rfl

/-- The final actual eighth crosses the cut exactly once and retains the signed full turn. -/
theorem eighth_seven : Lifted.compose eighth sevenEighths = Lifted.fullTurn common.positive := by
  apply Lifted.ext
  · apply Direction.ext
    rfl
  · rfl

/-- The original six local metric angles compose to one genuine full turn. -/
theorem corner_sum : Lifted.sum common.positive (fun index => common.corner (path.cornerAt index))
    (List.ofFn fun index : Fin (path.crossings.length + 1) => index) = Lifted.fullTurn common.positive := by
  have same := Lifted.sum_congr common.positive (List.ofFn fun index : Fin (path.crossings.length + 1) => index)
    (fun index => common.corner (path.cornerAt index))
    (fun index => if index.val = 1 ∨ index.val = 4 then quarter else eighth) (fun index _ => corner_value index)
  apply same.trans
  change Lifted.compose eighth (Lifted.compose quarter (Lifted.compose eighth (Lifted.compose eighth
    (Lifted.compose quarter (Lifted.compose eighth (Lifted.zero common.positive)))))) = _
  rewrite [Lifted.compose_zero, quarter_eighth, eighth_three, eighth_half, quarter_five, eighth_seven]
  rfl

/-- The actual original endpoint pair is read from the retained mapped corner segment. -/
def originalPoints (index : Fin (path.crossings.length + 1)) : Canonical × Canonical :=
  let actual := common.frameSegmentAt segments (path.cornerAt index)
  (actual.first, actual.last)

/-- The exact scalar orientation proposition keeps endpoint projections outside elaborator conversion. -/
def EndpointOrientation (points : Canonical × Canonical) : Prop :=
  0 < points.1.re * points.2.im - points.1.im * points.2.re

/-- Each actual retained endpoint pair has positive determinant from its original triangle and original frame. -/
theorem original_orientation (index : Fin (path.crossings.length + 1)) :
    EndpointOrientation (originalPoints index) :=
  (common.frameSegmentAt segments (path.cornerAt index)).orientation
    (frames.get (path.cornerAt index).face).oriented

/-- The actual reflected image endpoints retain its original inverse-prefix action on both saved rays. -/
def endpoints (index : Fin (path.crossings.length + 1)) : Canonical × Canonical :=
  let q := factors index
  let left : Pair Rational 1 := q * ⟨(originalPoints index).2.re, (originalPoints index).2.im⟩
  let right : Pair Rational 1 := q * ⟨(originalPoints index).1.re, (originalPoints index).1.im⟩
  (⟨left.re, left.im⟩, ⟨right.re, right.im⟩)

/-- Actual whole reflected coefficient tables are affine between those same original transformed endpoints. -/
theorem affine_value (index : Fin (path.crossings.length + 1)) (time : Rational) :
    value (imageEdges index) 1 time =
      (⟨(endpoints index).1.re + time * ((endpoints index).2.re - (endpoints index).1.re),
        (endpoints index).1.im + time * ((endpoints index).2.im - (endpoints index).1.im)⟩ : Pair Rational 1) := by
  have whole := image_whole index time
  rewrite [source_edge, (common.frameSegmentAt segments (path.cornerAt index)).value_eq] at whole
  exact whole.trans (by
    apply Pair.ext
    · change (factors index).re * ((originalPoints index).1.re + (1 - time) *
        ((originalPoints index).2.re - (originalPoints index).1.re)) -
        1 * (factors index).im * ((originalPoints index).1.im + (1 - time) *
          ((originalPoints index).2.im - (originalPoints index).1.im)) = _
      dsimp only [endpoints, Pair.mul_re]
      ring1
    · change (factors index).re * ((originalPoints index).1.im + (1 - time) *
        ((originalPoints index).2.im - (originalPoints index).1.im)) +
        (factors index).im * ((originalPoints index).1.re + (1 - time) *
          ((originalPoints index).2.re - (originalPoints index).1.re)) = _
      dsimp only [endpoints, Pair.mul_im]
      ring1)

/-- Positive original orientation and the actual nonzero inverse factor derive reflected endpoint independence. -/
theorem independent (index : Fin (path.crossings.length + 1)) :
    (endpoints index).1.re * (endpoints index).2.im -
      (endpoints index).1.im * (endpoints index).2.re ≠ 0 := by
  have positive := Arithmetic.mul_pos_direct (Pair.norm_pos common.positive (factors index) (factor_nonzero index))
    (original_orientation index)
  have scalar : Pair.norm (factors index) * ((originalPoints index).1.re * (originalPoints index).2.im -
      (originalPoints index).1.im * (originalPoints index).2.re) =
      -((endpoints index).1.re * (endpoints index).2.im - (endpoints index).1.im * (endpoints index).2.re) := by
    dsimp only [endpoints, Pair.norm, Pair.mul_re, Pair.mul_im]
    ring1
  intro zero
  have impossible : (0 : Rational) < 0 := positive.trans_eq
    (scalar.trans ((congrArg (fun x : Rational => -x) zero).trans (by decide)))
  exact (by decide : ¬(0 : Rational) < 0) impossible

/-- Build only the missing normalized segment/scan per actual independent reflected image comparison. -/
def actualSegments : DependentVector fun index => Segment (images.get index).traversal.initial.direction
    (images.get index).traversal.turn := DependentVector.ofFn fun index =>
  Segment.ofNoncollinearComparison (images.get index) (endpoints index).1 (endpoints index).2
    (fun time => congrArg Pair.re (affine_value index time))
    (fun time => congrArg Pair.im (affine_value index time))
    (image_start index) (image_stop index) (independent index)

/-- Every adopted segment retains its original independently scanned terminal direction. -/
theorem products (index : Fin (path.crossings.length + 1)) :
    (actualSegments.get index).product = (images.get index).traversal.terminal.direction := by
  unfold actualSegments
  rewrite [DependentVector.ofFn_get]
  exact Segment.ofNoncollinearComparison_product _ _ _ _ _ _ _ _

/-- Assemble the original six-corner cut with meeting derived from actual crossing and inverse-prefix caches. -/
def actualPath := Seam.Filling.reversedPath seamBank frames segments path forward backward factors factor_original
  sourceEdges sources source_unit source_readings imageEdges images image_unit image_whole
  actualSegments products none

/-- The same ordered independently scanned image word has its derived negative full turn. -/
theorem image_sum : Lifted.sum common.positive (fun index => (images.get index).traversal.turn)
    (List.ofFn fun index : Fin (path.crossings.length + 1) => index) =
    Lifted.integerTurns common.positive (-1) := by
  have same := Lifted.sum_congr common.positive (List.ofFn fun index : Fin (path.crossings.length + 1) => index)
    (fun index => (images.get index).traversal.turn)
    (fun index => (common.corner (path.cornerAt index)).inverse)
    (fun index _ => (image_turn index).trans (congrArg Lifted.inverse (source_turn index)))
  exact same.trans ((Lifted.inverse_sum common.positive
    (fun index => common.corner (path.cornerAt index)) _).symm.trans
      ((congrArg Lifted.inverse corner_sum).trans (Lifted.inverse_integerTurns common.positive 1)))

/-- The actual original normalized coordinate chain retains the negative full lifted turn. -/
theorem full_turn : actualPath.chain.turn = Lifted.integerTurns common.positive (-1) :=
  actualPath.chain_turn.trans image_sum

/-- The derived full-turn projection genuinely closes this original six-corner realization. -/
theorem terminal_direction : actualPath.terminal = (images.get 0).traversal.initial.direction := by
  have actual := actualPath.terminal_eq
  rewrite [image_sum] at actual
  exact actual.trans (Direction.multiply_one common.positive _)

/-- The original retained geometric point word closes at its actual initial point. -/
theorem closed_points : Polygon.Chain.terminal (point (images.get 0).traversal.initial.direction) actualPath.points =
    point (images.get 0).traversal.initial.direction :=
  actualPath.terminal_point.trans (congrArg point terminal_direction)

/-- The original chain's independently computed crossing count is the signed integer read from its full lift. -/
theorem crossing_count : actualPath.chain.crossings = -1 := by
  have actual := actualPath.chain.turn_of_closed
    (congrArg (vertexValue coordinatePolynomial 1) closed_points)
  have count := congrArg Lifted.winding actual
  rewrite [full_turn] at count
  exact count.symm

/-- The independently defined raw winding of the same original point word is minus four. -/
theorem raw_winding : Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial
    (point (images.get 0).traversal.initial.direction) actualPath.points = -4 := by
  have actual := actualPath.chain.raw_eq_four_mul_of_closed closed_points
  rewrite [full_turn] at actual
  exact actual.trans (by decide)

/-- Adopt the actual final forward prefix as the same original complete six-corner cut transport. -/
def cutForward : Seam.Transport seamBank word :=
  Seam.Transport.fromPrefix seamBank (Seam.Word.prefixAt word (Fin.last word.crossings.length)) word
    (Seam.Word.prefixAt_last word) (forward.get (Fin.last word.crossings.length))

/-- The original closed link supplies its actual last-to-first crossing witness. -/
def closing := Incidence.Crossing.ofSuccessor Surface.Torus.surface.incidence (link.successor_last_of_closed closed)

/-- Append just the missing original closing crossing to the retained cut transport. -/
def holonomy : Seam.Transport seamBank (Seam.Word.ofPath (common := common) (link.closedPath closed)) :=
  (cutForward.append seamBank (Seam.Transport.ofCrossing seamBank closing)).castWord
    (Seam.Word.ofPath_closedPath link closed).symm

/-- Retain the actual inverse of that same original closed-link holonomy once. -/
def holonomyInverse := holonomy.reverse seamBank

/-- The genuine terminal action preserves the original inverse holonomy instead of assuming closing. -/
theorem holonomy_endpoint : actualPath.terminal = Direction.multiply common.positive
    (Direction.ofPair (Seam.Transport.frameMultiplier seamBank frames holonomyInverse)
      (Seam.Transport.frameMultiplier_nonzero seamBank frames holonomyInverse))
    (images.get 0).traversal.initial.direction :=
  Seam.Filling.reversedPath_link_terminal seamBank frames segments link closed forward backward factors factor_original
    sourceEdges sources source_unit source_readings imageEdges images image_unit image_whole
    actualSegments products none cutForward holonomy holonomyInverse

/-- This actual flat link has identity projected holonomy while retaining a nonzero signed full turn. -/
theorem projected_holonomy : Direction.ofPair (Seam.Transport.frameMultiplier seamBank frames holonomyInverse)
    (Seam.Transport.frameMultiplier_nonzero seamBank frames holonomyInverse) = Direction.one := by
  apply Direction.multiply_right_cancel common.positive _ _ (images.get 0).traversal.initial.direction
  exact holonomy_endpoint.symm.trans (terminal_direction.trans (Direction.one_multiply common.positive _).symm)

/-- The original endpoint phases and arbitrary-base crossing carry remain available before closed reduction. -/
example := actualPath.chain.raw_eq

/-- The same original retained normalized scans give the full base-dependent crossing-carry law. -/
example := actualPath.crossings_eq_carry

/-- Whole reversal retains the original chain, actual reversed vertex word and independent signed raw reading. -/
def reversed := actualPath.chain.reverse

/-- The retained reversal has the opposite full signed turn. -/
theorem reversed_turn : reversed.turn = Lifted.integerTurns common.positive 1 := by
  have actual := reversed.turn_eq
  change reversed.turn = actualPath.chain.turn.inverse at actual
  rewrite [full_turn] at actual
  exact actual.trans (Lifted.inverse_integerTurns common.positive (-1))

/-- The actual reversed word has positive raw winding four. -/
theorem reversed_raw : Purelib.Polynomial.Winding.Polygon.Basic.chainRaw coordinatePolynomial
    reversed.source reversed.targets = 4 := by
  have actual := reversed.raw_eq
  rewrite [raw_winding] at actual
  exact actual.trans (by decide)

/-- Actual subsequent compared paths compose through the original retained terminal point and full lift. -/
example {remaining : List Purelib.Data.Gaussian.Basic.Canonical}
    (continuation : Chain coordinatePolynomial 1 common.positive
      (Polygon.Chain.terminal (point (images.get 0).traversal.initial.direction) actualPath.points) remaining) :=
  actualPath.chain.turn_append continuation

/-- The selected actual occurrence vector is exactly the original six-corner cyclic order, without repetition. -/
theorem occurrence_order : (List.ofFn fun index : Fin (path.crossings.length + 1) => path.cornerAt index) =
    (Surface.Torus.orders 0).corners := rfl

/-- Each original frame getter adopts the original common-map and saved position-zero quadrance. -/
theorem frame_original (face : Fin 18) : frames.get face = common.frame ⟨face, 0⟩ :=
  DependentVector.ofFn_get _ face

/-- Each cached image polynomial is the actual once-computed reflected original table and matrix image. -/
theorem image_edge_original (index : Fin (path.crossings.length + 1)) : imageEdges index =
    ((sourceEdges index).affine 1 (-1) 0 1).linearImage (matrices index) := vectorOfFn_apply _ index

/-- The image scan factory consumes its already cached polynomial and the same original source comparison. -/
theorem image_scan_original (index : Fin (path.crossings.length + 1)) : images.get index =
    (sources.get index).compareReflectedImageOfValues (matrices index) (matrix_invertible index)
      (imageEdges index) ⟨0, 1, by decide⟩ 1 (image_start index).symm (image_stop index).symm
      (image_mapped index) (fun time _ => image_real index time) (fun time _ => image_imaginary index time)
      (by decide) := DependentVector.ofFn_get _ index

/-- The segment factory retains the independent image comparison as its original source operand. -/
theorem actual_segment_original (index : Fin (path.crossings.length + 1)) : actualSegments.get index =
    Segment.ofNoncollinearComparison (images.get index) (endpoints index).1 (endpoints index).2
      (fun time => congrArg Pair.re (affine_value index time))
      (fun time => congrArg Pair.im (affine_value index time))
      (image_start index) (image_stop index) (independent index) := DependentVector.ofFn_get _ index

/-- The original full cut transport is the actual selected final prefix through exact word adoption. -/
theorem cut_forward_original : HEq cutForward (forward.get (Fin.last word.crossings.length)) :=
  Seam.Transport.fromPrefix_original seamBank _ word (Seam.Word.prefixAt_last word) _

/-- The constructed closed-link transport appends only the missing original closing crossing. -/
theorem holonomy_original : holonomy =
    (cutForward.append seamBank (Seam.Transport.ofCrossing seamBank closing)).castWord
      (Seam.Word.ofPath_closedPath link closed).symm := rfl

/-- The reversal retains the complete actual original chain and every original normalized comparison. -/
theorem reversed_original : reversed.original = actualPath.chain := rfl

/-- Projected identity is distinct from the actual negative full turn of this original closed geometric path. -/
theorem nonzero_lift : actualPath.chain.turn ≠ Lifted.zero common.positive := by
  intro zero
  have count := congrArg Lifted.winding zero
  rewrite [full_turn] at count
  exact (by decide : ¬(-1 : Int) = 0) count

/-- Every original image scan retains its whole-interval strict clearance, independently of its endpoints. -/
example (index : Fin (path.crossings.length + 1)) := (images.get index).retained_clearance.lower

/-- The retained whole-path floor is strictly positive in the actual image scanner. -/
example (index : Fin (path.crossings.length + 1)) := (images.get index).retained_clearance.positive

end TestPurelib.Geometry.Torus.VertexPaths
