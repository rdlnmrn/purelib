module

public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
public import Purelib.Topology.Surface.Triangulation.Euler
public import Purelib.Data.Rat.Fraction
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
import Purelib.Algebra.NatCast
import Purelib.Algebra.Ring.IntCast
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-! # Signed rational period observations on the actual ordered occurrences of an atlas -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces

open Purelib.Data renaming Vector → VectorData
open Purelib.Algebra
open Purelib.Algebra.Ring
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

set_option genInjectivity false in
/-- Original signed rational observations measured in full-turn units.

Each side and sector observation is indexed by its actual occurrence.
The scalar inventory admits separate local numerical models on the faces.
-/
public structure PeriodSamples (surface : Manifold gluing orders) where
  /-- The original signed Gaussian curvature observation on each face. -/
  curvature : Fin faceCount → Rational
  /-- The original directed intrinsic geodesic observation on each side. -/
  geodesic : Corner owner → Rational
  /-- The original interior sector angle observation at each corner. -/
  sector : Corner owner → Rational

namespace PeriodSamples

variable {surface : Manifold gluing orders}

/-- Sum the displayed rational readings in their original occurrence order. -/
public abbrev readSum {α : Type} (word : List α) (read : α → Rational) := (word.map read).sum

/-- The original face balance residual compares curvature and geodesic readings with the observed excess. -/
@[expose] public def faceResidual (saved : PeriodSamples surface) (face : Fin faceCount) : Rational :=
  saved.curvature face + ((Corner.faceEnumeration owner face).map saved.geodesic).sum + 1 / 2 -
    ((Corner.faceEnumeration owner face).map saved.sector).sum

/-- The two original oriented geodesic readings give the residual at an original internal edge. -/
public def seamResidual (saved : PeriodSamples surface) (pair : Corner owner × Corner owner) : Rational :=
  saved.geodesic pair.1 + saved.geodesic pair.2

/-- Read the seam residual from its two exact original signed geodesic side observations. -/
public theorem seamResidual_eq (saved : PeriodSamples surface) (pair : Corner owner × Corner owner) :
    saved.seamResidual pair = saved.geodesic pair.1 + saved.geodesic pair.2 := by
  unfold seamResidual
  rfl

/-- A full turn for a closed link or half a turn for an open link gives its original signed defect. -/
public def vertexDefect (saved : PeriodSamples surface) (vertex : Fin vertexCount) : Rational :=
  (Expression.unitWeight (orders := orders) vertex : Rational) / 2 -
    readSum (orders vertex).corners saved.sector

/-- A closed vertex's exact defect is one turn minus the sum over its original ordered sectors. -/
public theorem vertexDefect_of_closed (saved : PeriodSamples surface) (vertex : Fin vertexCount)
    (closed : (orders vertex).closed = true) :
    saved.vertexDefect vertex = 1 - ((orders vertex).corners.map saved.sector).sum := by
  unfold vertexDefect Expression.unitWeight
  rw [closed]
  change ((2 : Int) : Rational) / 2 - _ = _
  rw [show ((2 : Int) : Rational) / 2 = 1 by decide +kernel]

/-- The total signed Gaussian observation uses all original faces. -/
@[expose] public def area (saved : PeriodSamples surface) : Rational :=
  readSum (List.ofFn fun face : Fin faceCount => face) saved.curvature

/-- The smooth boundary observation uses the original unpaired directed sides. -/
public def smooth (saved : PeriodSamples surface) : Rational :=
  readSum surface.incidence.boundaryCorners saved.geodesic

/-- Only the original boundary links contribute a vertex turn to the physical boundary. -/
public def corners (saved : PeriodSamples surface) : Rational :=
  readSum surface.boundaryVertices saved.vertexDefect

/-- The original three signed observations in full-turn units. -/
@[expose] public def total (saved : PeriodSamples surface) : Rational :=
  saved.area + saved.smooth + saved.corners

/-- Subtraction distributes through the same original list of rational readings. -/
private theorem readSum_sub {α : Type} (word : List α) (first last : α → Rational) :
    readSum word (fun item => first item - last item) = readSum word first - readSum word last := by
  have negative : readSum word (fun item => last item * -1) = readSum word last * -1 :=
    Rat.Linear.sum_mul_right last (-1) word
  have canonical := Rat.Linear.sum_congr (fun item => first item - last item)
    (fun item => first item + last item * -1) word (fun _ _ => by ring1)
  change (word.map (fun item => first item - last item)).sum = (word.map first).sum - (word.map last).sum
  change (word.map (fun item => last item * -1)).sum = (word.map last).sum * -1 at negative
  rw [canonical, Rat.Linear.sum_add, negative]
  ring1

/-- A constant reading contributes exactly once for each original observation slot. -/
private theorem readSum_constant {α : Type} (word : List α) (constant : Rational) :
    readSum word (fun _ => constant) = (word.length : Rational) * constant := by
  induction word with
  | nil => change (0 : Rational) = 0 * constant; ring1
  | cons _ tail previous =>
    change constant + readSum tail (fun _ => constant) = ((tail.length + 1 : Nat) : Rational) * constant
    rw [previous, NatCast.add, Nat.cast_one]
    ring1

/-- Rational casting preserves the sum of the actual integer topological weights. -/
private theorem readSum_int {α : Type} (word : List α) (weight : α → Int) :
    readSum word (fun item => (weight item : Rational)) = ((word.map weight).foldr Int.add 0 : Int) := by
  induction word with
  | nil => rfl
  | cons item tail previous =>
    change (weight item : Rational) + readSum tail (fun entry => (weight entry : Rational)) =
      ((weight item + (tail.map weight).foldr Int.add 0 : Int) : Rational)
    rw [previous, IntCast.add]

/-- The original Euler count is extracted from the actual checked links, independently of observations. -/
private theorem weight_euler (surface : Manifold gluing orders) :
    readSum (List.ofFn fun vertex : Fin vertexCount => vertex)
      (fun vertex => (Expression.unitWeight (orders := orders) vertex : Rational) / 2) -
        (faceCount : Rational) / 2 = (owner.eulerCharacteristic : Rational) := by
  let word := List.ofFn fun vertex : Fin vertexCount => vertex
  let weight := Expression.unitWeight (orders := orders)
  have sum := Expression.unitWeight_sum (orders := orders) word
  change (word.map weight).foldr Int.add 0 = 2 * (surface.interiorVertices.length : Int) +
    (surface.boundaryVertices.length : Int) at sum
  have count := congrArg (fun value : Int => (value : Rational)) surface.weighted_vertex_face_count
  have half : (2 : Rational) * (2 : Rational)⁻¹ = 1 := by decide +kernel
  change readSum word (fun vertex => (weight vertex : Rational) / 2) - (faceCount : Rational) / 2 = _
  simp only [Field.div_eq_mul_inv_direct, readSum]
  rw [Rat.Linear.sum_mul_right]
  change readSum word (fun vertex => (weight vertex : Rational)) * (2 : Rational)⁻¹ -
    (faceCount : Rational) * (2 : Rational)⁻¹ = _
  rw [readSum_int, sum]
  have form : (↑(2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) : Rational) -
      (faceCount : Rational) = (2 : Rational) * (owner.eulerCharacteristic : Rational) := by
    simpa only [IntCast.sub, Fraction.Cast.intCast_mul_direct, Int.cast_natCast, Int.cast_ofNat] using count
  calc
    _ = ((↑(2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) : Rational) -
        (faceCount : Rational)) * (2 : Rational)⁻¹ := by ring1
    _ = _ := by
      rw [form]
      calc
        _ = (owner.eulerCharacteristic : Rational) * ((2 : Rational) * (2 : Rational)⁻¹) := by ring1
        _ = _ := by rw [half, Field.mul_one_direct]

/-- The finite sum of actual paired sides is the sum of their two readings in every original pair. -/
private theorem pair_sum (saved : PeriodSamples surface) (pairs : List (Corner owner × Corner owner)) :
    ((pairs.flatMap fun pair => [pair.1, pair.2]).map saved.geodesic).sum = (pairs.map saved.seamResidual).sum := by
  rw [Rat.Linear.flatMap_sum]
  apply Rat.Linear.sum_congr
  intro pair _
  change saved.geodesic pair.1 + (saved.geodesic pair.2 + 0) = _
  unfold seamResidual
  ring1

/-- The actual total residual is the signed sum of the original face, seam, and closed-link residuals.

The permutation of the checked corner inventories accounts for every
occurrence exactly once. The independent Euler identity uses only the
surface's checked topology and the original number of faces.
-/
public theorem total_sub_euler (saved : PeriodSamples surface) :
    saved.total - (owner.eulerCharacteristic : Rational) =
      ((List.ofFn fun face : Fin faceCount => face).map saved.faceResidual).sum -
        (surface.incidence.internalCornerPairs.map saved.seamResidual).sum -
        (surface.interiorVertices.map saved.vertexDefect).sum := by
  let faces := List.ofFn fun face : Fin faceCount => face
  let vertices := List.ofFn fun vertex : Fin vertexCount => vertex
  let sides := surface.incidence.internalCornerPairs.flatMap fun pair => [pair.1, pair.2]
  let joined := surface.incidence.boundaryCorners ++ sides
  have sideSum : readSum faces (fun face => readSum (Corner.faceEnumeration owner face) saved.geodesic) =
      saved.smooth + readSum surface.incidence.internalCornerPairs saved.seamResidual := by
    simp only [readSum]
    rw [← Rat.Linear.flatMap_sum]
    change ((Corner.faceBlocks owner).map saved.geodesic).sum = _
    rw [Rat.Linear.sum_permutation saved.geodesic surface.incidence.corner_occurrence_permutation]
    change (joined.map saved.geodesic).sum = _
    dsimp only [joined, sides]
    rw [Map.map_append, Fold.sum_append Field.zero_add Field.add_assoc, pair_sum]
    rfl
  have sectorSum : readSum vertices (fun vertex => readSum (orders vertex).corners saved.sector) =
      readSum faces (fun face => readSum (Corner.faceEnumeration owner face) saved.sector) := by
    let enumeration := CornerEnumeration.ofManifold surface
    have permutation := enumeration.ordering
    rw [enumeration.vertices_eq, enumeration.faces_eq] at permutation
    simp only [readSum]
    rw [← Rat.Linear.flatMap_sum, ← Rat.Linear.flatMap_sum]
    exact Rat.Linear.sum_permutation saved.sector (permutation.trans (Corner.enumeration_faceBlocks owner))
  have defectSum : readSum vertices saved.vertexDefect =
      saved.corners + readSum surface.interiorVertices saved.vertexDefect := by
    simp only [readSum]
    rw [← Rat.Linear.sum_permutation saved.vertexDefect surface.vertex_permutation]
    rw [Map.map_append, Fold.sum_append Field.zero_add Field.add_assoc]
    unfold corners
    simp only [readSum]
    ring1
  have faceParts : readSum faces saved.faceResidual = saved.area + saved.smooth +
      readSum surface.incidence.internalCornerPairs saved.seamResidual + (faceCount : Rational) * (1 / 2) -
      readSum faces (fun face => readSum (Corner.faceEnumeration owner face) saved.sector) := by
    unfold faceResidual
    rw [readSum_sub]
    simp only [readSum] at sideSum ⊢
    have half : (faces.map (fun _ => (1 / 2 : Rational))).sum = (faceCount : Rational) * (1 / 2) := by
      have count : faces.length = faceCount := OfFn.Basic.length_ofFn
      exact (readSum_constant faces (1 / 2)).trans (congrArg (fun n : Nat => (n : Rational) * (1 / 2)) count)
    rw [Rat.Linear.sum_add, Rat.Linear.sum_add, sideSum, half]
    unfold area
    ring1
  have defects : readSum vertices saved.vertexDefect = (owner.eulerCharacteristic : Rational) +
      (faceCount : Rational) / 2 -
      readSum faces (fun face => readSum (Corner.faceEnumeration owner face) saved.sector) := by
    unfold vertexDefect
    rw [readSum_sub, sectorSum]
    have weights := weight_euler surface
    change readSum vertices (fun vertex => (Expression.unitWeight (orders := orders) vertex : Rational) / 2) -
      (faceCount : Rational) / 2 = _ at weights
    have reverse := congrArg (· + (faceCount : Rational) / 2) weights
    rw [show (readSum vertices (fun vertex => (Expression.unitWeight (orders := orders) vertex : Rational) / 2) -
        (faceCount : Rational) / 2) + (faceCount : Rational) / 2 =
          readSum vertices (fun vertex => (Expression.unitWeight (orders := orders) vertex : Rational) / 2) by ring1]
      at reverse
    rw [reverse]
  change saved.total - (owner.eulerCharacteristic : Rational) = readSum faces saved.faceResidual -
    readSum surface.incidence.internalCornerPairs saved.seamResidual -
      readSum surface.interiorVertices saved.vertexDefect
  rw [faceParts]
  have link := defectSum.symm.trans defects
  simp only [Field.div_eq_mul_inv_direct] at link
  unfold total
  calc
    _ = saved.area + saved.smooth +
        (saved.corners + readSum surface.interiorVertices saved.vertexDefect) -
        (owner.eulerCharacteristic : Rational) - readSum surface.interiorVertices saved.vertexDefect := by ring1
    _ = _ := by rw [link]; simp only [Field.div_eq_mul_inv_direct]; ring1

/-- The sum of absolute residuals is an allowance on the actual signed total. -/
public def allowance (saved : PeriodSamples surface) : Rational :=
  readSum (List.ofFn fun face : Fin faceCount => face) (fun face => Fraction.abs (saved.faceResidual face)) +
    readSum surface.incidence.internalCornerPairs (fun seam => Fraction.abs (saved.seamResidual seam)) +
    readSum surface.interiorVertices (fun vertex => Fraction.abs (saved.vertexDefect vertex))

/-- The allowance reads the three original residual inventories in their stored order. -/
public theorem allowance_eq (saved : PeriodSamples surface) :
    saved.allowance =
      ((List.ofFn fun face : Fin faceCount => face).map fun face => Fraction.abs (saved.faceResidual face)).sum +
        (surface.incidence.internalCornerPairs.map fun seam => Fraction.abs (saved.seamResidual seam)).sum +
        (surface.interiorVertices.map fun vertex => Fraction.abs (saved.vertexDefect vertex)).sum := by
  unfold allowance
  rfl

/-- The absolute value of one original signed fold is bounded by its absolute fold. -/
private theorem abs_readSum_le {α : Type} (word : List α) (read : α → Rational) :
    Fraction.abs (readSum word read) ≤ readSum word (fun item => Fraction.abs (read item)) := by
  induction word with
  | nil => change Fraction.abs (0 : Rational) ≤ 0; decide +kernel
  | cons item tail previous =>
    change Fraction.abs (read item + readSum tail read) ≤
      Fraction.abs (read item) + readSum tail (fun entry => Fraction.abs (read entry))
    exact (Bounds.Abs.abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct le_rfl previous)

/-- The absolute difference of two rational readings is bounded by the sum of their absolute values. -/
private theorem abs_sub_le (first last : Rational) :
    Fraction.abs (first - last) ≤ Fraction.abs first + Fraction.abs last := by
  rw [show first - last = first + -last by ring1, ← Bounds.Abs.abs_neg_direct last]
  exact Bounds.Abs.abs_add_le_direct _ _

/-- Every actual atlas sample has its signed Euler error bounded by the original residual allowance. -/
public theorem abs_total_sub_euler_le (saved : PeriodSamples surface) :
    Fraction.abs (saved.total - (owner.eulerCharacteristic : Rational)) ≤ saved.allowance := by
  let face := readSum (List.ofFn fun face : Fin faceCount => face) saved.faceResidual
  let seam := readSum surface.incidence.internalCornerPairs saved.seamResidual
  let vertex := readSum surface.interiorVertices saved.vertexDefect
  rw [saved.total_sub_euler]
  change Fraction.abs (face - seam - vertex) ≤ _
  calc
    _ ≤ Fraction.abs (face - seam) + Fraction.abs vertex := abs_sub_le _ _
    _ ≤ (Fraction.abs face + Fraction.abs seam) + Fraction.abs vertex :=
      Arithmetic.add_le_add_right_direct (abs_sub_le _ _) _
    _ ≤ saved.allowance := Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (abs_readSum_le _ saved.faceResidual)
        (abs_readSum_le _ saved.seamResidual))
      (abs_readSum_le _ saved.vertexDefect)

set_option genInjectivity false in
/-- A paid original reading or the retained allowance that needs further refinement. -/
public inductive Payment (saved : PeriodSamples surface) (request : Request) where
  /-- The calculated allowance pays the request for the original total. -/
  | paid (bound : Rational) (original : bound = saved.allowance) (within : bound ^ 2 < request.targetSq)
      (actual : (saved.total - (owner.eulerCharacteristic : Rational)) ^ 2 < request.targetSq)
  /-- The calculated allowance leaves the original finite request unresolved. -/
  | inconclusive (bound : Rational) (original : bound = saved.allowance) (unpaid : ¬ bound ^ 2 < request.targetSq)

/-- Check the original face, seam and closed-link observations at a positive squared-error request.

The test charges each residual separately before comparing to the target.
An inconclusive result retains the allowance and the same original samples,
so the caller can refine the corresponding chart or seam observations.
-/
public def check (saved : PeriodSamples surface) (request : Request) : Payment saved request := by
  let bound := saved.allowance
  if within : bound ^ 2 < request.targetSq then
    have paid := Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) saved.abs_total_sub_euler_le 2
    rw [Bounds.Abs.abs_sq_direct] at paid
    exact .paid bound rfl within (paid.trans_lt within)
  else
    exact .inconclusive bound rfl within

end PeriodSamples

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces
