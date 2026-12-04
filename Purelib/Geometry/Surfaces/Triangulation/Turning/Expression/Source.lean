module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Global
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Basic
import Purelib.Algebra.Ring.IntCast
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original corner-source incidence readings

The original expression and corner occurrences index arithmetic readings
of retained normalized sources. Vertex defects and face excesses have their
independent Euler coefficient in half units. Face-local half-unit
comparisons give the flat-face specialization. Geometric and integral
interpretations retain their separate local comparison obligations.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : FaceBank owner inputs}

/-- Interpret the same original expression with supplied normalized corner heads and a retained half-unit source.

The arithmetic follows the original expression tree and every displayed
signed occurrence. It constructs only arithmetic readings; it neither
observes another source nor composes unlike quadratic lifted turns.
-/
def sourceReading (halfUnit : CoherentNamed) (heads : Corner owner → CoherentNamed) :
    Expression realization → CoherentNamed
  | .zero => CoherentNamed.Coherence.exact 0
  | .half count => Additive.Multiple.intMultiple count halfUnit
  | .corner occurrence => heads occurrence
  | .add first last => CoherentNamed.add (sourceReading halfUnit heads first) (sourceReading halfUnit heads last)
  | .negate value => CoherentNamed.neg (sourceReading halfUnit heads value)

namespace Source

variable (halfUnit : CoherentNamed) (heads : Corner owner → CoherentNamed)

/-- The same half-unit expression reads its original signed repeated source. -/
theorem half_eq (count : Int) : sourceReading (realization := realization) halfUnit heads (.half count) =
    Additive.Multiple.intMultiple count halfUnit := by rfl

/-- The same signed expression pair reads the addition of its two original source readings. -/
theorem add_eq (first last : Expression realization) :
    sourceReading halfUnit heads (.add first last) =
      CoherentNamed.add (sourceReading halfUnit heads first) (sourceReading halfUnit heads last) := by rfl

/-- The same reversed expression reads the original stateful negation of its retained source. -/
theorem negate_eq (value : Expression realization) : sourceReading halfUnit heads (.negate value) =
    CoherentNamed.neg (sourceReading halfUnit heads value) := by rfl

/-- The original expression sum retains the same literal ordered fold of its source readings. -/
theorem sum_eq (values : List (Expression realization)) :
    sourceReading (realization := realization) halfUnit heads (Expression.sum values) =
      Additive.Sum.sumList (values.map (sourceReading (realization := realization) halfUnit heads)) := by
  induction values with
  | nil => rfl
  | cons head tail retained => exact congrArg (CoherentNamed.add (sourceReading
      (realization := realization) halfUnit heads head)) retained

/-- The selected original corner clause computes its retained head. -/
private theorem corner_original (occurrence : Corner owner) :
    sourceReading (realization := realization) halfUnit heads (.corner occurrence) = heads occurrence := rfl

/-- One original corner expression reads its same retained normalized source head. -/
theorem corner_eq (occurrence : Corner owner) :
    sourceReading (realization := realization) halfUnit heads (.corner occurrence) = heads occurrence :=
  corner_original halfUnit heads occurrence

/-- A materialized original vertex bank gives the literal total source fold in its original vertex order.

Each supplied entry retains its own original vertex-contribution expression.
The equality identifies only the arithmetic operation tree; it supplies no
source meaning, Euler relation or cross-parameter lifted composition.
-/
theorem vertex_sum (vertices : VectorData CoherentNamed vertexCount)
    (original : ∀ vertex, vertices vertex = sourceReading (realization := realization) halfUnit heads
      (Expression.vertexContribution (orders := orders) vertex)) :
    sourceReading (realization := realization) halfUnit heads (Expression.totalContribution (orders := orders)) =
      Additive.Sum.sumList (List.ofFn fun vertex => vertices vertex) := by
  have ordered := sum_eq (realization := realization) halfUnit heads
    ((List.ofFn fun vertex : Fin vertexCount => vertex).map (Expression.vertexContribution (orders := orders)))
  change sourceReading (realization := realization) halfUnit heads
    (Expression.totalContribution (orders := orders)) = _ at ordered
  rewrite [Map.map_map, OfFn.Basic.map_ofFn] at ordered
  exact ordered.trans (congrArg Additive.Sum.sumList (OfFn.Basic.ofFn_congr fun vertex => (original vertex).symm))

/-- Original corner expressions read their same retained corner heads in the displayed occurrence order. -/
private theorem corners_eq (values : List (Corner owner)) :
    sourceReading (realization := realization) halfUnit heads (Expression.corners (realization := realization) values) =
      Additive.Sum.sumList (values.map heads) := by
  induction values with
  | nil => rfl
  | cons head tail retained => exact congrArg (CoherentNamed.add (heads head)) retained

/-- The original selected vertex clause keeps its actual unit count and negative sector reading. -/
private theorem vertex_clause (vertex : Fin vertexCount) :
    sourceReading (realization := realization) halfUnit heads
      (Expression.vertexContribution (orders := orders) vertex) =
      CoherentNamed.add (Additive.Multiple.intMultiple (Expression.unitWeight (orders := orders) vertex) halfUnit)
        (CoherentNamed.neg (sourceReading (realization := realization) halfUnit heads
          (Expression.corners (orders vertex).corners))) := by
  rewrite [Expression.vertexContribution_eq]
  rfl

/-- An original vertex reading is its actual half-unit weight minus its retained ordered normalized corner heads.

The original checked link chooses the interior-defect or boundary-turning
weight. This exact arithmetic readback preserves each incident occurrence;
it neither assigns a winding integer nor composes unlike lifted parameters.
-/
theorem vertex_eq (vertex : Fin vertexCount) :
    sourceReading (realization := realization) halfUnit heads
      (Expression.vertexContribution (orders := orders) vertex) =
      CoherentNamed.add (Additive.Multiple.intMultiple (Expression.unitWeight (orders := orders) vertex) halfUnit)
        (CoherentNamed.neg (Additive.Sum.sumList ((orders vertex).corners.map heads))) :=
  (vertex_clause halfUnit heads vertex).trans (congrArg (fun sectors =>
    CoherentNamed.add (Additive.Multiple.intMultiple (Expression.unitWeight (orders := orders) vertex) halfUnit)
      (CoherentNamed.neg sectors)) (corners_eq halfUnit heads (orders vertex).corners))

/-- Genuine per-entry source comparisons compose along the original finite expression order. -/
private def sum_congr {Index : Type} (first last : Index → Expression realization) :
    (values : List Index) →
    (∀ index, NamedEquivalent (sourceReading (realization := realization) halfUnit heads (first index)).name
      (sourceReading (realization := realization) halfUnit heads (last index)).name) →
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads (Expression.sum (values.map first))).name
      (sourceReading (realization := realization) halfUnit heads (Expression.sum (values.map last))).name
  | [], _ => NamedEquivalent.refl _
  | index :: values, comparisons => coherentAdd_respects _ _ _ _ (comparisons index)
      (sum_congr first last values comparisons)

/-- The original finite list of expression pairs regroups into its same two source folds. -/
private def sum_pairs {Index : Type} (first last : Index → Expression realization) : (values : List Index) →
    NamedEquivalent
      (sourceReading (realization := realization) halfUnit heads (Expression.sum (values.map fun index => .add
      (first index) (last index)))).name
      (sourceReading (realization := realization) halfUnit heads (.add (Expression.sum (values.map first))
        (Expression.sum (values.map last)))).name
  | [] => (Add.coherentAdd_zero_left (CoherentNamed.Coherence.exact 0)).symm
  | index :: values =>
      (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (sum_pairs first last values)).trans
        (Additive.coherentAdd_interchange (sourceReading (realization := realization) halfUnit heads (first index))
          (sourceReading (realization := realization) halfUnit heads (last index))
          (sourceReading (realization := realization) halfUnit heads (Expression.sum (values.map first)))
          (sourceReading (realization := realization) halfUnit heads (Expression.sum (values.map last))))

/-- Original signed reversal distributes over the same finite expression source fold. -/
private def negate_sum : (values : List (Expression realization)) →
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads (Expression.sum
      (values.map Expression.negate))).name
      (sourceReading (realization := realization) halfUnit heads (.negate (Expression.sum values))).name
  | [] => Additive.zero_equivalent_neg_zero
  | head :: tail =>
      (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (negate_sum tail)).trans
        (Additive.coherentNeg_add (sourceReading (realization := realization) halfUnit heads head)
          (sourceReading (realization := realization) halfUnit heads (Expression.sum tail)))

/-- Appended original corner occurrences give addition of the same two retained head folds. -/
private def corners_append (first last : List (Corner owner)) :
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads (Expression.corners
      (realization := realization)
      (first ++ last))).name
      (sourceReading (realization := realization) halfUnit heads (.add (Expression.corners first)
      (Expression.corners last))).name := by
  change NamedEquivalent
    (sourceReading (realization := realization) halfUnit heads (Expression.corners (first ++ last))).name
    (CoherentNamed.add (sourceReading (realization := realization) halfUnit heads (Expression.corners first))
      (sourceReading (realization := realization) halfUnit heads (Expression.corners last))).name
  rewrite [corners_eq, corners_eq, corners_eq, Map.map_append]
  exact Additive.Sum.sumList_append (first.map heads) (last.map heads)

/-- Consecutive original corner blocks flatten into the same ordered expression source fold. -/
private def corners_flatMap {Index : Type} (block : Index → List (Corner owner)) : (values : List Index) →
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads (Expression.corners
      (realization := realization)
      (values.flatMap block))).name
      (sourceReading (realization := realization) halfUnit heads (Expression.sum
      (values.map fun index => Expression.corners (block index)))).name
  | [] => NamedEquivalent.refl _
  | index :: values =>
      (corners_append halfUnit heads (block index) (values.flatMap block)).trans
        (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _) (corners_flatMap block values))

/-- The original signed half-unit expression fold retains its actual finite integer sum. -/
private def sum_halves (counts : List Int) :
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads
      (Expression.sum (realization := realization) (counts.map Expression.half))).name
      (Additive.Multiple.intMultiple (counts.foldr Int.add 0) halfUnit).name := by
  rewrite [sum_eq, Map.map_map]
  exact Additive.Sum.sumList_intMultiple halfUnit counts

/-- A genuine local three-corner source comparison identifies its same original face expression half unit. -/
private def face_corners (faceMeaning : ∀ index : Fin faceCount,
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨index, 0⟩) (heads ⟨index, 1⟩))
        (heads ⟨index, 2⟩)).name halfUnit.name) (index : Fin faceCount) :
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads
      (Expression.corners (realization := realization) (Corner.faceEnumeration owner index))).name
      (sourceReading (realization := realization) halfUnit heads (.half 1)).name := by
  let first := heads ⟨index, 0⟩
  let middle := heads ⟨index, 1⟩
  let last := heads ⟨index, 2⟩
  let zero := CoherentNamed.Coherence.exact 0
  have inner := coherentAdd_respects middle middle (CoherentNamed.add last zero) last
    (NamedEquivalent.refl _) (Add.coherentAdd_zero_right last)
  have trim := coherentAdd_respects first first (CoherentNamed.add middle (CoherentNamed.add last zero))
    (CoherentNamed.add middle last) (NamedEquivalent.refl _) inner
  exact trim.trans ((Add.coherentAdd_assoc first middle last).symm.trans
    ((faceMeaning index).trans (Add.coherentAdd_zero_right halfUnit).symm))

/-- A finite list of original unit counts has its displayed integer length as sum. -/
private theorem ones_count {Index : Type} (values : List Index) :
    (values.map (fun _ => (1 : Int))).foldr Int.add 0 = (values.length : Int) := by
  induction values with
  | nil => rfl
  | cons _ tail retained =>
      change 1 + (tail.map (fun _ => (1 : Int))).foldr Int.add 0 = ((tail.length + 1 : Nat) : Int)
      omega0

/-- Actual consecutive original face blocks read one genuine source half unit per original face. -/
private def faces_halves (faceMeaning : ∀ index : Fin faceCount,
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨index, 0⟩) (heads ⟨index, 1⟩))
        (heads ⟨index, 2⟩)).name halfUnit.name) (faces : List (Fin faceCount)) :
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads
      (Expression.corners (faces.flatMap (Corner.faceEnumeration owner)))).name
      (Additive.Multiple.intMultiple (faces.length : Int) halfUnit).name := by
  have first := corners_flatMap (realization := realization) halfUnit heads (Corner.faceEnumeration owner) faces
  have second := sum_congr (realization := realization) halfUnit heads (fun index => Expression.corners
      (Corner.faceEnumeration owner index))
    (fun _ => Expression.half 1) faces (face_corners halfUnit heads faceMeaning)
  have units := sum_halves (realization := realization) halfUnit heads (faces.map (fun _ => (1 : Int)))
  have units_map := Map.map_map (Expression.half (realization := realization)) (fun _ : Fin faceCount =>
      (1 : Int)) faces
  rewrite [units_map, ones_count] at units
  exact first.trans (second.trans units)

/-- Normalize original vertex source contributions using only their actual unit weights and corner lists.

Every vertex keeps its original closed-link or boundary-path convention.
Finite arithmetic regrouping retains the displayed signed occurrences;
no source/Euler balance or cross-parameter angle equation is used.
-/
def vertex_normalize :
    NamedEquivalent (sourceReading (realization := realization) halfUnit heads
      (Expression.totalContribution (orders := orders))).name
      (sourceReading (realization := realization) halfUnit heads
        (.add (.half (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)))
          (.negate (Expression.corners surface.vertexCorners)))).name := by
  let vertices := List.ofFn fun vertex : Fin vertexCount => vertex
  have first := sum_congr halfUnit heads (Expression.vertexContribution (realization := realization) (orders := orders))
    (fun vertex => .add (.half (Expression.unitWeight (orders := orders) vertex))
      (.negate (Expression.corners (orders vertex).corners))) vertices (fun vertex => by
        rewrite [Expression.vertexContribution_eq]
        exact NamedEquivalent.refl _)
  have second := sum_pairs halfUnit heads
    (fun vertex => Expression.half (realization := realization) (Expression.unitWeight (orders := orders) vertex))
    (fun vertex => Expression.negate (Expression.corners (orders vertex).corners)) vertices
  have units := sum_halves (realization := realization) halfUnit heads
    (vertices.map (Expression.unitWeight (orders := orders)))
  have units_map := Map.map_map (Expression.half (realization := realization))
    (Expression.unitWeight (orders := orders)) vertices
  rewrite [units_map, Expression.unitWeight_sum] at units
  have reversed := negate_sum halfUnit heads
    (vertices.map fun vertex => Expression.corners (realization := realization) (orders vertex).corners)
  have reversed_map := Map.map_map (Expression.negate (realization := realization))
    (fun vertex => Expression.corners (realization := realization) (orders vertex).corners) vertices
  rewrite [reversed_map] at reversed
  have corners := corners_flatMap (realization := realization) halfUnit heads
    (fun vertex => (orders vertex).corners) vertices
  exact first.trans (second.trans (coherentAdd_respects _ _ _ _ units
    (reversed.trans (Additive.coherentNeg_respects _ _ corners.symm))))

/-- Derive the original source total from local face halves and one final unit interpretation.

The actual corner enumeration, both saved orderings and all same retained
folds determine the independent Euler multiplicity before normalization.
The supplied final controller changes only its operational period units.
-/
private def totalOfFaces (faceMeaning : ∀ index : Fin faceCount,
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨index, 0⟩) (heads ⟨index, 1⟩))
        (heads ⟨index, 2⟩)).name halfUnit.name)
    (enumeration : CornerEnumeration surface) (views : Corner owner → GeometricApproximation)
    (viewOriginal : ∀ corner, views corner = GeometricApproximation.ofNamed (heads corner).name)
    (vertexFold blockFold : CoherentNamed) (vertexGeometric blockGeometric : GeometricApproximation)
    (vertexOriginal : vertexFold = Additive.Sum.sumList (enumeration.vertices.map heads))
    (blockOriginal : blockFold = Additive.Sum.sumList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map heads))
    (vertexGeometricOriginal : vertexGeometric = Additive.Sum.geometricList (enumeration.vertices.map views))
    (blockGeometricOriginal : blockGeometric = Additive.Sum.geometricList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map views))
    (reading : CoherentNamed)
    (readingOriginal : reading = sourceReading (realization := realization) halfUnit heads
      (Expression.totalContribution (orders := orders))) (target : CoherentNamed)
    (normalizedMeaning : NamedEquivalent (Additive.Multiple.intMultiple
      (2 * owner.eulerCharacteristic) halfUnit).name target.name) :
    NamedEquivalent reading.name target.name := by
  let faces := List.ofFn fun index : Fin faceCount => index
  let blocks := faces.flatMap (Corner.faceEnumeration owner)
  have ordering := enumeration.ordering
  rewrite [enumeration.faces_eq] at ordering
  have order := ordering.trans (Corner.enumeration_faceBlocks owner)
  have reorder := Additive.Sum.reordering_ofObservations heads views viewOriginal order
    vertexFold blockFold vertexGeometric blockGeometric vertexOriginal blockOriginal
    vertexGeometricOriginal blockGeometricOriginal
  have vertex_eq := vertexOriginal
  rewrite [enumeration.vertices_eq] at vertex_eq
  have corner_eq := (corners_eq (realization := realization) halfUnit heads surface.vertexCorners).trans
    vertex_eq.symm
  let before := Eq.ndrec (motive := fun name => NamedEquivalent name vertexFold.name)
    (NamedEquivalent.refl vertexFold.name) (congrArg (fun value : CoherentNamed => value.name) corner_eq).symm
  have block_eq := blockOriginal.trans (corners_eq (realization := realization) halfUnit heads blocks).symm
  let after := Eq.ndrec (motive := fun name => NamedEquivalent blockFold.name name)
    (NamedEquivalent.refl blockFold.name) (congrArg (fun value : CoherentNamed => value.name) block_eq)
  have units := faces_halves (realization := realization) halfUnit heads faceMeaning faces
  have faceCount_eq : faces.length = faceCount := OfFn.Basic.length_ofFn
  rewrite [faceCount_eq] at units
  have corners := before.trans (reorder.trans (after.trans units))
  have normalized := vertex_normalize (surface := surface) (realization := realization) halfUnit heads
  let unitReading := Additive.Multiple.intMultiple
    (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit
  let cornerReading := sourceReading (realization := realization) halfUnit heads
    (Expression.corners surface.vertexCorners)
  let faceReading := Additive.Multiple.intMultiple (faceCount : Int) halfUnit
  have substituted := coherentAdd_respects unitReading unitReading
    (CoherentNamed.neg cornerReading) (CoherentNamed.neg faceReading) (NamedEquivalent.refl _)
    (Additive.coherentNeg_respects cornerReading faceReading corners)
  have negativeCount : NamedEquivalent
      (CoherentNamed.neg (Additive.Multiple.intMultiple (faceCount : Int) halfUnit)).name
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit).name := by
    have count : (faceCount : Int) + -(faceCount : Int) = 0 := by omega0
    have cancellation := (Additive.Multiple.intMultiple_add halfUnit
      (faceCount : Int) (-(faceCount : Int))).symm
    rewrite [count] at cancellation
    exact (Additive.equivalent_neg_of_add_zero
      (Additive.Multiple.intMultiple (faceCount : Int) halfUnit)
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit) cancellation).symm
  have coefficient : 2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) +
      -(faceCount : Int) = 2 * owner.eulerCharacteristic := by
    have incidence := surface.weighted_vertex_face_count
    omega0
  have combine := (Additive.Multiple.intMultiple_add halfUnit
    (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))
      (-(faceCount : Int))).symm
  rewrite [coefficient] at combine
  let original := Eq.ndrec (motive := fun name => NamedEquivalent reading.name name)
    (NamedEquivalent.refl reading.name) (congrArg (fun value : CoherentNamed => value.name) readingOriginal)
  exact original.trans (normalized.trans (substituted.trans
    ((coherentAdd_respects unitReading unitReading (CoherentNamed.neg faceReading)
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit)
      (NamedEquivalent.refl _) negativeCount).trans (combine.trans normalizedMeaning))))

/-- Genuine per-face half units and original occurrence incidence determine the supplied total source fold.

All corner heads and canonical sampling views are supplied actual banks.
Both whole corner folds and their geometric folds remain original input
objects with literal occurrence equations. The original enumeration and
weighted vertex/face count derive the integer coefficient. The supplied
whole expression reading is adopted by its literal operation equation;
no desired source sum, scanner correction or common lifted turn is assumed.
-/
def total (halfMeaning : NamedEquivalent halfUnit.name (CoherentNamed.Coherence.exact (1 / 2)).name)
    (faceMeaning : ∀ index : Fin faceCount,
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨index, 0⟩) (heads ⟨index, 1⟩))
        (heads ⟨index, 2⟩)).name (CoherentNamed.Coherence.exact (1 / 2)).name)
    (enumeration : CornerEnumeration surface) (views : Corner owner → GeometricApproximation)
    (viewOriginal : ∀ corner, views corner = GeometricApproximation.ofNamed (heads corner).name)
    (vertexFold blockFold : CoherentNamed) (vertexGeometric blockGeometric : GeometricApproximation)
    (vertexOriginal : vertexFold = Additive.Sum.sumList (enumeration.vertices.map heads))
    (blockOriginal : blockFold = Additive.Sum.sumList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map heads))
    (vertexGeometricOriginal : vertexGeometric = Additive.Sum.geometricList (enumeration.vertices.map views))
    (blockGeometricOriginal : blockGeometric = Additive.Sum.geometricList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map views))
    (reading : CoherentNamed)
    (readingOriginal : reading = sourceReading (realization := realization) halfUnit heads
      (Expression.totalContribution (orders := orders))) :
    NamedEquivalent reading.name (CoherentNamed.Coherence.exact (owner.eulerCharacteristic : Canonical)).name := by
  have exactUnits := Additive.Multiple.exact_reading halfUnit (1 / 2) halfMeaning (2 * owner.eulerCharacteristic)
  have castProduct : ((2 * owner.eulerCharacteristic : Int) : Canonical) =
      2 * (owner.eulerCharacteristic : Canonical) := by
    rewrite [Purelib.Algebra.Ring.IntCast.intCast_mul]
    rfl
  have scalar (value half : Canonical) : (2 * value) * half = value * (2 * half) := by ring1
  have twice : (2 : Canonical) * (1 / 2) = 1 := by decide
  have exactScalar : ((2 * owner.eulerCharacteristic : Int) : Canonical) * (1 / 2) =
      (owner.eulerCharacteristic : Canonical) := by
    rewrite [castProduct, scalar, twice]
    exact Purelib.Data.Gaussian.Basic.mul_one _
  have final := Eq.ndrec (motive := fun target => NamedEquivalent
    (Additive.Multiple.intMultiple (2 * owner.eulerCharacteristic) halfUnit).name
    (CoherentNamed.Coherence.exact target).name) exactUnits exactScalar
  exact totalOfFaces halfUnit heads (fun index => (faceMeaning index).trans halfMeaning.symm)
    enumeration views viewOriginal vertexFold blockFold vertexGeometric blockGeometric
    vertexOriginal blockOriginal vertexGeometricOriginal blockGeometricOriginal reading readingOriginal
    (CoherentNamed.Coherence.exact (owner.eulerCharacteristic : Canonical)) final

/-- Genuine face-corner sources determine the independent Euler charge in the supplied canonical period.

Every original face has its three actual corner heads compared with the
same retained half-period. A genuine twice-half controller identifies its
period units. Exhaustive original corner incidence derives the Euler
multiplicity; no desired global source, winding or curvature balance is
supplied. Both ordered folds and their actual geometric views stay cached.
-/
def total_period (period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name period.name)
    (faceMeaning : ∀ index : Fin faceCount,
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨index, 0⟩) (heads ⟨index, 1⟩))
        (heads ⟨index, 2⟩)).name halfUnit.name)
    (enumeration : CornerEnumeration surface) (views : Corner owner → GeometricApproximation)
    (viewOriginal : ∀ corner, views corner = GeometricApproximation.ofNamed (heads corner).name)
    (vertexFold blockFold : CoherentNamed) (vertexGeometric blockGeometric : GeometricApproximation)
    (vertexOriginal : vertexFold = Additive.Sum.sumList (enumeration.vertices.map heads))
    (blockOriginal : blockFold = Additive.Sum.sumList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map heads))
    (vertexGeometricOriginal : vertexGeometric = Additive.Sum.geometricList (enumeration.vertices.map views))
    (blockGeometricOriginal : blockGeometric = Additive.Sum.geometricList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map views))
    (reading : CoherentNamed)
    (readingOriginal : reading = sourceReading (realization := realization) halfUnit heads
      (Expression.totalContribution (orders := orders))) :
    NamedEquivalent reading.name
      (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name := by
  let normalized := Additive.Multiple.intMultiple_twice halfUnit period twiceHalf owner.eulerCharacteristic
  exact totalOfFaces halfUnit heads faceMeaning enumeration views viewOriginal
    vertexFold blockFold vertexGeometric blockGeometric vertexOriginal blockOriginal
    vertexGeometricOriginal blockGeometricOriginal reading readingOriginal
    (Additive.Multiple.intMultiple owner.eulerCharacteristic period) normalized

/-- Original vertex readings retain one materialized entry per vertex and their same actual total fold.

Each entry is indexed by its original vertex-contribution expression. The
actual whole reading stores both its literal source-expression equation and
its literal fold equation; its genuine Euler comparison is separate data.
-/
abbrev VertexReadings :=
  (vertices : {bank : VectorData CoherentNamed vertexCount // ∀ vertex, bank vertex =
    sourceReading (realization := realization) halfUnit heads
      (Expression.vertexContribution (orders := orders) vertex)}) ×
  (reading : CoherentNamed) ×
  {_meaning : NamedEquivalent reading.name
    (CoherentNamed.Coherence.exact (owner.eulerCharacteristic : Canonical)).name //
    reading = sourceReading (realization := realization) halfUnit heads
      (Expression.totalContribution (orders := orders)) ∧
      reading = Additive.Sum.sumList (List.ofFn fun vertex => vertices.val vertex)}

/-- Materialize original vertex source readings once and derive their same whole fold from genuine local units.

The supplied original heads, local half-unit comparisons, exhaustive corner
incidence and both actual corner folds feed the original total theorem.
Only the missing vertex arithmetic and its total fold are constructed; no
physical source, preparation, program, quotient or observation is replayed.
-/
def vertexReadings (halfMeaning : NamedEquivalent halfUnit.name (CoherentNamed.Coherence.exact (1 / 2)).name)
    (faceMeaning : ∀ index : Fin faceCount,
      NamedEquivalent (CoherentNamed.add (CoherentNamed.add (heads ⟨index, 0⟩) (heads ⟨index, 1⟩))
        (heads ⟨index, 2⟩)).name (CoherentNamed.Coherence.exact (1 / 2)).name)
    (enumeration : CornerEnumeration surface) (views : Corner owner → GeometricApproximation)
    (viewOriginal : ∀ corner, views corner = GeometricApproximation.ofNamed (heads corner).name)
    (vertexFold blockFold : CoherentNamed) (vertexGeometric blockGeometric : GeometricApproximation)
    (vertexOriginal : vertexFold = Additive.Sum.sumList (enumeration.vertices.map heads))
    (blockOriginal : blockFold = Additive.Sum.sumList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map heads))
    (vertexGeometricOriginal : vertexGeometric = Additive.Sum.geometricList (enumeration.vertices.map views))
    (blockGeometricOriginal : blockGeometric = Additive.Sum.geometricList
      (((List.ofFn fun index : Fin faceCount => index).flatMap (Corner.faceEnumeration owner)).map views))
    : VertexReadings (realization := realization) (orders := orders) halfUnit heads := by
  let vertices := vectorOfFn fun vertex : Fin vertexCount =>
    sourceReading (realization := realization) halfUnit heads (Expression.vertexContribution (orders := orders) vertex)
  have entryOriginal (vertex : Fin vertexCount) : vertices vertex =
      sourceReading (realization := realization) halfUnit heads
        (Expression.vertexContribution (orders := orders) vertex) :=
    vectorOfFn_apply _ vertex
  let reading := Additive.Sum.sumList (List.ofFn fun vertex => vertices vertex)
  have readingOriginal : reading = sourceReading (realization := realization) halfUnit heads
      (Expression.totalContribution (orders := orders)) := (vertex_sum halfUnit heads vertices entryOriginal).symm
  let meaning := total halfUnit heads halfMeaning faceMeaning enumeration views viewOriginal vertexFold blockFold
    vertexGeometric blockGeometric vertexOriginal blockOriginal vertexGeometricOriginal blockGeometricOriginal
    reading readingOriginal
  exact ⟨⟨vertices, entryOriginal⟩, reading, ⟨meaning, readingOriginal, rfl⟩⟩

open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- Original vertex defects and face excess sources have the independently counted Euler coefficient.

The two whole corner folds retain the same original occurrences and saved
geometric controllers. Only their actual incidence permutation and literal
defect/excess construction equations are used. No face-half-turn, local
curvature, winding or desired total comparison is supplied.
-/
def corner_inventory {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (halfUnit : CoherentNamed) (heads : Corner owner → CoherentNamed)
    (views : Corner owner → GeometricApproximation)
    (vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold heads views
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner)))
    (defect excess total : CoherentNamed)
    (defectOriginal : defect = CoherentNamed.add
      (Additive.Multiple.intMultiple
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit)
      (CoherentNamed.neg vertexFold.1))
    (excessOriginal : excess = CoherentNamed.add faceFold.1
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit))
    (totalOriginal : total = CoherentNamed.add defect excess) :
    NamedEquivalent total.name (Additive.Multiple.intMultiple (2 * owner.eulerCharacteristic) halfUnit).name := by
  have order := enumeration.ordering
  rewrite [enumeration.faces_eq] at order
  have actualOrder := order.trans (Corner.enumeration_faceBlocks owner)
  let corners := Additive.Sum.reordering_ofComparisons heads views actualOrder
    vertexFold.1 faceFold.1 vertexFold.2.1 faceFold.2.1
    vertexFold.2.2.property.1 faceFold.2.2.property.1
    vertexFold.2.2.property.2 faceFold.2.2.property.2 vertexFold.2.2.val faceFold.2.2.val
  let units := Additive.Multiple.intMultiple
    (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit
  let negative := CoherentNamed.neg vertexFold.1
  let faceUnits := Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit
  let zero := CoherentNamed.Coherence.exact 0
  let replace := Congruence.coherentAdd_respects (CoherentNamed.add units negative)
    (CoherentNamed.add units negative) (CoherentNamed.add faceFold.1 faceUnits)
    (CoherentNamed.add vertexFold.1 faceUnits) (NamedEquivalent.refl _)
    (Congruence.coherentAdd_respects faceFold.1 vertexFold.1 faceUnits faceUnits corners.symm
      (NamedEquivalent.refl _))
  let cancel := (Add.coherentAdd_assoc negative vertexFold.1 faceUnits).symm.trans
    ((Congruence.coherentAdd_respects (CoherentNamed.add negative vertexFold.1) zero
      faceUnits faceUnits (Neg.coherentAdd_neg_left vertexFold.1) (NamedEquivalent.refl _)).trans
        (Add.coherentAdd_zero_left faceUnits))
  let remove := (Add.coherentAdd_assoc units negative (CoherentNamed.add vertexFold.1 faceUnits)).trans
    (Congruence.coherentAdd_respects units units (CoherentNamed.add negative
      (CoherentNamed.add vertexFold.1 faceUnits)) faceUnits (NamedEquivalent.refl _) cancel)
  have count : 2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) +
      -(faceCount : Int) = 2 * owner.eulerCharacteristic := by
    have incidence := surface.weighted_vertex_face_count
    omega0
  have combine := (Additive.Multiple.intMultiple_add halfUnit
    (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int))
    (-(faceCount : Int))).symm
  rewrite [count] at combine
  rewrite [totalOriginal, defectOriginal, excessOriginal]
  exact replace.trans (remove.trans combine)

/-- Original vertex defects and face excesses determine the independent Euler charge in a retained period.

The original ordered corner observations, literal defect/excess arithmetic
and genuine twice-half controller are retained. Incidence determines the
signed Euler coefficient before the original period unit is normalized;
no face-half-turn or desired global source comparison is assumed.
-/
def corner_inventory_period {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (halfUnit period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name period.name)
    (heads : Corner owner → CoherentNamed)
    (views : Corner owner → GeometricApproximation)
    (vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold heads views
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner)))
    (defect excess total : CoherentNamed)
    (defectOriginal : defect = CoherentNamed.add
      (Additive.Multiple.intMultiple
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit)
      (CoherentNamed.neg vertexFold.1))
    (excessOriginal : excess = CoherentNamed.add faceFold.1
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit))
    (totalOriginal : total = CoherentNamed.add defect excess) :
    NamedEquivalent total.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name :=
  (corner_inventory surface enumeration halfUnit heads views vertexFold faceFold defect excess total
    defectOriginal excessOriginal totalOriginal).trans
      (Additive.Multiple.intMultiple_twice halfUnit period twiceHalf owner.eulerCharacteristic)

/-- Retained defect, face-excess and total sources with their original corner folds and Euler comparison.

The original surface, occurrence enumeration, two complete observed folds
and period remain indices. The three arithmetic outputs retain their literal
construction equations. This certificate concerns incidence bookkeeping;
physical curvature and corner interpretations require separate comparisons.
-/
abbrev CornerBalance {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (halfUnit period : CoherentNamed) (heads : Corner owner → CoherentNamed)
    (views : Corner owner → GeometricApproximation)
    (vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold heads views
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner))) :=
  (defect : CoherentNamed) × (excess : CoherentNamed) × (total : CoherentNamed) ×
    {_meaning : NamedEquivalent total.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name //
      defect = CoherentNamed.add
        (Additive.Multiple.intMultiple
          (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit)
        (CoherentNamed.neg vertexFold.1) ∧
      excess = CoherentNamed.add faceFold.1 (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit) ∧
      total = CoherentNamed.add defect excess}

/-- Adopt a complete corner balance before forming missing defect and excess arithmetic from the saved folds.

Only the three missing arithmetic outputs and their incidence comparison
are constructed. The supplied vertex and face wholes, geometric folds and
paid controllers remain operands; no observation or local source is replayed.
-/
def prepareCornerBalance {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (halfUnit period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name period.name)
    (heads : Corner owner → CoherentNamed) (views : Corner owner → GeometricApproximation)
    (vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold heads views
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner)))
    (cached : Option (CornerBalance surface enumeration halfUnit period heads views vertexFold faceFold)) :
    CornerBalance surface enumeration halfUnit period heads views vertexFold faceFold :=
  match cached with
  | some retained => retained
  | none =>
    let defect := CoherentNamed.add
      (Additive.Multiple.intMultiple
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit)
      (CoherentNamed.neg vertexFold.1)
    let excess := CoherentNamed.add faceFold.1 (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit)
    let total := CoherentNamed.add defect excess
    ⟨defect, excess, total, ⟨corner_inventory_period surface enumeration halfUnit period twiceHalf
      heads views vertexFold faceFold defect excess total rfl rfl rfl, rfl, rfl, rfl⟩⟩

/-- Whole-balance adoption preserves every supplied output and its completed comparison. -/
theorem prepareCornerBalance_saved
    {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (halfUnit period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add halfUnit halfUnit).name period.name)
    (heads : Corner owner → CoherentNamed) (views : Corner owner → GeometricApproximation)
    (vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold heads views
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner)))
    (retained : CornerBalance surface enumeration halfUnit period heads views vertexFold faceFold) :
    prepareCornerBalance surface enumeration halfUnit period twiceHalf heads views vertexFold faceFold
      (some retained) = retained := by rfl

/-- An original block-ordered corner whole groups into its same supplied local observation wholes.

The original bounded occurrence words and all local observed folds remain
operands. Existing finite row flattening derives the comparison of the two
supplied whole outputs without replaying any programme or observation.
-/
def corner_groups {vertexCount faceCount blockCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    (cornerWords : Fin blockCount → List (Corner owner))
    (heads : Corner owner → CoherentNamed) (views : Corner owner → GeometricApproximation)
    (locals : DependentVector (fun face : Fin blockCount =>
      Additive.Sum.ObservedFold heads views (cornerWords face)))
    (whole grouped : CoherentNamed)
    (wholeOriginal : whole = Additive.Sum.sumList
      (((List.ofFn (fun face : Fin blockCount => face)).flatMap cornerWords).map heads))
    (groupedOriginal : grouped = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin blockCount => face)).map (fun face => (locals.get face).1))) :
    NamedEquivalent whole.name grouped.name :=
  Additive.Sum.observed_groups cornerWords heads views locals
    (List.ofFn (fun face : Fin blockCount => face)) whole grouped wholeOriginal groupedOriginal

namespace CornerBalance

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {surface : Manifold gluing orders} {enumeration : CornerEnumeration surface}
  {halfUnit period : CoherentNamed} {heads : Corner owner → CoherentNamed}
  {views : Corner owner → GeometricApproximation}
  {vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices}
  {faceFold : Additive.Sum.ObservedFold heads views
    ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner))}
  (balance : CornerBalance surface enumeration halfUnit period heads views vertexFold faceFold)

/-- Read the same retained total vertex-defect source. -/
abbrev defect : CoherentNamed := balance.1

/-- Read the same retained total face-excess source. -/
abbrev excess : CoherentNamed := balance.2.1

/-- Read the same retained sum of vertex defects and face excesses. -/
abbrev total : CoherentNamed := balance.2.2.1

/-- The retained defect subtracts the original vertex-ordered corner whole from its independent unit weight. -/
theorem defect_original : balance.defect = CoherentNamed.add
    (Additive.Multiple.intMultiple
      (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit)
    (CoherentNamed.neg vertexFold.1) := balance.2.2.2.property.1

/-- The retained excess subtracts one half unit per face from the original face-ordered corner whole. -/
theorem excess_original : balance.excess = CoherentNamed.add faceFold.1
    (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit) := balance.2.2.2.property.2.1

/-- The retained total uses those same defect and excess outputs. -/
theorem total_original : balance.total = CoherentNamed.add balance.defect balance.excess :=
  balance.2.2.2.property.2.2

/-- The original incidence comparison reads the independently counted Euler multiple of the retained period. -/
def meaning : NamedEquivalent balance.total.name
    (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name := balance.2.2.2.val

/-- Local vertex-defect observations group into the same original global defect.

Every local defect uses its actual closed-link or boundary-path weight and
its own retained corner whole. The original exhaustive vertex order groups
those same corners, while the independently computed interior and boundary
counts determine the total half-unit weight. All local and global observed
folds remain operands; no defect-zero or physical boundary comparison is
assumed.
-/
def defect_of_vertices
    (localCorners : DependentVector (fun vertex : Fin vertexCount =>
      Additive.Sum.ObservedFold heads views (orders vertex).corners))
    (localDefects : Fin vertexCount → CoherentNamed)
    (localOriginal : ∀ vertex, localDefects vertex = CoherentNamed.add
      (Additive.Multiple.intMultiple (unitWeight (orders := orders) vertex) halfUnit)
      (CoherentNamed.neg (localCorners.get vertex).1))
    (localViews : Fin vertexCount → GeometricApproximation)
    (localFold : Additive.Sum.ObservedFold localDefects localViews
      (List.ofFn (fun vertex : Fin vertexCount => vertex))) :
    NamedEquivalent localFold.1.name balance.defect.name := by
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  let units (vertex : Fin vertexCount) :=
    Additive.Multiple.intMultiple (unitWeight (orders := orders) vertex) halfUnit
  let blocks (vertex : Fin vertexCount) := (localCorners.get vertex).1
  let unitWhole := Additive.Sum.sumList (vertices.map units)
  let cornerWhole := Additive.Sum.sumList (vertices.map blocks)
  have compared (vertex : Fin vertexCount) (first last difference : CoherentNamed)
      (firstOriginal : first = units vertex) (lastOriginal : last = blocks vertex)
      (differenceOriginal : difference = localDefects vertex) :
      NamedEquivalent difference.name (CoherentNamed.add first (CoherentNamed.neg last)).name := by
    cases firstOriginal
    cases lastOriginal
    have original := differenceOriginal.trans (localOriginal vertex)
    cases original
    exact NamedEquivalent.refl _
  let differences := Additive.Sum.difference_ofObservations units blocks localDefects compared vertices
    unitWhole cornerWhole localFold.1 rfl rfl localFold.2.2.property.1
  have cornersOriginal : vertexFold.1 = Additive.Sum.sumList
      ((vertices.flatMap (fun vertex => (orders vertex).corners)).map heads) :=
    vertexFold.2.2.property.1.trans
      (congrArg (fun word => Additive.Sum.sumList (word.map heads)) enumeration.vertices_eq)
  let grouped := corner_groups (fun vertex => (orders vertex).corners) heads views localCorners
    vertexFold.1 cornerWhole cornersOriginal rfl
  have mapped : vertices.map units =
      (vertices.map (unitWeight (orders := orders))).map
        (fun count => Additive.Multiple.intMultiple count halfUnit) :=
    (Map.map_map (fun count => Additive.Multiple.intMultiple count halfUnit)
      (unitWeight (orders := orders)) vertices).symm
  have unitMeaning : NamedEquivalent unitWhole.name
      (Additive.Multiple.intMultiple
        ((vertices.map (unitWeight (orders := orders))).foldr Int.add 0) halfUnit).name := by
    change NamedEquivalent (Additive.Sum.sumList (vertices.map units)).name _
    rewrite [mapped]
    exact Additive.Sum.sumList_intMultiple halfUnit _
  have counted : (vertices.map (unitWeight (orders := orders))).foldr Int.add 0 =
      2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int) :=
    unitWeight_sum vertices
  rewrite [counted] at unitMeaning
  have replaced : NamedEquivalent (CoherentNamed.add unitWhole (CoherentNamed.neg cornerWhole)).name
      (CoherentNamed.add (Additive.Multiple.intMultiple
        (2 * (surface.interiorVertices.length : Int) + (surface.boundaryVertices.length : Int)) halfUnit)
        (CoherentNamed.neg vertexFold.1)).name :=
    Congruence.coherentAdd_respects _ _ _ _ unitMeaning
      (Additive.coherentNeg_respects _ _ grouped.symm)
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent localFold.1.name head.name)
    (differences.trans replaced) balance.defect_original.symm

/-- The same local face-excess observations group into the original retained global face excess.

Each local head subtracts one retained half unit from its own cached
corner whole. Exact face order and original corner enumeration flatten
the supplied local folds into the same global corner whole; finite signed
half-unit arithmetic then gives the existing global excess. No local
observation is constructed. Only missing grouped-corner and half-unit
arithmetic is formed beside the supplied original whole folds.
-/
def excess_of_faces {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {surface : Manifold gluing orders} {enumeration : CornerEnumeration surface}
    {halfUnit period : CoherentNamed} {heads : Corner owner → CoherentNamed}
    {views : Corner owner → GeometricApproximation}
    {vertexFold : Additive.Sum.ObservedFold heads views enumeration.vertices}
    {faceFold : Additive.Sum.ObservedFold heads views
      ((List.ofFn (fun face : Fin faceCount => face)).flatMap (Corner.faceEnumeration owner))}
    (balance : CornerBalance surface enumeration halfUnit period heads views vertexFold faceFold)
    (localCorners : DependentVector (fun face : Fin faceCount =>
      Additive.Sum.ObservedFold heads views (Corner.faceEnumeration owner face)))
    (localExcess : Fin faceCount → CoherentNamed)
    (localOriginal : ∀ face, localExcess face =
      CoherentNamed.add (localCorners.get face).1 (CoherentNamed.neg halfUnit))
    (localViews : Fin faceCount → GeometricApproximation)
    (localFold : Additive.Sum.ObservedFold localExcess localViews
      (List.ofFn (fun face : Fin faceCount => face))) :
    NamedEquivalent localFold.1.name balance.excess.name := by
  let faces := List.ofFn (fun face : Fin faceCount => face)
  let blocks (face : Fin faceCount) := (localCorners.get face).1
  let grouped := Additive.Sum.sumList (faces.map blocks)
  let halves := Additive.Sum.sumList (faces.map (fun _ => halfUnit))
  have compared (face : Fin faceCount) (first last difference : CoherentNamed)
      (firstOriginal : first = blocks face) (lastOriginal : last = halfUnit)
      (differenceOriginal : difference = localExcess face) :
      NamedEquivalent difference.name (CoherentNamed.add first (CoherentNamed.neg last)).name := by
    cases firstOriginal
    cases lastOriginal
    have original := differenceOriginal.trans (localOriginal face)
    cases original
    exact NamedEquivalent.refl _
  let differences := Additive.Sum.difference_ofObservations blocks (fun _ => halfUnit) localExcess compared faces
    grouped halves localFold.1 rfl rfl localFold.2.2.property.1
  let flattened := corner_groups (Corner.faceEnumeration owner) heads views localCorners faceFold.1 grouped
    faceFold.2.2.property.1 rfl
  have halfCount (word : List (Fin faceCount)) :
      Additive.Sum.sumList (word.map (fun _ => halfUnit)) = Additive.Multiple.natMultiple word.length halfUnit := by
    induction word with
    | nil => rfl
    | cons face tail retained => exact congrArg (CoherentNamed.add halfUnit) retained
  have negativeCount (count : Nat) :
      NamedEquivalent (CoherentNamed.neg (Additive.Multiple.natMultiple count halfUnit)).name
        (Additive.Multiple.intMultiple (-(count : Int)) halfUnit).name := by
    cases count with
    | zero => exact Additive.zero_equivalent_neg_zero.symm
    | succ count => exact NamedEquivalent.refl _
  have halfOriginal : halves = Additive.Multiple.natMultiple faceCount halfUnit :=
    (halfCount faces).trans (congrArg (fun count => Additive.Multiple.natMultiple count halfUnit)
      OfFn.Basic.length_ofFn)
  have negativeHalves : NamedEquivalent (CoherentNamed.neg halves).name
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit).name := by
    exact Eq.ndrec (motive := fun value : CoherentNamed => NamedEquivalent (CoherentNamed.neg value).name
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit).name)
      (negativeCount faceCount) halfOriginal.symm
  have replaced : NamedEquivalent (CoherentNamed.add grouped (CoherentNamed.neg halves)).name
      (CoherentNamed.add faceFold.1 (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit)).name :=
    Congruence.coherentAdd_respects grouped faceFold.1 (CoherentNamed.neg halves)
      (Additive.Multiple.intMultiple (-(faceCount : Int)) halfUnit) flattened.symm negativeHalves
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent localFold.1.name head.name)
    (differences.trans replaced) balance.excess_original.symm

/-- Local curvature and intrinsic side sources group into the original face excess.

Each local physical comparison concerns the same retained corner excess,
curvature output and intrinsic boundary output. The original face order and
all three supplied whole folds remain operands. Finite difference assembly
then gives curvature plus the complete intrinsic side inventory; internal
seam cancellation and the local physical comparisons remain separate inputs.
-/
def curvature_of_faces
    (localCorners : DependentVector (fun face : Fin faceCount =>
      Additive.Sum.ObservedFold heads views (Corner.faceEnumeration owner face)))
    (localExcess : Fin faceCount → CoherentNamed)
    (localOriginal : ∀ face, localExcess face =
      CoherentNamed.add (localCorners.get face).1 (CoherentNamed.neg halfUnit))
    (localViews : Fin faceCount → GeometricApproximation)
    (localFold : Additive.Sum.ObservedFold localExcess localViews
      (List.ofFn (fun face : Fin faceCount => face)))
    (curvature intrinsic : Fin faceCount → CoherentNamed)
    (localMeaning : ∀ face, NamedEquivalent (localExcess face).name
      (CoherentNamed.add (curvature face) (intrinsic face)).name)
    (curvatureWhole intrinsicWhole : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map curvature))
    (intrinsicOriginal : intrinsicWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map intrinsic)) :
    NamedEquivalent (CoherentNamed.add curvatureWhole intrinsicWhole).name balance.excess.name := by
  have perFace (face : Fin faceCount) (first last difference : CoherentNamed)
      (firstOriginal : first = localExcess face) (lastOriginal : last = intrinsic face)
      (differenceOriginal : difference = curvature face) :
      NamedEquivalent difference.name (CoherentNamed.add first (CoherentNamed.neg last)).name := by
    cases firstOriginal
    cases lastOriginal
    cases differenceOriginal
    let negative := CoherentNamed.neg (intrinsic face)
    have cancel := (Add.coherentAdd_assoc (curvature face) (intrinsic face) negative).trans
      (Add.addRightZero (curvature face) (CoherentNamed.add (intrinsic face) negative)
        (Neg.coherentAdd_neg_right_ofCaches (intrinsic face) negative rfl))
    exact cancel.symm.trans
      (Congruence.coherentAdd_respects (CoherentNamed.add (curvature face) (intrinsic face))
        (localExcess face) negative negative (localMeaning face).symm (NamedEquivalent.refl _))
  have difference := Additive.Sum.difference_ofObservations localExcess intrinsic curvature perFace
    (List.ofFn (fun face : Fin faceCount => face)) localFold.1 intrinsicWhole curvatureWhole
    localFold.2.2.property.1 intrinsicOriginal curvatureOriginal
  have assembled :=
    (Congruence.coherentAdd_respects curvatureWhole
      (CoherentNamed.add localFold.1 (CoherentNamed.neg intrinsicWhole))
      intrinsicWhole intrinsicWhole difference (NamedEquivalent.refl _)).trans
      ((Add.coherentAdd_assoc localFold.1 (CoherentNamed.neg intrinsicWhole) intrinsicWhole).trans
        (Add.addRightZero localFold.1 (CoherentNamed.add (CoherentNamed.neg intrinsicWhole) intrinsicWhole)
          (Neg.coherentAdd_neg_left intrinsicWhole)))
  exact assembled.trans (balance.excess_of_faces localCorners localExcess localOriginal localViews localFold)

/-- Sew retained face sources and original vertex defects into the same Euler-period comparison.

The supplied physical face comparisons and intrinsic sewing comparison are
independent local results. Original corner folds derive the global excess
and defect through the same exhaustive occurrence enumeration. This finite
assembly neither constructs those geometric comparisons nor discards any
vertex defect; the output retains its literal curvature, outer-boundary
and vertex-source arithmetic.
-/
def total_of_sources
    (localFaceCorners : DependentVector (fun face : Fin faceCount =>
      Additive.Sum.ObservedFold heads views (Corner.faceEnumeration owner face)))
    (localExcess : Fin faceCount → CoherentNamed)
    (localExcessOriginal : ∀ face, localExcess face =
      CoherentNamed.add (localFaceCorners.get face).1 (CoherentNamed.neg halfUnit))
    (faceViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold localExcess faceViews
      (List.ofFn (fun face : Fin faceCount => face)))
    (curvature intrinsic : Fin faceCount → CoherentNamed)
    (localMeaning : ∀ face, NamedEquivalent (localExcess face).name
      (CoherentNamed.add (curvature face) (intrinsic face)).name)
    (curvatureWhole intrinsicWhole outer : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map curvature))
    (intrinsicOriginal : intrinsicWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map intrinsic))
    (sewn : NamedEquivalent intrinsicWhole.name outer.name)
    (localVertexCorners : DependentVector (fun vertex : Fin vertexCount =>
      Additive.Sum.ObservedFold heads views (orders vertex).corners))
    (localDefects : Fin vertexCount → CoherentNamed)
    (localDefectOriginal : ∀ vertex, localDefects vertex = CoherentNamed.add
      (Additive.Multiple.intMultiple (unitWeight (orders := orders) vertex) halfUnit)
      (CoherentNamed.neg (localVertexCorners.get vertex).1))
    (vertexViews : Fin vertexCount → GeometricApproximation)
    (defectFold : Additive.Sum.ObservedFold localDefects vertexViews
      (List.ofFn (fun vertex : Fin vertexCount => vertex)))
    (output : CoherentNamed)
    (outputOriginal : output = CoherentNamed.add (CoherentNamed.add curvatureWhole outer) defectFold.1) :
    NamedEquivalent output.name
      (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name := by
  have physical := (Congruence.coherentAdd_respects curvatureWhole curvatureWhole outer intrinsicWhole
    (NamedEquivalent.refl _) sewn.symm).trans
      (balance.curvature_of_faces localFaceCorners localExcess localExcessOriginal faceViews excessFold
        curvature intrinsic localMeaning curvatureWhole intrinsicWhole curvatureOriginal intrinsicOriginal)
  have vertices := balance.defect_of_vertices localVertexCorners localDefects localDefectOriginal
    vertexViews defectFold
  have original : NamedEquivalent output.name
      (CoherentNamed.add (CoherentNamed.add curvatureWhole outer) defectFold.1).name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent output.name head.name)
      (NamedEquivalent.refl _) outputOriginal
  have combined := (Congruence.coherentAdd_respects (CoherentNamed.add curvatureWhole outer) balance.excess
    defectFold.1 balance.defect physical vertices).trans (Add.coherentAdd_comm balance.excess balance.defect)
  have total : NamedEquivalent (CoherentNamed.add balance.defect balance.excess).name balance.total.name :=
    Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent (CoherentNamed.add balance.defect balance.excess).name head.name)
      (NamedEquivalent.refl _) balance.total_original.symm
  exact original.trans (combined.trans (total.trans balance.meaning))

end CornerBalance

end Source

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
