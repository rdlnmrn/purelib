module

public import Purelib.Geometry.Surfaces.Triangulation.Refinement
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Parameter
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.List.Map
import Purelib.Data.List.Permutation
import Purelib.Data.List.Append
import Purelib.Tactic.QuotientFreeOmega

/-!
# Original-chart parameter maps of actual refinement leaves

Only the tree's actual target corners receive inverse chart maps into the
original sector parameter. Unrelated target faces need no common parameter.
Cuts retain both child lists once. An occurrence permutation leaves those
caches intact and certifies their exact relation to the target fiber.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Refinement.Corner

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Topology.Surface.Triangulation renaming Corner → OwnerCorner
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Algebra.Quadratic (Pair)

variable {Occurrence : Type} {forms : Occurrence → Gram Rational}
  {target : ∀ occurrence, Metric.Sector (forms occurrence)} {form : Gram Rational}

/-- Every actual geometric corner tree retains at least one original target occurrence. -/
theorem occurrences_length_pos {sector : Metric.Sector form} {occurrences : List Occurrence}
    (tree : Corner target form sector occurrences) : 0 < occurrences.length := by
  induction tree with
  | original occurrence chart => exact Nat.zero_lt_succ _
  | cut corner initial terminal first last firstPositive lastPositive =>
      rewrite [Append.length_append]
      exact Nat.lt_of_lt_of_le firstPositive (Nat.le_add_right _ _)
  | permute previous ordering retained =>
      exact (Permutation.length_eq ordering) ▸ retained

/-- Read the actual retained ray isometry of a geometric tree whose full target fiber is one occurrence.

Both children of a genuine cut have nonempty fibers, so the singleton
condition excludes cuts constructively. A permutation transports only
its original target occurrence; the original chart value is retained.
-/
def chartOfSingleton : {sector : Metric.Sector form} → {occurrences : List Occurrence} →
    (tree : Corner target form sector occurrences) → (occurrence : Occurrence) →
    occurrences = [occurrence] →
      Metric.Sector.Isometry sector (target occurrence)
  | sector, _, .original current chart, occurrence, same =>
      let aligned : current = occurrence :=
        congrArg (fun values : List Occurrence => values.headD current) same
      Eq.ndrec (motive := fun current : Occurrence =>
        Metric.Sector.Isometry sector (target current)) chart aligned
  | _, _, .cut corner initial terminal first last, occurrence, same => by
      have firstPositive := first.occurrences_length_pos
      have lastPositive := last.occurrences_length_pos
      have count := congrArg List.length same
      rewrite [Append.length_append] at count
      have impossible (a b : Nat) (ha : 0 < a) (hb : 0 < b) (total : a + b = 1) : False := by omega0
      exact False.elim (impossible _ _ firstPositive lastPositive count)
  | _, _, .permute previous ordering, occurrence, same =>
      chartOfSingleton previous occurrence (by
        have count := Permutation.length_eq ordering
        rewrite [same] at count
        have singleton : ∀ (values : List Occurrence),
            List.Perm values [occurrence] → values.length = 1 → values = [occurrence] := by
          intro values order size
          cases values with
          | nil => cases size
          | cons head tail =>
              cases tail with
              | nil =>
                  have member := (Permutation.mem_iff order head).mp (List.Mem.head [])
                  cases member with
                  | head => rfl
                  | tail _ impossible => cases impossible
              | cons next rest =>
                  have impossible (n : Nat) (same : n + 2 = 1) : False := by omega0
                  exact False.elim (impossible rest.length size)
        exact singleton _ (same ▸ ordering) count)

/-- Selecting an original singleton leaf retains its complete supplied ray-isometry value. -/
private theorem chartOfSingleton_original_proof {sector : Metric.Sector form}
    (occurrence : Occurrence)
    (chart : Metric.Sector.Isometry sector (target occurrence)) :
    chartOfSingleton (.original occurrence chart) occurrence rfl = chart := rfl

/-- Read the same complete chart cache when the singleton geometric tree is its original leaf. -/
theorem chartOfSingleton_original {sector : Metric.Sector form}
    (occurrence : Occurrence)
    (chart : Metric.Sector.Isometry sector (target occurrence)) :
    chartOfSingleton (.original occurrence chart) occurrence rfl = chart :=
  chartOfSingleton_original_proof occurrence chart

/-- One actual target occurrence retains its positive inverse chart map into the original sector parameter.

This is an exact tuple of the original bounded occurrence and original
parameter-map owner. Its factor positivity permits signed-lift transport;
no target chart or geometric corner is copied.
-/
abbrev LeafMap (_target : ∀ occurrence, Metric.Sector (forms occurrence)) (form : Gram Rational) :=
  (occurrence : Occurrence) ×
  {change : Pair.ParameterMap Rational (forms occurrence).determinant form.determinant //
    0 < change.factor}

/-- Materialize inverse maps of the actual original chart leaves, retaining each child cache once.

The finite list follows geometric cut order. A subsequent occurrence
permutation keeps this same list; its public occurrence law records the
exact relation to the displayed target fiber.
-/
def leafMaps : {sector : Metric.Sector form} → {occurrences : List Occurrence} →
    Corner target form sector occurrences → List (LeafMap target form)
  | _, _, .original occurrence chart =>
    [⟨occurrence, ⟨chart.change.parameterMap.inverse, Field.inv_pos_direct chart.change.positive⟩⟩]
  | _, _, .cut _ _ _ first last => first.leafMaps ++ last.leafMaps
  | _, _, .permute previous _ => previous.leafMaps

/-- An original leaf reads its exact inverse-map value and same original occurrence. -/
theorem leafMaps_original {sector : Metric.Sector form} (occurrence : Occurrence)
    (chart : Metric.Sector.Isometry sector (target occurrence))
    (inversePositive : 0 < chart.change.parameterMap.inverse.factor) :
    leafMaps (.original occurrence chart) =
      [⟨occurrence, ⟨chart.change.parameterMap.inverse, inversePositive⟩⟩] := by rfl

/-- A geometric cut retains the exact ordered concatenation of its two original inverse-map lists. -/
theorem leafMaps_cut {base first last middle : Point Rational}
    (corner : Metric.Corner form base first last) (initial : Metric.Corner form base first middle)
    (terminal : Metric.Corner form base middle last) {before after : List Occurrence}
    (firstCut : Corner target form (Metric.Sector.ofCorner initial) before)
    (lastCut : Corner target form (Metric.Sector.ofCorner terminal) after) :
    leafMaps (.cut corner initial terminal firstCut lastCut) = firstCut.leafMaps ++ lastCut.leafMaps := by rfl

/-- Reordering the displayed occurrence fiber returns the exact original inverse-map cache list. -/
theorem leafMaps_permute {sector : Metric.Sector form} {before after : List Occurrence}
    (tree : Corner target form sector before) (ordering : List.Perm before after) :
    leafMaps (.permute tree ordering) = tree.leafMaps := by rfl

/-- The retained inverse-map list exhausts the same original target occurrence fiber with its multiplicities. -/
theorem leafMaps_occurrences {sector : Metric.Sector form} {occurrences : List Occurrence}
    (value : Corner target form sector occurrences) :
    List.Perm (value.leafMaps.map fun leaf => leaf.1) occurrences := by
  induction value with
  | original occurrence chart => exact Permutation.refl _
  | cut corner initial terminal first last firstOrder lastOrder =>
      change List.Perm ((first.leafMaps ++ last.leafMaps).map fun leaf => leaf.1) _
      rewrite [Map.map_append]
      exact (Permutation.append_right _ firstOrder).trans (Permutation.append_left _ lastOrder)
  | permute original ordering retained => exact retained.trans ordering

/-- Transport the supplied original target reading through the same retained local inverse chart map. -/
def leafTurn (readings : ∀ occurrence, Lifted (forms occurrence).determinant) (positive : form.Positive)
    (leaf : LeafMap target form) : Lifted form.determinant :=
  Lifted.transport leaf.2.val leaf.2.property positive.2 (readings leaf.1)

/-- Actual internal-ray cuts recover the original complete sector lift from retained target readings.

Each target reading remains an independent supplied cache. Its local
sector readback relates the same original corner and positive Gram form;
no source, global charge or lifted-sum equality is taken as input.
-/
theorem leafMaps_lifted_sum (targetPositive : ∀ occurrence, (forms occurrence).Positive)
    (readings : ∀ occurrence, Lifted (forms occurrence).determinant)
    (readingOriginal : ∀ occurrence, readings occurrence = (target occurrence).lifted (targetPositive occurrence))
    (positive : form.Positive) {sector : Metric.Sector form} {occurrences : List Occurrence}
    (value : Corner target form sector occurrences) :
    Lifted.sum positive.2 (leafTurn readings positive) value.leafMaps = sector.lifted positive := by
  induction value with
  | @original source occurrence chart =>
      change Lifted.sum positive.2 (leafTurn readings positive)
        [⟨occurrence, ⟨chart.change.parameterMap.inverse, Field.inv_pos_direct chart.change.positive⟩⟩] = _
      rewrite [Lifted.sum_singleton]
      change Lifted.transport chart.change.parameterMap.inverse (Field.inv_pos_direct chart.change.positive)
        positive.2 (readings occurrence) = _
      have actual := (readingOriginal occurrence).trans (chart.lifted positive (targetPositive occurrence))
      exact (congrArg (Lifted.transport chart.change.parameterMap.inverse
        (Field.inv_pos_direct chart.change.positive) positive.2) actual).trans
        (Lifted.transport_inverse chart.change.parameterMap chart.change.positive
          (targetPositive occurrence).2 (source.lifted positive))
  | cut corner initial terminal first last firstSum lastSum =>
      change Lifted.sum positive.2 (leafTurn readings positive) (first.leafMaps ++ last.leafMaps) = _
      rewrite [Lifted.sum_append, firstSum, lastSum]
      exact Metric.Corner.lifted_split positive corner initial terminal
  | permute original ordering retained => exact retained

/-- A supplied original inverse-map list transports the same retained readings without rebuilding either cache.

The complete list equation certifies cache provenance. Actual local
reading equations, retained isometries and geometric cuts derive the
complete lift; unrelated target occurrences need no parameter map.
-/
theorem leafMaps_lifted_sum_ofCache (targetPositive : ∀ occurrence, (forms occurrence).Positive)
    (readings : ∀ occurrence, Lifted (forms occurrence).determinant)
    (readingOriginal : ∀ occurrence, readings occurrence = (target occurrence).lifted (targetPositive occurrence))
    (positive : form.Positive) {sector : Metric.Sector form} {occurrences : List Occurrence}
    (value : Corner target form sector occurrences) (maps : List (LeafMap target form))
    (original : maps = value.leafMaps) :
    Lifted.sum positive.2 (leafTurn readings positive) maps = sector.lifted positive :=
  (congrArg (Lifted.sum positive.2 (leafTurn readings positive)) original).trans
    (value.leafMaps_lifted_sum targetPositive readings readingOriginal positive)

end Purelib.Geometry.Surfaces.Triangulation.Refinement.Corner
