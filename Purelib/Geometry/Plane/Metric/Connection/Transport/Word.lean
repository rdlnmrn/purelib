module
import Purelib.Data.List.Reverse

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Bounds
public import Purelib.Integration.Partition.Interval.Bisection
public import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Data.Gaussian.Norm.Product
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Compatibility
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# Retained finite physical connection-step words

Exact dependent tuples adopt original rational interval and step owners.
Separate factor-list and product caches retain their original map and list
product equations. Bisection reuses each original first-half step and computes
only the actual midpoint step for its second child.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Partition (Interval)
open Purelib.Data.List
open Conformal
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

/-- The actual coordinate multiplication retained by a word's products and chronological prefix scans. -/
abbrev Multiplication : Type := Canonical → Canonical → Canonical

variable (scale : RationalFunction 2) {map : RationalMap}
variable (path : RationalMap.Horizontal map 0) (source : path.curve.Differential)

/-- The retained conformal normalizer family uses the original scalar owner at each actual start. -/
abbrev normalizers (scale : RationalFunction 2) (map : RationalMap) : Rational → RationalMap :=
  fun start => Step.normalizerMap scale map (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))

/-- The original step family at the actual original interval's starting coordinate. -/
@[expose] def At (interval : Interval)
    (coefficient : Rational → Rational := Square.curveAngular scale source)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (normalizerFamily : Rational → RationalMap := normalizers scale map) : Type :=
  Step.Values scale map (scale.eval (Point.environment (map.eval ⟨interval.start, 0⟩)))
    (coefficient interval.start) interval.start rotationFactory (normalizerFamily interval.start)

/-- An exact dependent pair of an original interval and its same original physical step cache. -/
@[expose] def Entry (coefficient : Rational → Rational := Square.curveAngular scale source)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (normalizerFamily : Rational → RationalMap := normalizers scale map) : Type :=
  Σ interval : Interval, At scale path source interval coefficient rotationFactory normalizerFamily

namespace Entry

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}

/-- Adopt the same original interval and its retained arbitrary-normalizer step realization. -/
@[expose] def ofNormalizerValues (normalizerFamily : Rational → RationalMap)
    (interval : Interval)
    (values : At scale path source interval coefficient rotationFactory normalizerFamily) :
    Entry scale path source coefficient rotationFactory normalizerFamily := ⟨interval, values⟩

/-- Adopt an actual original interval and supplied step cache without rebuilding either owner. -/
@[expose] def ofValues (interval : Interval) (values : At scale path source interval coefficient
  rotationFactory) : Entry scale path source coefficient rotationFactory :=
  ⟨interval, values⟩

/-- Compute one actual starting-scale and connection step for the supplied original interval. -/
@[expose] def ofPath (interval : Interval)
    (coefficient : Rational → Rational := Square.curveAngular scale source)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (normalizerFamily : Rational → RationalMap := normalizers scale map) : Entry scale path source
      coefficient rotationFactory normalizerFamily :=
  ofNormalizerValues scale path source normalizerFamily interval
    (Step.Values.ofPath scale path source interval.start coefficient rotationFactory (normalizerFamily interval.start))

variable {scale path source}

/-- Read the retained original interval pointer of this occurrence. -/
@[expose] def interval (entry : Entry scale path source coefficient rotationFactory normalizerFamily) : Interval
  := entry.1

/-- Read the retained original step pointer indexed by the same actual interval start. -/
@[expose] def values (entry : Entry scale path source coefficient rotationFactory normalizerFamily) : At scale
  path source
  entry.interval coefficient rotationFactory normalizerFamily := entry.2

/-- Evaluate the same original retained rotation curve at the occurrence's actual finishing coordinate. -/
@[expose] def rotation (entry : Entry scale path source coefficient rotationFactory normalizerFamily) : Canonical :=
  entry.values.rotation.point entry.interval.finish

/-- Evaluate the same original physical product curve at that actual finishing coordinate. -/
@[expose] def physical (entry : Entry scale path source coefficient rotationFactory normalizerFamily) : Canonical :=
  entry.values.curve.point entry.interval.finish

/-- Split an occurrence using supplied values at its actual midpoint.

The first child retains the original values; the second adopts the supplied
midpoint cache with its original coefficient, rotation and normalizer indices.
-/
@[expose] def refineWithValues (entry : Entry scale path source coefficient rotationFactory normalizerFamily)
    (midpointValues : Step.Values scale map
      (scale.eval (Point.environment (map.eval ⟨Interval.midpoint entry.interval, 0⟩)))
      (coefficient (Interval.midpoint entry.interval)) (Interval.midpoint entry.interval)
      rotationFactory (normalizerFamily (Interval.midpoint entry.interval))) :
    Entry scale path source coefficient rotationFactory normalizerFamily ×
      Entry scale path source coefficient rotationFactory normalizerFamily :=
  let children := Interval.splitAt entry.interval (Interval.midpoint entry.interval)
  (ofNormalizerValues scale path source normalizerFamily children.1 entry.values,
    ofNormalizerValues scale path source normalizerFamily children.2 midpointValues)

/-- The first child of a supplied midpoint split retains its complete original values. -/
theorem refineWithValues_left (entry : Entry scale path source coefficient rotationFactory normalizerFamily)
    (midpointValues : Step.Values scale map
      (scale.eval (Point.environment (map.eval ⟨Interval.midpoint entry.interval, 0⟩)))
      (coefficient (Interval.midpoint entry.interval)) (Interval.midpoint entry.interval)
      rotationFactory (normalizerFamily (Interval.midpoint entry.interval))) :
    (entry.refineWithValues midpointValues).1.values = entry.values := rfl

/-- The second child adopts the supplied midpoint values. -/
theorem refineWithValues_right (entry : Entry scale path source coefficient rotationFactory normalizerFamily)
    (midpointValues : Step.Values scale map
      (scale.eval (Point.environment (map.eval ⟨Interval.midpoint entry.interval, 0⟩)))
      (coefficient (Interval.midpoint entry.interval)) (Interval.midpoint entry.interval)
      rotationFactory (normalizerFamily (Interval.midpoint entry.interval))) :
    (entry.refineWithValues midpointValues).2.values = midpointValues := rfl

/-- Refine this actual occurrence, sharing its original first-half step and computing one midpoint step.

The original affine midpoint is computed once. Its two original interval
children share that cut. The left child keeps the original step pointer;
the right child adopts one genuinely constructed midpoint step.
-/
@[expose] def refine (entry : Entry scale path source coefficient rotationFactory normalizerFamily) : Entry
  scale path source
  coefficient rotationFactory normalizerFamily ×
    Entry scale path source coefficient rotationFactory normalizerFamily :=
  let cut := Interval.midpoint entry.interval
  let children := Interval.splitAt entry.interval cut
  let left := ofNormalizerValues scale path source normalizerFamily children.1 entry.values
  let midpointValues := Step.Values.ofPath scale path source cut coefficient rotationFactory (normalizerFamily cut)
  let right := ofNormalizerValues scale path source normalizerFamily children.2 midpointValues
  (left, right)

/-- Refinement preserves the complete original child pair and shares its actual first-step cache.

The midpoint and interval children are computed once. The right child
executes only the supplied original coefficient and rotation factories at
that midpoint; the left child adopts the unchanged original step.
-/
theorem refine_original (entry : Entry scale path source coefficient rotationFactory normalizerFamily) :
    entry.refine =
      let cut := Interval.midpoint entry.interval
      let children := Interval.splitAt entry.interval cut
      let left := ofNormalizerValues scale path source normalizerFamily children.1 entry.values
      let midpointValues := Step.Values.ofPath scale path source cut coefficient rotationFactory (normalizerFamily cut)
      let right := ofNormalizerValues scale path source normalizerFamily children.2 midpointValues
      (left, right) := rfl

/-- The actual first child retains the same original step object exactly. -/
theorem refine_left_values (entry : Entry scale path source coefficient rotationFactory normalizerFamily) :
  entry.refine.1.values = entry.values := rfl

/-- The right child adopts the actual original midpoint construction equation. -/
theorem refine_right_values (entry : Entry scale path source coefficient rotationFactory normalizerFamily) :
    entry.refine.2.values = Step.Values.ofPath scale path source (Interval.midpoint entry.interval)
      coefficient rotationFactory (normalizerFamily (Interval.midpoint entry.interval)) := rfl

/-- The first child adopts the original complete materialized normalizer map. -/
theorem refine_left_normalizerMap (entry : Entry scale path source coefficient rotationFactory normalizerFamily) :
    entry.refine.1.values.normalizerMap = entry.values.normalizerMap := by rfl

/-- The midpoint child retains the same single normalizer-family result passed to its original Values factory. -/
theorem refine_right_normalizerMap (entry : Entry scale path source coefficient rotationFactory normalizerFamily) :
    entry.refine.2.values.normalizerMap =
      (⟨normalizerFamily (Interval.midpoint entry.interval), rfl⟩ :
        Step.NormalizerMap (normalizerFamily (Interval.midpoint entry.interval))) := by rfl

/-- Both original child intervals retain their exact parent endpoints and original affine midpoint. -/
theorem refine_intervals (entry : Entry scale path source coefficient rotationFactory normalizerFamily) :
    (entry.refine.1.interval, entry.refine.2.interval) =
      Interval.splitAt entry.interval (Interval.midpoint entry.interval) := rfl

/-- The same stored original rotation factor has unit quadrance. -/
theorem rotation_normSq (entry : Entry scale path source coefficient Step.rotation normalizerFamily) :
  entry.rotation.normSq = 1 := by
  dsimp only [rotation]
  rewrite [entry.values.rotation_eq]
  exact Step.rotation_normSq _ _ _

/-- A supplied rotation domain gives the same cached occurrence's exact metric-scale factor.

The retained product curve and supplied normalizer are read directly. No
rotation, curve or differential is reconstructed to establish this value.
-/
theorem physical_eq_of_defined (entry : Entry scale path source coefficient rotationFactory)
    (domain : Step.Domain scale map entry.interval.finish)
    (rotationDefined : entry.values.rotation.denominatorAt entry.interval.finish ≠ 0) :
    entry.physical =
      (⟨scale.eval (Point.environment (map.eval ⟨entry.interval.start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨entry.interval.finish, 0⟩)), 0⟩ : Canonical) *
          entry.rotation := by
  have normalizerDomain := Step.normalizer_defined scale map
    (scale.eval (Point.environment (map.eval ⟨entry.interval.start, 0⟩))) _ domain.1 domain.2.1 domain.2.2.ne'
  dsimp only [physical, rotation]
  rewrite [entry.values.curve_eq, RationalCurve.point_mul _ _ _
    (entry.values.normalizer.defined _ normalizerDomain) rotationDefined,
    entry.values.normalizer.point _ normalizerDomain,
    Step.normalizer_eval _ _ _ _ domain.1 domain.2.1 domain.2.2.ne']
  rfl

/-- The actual retained quadratic rotation factor has unit norm for its original positive parameter. -/
theorem quadratic_rotation_norm {determinant : Rational} (positive : 0 < determinant)
    (entry : Entry scale path source coefficient (Step.Gram.rotation determinant) normalizerFamily) :
    (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant).norm = 1 := by
  dsimp only [rotation]
  rewrite [entry.values.rotation_eq]
  exact Step.Gram.rotation_norm positive _ _ _

/-- The same cached quadratic physical factor reads its true original scale ratio and retained rotation. -/
theorem quadratic_physical_eq {determinant : Rational} (positive : 0 < determinant)
    (entry : Entry scale path source coefficient (Step.Gram.rotation determinant))
    (domain : Step.Domain scale map entry.interval.finish) :
    entry.physical =
      (⟨scale.eval (Point.environment (map.eval ⟨entry.interval.start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨entry.interval.finish, 0⟩)), 0⟩ : Canonical) *
          entry.rotation := by
  apply physical_eq_of_defined entry domain
  rewrite [entry.values.rotation_eq]
  exact Step.Gram.rotation_defined positive _ _ _

/-- An original physical occurrence reads its actual metric-scale ratio times its same stored rotation factor. -/
theorem physical_eq (entry : Entry scale path source coefficient Step.rotation)
    (domain : Step.Domain scale map entry.interval.finish) :
    entry.physical =
      (⟨scale.eval (Point.environment (map.eval ⟨entry.interval.start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨entry.interval.finish, 0⟩)), 0⟩ : Canonical) * entry.rotation := by
  apply physical_eq_of_defined entry domain
  rewrite [entry.values.rotation_eq]
  exact Step.rotation_defined _ _ _

/-- Actual parent interval bounds hold for both retained midpoint children. -/
theorem refine_within (entry : Entry scale path source coefficient rotationFactory normalizerFamily) {lower
  upper : Rational}
    (within : entry.interval.Within lower upper) :
    entry.refine.1.interval.Within lower upper ∧ entry.refine.2.interval.Within lower upper :=
  within.splitAt

end Entry

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}

namespace Quadratic

/-- Multiply retained coordinate factors using their actual original quadratic parameter.

The factor carrier remains the original Gaussian coordinate pair. The
parameter occurs in the executed scalar multiplication; no parameter-one
product is substituted for its same two retained coordinates.
-/
@[expose] def multiply (determinant : Rational) (first second : Canonical) : Canonical :=
  ⟨first.re * second.re - determinant * first.im * second.im,
    first.re * second.im + first.im * second.re⟩

/-- The executed coordinate product is the original same-parameter quadratic pair multiplication. -/
theorem multiply_pair (determinant : Rational) (first second : Canonical) :
    (⟨(multiply determinant first second).re, (multiply determinant first second).im⟩ :
      Pair Rational determinant) =
        (⟨first.re, first.im⟩ : Pair Rational determinant) * ⟨second.re, second.im⟩ := rfl

/-- At parameter one the executed multiplication has the complete original Gaussian value. -/
theorem multiply_one (first second : Canonical) : multiply 1 first second = first * second := by
  apply Gaussian.Basic.ext
  · change first.re * second.re - 1 * first.im * second.im = first.re * second.re - first.im * second.im
    ring1
  · rfl

/-- Fold the same retained ordered factors with the actual parameter-valued coordinate multiplication. -/
@[expose] def product (determinant : Rational) (factors : List Canonical) : Canonical :=
  factors.foldr (multiply determinant) 1

/-- Parameter one specializes the complete finite fold to the original ordered Gaussian product. -/
theorem product_one : ∀ factors : List Canonical, product 1 factors = factors.prod
  | [] => rfl
  | first :: tail => by
      change multiply 1 first (product 1 tail) = first * tail.prod
      rewrite [product_one tail, multiply_one]
      rfl

/-- The actual retained coordinate fold reads the original quadratic-pair product on those same factors.

This equality is an erased readback. Its right side is not a second runtime
product cache or an alternate construction of the original word.
-/
theorem product_pair (determinant : Rational) : ∀ factors : List Canonical,
    (⟨(product determinant factors).re, (product determinant factors).im⟩ : Pair Rational determinant) =
      (factors.map (fun factor => (⟨factor.re, factor.im⟩ : Pair Rational determinant))).prod
  | [] => rfl
  | first :: tail => by
      change (⟨(multiply determinant first (product determinant tail)).re,
        (multiply determinant first (product determinant tail)).im⟩ : Pair Rational determinant) =
          (⟨first.re, first.im⟩ : Pair Rational determinant) *
            (tail.map (fun factor => (⟨factor.re, factor.im⟩ : Pair Rational determinant))).prod
      rewrite [multiply_pair, product_pair determinant tail]
      rfl

/-- The actual chronological D-fold has the original ordered quadratic product with its same initial accumulator. -/
theorem foldl_pair (determinant : Rational) : ∀ (factors : List Canonical) (initial : Canonical),
    (⟨(factors.foldl (multiply determinant) initial).re,
      (factors.foldl (multiply determinant) initial).im⟩ : Pair Rational determinant) =
      (⟨initial.re, initial.im⟩ : Pair Rational determinant) *
        (factors.map (fun factor => (⟨factor.re, factor.im⟩ : Pair Rational determinant))).prod
  | [], initial => (mul_one _).symm
  | first :: tail, initial => by
      change (⟨(tail.foldl (multiply determinant) (multiply determinant initial first)).re,
        (tail.foldl (multiply determinant) (multiply determinant initial first)).im⟩ : Pair Rational determinant) =
        (⟨initial.re, initial.im⟩ : Pair Rational determinant) *
          ((⟨first.re, first.im⟩ : Pair Rational determinant) *
            (tail.map (fun factor => (⟨factor.re, factor.im⟩ : Pair Rational determinant))).prod)
      rewrite [foldl_pair, multiply_pair]
      exact mul_assoc _ _ _

/-- Unit norms of the actual retained factors give unit norm of their same-parameter finite product. -/
theorem product_norm (determinant : Rational) : ∀ factors : List Canonical,
    (∀ factor ∈ factors, (⟨factor.re, factor.im⟩ : Pair Rational determinant).norm = 1) →
      (⟨(product determinant factors).re, (product determinant factors).im⟩ :
        Pair Rational determinant).norm = 1
  | [], _ => by change (1 : Rational) * 1 + determinant * 0 * 0 = 1; ring1
  | first :: tail, norms => by
      change (⟨(multiply determinant first (product determinant tail)).re,
        (multiply determinant first (product determinant tail)).im⟩ : Pair Rational determinant).norm = 1
      rewrite [multiply_pair, Pair.norm_mul, norms first (List.mem_cons_self ..),
        product_norm determinant tail (fun factor member => norms factor (List.mem_cons_of_mem first member))]
      ring1

end Quadratic

variable {normalizerFamily : Rational → RationalMap}

/-- Exact dependent factor-list and product caches over the same retained occurrence inventory.

The first list/product uses original rotation curves; the second uses
original physical curves. The erased equations identify both actual map
lists and the retained actual product function. Its default is the original
Gaussian multiplication; the operation is used by construction and refinement. No
geometric comparison is stored.
-/
@[expose] def Cached (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (product : Multiplication := (· * ·)) : Type :=
  Σ factors : List Canonical × List Canonical, { products : Canonical × Canonical //
    factors.1 = entries.map Entry.rotation ∧ factors.2 = entries.map Entry.physical ∧
      products.1 = factors.1.foldr product 1 ∧ products.2 = factors.2.foldr product 1 }

namespace Cached

variable {product : Multiplication}

/-- Adopt supplied original factor lists and exact product values with their erased defining equations. -/
@[expose] def ofProducts (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (rotationFactors physicalFactors : List Canonical) (rotationProduct physicalProduct : Canonical)
    (rotationFactors_eq : rotationFactors = entries.map Entry.rotation)
    (physicalFactors_eq : physicalFactors = entries.map Entry.physical)
    (rotationProduct_eq : rotationProduct = rotationFactors.foldr product 1)
    (physicalProduct_eq : physicalProduct = physicalFactors.foldr product 1) :
    Cached scale path source entries product :=
  ⟨(rotationFactors, physicalFactors), (rotationProduct, physicalProduct),
    rotationFactors_eq, physicalFactors_eq, rotationProduct_eq, physicalProduct_eq⟩

/-- Compute each actual factor list and original product exactly once from the supplied retained occurrences. -/
@[expose] def ofEntries (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (product : Multiplication := (· * ·)) : Cached scale path source entries product :=
  let rotations := entries.map Entry.rotation
  let physical := entries.map Entry.physical
  let rotationProduct := rotations.foldr product 1
  let physicalProduct := physical.foldr product 1
  ofProducts scale path source entries rotations physical rotationProduct physicalProduct rfl rfl rfl rfl

/-- Factor construction preserves the complete original ordered lists and both actual product-cache values.

The supplied multiplication is folded over each retained list once. Its
default specializes this exact tuple to the previous Gaussian product
construction, including all original occurrence and factory indices.
-/
theorem ofEntries_original (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (product : Multiplication := (· * ·)) :
    ofEntries scale path source entries product =
      let rotations := entries.map Entry.rotation
      let physical := entries.map Entry.physical
      (⟨(rotations, physical), (rotations.foldr product 1, physical.foldr product 1), rfl, rfl, rfl, rfl⟩ :
        Cached scale path source entries product) := rfl

variable {scale path source} {entries : List (Entry scale path source coefficient rotationFactory normalizerFamily)}

/-- Read the exact supplied rotation-factor list without reevaluating any step. -/
@[expose] def rotationFactors (cached : Cached scale path source entries product) : List Canonical := cached.1.1

/-- Read the exact supplied physical-factor list without reevaluating any step. -/
@[expose] def physicalFactors (cached : Cached scale path source entries product) : List Canonical := cached.1.2

/-- Read the retained actual rotation product without refolding its factor list. -/
@[expose] def rotationProduct (cached : Cached scale path source entries product) : Canonical := cached.2.val.1

/-- Read the retained actual physical product without refolding its factor list. -/
@[expose] def physicalProduct (cached : Cached scale path source entries product) : Canonical := cached.2.val.2

/-- The retained rotation-factor list reads the same original ordered occurrence inventory. -/
theorem rotationFactors_eq (cached : Cached scale path source entries product) :
    cached.rotationFactors = entries.map Entry.rotation := cached.2.property.1

/-- The retained physical-factor list reads the same original ordered occurrence inventory. -/
theorem physicalFactors_eq (cached : Cached scale path source entries product) :
    cached.physicalFactors = entries.map Entry.physical := cached.2.property.2.1

/-- The supplied rotation product is the exact original list product of the retained factor list. -/
theorem rotationProduct_eq (cached : Cached scale path source entries product) :
    cached.rotationProduct = cached.rotationFactors.foldr product 1 := cached.2.property.2.2.1

/-- The supplied physical product is the exact original list product of the retained factor list. -/
theorem physicalProduct_eq (cached : Cached scale path source entries product) :
    cached.physicalProduct = cached.physicalFactors.foldr product 1 := cached.2.property.2.2.2

/-- Both actual retained products read their original ordered quadratic factors without any second runtime fold. -/
theorem quadratic_products_pair {determinant : Rational}
    (cached : Cached scale path source entries (Quadratic.multiply determinant)) :
    ((⟨cached.rotationProduct.re, cached.rotationProduct.im⟩ : Pair Rational determinant),
      (⟨cached.physicalProduct.re, cached.physicalProduct.im⟩ : Pair Rational determinant)) =
      ((entries.map (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))).prod,
        (entries.map (fun entry => (⟨entry.physical.re, entry.physical.im⟩ : Pair Rational determinant))).prod) := by
  apply Prod.ext
  · rewrite [cached.rotationProduct_eq, cached.rotationFactors_eq]
    change (⟨(Quadratic.product determinant (entries.map Entry.rotation)).re,
      (Quadratic.product determinant (entries.map Entry.rotation)).im⟩ : Pair Rational determinant) = _
    rewrite [Quadratic.product_pair, Map.map_map]
    rfl
  · rewrite [cached.physicalProduct_eq, cached.physicalFactors_eq]
    change (⟨(Quadratic.product determinant (entries.map Entry.physical)).re,
      (Quadratic.product determinant (entries.map Entry.physical)).im⟩ : Pair Rational determinant) = _
    rewrite [Quadratic.product_pair, Map.map_map]
    rfl

/-- The actual retained rotation-product cache has unit quadrance, without refolding it at runtime. -/
theorem rotationProduct_normSq
    {entries : List (Entry scale path source coefficient Step.rotation)}
    (cached : Cached scale path source entries) : cached.rotationProduct.normSq = 1 := by
  rewrite [cached.rotationProduct_eq, cached.rotationFactors_eq]
  exact Gaussian.Norm.Product.normSq_prod_map entries Entry.rotation (fun entry _ => entry.rotation_normSq)

/-- The retained quadratic product cache has unit norm in its same original positive parameter. -/
theorem quadratic_rotationProduct_norm {determinant : Rational} (positive : 0 < determinant)
    {entries : List (Entry scale path source coefficient (Step.Gram.rotation determinant))}
    (cached : Cached scale path source entries (Quadratic.multiply determinant)) :
    (⟨cached.rotationProduct.re, cached.rotationProduct.im⟩ : Pair Rational determinant).norm = 1 := by
  rewrite [cached.rotationProduct_eq, cached.rotationFactors_eq]
  apply Quadratic.product_norm
  intro factor member
  rcases Map.mem_map.mp member with ⟨entry, _, original⟩
  cases original
  exact entry.quadratic_rotation_norm positive

end Cached

/-- A finite original occurrence bank with its exact separately retained factor and product caches. -/
@[expose] def Bank (coefficient : Rational → Rational := Square.curveAngular scale source)
    (rotationFactory : Rational → Rational → RationalCurve := Step.rotation)
    (product : Multiplication := (· * ·))
    (normalizerFamily : Rational → RationalMap := normalizers scale map) : Type :=
  Σ entries : List (Entry scale path source coefficient rotationFactory normalizerFamily), Cached scale path
    source entries product

namespace Bank

variable {product : Multiplication}

/-- Produce the original indexed step values at any start in a retained domain.

The producer receives evidence for the actual start, and returns the complete
step cache indexed by that start, coefficient, rotation and normalizer family.
-/
abbrev ValuesFactory (lower upper : Rational) :=
  (start : Rational) → lower ≤ start → start ≤ upper →
    Step.Values scale map (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))
      (coefficient start) start rotationFactory (normalizerFamily start)

/-- Adopt the supplied original occurrence list and already constructed same-list caches. -/
@[expose] def ofCached (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
  (cached : Cached
  scale path source entries product) :
    Bank scale path source coefficient rotationFactory product normalizerFamily := ⟨entries, cached⟩

/-- Construct the actual factor/product cache once for the supplied original occurrence list. -/
@[expose] def ofEntries (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (product : Multiplication := (· * ·)) : Bank scale path source coefficient rotationFactory product
      normalizerFamily :=
  ofCached scale path source entries (Cached.ofEntries scale path source entries product)

/-- The occurrence builder retains the same list and the complete original factor/product-cache branch. -/
theorem ofEntries_original (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (product : Multiplication := (· * ·)) :
    ofEntries scale path source entries product =
      (⟨entries, Cached.ofEntries scale path source entries product⟩ :
        Bank scale path source coefficient rotationFactory product normalizerFamily) := rfl

variable {scale path source}

/-- Read the exact retained occurrence inventory of the original bank. -/
@[expose] def entries (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) :
  List (Entry scale
  path source coefficient rotationFactory normalizerFamily) := bank.1

/-- Read the same bank's factor and product caches without rebuilding them. -/
@[expose] def cached (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) :
  Cached scale path
  source bank.entries product := bank.2

/-- Refine every actual original occurrence in order, passing the unchanged original tail to recursion. -/
@[expose] def refineEntries : List (Entry scale path source coefficient rotationFactory normalizerFamily) → List
  (Entry scale
  path source coefficient rotationFactory normalizerFamily)
  | [] => []
  | entry :: tail =>
      let children := entry.refine
      children.1 :: children.2 :: refineEntries tail

/-- Refine the actual retained bank once and cache its new original factor lists and products once. -/
@[expose] def refine (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) : Bank
  scale path
  source coefficient rotationFactory product normalizerFamily :=
  let entries := refineEntries bank.entries
  ofEntries scale path source entries product

/-- Whole-bank refinement preserves the complete original branch with its same actual product operation. -/
theorem refine_original (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) :
    bank.refine =
      let entries := refineEntries bank.entries
      ofEntries scale path source entries product := rfl

/-- The original refined bank retains the actual ordered parent-to-two-child inventory. -/
theorem refine_entries (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) :
  bank.refine.entries = refineEntries bank.entries := rfl

/-- Each original occurrence contributes exactly two ordered children, preserving repetitions. -/
theorem refineEntries_length : ∀ entries : List (Entry scale path source coefficient rotationFactory normalizerFamily),
    (refineEntries entries).length = 2 * entries.length
  | [] => rfl
  | entry :: tail => by
      dsimp only [refineEntries]
      change (refineEntries tail).length + 1 + 1 = 2 * (tail.length + 1)
      rewrite [refineEntries_length tail, Nat.mul_add, Nat.mul_one]
      exact Nat.add_assoc _ 1 1

/-- Taking complete retained parent occurrences selects exactly their actual first twice-as-many child occurrences. -/
theorem refineEntries_take : ∀ (entries : List (Entry scale path source coefficient rotationFactory
  normalizerFamily)) (count : Nat),
    (refineEntries entries).take (2 * count) = refineEntries (entries.take count)
  | [], count => by cases count <;> rfl
  | _entry :: _remaining, 0 => rfl
  | entry :: remaining, count + 1 => by
      rewrite [show 2 * (count + 1) = (2 * count + 1) + 1 by omega0]
      dsimp only [refineEntries, List.take]
      rewrite [refineEntries_take remaining count]
      rfl

/-- The even original child coordinate reads the same retained parent's actual first child. -/
theorem refineEntries_get_left : ∀ (entries : List (Entry scale path source coefficient rotationFactory
  normalizerFamily)) (index : Nat)
    (bound : index < entries.length) (childBound : 2 * index < (refineEntries entries).length),
    (refineEntries entries)[2 * index]'childBound = (entries[index]'bound).refine.1
  | [], _index, bound, _childBound => by nomatch bound
  | _entry :: _remaining, 0, _bound, _childBound => rfl
  | entry :: remaining, index + 1, bound, childBound => by
      have remainingBound : index < remaining.length := Nat.lt_of_succ_lt_succ bound
      have remainingChildBound : 2 * index < (refineEntries remaining).length := by
        rewrite [refineEntries_length]
        omega0
      have shift : 2 * (index + 1) = (2 * index + 1) + 1 := by omega0
      apply (getElem_congr (show refineEntries (entry :: remaining) =
        entry.refine.1 :: entry.refine.2 :: refineEntries remaining from rfl) shift childBound).trans
      exact refineEntries_get_left remaining index remainingBound remainingChildBound

/-- The odd original child coordinate reads the same retained parent's actual midpoint child. -/
theorem refineEntries_get_right : ∀ (entries : List (Entry scale path source coefficient rotationFactory
  normalizerFamily)) (index : Nat)
    (bound : index < entries.length) (childBound : 2 * index + 1 < (refineEntries entries).length),
    (refineEntries entries)[2 * index + 1]'childBound = (entries[index]'bound).refine.2
  | [], _index, bound, _childBound => by nomatch bound
  | _entry :: _remaining, 0, _bound, _childBound => rfl
  | entry :: remaining, index + 1, bound, childBound => by
      have remainingBound : index < remaining.length := Nat.lt_of_succ_lt_succ bound
      have remainingChildBound : 2 * index + 1 < (refineEntries remaining).length := by
        rewrite [refineEntries_length]
        omega0
      have shift : 2 * (index + 1) + 1 = ((2 * index + 1) + 1) + 1 := by omega0
      apply (getElem_congr (show refineEntries (entry :: remaining) =
        entry.refine.1 :: entry.refine.2 :: refineEntries remaining from rfl) shift childBound).trans
      exact refineEntries_get_right remaining index remainingBound remainingChildBound

/-- The actual child inventory is the ordered concatenation of each retained parent's original two children. -/
theorem refineEntries_eq_flatMap : ∀ entries : List (Entry scale path source coefficient rotationFactory
  normalizerFamily),
    refineEntries entries = entries.flatMap (fun entry => [entry.refine.1, entry.refine.2])
  | [] => rfl
  | entry :: tail => by
      dsimp only [refineEntries, List.flatMap]
      rewrite [refineEntries_eq_flatMap tail]
      rfl

/-- Every actual retained child preserves its parent inventory's original enclosing bounds. -/
theorem refineEntries_within {lower upper : Rational} : ∀ entries : List (Entry scale path source coefficient
  rotationFactory normalizerFamily),
    (∀ entry ∈ entries, entry.interval.Within lower upper) →
      ∀ child ∈ refineEntries entries, child.interval.Within lower upper
  | [], _, child, member => by nomatch member
  | entry :: tail, within, child, member => by
      dsimp only [refineEntries] at member
      rcases Membership.mem_cons.mp member with first | rest
      · exact first ▸ (entry.refine_within (within entry (List.mem_cons_self ..))).1
      · rcases Membership.mem_cons.mp rest with second | rest
        · exact second ▸ (entry.refine_within (within entry (List.mem_cons_self ..))).2
        · exact refineEntries_within tail
            (fun other member => within other (List.mem_cons_of_mem entry member)) child rest

/-- Refine the supplied occurrence inventory with its domain-indexed value producer.

Each first child keeps its parent's cache; the second child uses one value
constructed at the actual midpoint. The result retains domain evidence for
every child so that the same producer can be used at later stages.
-/
@[expose] def refineEntriesWith {lower upper : Rational}
    (factory : ValuesFactory (scale := scale) (map := map)
      (coefficient := coefficient) (rotationFactory := rotationFactory)
      (normalizerFamily := normalizerFamily) lower upper) :
    (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily)) →
    (∀ entry ∈ entries, entry.interval.Within lower upper) →
    {children : List (Entry scale path source coefficient rotationFactory normalizerFamily) //
      ∀ child ∈ children, child.interval.Within lower upper}
  | [], _ => ⟨[], fun _ member => nomatch member⟩
  | entry :: tail, within =>
    let parentWithin := within entry (List.mem_cons_self ..)
    let midpoint := parentWithin.midpoint
    let children := entry.refineWithValues (factory _ midpoint.1 midpoint.2)
    let rest := refineEntriesWith factory tail
      (fun other member => within other (List.mem_cons_of_mem entry member))
    ⟨children.1 :: children.2 :: rest.val, by
      intro child member
      rcases Membership.mem_cons.mp member with first | remaining
      · cases first
        exact parentWithin.splitAt.1
      · rcases Membership.mem_cons.mp remaining with second | remaining
        · cases second
          exact parentWithin.splitAt.2
        · exact rest.property child remaining⟩

/-- Refine the retained bank once using its original ordered entries and producer. -/
@[expose] def refineWith {lower upper : Rational}
    (bank : Bank scale path source coefficient rotationFactory product normalizerFamily)
    (factory : ValuesFactory (scale := scale) (map := map)
      (coefficient := coefficient) (rotationFactory := rotationFactory)
      (normalizerFamily := normalizerFamily) lower upper)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within lower upper) :
    {result : Bank scale path source coefficient rotationFactory product normalizerFamily //
      ∀ entry ∈ result.entries, entry.interval.Within lower upper} :=
  let children := refineEntriesWith factory bank.entries within
  ⟨ofEntries scale path source children.val product, children.property⟩

/-- The refined bank retains exactly the ordered children produced from its saved entries. -/
theorem refineWith_entries {lower upper : Rational}
    (bank : Bank scale path source coefficient rotationFactory product normalizerFamily)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within lower upper) :
    (bank.refineWith factory within).val.entries = (refineEntriesWith factory bank.entries within).val := (rfl)

/-- The ordered children of a retained head use its saved left cache and one actual midpoint cache. -/
theorem refineEntriesWith_cons {lower upper : Rational}
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (entry : Entry scale path source coefficient rotationFactory normalizerFamily)
    (tail : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (within : ∀ other ∈ entry :: tail, other.interval.Within lower upper) :
    (refineEntriesWith factory (entry :: tail) within).val =
      let parentWithin := within entry (List.mem_cons_self ..)
      let midpoint := parentWithin.midpoint
      let children := entry.refineWithValues (factory _ midpoint.1 midpoint.2)
      children.1 :: children.2 ::
        (refineEntriesWith factory tail (fun other member => within other (List.mem_cons_of_mem entry member))).val :=
  (rfl)

/-- Every child preceding an actual parent prefix finishes before its time when those original parents do.

Actual midpoint bounds place each first child before its original parent
finish; second children retain that same finish. Structural recursion keeps
the original occurrence bounds and the doubled parent-prefix coordinate.
-/
theorem refineEntries_finishes_before (time : Rational) :
    ∀ (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily)) (count : Nat),
      (∀ entry ∈ entries, entry.interval.start ≤ entry.interval.finish) →
      (∀ (index : Nat) (bound : index < entries.length), index < count →
        ¬time ≤ (entries[index]'bound).interval.finish) →
      ∀ (previous : Nat) (bound : previous < (refineEntries entries).length), previous < 2 * count →
        ¬time ≤ ((refineEntries entries)[previous]'bound).interval.finish
  | [], _count, _ordered, _before, _previous, bound, _earlier => by nomatch bound
  | head :: remaining, count, ordered, before, previous, bound, earlier => by
      cases count with
      | zero => exact False.elim (by omega0)
      | succ count =>
          cases previous with
          | zero =>
              change ¬time ≤ Interval.midpoint head.interval
              intro inside
              exact before 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                (inside.trans (Interval.midpoint_bounds head.interval
                  (ordered head (List.mem_cons_self ..))).2)
          | succ previous =>
              cases previous with
              | zero => exact before 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
              | succ previous =>
                  have tailBound : previous < (refineEntries remaining).length :=
                    Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound)
                  have tailEarlier : previous < 2 * count := by omega0
                  exact refineEntries_finishes_before time remaining count
                    (fun entry member => ordered entry (List.mem_cons_of_mem head member))
                    (fun index bounded prior => before (index + 1) (Nat.succ_lt_succ bounded)
                      (Nat.succ_lt_succ prior)) previous tailBound tailEarlier

/-- The actual child rotation product regroups exactly into the same ordered parent occurrence pairs. -/
theorem refineEntries_rotation_product : ∀ entries : List (Entry scale path source),
    ((refineEntries entries).map Entry.rotation).prod =
      (entries.map (fun entry => entry.refine.1.rotation * entry.refine.2.rotation)).prod
  | [] => rfl
  | entry :: tail => by
      dsimp only [refineEntries]
      rewrite [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons,
        refineEntries_rotation_product tail]
      exact (Gaussian.Basic.mul_assoc _ _ _).symm

/-- The supplied fine bank's product reads its actual parent-to-child construction provenance.

The equality is an inventory construction equation. The conclusion is
derived from both retained factor and product caches; no desired operational
comparison or transport balance is supplied.
-/
theorem refined_rotationProduct_eq (coarse fine : Bank scale path source)
    (original : fine.entries = refineEntries coarse.entries) :
    fine.cached.rotationProduct =
      (coarse.entries.map (fun entry => entry.refine.1.rotation * entry.refine.2.rotation)).prod := by
  rewrite [fine.cached.rotationProduct_eq, fine.cached.rotationFactors_eq, original]
  exact refineEntries_rotation_product _

/-- The actual refined occurrence inventory preserves the original endpoint chain.

Every retained parent contributes its two actual original interval children.
Their common cut is the original affine midpoint; no unrelated gluing or
coverage premise replaces the original ordered incidence.
-/
theorem refineEntries_chain (start finish : Rational)
    (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (chain : Interval.Chain start finish (entries.map Entry.interval)) :
    Interval.Chain start finish ((refineEntries entries).map Entry.interval) := by
  induction entries generalizing start with
  | nil => exact chain
  | cons entry tail induction =>
      rcases entry with ⟨⟨first, last⟩, values⟩
      change Interval.Chain start finish (⟨first, last⟩ :: tail.map Entry.interval) at chain
      cases chain with
      | cons rest =>
          exact .cons (.cons (induction last rest))

/-- The original physical factor product telescopes its genuine metric normalizers along the retained endpoint chain. -/
theorem physical_product_chain (start finish : Rational) (entries : List (Entry scale path source))
    (chain : Interval.Chain start finish (entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (entries.map Entry.physical).prod =
      (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ : Canonical) *
          (entries.map Entry.rotation).prod := by
  induction entries generalizing start with
  | nil =>
      cases chain
      change (1 : Canonical) = (⟨_ / _, 0⟩ : Canonical) * 1
      rewrite [Gaussian.Basic.mul_one, Fraction.Field.div_eq_mul_inv_direct,
        Fraction.Field.mul_inv_cancel _ startDomain.2.2.ne']
      rfl
  | cons entry tail induction =>
      rcases entry with ⟨⟨first, last⟩, values⟩
      change Interval.Chain start finish (⟨first, last⟩ :: tail.map Entry.interval) at chain
      cases chain with
      | cons rest =>
          let entry : Entry scale path source := ⟨⟨start, last⟩, values⟩
          have headDomain := domains entry (List.mem_cons_self ..)
          have tailReading := induction last rest headDomain.2
            (fun other member => domains other (List.mem_cons_of_mem entry member))
          change entry.physical * (tail.map Entry.physical).prod =
            (_ : Canonical) * (entry.rotation * (tail.map Entry.rotation).prod)
          rewrite (config := {transparency := .default}) [entry.physical_eq headDomain.2, tailReading]
          rewrite [show entry.interval.start = start from rfl, show entry.interval.finish = last from rfl]
          have telescope := Fraction.Compatibility.div_mul_div_telescope
            (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))
            (scale.eval (Point.environment (map.eval ⟨last, 0⟩)))
            (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) headDomain.2.2.2.ne' finishDomain.2.2.ne'
          have scalar :
              (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
                scale.eval (Point.environment (map.eval ⟨last, 0⟩)), 0⟩ : Canonical) *
                ⟨scale.eval (Point.environment (map.eval ⟨last, 0⟩)) /
                  scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ =
                ⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
                  scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ := by
            exact (Gaussian.RationalEmbedding.coordinate_mul _ _).symm.trans
              (congrArg Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate telescope)
          calc
            _ = ((⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
                  scale.eval (Point.environment (map.eval ⟨last, 0⟩)), 0⟩ : Canonical) *
                ⟨scale.eval (Point.environment (map.eval ⟨last, 0⟩)) /
                  scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩) *
                (entry.rotation * (tail.map Entry.rotation).prod) := by
              ring1
            _ = _ := by rewrite [scalar]; rfl

/-- Both retained products satisfy the same physical normalization on the supplied original interval inventory.

The actual original chain, domains, factor lists and product caches remain
inputs. Their defining equations derive normalization without rebuilding a
step or refolding a product during execution.
-/
theorem physicalProduct_chain (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    bank.cached.physicalProduct =
      (⟨scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨finish, 0⟩)), 0⟩ : Canonical) * bank.cached.rotationProduct := by
  rewrite [bank.cached.physicalProduct_eq, bank.cached.physicalFactors_eq,
    bank.cached.rotationProduct_eq, bank.cached.rotationFactors_eq]
  exact physical_product_chain start finish bank.entries (original ▸ chain) startDomain finishDomain domains

/-- The real coordinate matrix of multiplication by the same retained physical product.

The product cache is read once. No occurrence, step curve, factor list or
list product is constructed by this coordinate action.
-/
def coordinateMatrix (bank : Bank scale path source) : Matrix2 Rational :=
  let product := bank.cached.physicalProduct
  ⟨product.re, -product.im, product.im, product.re⟩

/-- The retained coordinate matrix acts by the same saved Gaussian product. -/
theorem coordinateMatrix_apply (bank : Bank scale path source) (vector : Canonical) :
    Point.Vector.transform bank.coordinateMatrix ⟨vector.re, vector.im⟩ =
      ⟨(bank.cached.physicalProduct * vector).re, (bank.cached.physicalProduct * vector).im⟩ := by
  apply Point.ext <;> dsimp only [coordinateMatrix, Point.Vector.transform]
  · rewrite [Gaussian.Basic.mul_re]
    ring1
  · rewrite [Gaussian.Basic.mul_im]
    ring1

/-- The determinant of the saved product action is its original squared norm. -/
private theorem coordinateMatrix_determinant (bank : Bank scale path source) :
    bank.coordinateMatrix.determinant = bank.cached.physicalProduct.normSq := by
  dsimp only [coordinateMatrix, Matrix2.determinant, Canonical.normSq]
  ring1

/-- The actual endpoint scales normalize the same saved physical product. -/
private theorem physicalProduct_quadrance (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 * bank.cached.physicalProduct.normSq =
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 := by
  rewrite [bank.physicalProduct_chain start finish intervals original chain startDomain finishDomain domains,
    Canonical.normSq_mul, bank.cached.rotationProduct_normSq]
  change _ * (((_ / _) * (_ / _) + 0 * 0) * 1) = _
  have cancel := Fraction.Field.mul_inv_cancel _ finishDomain.2.2.ne'
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
      ((scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))⁻¹) *
      (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))⁻¹)) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- Genuine positive endpoint scales make the original whole-product matrix oriented and invertible. -/
private theorem coordinateMatrix_positive (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) : 0 < bank.coordinateMatrix.determinant := by
  rewrite [coordinateMatrix_determinant,
    bank.physicalProduct_chain start finish intervals original chain startDomain finishDomain domains,
    Canonical.normSq_mul, bank.cached.rotationProduct_normSq]
  have ratio := Fraction.Order.Field.div_pos_direct startDomain.2.2 finishDomain.2.2
  have positive := Fraction.Order.Arithmetic.mul_pos_direct ratio ratio
  exact (show ((scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) *
    (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) + 0 * 0) * 1 =
    (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) *
    (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
    scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) by ring1).symm ▸ positive

/-- Certify the same saved product action using the genuine original interval chain and scale domains.

Only the original invertible-matrix wrapper is constructed. The supplied
bank, occurrence inventory and product cache remain its original inputs.
-/
def coordinateMap (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) : Matrix2.Invertible Rational :=
  ⟨bank.coordinateMatrix,
    (bank.coordinateMatrix_positive start finish intervals original chain startDomain finishDomain domains).ne'⟩

/-- The certified coordinate map retains exactly the original bank's product matrix. -/
private theorem coordinateMap_matrix_proof (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (bank.coordinateMap start finish intervals original chain startDomain finishDomain domains).matrix =
      bank.coordinateMatrix := rfl

/-- The certified coordinate map retains exactly the original bank's product matrix. -/
theorem coordinateMap_matrix (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (bank.coordinateMap start finish intervals original chain startDomain finishDomain domains).matrix =
      bank.coordinateMatrix :=
  coordinateMap_matrix_proof bank start finish intervals original chain startDomain finishDomain domains

/-- The actual endpoint metric caches agree after the same saved product's coordinate action. -/
private theorem coordinateMatrix_pullback (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (first last : Gram Rational)
    (firstOriginal : first = (Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨start, 0⟩))
    (lastOriginal : last = (Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨finish, 0⟩)) :
    first.matrix = (last.pullback bank.coordinateMatrix).matrix := by
  have quadrance := bank.physicalProduct_quadrance start finish intervals original chain
    startDomain finishDomain domains
  rewrite [firstOriginal, lastOriginal, Field.Conformal.formAt, Field.Conformal.formAt,
    RationalFunction.eval_mul, RationalFunction.eval_mul]
  apply Matrix2.ext <;> dsimp only [Gram.pullback, Gram.ofCoefficients, Gram.ofMatrix,
    coordinateMatrix, Matrix2.mul, Matrix2.transpose]
  · calc
      _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 := by ring1
      _ = (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
          bank.cached.physicalProduct.normSq := quadrance.symm
      _ = _ := by dsimp only [Canonical.normSq]; ring1
  · ring1
  · ring1
  · calc
      _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 := by ring1
      _ = (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
          bank.cached.physicalProduct.normSq := quadrance.symm
      _ = _ := by dsimp only [Canonical.normSq]; ring1

/-- Adopt the supplied original map and endpoint Gram caches as the bank's oriented metric isometry.

The actual chain and scale domains derive metric compatibility. The saved
product supplies the determinant factor, and only the missing target
pullback is computed; no connection or source observation is replayed.
-/
def isometry (bank : Bank scale path source) (start finish : Rational)
    (intervals : List Interval) (original : intervals = bank.entries.map Entry.interval)
    (chain : Interval.Chain start finish intervals)
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (coordinates : Matrix2.Invertible Rational) (coordinatesOriginal : coordinates.matrix = bank.coordinateMatrix)
    (first last : Gram Rational)
    (firstOriginal : first = (Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨start, 0⟩))
    (lastOriginal : last = (Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨finish, 0⟩)) :
    Gram.Isometry first last coordinates :=
  let factor := bank.cached.physicalProduct.normSq
  let pullback := last.pullback coordinates.matrix
  Gram.Isometry.ofPullback factor
    (by rewrite [coordinatesOriginal]; exact bank.coordinateMatrix_determinant.symm)
    (by
      have positive := bank.coordinateMatrix_positive start finish intervals original chain
        startDomain finishDomain domains
      rewrite [bank.coordinateMatrix_determinant] at positive
      exact positive)
    pullback rfl (by
      change first.matrix = (last.pullback coordinates.matrix).matrix
      rewrite [coordinatesOriginal]
      exact bank.coordinateMatrix_pullback start finish intervals original chain startDomain finishDomain
        domains first last firstOriginal lastOriginal)

/-- The two original saved product actions compose through the same supplied Gaussian product.

The banks can retain different original path and differential owners. The
matrix equation reads their existing product caches and the supplied
composite product; no word, factor list, prefix or product fold is rebuilt.
-/
theorem coordinateMatrix_product
    {otherScale : RationalFunction 2} {otherMap : RationalMap}
    {otherPath : RationalMap.Horizontal otherMap 0} {otherSource : otherPath.curve.Differential}
    (first : Bank scale path source) (second : Bank otherScale otherPath otherSource)
    (product : Canonical) (original : product = second.cached.physicalProduct * first.cached.physicalProduct) :
    Matrix2.mul second.coordinateMatrix first.coordinateMatrix =
      (⟨product.re, -product.im, product.im, product.re⟩ : Matrix2 Rational) := by
  rewrite [original]
  apply Matrix2.ext <;> dsimp only [coordinateMatrix, Matrix2.mul]
  · rewrite [Gaussian.Basic.mul_re]
    ring1
  · rewrite [Gaussian.Basic.mul_im]
    ring1
  · rewrite [Gaussian.Basic.mul_im]
    ring1
  · rewrite [Gaussian.Basic.mul_re]
    ring1

/-- The supplied product of two genuinely closing physical banks is their ordered rotation product.

Both original paths retain their own interval inventories, domains and
product caches. Equality of their actual middle and closing image points
cancels the positive conformal endpoint factors; no combined word or
product cache is constructed.
-/
theorem physicalProduct_closed
    {otherMap : RationalMap} {otherPath : RationalMap.Horizontal otherMap 0}
    {otherSource : otherPath.curve.Differential}
    (first : Bank scale path source) (second : Bank scale otherPath otherSource)
    (firstStart firstFinish secondStart secondFinish : Rational)
    (firstIntervals secondIntervals : List Interval)
    (firstOriginal : firstIntervals = first.entries.map Entry.interval)
    (secondOriginal : secondIntervals = second.entries.map Entry.interval)
    (firstChain : Interval.Chain firstStart firstFinish firstIntervals)
    (secondChain : Interval.Chain secondStart secondFinish secondIntervals)
    (firstStartDomain : Step.Domain scale map firstStart)
    (firstFinishDomain : Step.Domain scale map firstFinish)
    (secondStartDomain : Step.Domain scale otherMap secondStart)
    (secondFinishDomain : Step.Domain scale otherMap secondFinish)
    (firstDomains : ∀ entry ∈ first.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (secondDomains : ∀ entry ∈ second.entries, Step.Domain scale otherMap entry.interval.start ∧
      Step.Domain scale otherMap entry.interval.finish)
    (middle : map.eval ⟨firstFinish, 0⟩ = otherMap.eval ⟨secondStart, 0⟩)
    (closing : map.eval ⟨firstStart, 0⟩ = otherMap.eval ⟨secondFinish, 0⟩)
    (product : Canonical)
    (original : product = second.cached.physicalProduct * first.cached.physicalProduct) :
    product = second.cached.rotationProduct * first.cached.rotationProduct := by
  rewrite [original,
    first.physicalProduct_chain firstStart firstFinish firstIntervals firstOriginal firstChain
      firstStartDomain firstFinishDomain firstDomains,
    second.physicalProduct_chain secondStart secondFinish secondIntervals secondOriginal secondChain
      secondStartDomain secondFinishDomain secondDomains, ← middle, ← closing]
  let a := scale.eval (Point.environment (map.eval ⟨firstStart, 0⟩))
  let b := scale.eval (Point.environment (map.eval ⟨firstFinish, 0⟩))
  have cancel : (b / a) * (a / b) = 1 := by
    calc
      (b / a) * (a / b) = b / b :=
        Fraction.Compatibility.div_mul_div_telescope b a b
          firstStartDomain.2.2.ne' firstFinishDomain.2.2.ne'
      _ = 1 := by
        rewrite [Fraction.Field.div_eq_mul_inv_direct]
        exact Fraction.Field.mul_inv_cancel b firstFinishDomain.2.2.ne'
  have scalar : (⟨b / a, 0⟩ : Canonical) * ⟨a / b, 0⟩ = 1 :=
    (Gaussian.RationalEmbedding.coordinate_mul _ _).symm.trans
      (congrArg Gaussian.RationalEmbedding.PolynomialEmbedding.coordinate cancel)
  calc
    _ = ((⟨b / a, 0⟩ : Canonical) * ⟨a / b, 0⟩) *
        (second.cached.rotationProduct * first.cached.rotationProduct) := by ring1
    _ = _ := by rewrite [scalar, Gaussian.Basic.one_mul]; rfl

/-- Original scalar normalizers factor out of the same two genuine quadratic multiplications. -/
private theorem quadratic_scaled_mul {determinant : Rational} (first last : Rational)
    (left right : Pair Rational determinant) :
    Pair.scale first left * Pair.scale last right = Pair.scale (first * last) (left * right) := by
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.mul_re, Pair.mul_im] <;> ring1

/-- The actual original fixed-Gram physical factors telescope their normalizers in retained chronological order. -/
theorem quadratic_physical_product_chain {determinant : Rational} (positive : 0 < determinant)
    (start finish : Rational) (entries : List (Entry scale path source coefficient (Step.Gram.rotation determinant)))
    (chain : Interval.Chain start finish (entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (entries.map (fun entry => (⟨entry.physical.re, entry.physical.im⟩ : Pair Rational determinant))).prod =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))
        ((entries.map (fun entry => (⟨entry.rotation.re, entry.rotation.im⟩ : Pair Rational determinant))).prod) := by
  induction entries generalizing start with
  | nil =>
      cases chain
      change (1 : Pair Rational determinant) = Pair.scale (_ / _) 1
      rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_inv_cancel _ startDomain.2.2.ne']
      apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1
  | cons entry tail induction =>
      rcases entry with ⟨⟨first, last⟩, values⟩
      change Interval.Chain start finish (⟨first, last⟩ :: tail.map Entry.interval) at chain
      cases chain with
      | cons rest =>
          let entry : Entry scale path source coefficient (Step.Gram.rotation determinant) := ⟨⟨start, last⟩, values⟩
          have headDomain := domains entry (List.mem_cons_self ..)
          have tailReading := induction last rest headDomain.2
            (fun other member => domains other (List.mem_cons_of_mem entry member))
          have headReading : (⟨entry.physical.re, entry.physical.im⟩ : Pair Rational determinant) =
              Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
                scale.eval (Point.environment (map.eval ⟨last, 0⟩)))
                  ⟨entry.rotation.re, entry.rotation.im⟩ := by
            have original := congrArg (fun value : Canonical =>
              (⟨value.re, value.im⟩ : Pair Rational determinant)) (entry.quadratic_physical_eq positive headDomain.2)
            rewrite [show entry.interval.start = start from rfl, show entry.interval.finish = last from rfl] at original
            apply original.trans
            apply Pair.ext <;> dsimp only [Pair.scale, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
          let coordinates (value : Canonical) : Pair Rational determinant := ⟨value.re, value.im⟩
          change coordinates entry.physical * (tail.map fun other => coordinates other.physical).prod =
            Pair.scale _ (coordinates entry.rotation * (tail.map fun other => coordinates other.rotation).prod)
          dsimp only [coordinates]
          rewrite (config := {transparency := .default}) [headReading, tailReading, quadratic_scaled_mul]
          have telescope := Fraction.Compatibility.div_mul_div_telescope
            (scale.eval (Point.environment (map.eval ⟨start, 0⟩)))
            (scale.eval (Point.environment (map.eval ⟨last, 0⟩)))
            (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) headDomain.2.2.2.ne' finishDomain.2.2.ne'
          rewrite [telescope]
          rfl

/-- The SAME two retained D-products have the true physical endpoint scale ratio derived from the original path chain.

Actual source/curve/differential owners, domains and the chronological
interval inventory remain supplied. Scalar cancellation is proved from the
original normalizer readings; no matrix or product relation is assumed.
-/
theorem quadratic_physicalProduct_chain {determinant : Rational} (positive : 0 < determinant)
    (bank : Bank scale path source coefficient (Step.Gram.rotation determinant) (Quadratic.multiply determinant))
    (start finish : Rational) (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) :
    (⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ : Pair Rational determinant) =
      Pair.scale (scale.eval (Point.environment (map.eval ⟨start, 0⟩)) /
        scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))
          ⟨bank.cached.rotationProduct.re, bank.cached.rotationProduct.im⟩ := by
  have physical := congrArg Prod.snd bank.cached.quadratic_products_pair
  have rotation := congrArg Prod.fst bank.cached.quadratic_products_pair
  dsimp only at physical rotation
  rewrite [physical, rotation]
  exact quadratic_physical_product_chain positive start finish bank.entries chain startDomain finishDomain domains

/-- Read the actual saved physical D-product through its original division-free Gram physical matrix.

Only this matrix is constructed. The original bank, factor lists, normalizer,
rotation curves and all quotient differentials remain the same cache owners.
-/
@[expose] def gramMatrix (form : GramForm Rational)
    (bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)) : Matrix2 Rational :=
  let actual := bank.cached.physicalProduct
  Step.Gram.vectorMatrix form ⟨actual.re, actual.im⟩

/-- The computed bank matrix acts by its same original physical product through the genuine Gram normalization. -/
theorem gramMatrix_apply (form : GramForm Rational) (positive : form.Positive)
    (bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)) (vector : Point Rational) :
    Point.Vector.transform (bank.gramMatrix form) vector = Step.Gram.action form
      ⟨bank.cached.physicalProduct.re, bank.cached.physicalProduct.im⟩ 1 vector :=
  Step.Gram.vectorMatrix_apply form positive _ vector

/-- The actual target scale cancels the original normalizers in the physical matrix's same Gram quadrance. -/
theorem gramMatrix_scaled_quadrance (form : GramForm Rational) (positive : form.Positive)
    (bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)) (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (domains : ∀ entry ∈ bank.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) (vector : Point Rational) :
    (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
      form.quadrance (Point.Vector.transform (bank.gramMatrix form) vector) =
        (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * form.quadrance vector := by
  dsimp only [gramMatrix]
  rewrite [Step.Gram.vectorMatrix_quadrance form positive,
    bank.quadratic_physicalProduct_chain positive.2 start finish chain startDomain finishDomain domains,
    Pair.norm_scale, bank.cached.quadratic_rotationProduct_norm positive.2]
  have cancel := Fraction.Field.mul_inv_cancel
    (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) finishDomain.2.2.ne'
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 * form.quadrance vector *
      ((scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))⁻¹) *
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) *
          (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))⁻¹)) := by ring1
    _ = _ := by rewrite [cancel]; ring1

/-- Actual endpoint scale cancellation transports the SAME two saved product errors to physical Gram quadrance.

Both original occurrence chains and domain banks remain independent.
Their genuine normalizer readbacks give the common physical endpoint ratio;
the computed matrix difference and original Gram action then derive this
identity, without a desired comparison or matrix equality premise.
-/
theorem gramMatrix_difference_quadrance (form : GramForm Rational) (positive : form.Positive)
    (first last : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)) (start finish : Rational)
    (firstChain : Interval.Chain start finish (first.entries.map Entry.interval))
    (lastChain : Interval.Chain start finish (last.entries.map Entry.interval))
    (startDomain : Step.Domain scale map start) (finishDomain : Step.Domain scale map finish)
    (firstDomains : ∀ entry ∈ first.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish)
    (lastDomains : ∀ entry ∈ last.entries, Step.Domain scale map entry.interval.start ∧
      Step.Domain scale map entry.interval.finish) (vector : Point Rational) :
    (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) ^ 2 *
      form.quadrance ⟨(Point.Vector.transform (first.gramMatrix form) vector).x -
        (Point.Vector.transform (last.gramMatrix form) vector).x,
        (Point.Vector.transform (first.gramMatrix form) vector).y -
        (Point.Vector.transform (last.gramMatrix form) vector).y⟩ =
      (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
        (((⟨first.cached.rotationProduct.re, first.cached.rotationProduct.im⟩ : Pair Rational form.determinant) -
          ⟨last.cached.rotationProduct.re, last.cached.rotationProduct.im⟩).norm) * form.quadrance vector := by
  dsimp only [gramMatrix]
  rewrite [Step.Gram.vectorMatrix_difference, Step.Gram.vectorMatrix_quadrance form positive,
    first.quadratic_physicalProduct_chain positive.2 start finish firstChain startDomain finishDomain firstDomains,
    last.quadratic_physicalProduct_chain positive.2 start finish lastChain startDomain finishDomain lastDomains]
  have scale_sub (ratio : Rational) (left right : Pair Rational form.determinant) :
      Pair.scale ratio left - Pair.scale ratio right = Pair.scale ratio (left - right) := by
    apply Pair.ext <;> dsimp only [Pair.scale] <;> simp only [Pair.sub_re, Pair.sub_im] <;> ring1
  rewrite [scale_sub, Pair.norm_scale]
  have cancel := Fraction.Field.mul_inv_cancel
    (scale.eval (Point.environment (map.eval ⟨finish, 0⟩))) finishDomain.2.2.ne'
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  calc
    _ = (scale.eval (Point.environment (map.eval ⟨start, 0⟩))) ^ 2 *
      (((⟨first.cached.rotationProduct.re, first.cached.rotationProduct.im⟩ : Pair Rational form.determinant) -
        ⟨last.cached.rotationProduct.re, last.cached.rotationProduct.im⟩).norm) * form.quadrance vector *
      ((scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) *
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))⁻¹) *
        (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)) *
          (scale.eval (Point.environment (map.eval ⟨finish, 0⟩)))⁻¹)) := by ring1
    _ = _ := by rewrite [cancel]; ring1

end Bank

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Geometry.Plane.Point (RationalMap)

namespace Quadratic

/-- Invert the same retained coordinate factor by its genuine parameter-valued norm. -/
@[expose] def inverse (parameter : Rational) (value : Canonical) : Canonical :=
  let actual := (⟨value.re, value.im⟩ : Pair Rational parameter).inverse
  ⟨actual.re, actual.im⟩

/-- Coordinate inversion retains exactly the original quadratic pair's explicit inverse. -/
theorem inverse_pair (parameter : Rational) (value : Canonical) :
    (⟨(inverse parameter value).re, (inverse parameter value).im⟩ : Pair Rational parameter) =
      (⟨value.re, value.im⟩ : Pair Rational parameter).inverse := by rfl

/-- Finite original pair products concatenate without replacing their ordered factors. -/
private theorem pair_product_append {parameter : Rational} :
    ∀ (first last : List (Pair Rational parameter)), (first ++ last).prod = first.prod * last.prod
  | [], _ => (one_mul _).symm
  | head :: tail, last => by
      change head * (tail ++ last).prod = (head * tail.prod) * last.prod
      rewrite [pair_product_append tail last]
      exact (mul_assoc _ _ _).symm

/-- Reverse-ordered inverses cancel the same original finite pair word. -/
private theorem pair_reverse_inverse {parameter : Rational} :
    ∀ values : List (Pair Rational parameter), (∀ value ∈ values, value.norm ≠ 0) →
      (values.reverse.map Pair.inverse).prod * values.prod = 1
  | [], _ => one_mul _
  | head :: tail, nonzero => by
      rewrite [Reverse.reverse_cons, Map.map_append, List.map_cons, List.map_nil, pair_product_append,
        List.prod_cons, List.prod_nil, mul_one]
      change ((tail.reverse.map Pair.inverse).prod * head.inverse) * (head * tail.prod) = 1
      calc
        _ = (tail.reverse.map Pair.inverse).prod * ((head.inverse * head) * tail.prod) := by
          rewrite [mul_assoc, ← mul_assoc head.inverse head tail.prod]
          rfl
        _ = (tail.reverse.map Pair.inverse).prod * tail.prod := by
          rewrite [head.inverse_mul (nonzero head (List.mem_cons_self ..)), one_mul]
          rfl
        _ = 1 := pair_reverse_inverse tail (fun value member => nonzero value (List.mem_cons_of_mem head member))

/-- The retained coordinate word's reverse uses its actual inverses and cancels its same original product.

Every nonzero norm belongs to an original retained factor. Reversing this
finite list constructs no normalizer, rotation or independently recomputed
backward step.
-/
theorem reverse_product (parameter : Rational) (values : List Canonical)
    (nonzero : ∀ value ∈ values, (⟨value.re, value.im⟩ : Pair Rational parameter).norm ≠ 0) :
    multiply parameter (product parameter (values.reverse.map (inverse parameter))) (product parameter values) = 1 := by
  have actual := pair_reverse_inverse (values.map (fun value => (⟨value.re, value.im⟩ : Pair Rational parameter)))
    (by
      intro value member
      rcases Map.mem_map.mp member with ⟨original, present, same⟩
      cases same
      exact nonzero original present)
  have transformed :
      ((values.reverse.map (inverse parameter)).map
        (fun value => (⟨value.re, value.im⟩ : Pair Rational parameter))) =
      (values.map (fun value => (⟨value.re, value.im⟩ : Pair Rational parameter))).reverse.map Pair.inverse := by
    rewrite [← Reverse.map_reverse, Map.map_map, Map.map_map]
    rfl
  have productReading := multiply_pair parameter
    (product parameter (values.reverse.map (inverse parameter))) (product parameter values)
  rewrite [product_pair, product_pair, transformed] at productReading
  have same := productReading.trans actual
  exact Gaussian.Basic.ext (congrArg Pair.re same) (congrArg Pair.im same)

end Quadratic

namespace Cached

variable {scalar : RationalFunction 2} {base : RationalMap} {path : RationalMap.Horizontal base 0}
  {source : path.curve.Differential} {coefficient : Rational → Rational}
  {rotationFactory : Rational → Rational → RationalCurve} {normalizerFamily : Rational → RationalMap}
  {entries : List (Entry scalar path source coefficient rotationFactory normalizerFamily)} {parameter : Rational}

/-- A reversal retains the original forward cache, reversed inverse factors and their same original product
  operation. -/
abbrev Reversal (cached : Cached scalar path source entries (Quadratic.multiply parameter)) :=
  {actual : List Canonical × Canonical //
    actual.1 = cached.physicalFactors.reverse.map (Quadratic.inverse parameter) ∧
      actual.2 = Quadratic.product parameter actual.1}

/-- Adopt a completed reversal first, otherwise reverse the saved factors and fold them once. -/
def reverse (cached : Cached scalar path source entries (Quadratic.multiply parameter))
    (retained : Option (Reversal cached)) : Reversal cached :=
  match retained with
  | some actual => actual
  | none =>
      let factors := cached.physicalFactors.reverse.map (Quadratic.inverse parameter)
      let product := Quadratic.product parameter factors
      ⟨(factors, product), rfl, rfl⟩

/-- Whole reversal adoption keeps the exact supplied inverse-factor and product caches. -/
theorem reverse_some (cached : Cached scalar path source entries (Quadratic.multiply parameter))
    (actual : Reversal cached) : reverse cached (some actual) = actual := by rfl

/-- The missing reversal branch reads only the saved factor list and original quadratic product. -/
theorem reverse_none (cached : Cached scalar path source entries (Quadratic.multiply parameter)) :
    reverse cached none =
      let factors := cached.physicalFactors.reverse.map (Quadratic.inverse parameter)
      let product := Quadratic.product parameter factors
      (⟨(factors, product), rfl, rfl⟩ : Reversal cached) := by rfl

namespace Reversal

/-- Read the same stored reverse-ordered inverse factors. -/
@[expose] def factors {cached : Cached scalar path source entries (Quadratic.multiply parameter)}
    (actual : Reversal cached) : List Canonical := actual.val.1

/-- Read the same stored reverse product without another fold. -/
@[expose] def product {cached : Cached scalar path source entries (Quadratic.multiply parameter)}
    (actual : Reversal cached) : Canonical := actual.val.2

/-- The actual cached reversal cancels its original stored forward product.

The input nonzero norms are genuine retained-factor domain conditions.
The result concerns these same computed factors, not any fresh backward
Newton approximations.
-/
theorem cancel {cached : Cached scalar path source entries (Quadratic.multiply parameter)}
    (actual : Reversal cached)
    (nonzero : ∀ value ∈ cached.physicalFactors,
      (⟨value.re, value.im⟩ : Pair Rational parameter).norm ≠ 0) :
    Quadratic.multiply parameter actual.product cached.physicalProduct = 1 := by
  change Quadratic.multiply parameter actual.val.2 cached.physicalProduct = 1
  rewrite [actual.property.2, cached.physicalProduct_eq]
  change Quadratic.multiply parameter (Quadratic.product parameter actual.val.1)
    (Quadratic.product parameter cached.physicalFactors) = 1
  rewrite [actual.property.1]
  exact Quadratic.reverse_product parameter cached.physicalFactors nonzero

end Reversal

end Cached

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

end
