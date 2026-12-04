module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages
public import Purelib.Geometry.Space.Box.Partition
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Fin.Check

/-! # A signed census of exact normal preimages in an original spatial partition -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

namespace Check

/-- A resolved cell either excludes every root or retains an isolated exact witness. -/
@[expose] public def Resolved (result : Check system box) : Prop :=
  match result with
  | .excluded _ => True
  | .isolated _ => True
  | .unresolved _ _ => False

/-- Decide the resolution of an already retained original leaf check. -/
public instance (result : Check system box) : Decidable result.Resolved := by
  cases result
  · exact isTrue True.intro
  · exact isTrue True.intro
  · exact isFalse id

end Check

/-- One checked result at each actual original leaf, in the partition's retained order. -/
public abbrev Census (system : NormalEquations equation ray) (partition : box.Partition) :=
  DependentVector fun index : Fin partition.leaves.length => Check system (partition.leaves.get index)

namespace Census

variable {partition : box.Partition}

/-- Inspect all actual original leaves using optional exact witnesses on their own boxes. -/
public def inspect (system : NormalEquations equation ray) (partition : box.Partition)
    (candidates : ∀ index : Fin partition.leaves.length,
      Option {point : Vector3 Rational // (partition.leaves.get index).Contains (spatialCoordinate point)}) :
    Census system partition :=
  DependentVector.ofFn fun index => system.check (partition.leaves.get index) (candidates index)

/-- Check completeness or return the original index of the first unresolved leaf. -/
public def verify (census : Census system partition) : FiniteCheck (fun index => (census.get index).Resolved) :=
  FiniteCheck.check fun index => (census.get index).Resolved

/-- Recover the original enclosing-box membership of an isolated leaf witness. -/
public theorem inside_parent {index : Fin partition.leaves.length}
    (root : SignedPreimage system (partition.leaves.get index)) : box.Contains (spatialCoordinate root.point) :=
  (partition.leaf_refines (List.getElem_mem index.isLt)).contains root.inside

/-- Select the owner of an isolated point using the original partition's exact seam tie-break. -/
public def owner {index : Fin partition.leaves.length} (root : SignedPreimage system (partition.leaves.get index)) :
    Fin partition.leaves.length :=
  (partition.locate (spatialCoordinate root.point) (inside_parent root)).val

/-- Identical points in overlapping closed leaves have the same owner. -/
public theorem owner_eq_of_point_eq {first last : Fin partition.leaves.length}
    (a : SignedPreimage system (partition.leaves.get first))
    (b : SignedPreimage system (partition.leaves.get last)) (same : a.point = b.point) : owner a = owner b := by
  exact congrArg (fun w : {point : Vector3 Rational // box.Contains (spatialCoordinate point)} =>
    (partition.locate (spatialCoordinate w.val) w.property).val)
      (Subtype.ext (a1 := ⟨a.point, inside_parent a⟩) (a2 := ⟨b.point, inside_parent b⟩) same)

/-- Every rational zero is represented by its actual owner in a fully resolved census.

Even when a witness lies on multiple closed leaves, the representative is
at the one exact index returned by the original partition's point lookup.
-/
public theorem root_at_owner (census : Census system partition)
    (resolved : ∀ index, (census.get index).Resolved) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point))
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) :
    let index := (partition.locate (spatialCoordinate point) inside).val
    ∃ root : SignedPreimage system (partition.leaves.get index),
      census.get index = .isolated root ∧ root.point = point ∧ owner root = index := by
  let located := partition.locate (spatialCoordinate point) inside
  let index := located.val
  have available := resolved index
  cases read : census.get index with
  | excluded saved => exact False.elim (saved.no_root located.property zero)
  | unresolved _ _ => rw [read] at available; exact False.elim available
  | isolated root =>
    have pointEq := (root.unique located.property zero).symm
    refine ⟨root, read, pointEq, ?_⟩
    exact congrArg (fun w : {point : Vector3 Rational // box.Contains (spatialCoordinate point)} =>
      (partition.locate (spatialCoordinate w.val) w.property).val)
        (Subtype.ext (a1 := ⟨root.point, inside_parent root⟩) (a2 := ⟨point, inside⟩) pointEq)

/-- Read the signed contribution at its real owner, for one chosen ray of the original line. -/
public def contribution (census : Census system partition) (index : Fin partition.leaves.length)
    (resolved : (census.get index).Resolved) (positiveRay : Bool) : Int :=
  match census.get index, resolved with
  | .excluded _, _ => 0
  | .isolated root, _ => if owner root = index then root.contribution positiveRay else 0
  | .unresolved _ _, impossible => False.elim impossible

/-- Add the signed rational preimages of the chosen ray on the original partition.

The proof of complete leaf resolution prevents an unresolved leaf from
being silently omitted. Every crossing on a shared boundary is counted
only at its original owner.
-/
public def signedCount (census : Census system partition)
    (resolved : ∀ index, (census.get index).Resolved) (positiveRay : Bool) : Int :=
  (List.ofFn fun index => census.contribution index (resolved index) positiveRay).sum

end Census

end Purelib.Geometry.Surfaces.Implicit.GaussMap
