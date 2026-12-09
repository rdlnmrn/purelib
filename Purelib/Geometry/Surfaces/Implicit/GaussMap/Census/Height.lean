module
import Purelib.Geometry.Space.Box.Partition.Interior

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Height.Samples
public import Purelib.Topology.Surface.Triangulation.Height.Runs
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Data.Rat.Sign.Basic

/-! # The original normal-preimage census and the Euler count of a physical mesh -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_ite_eq sumFin_swap sumFin_zero)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Sign.Basic (sign sign_of_neg sign_of_pos)
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold VertexLink)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box cell : Box}
  {system : NormalEquations equation ray} {partition : box.Partition}
  {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- The actual mesh vertex representing an original signed normal-preimage name.

The physical point of the retained vertex belongs to the strict interior
of that name's leaf. Its local index for the original physical height is
the name's signed contribution supported on its selected ray. -/
public structure HeightStar (name : NamedPreimage system cell) (owner : Stokes.Triangulation vertexCount faceCount)
    (points : Fin vertexCount → Vector3 Rational) where
  /-- The actual center of the original mesh link. -/
  vertex : Fin vertexCount
  /-- Its original physical point is strictly in the name's original cell. -/
  inside : cell.StrictContains (spatialCoordinate (points vertex))
  /-- The original height index agrees with the name's contribution on the whole normal line. -/
  index_eq : owner.heightIndex (fun vertex => system.height (points vertex)) vertex =
    name.contribution true + name.contribution false

/-- A local exact-root height computation yields a star for the original name.

The cofactor sign is read at the same original representative. The
name's inward correction rules out a leaf-boundary center, while the
uniform determinant and pivot bounds identify its signed contribution.
-/
public def HeightStar.ofExact (name : NamedPreimage system cell) (root : SignedPreimage system cell)
    (points : Fin vertexCount → Vector3 Rational) (vertex : Fin vertexCount)
    (center : points vertex = root.point)
    (index : owner.heightIndex (fun vertex => system.height (points vertex)) vertex =
      sign (NormalEquations.cofactor root.jet root.point)) :
    HeightStar name owner points where
  vertex := vertex
  inside := center ▸ name.strict_of_residual root.inside le_rfl name.residualCutoff_pos.le
    (NormalEquations.residualWithin_of_zero root.zero)
  index_eq := by
    have orientation := name.orientation_at_root root.jet root.inside root.zero
    rw [index, name.contribution_both]
    cases chosen : name.orientationPositive
    · rw [chosen] at orientation
      exact sign_of_neg orientation
    · rw [chosen] at orientation
      exact sign_of_pos orientation

/-- The exact physical star stores the original supplied mesh vertex. -/
public theorem HeightStar.ofExact_vertex (name : NamedPreimage system cell) (root : SignedPreimage system cell)
    (points : Fin vertexCount → Vector3 Rational) (vertex : Fin vertexCount)
    (center : points vertex = root.point)
    (index : owner.heightIndex (fun v => system.height (points v)) vertex =
      sign (NormalEquations.cofactor root.jet root.point)) :
    (HeightStar.ofExact name root points vertex center index).vertex = vertex := (rfl)

/-- Read the center only from a named original leaf and its corresponding physical star. -/
private def center {points : Fin vertexCount → Vector3 Rational} :
    (leaf : NamedLeaf system cell) →
    (∀ name, leaf = .inr name → HeightStar name owner points) → Option (Fin vertexCount)
  | .inl _, _ => none
  | .inr name, star => some (star name rfl).vertex

/-- An excluded original leaf has no physical mesh center in the census. -/
private theorem center_excluded {points : Fin vertexCount → Vector3 Rational} {leaf : NamedLeaf system cell}
    (star : ∀ name, leaf = .inr name → HeightStar name owner points)
    {excluded : Exclusion system cell} (same : leaf = .inl excluded) : center leaf star = none := by
  cases same
  rfl

/-- A named original leaf selects exactly the original center supplied for that name. -/
private theorem center_named {points : Fin vertexCount → Vector3 Rational} {leaf : NamedLeaf system cell}
    (star : ∀ name, leaf = .inr name → HeightStar name owner points)
    {name : NamedPreimage system cell} (same : leaf = .inr name) :
    center leaf star = some (star name same).vertex := by
  cases same
  rfl

/-- The center lookup keeps the original strict physical membership. -/
private theorem center_inside {points : Fin vertexCount → Vector3 Rational} {leaf : NamedLeaf system cell}
    (star : ∀ name, leaf = .inr name → HeightStar name owner points) {vertex : Fin vertexCount}
    (selected : center leaf star = some vertex) : cell.StrictContains (spatialCoordinate (points vertex)) := by
  cases leaf with
  | inl _ => cases selected
  | inr name =>
    rw [← Option.some.inj selected]
    exact (star name rfl).inside

/-- The two oriented ray counts sum to the Euler count of the actual original triangulation.

Each named leaf retains one physical height star. Different leaves cannot
select the same original vertex because their interiors are disjoint.
Every other original checked link has just one descending transition.
The summation uses all the original leaf and mesh indices in their own orders.
-/
public theorem signedCount_both_eq_euler (census : Named system partition) {gluing : Gluing owner}
    {orders : VectorData (LinkOrder owner) vertexCount} (surface : Manifold gluing orders)
    (closed : ∀ vertex, (orders vertex).closed = true) (points : Fin vertexCount → Vector3 Rational)
    (strict : Function.Injective (fun vertex => system.height (points vertex)))
    (stars : ∀ index name, census.leaf index = .inr name → HeightStar name owner points)
    (coverage : ∀ vertex, (∃ index name, ∃ read : census.leaf index = .inr name,
      (stars index name read).vertex = vertex) ∨
      VertexLink.Regular (orders vertex) (fun vertex => system.height (points vertex)) vertex) :
    census.signedCount true + census.signedCount false = owner.eulerCharacteristic := by
  let height (vertex : Fin vertexCount) := system.height (points vertex)
  let selected (index : Fin partition.leaves.length) := center (census.leaf index) (stars index)
  let entry (index : Fin partition.leaves.length) (vertex : Fin vertexCount) : Int :=
    if selected index = some vertex then owner.heightIndex height vertex else 0
  have disjoint {first last : Fin partition.leaves.length} {vertex : Fin vertexCount}
      (one : selected first = some vertex) (two : selected last = some vertex) : first = last :=
    partition.index_eq_of_strict_and_closed (center_inside (stars first) one)
      ((center_inside (stars last) two).contains)
  have row (index : Fin partition.leaves.length) :
      sumFin (entry index) = census.contribution index true + census.contribution index false := by
    rw [census.contribution_eq_match, census.contribution_eq_match]
    cases leaf : census.leaf index with
    | inl excluded =>
      refine (sumFin_congr (right := fun _ => (0 : Int)) ?_).trans sumFin_zero
      intro vertex
      unfold entry selected
      rw [center_excluded (stars index) leaf]
      rfl
    | inr name =>
      let star := stars index name leaf
      have read : selected index = some star.vertex := center_named (stars index) leaf
      calc
        _ = sumFin (fun vertex => if vertex = star.vertex then owner.heightIndex height vertex else 0) := by
          apply sumFin_congr
          intro vertex
          unfold entry
          rw [read]
          by_cases same : vertex = star.vertex
          · rw [same, ite_eq_left rfl, ite_eq_left rfl]
          · rw [ite_eq_right same, ite_eq_right (fun other => same (Option.some.inj other).symm)]
        _ = owner.heightIndex height star.vertex := sumFin_ite_eq star.vertex (owner.heightIndex height)
        _ = _ := star.index_eq
  have column (vertex : Fin vertexCount) :
      sumFin (fun index => entry index vertex) = owner.heightIndex height vertex := by
    rcases coverage vertex with ⟨original, name, read, atVertex⟩ | regular
    · have found : selected original = some vertex :=
        (center_named (stars original) read).trans (congrArg some atVertex)
      let atOriginal (index : Fin partition.leaves.length) :=
        if index = original then owner.heightIndex height vertex else 0
      refine (sumFin_congr (right := atOriginal) ?_).trans
        (sumFin_ite_eq original (fun _ => owner.heightIndex height vertex))
      intro index
      unfold entry atOriginal
      by_cases same : index = original
      · rw [same, ite_eq_left found, ite_eq_left rfl]
      · rw [ite_eq_right same, ite_eq_right (fun claims => same (disjoint claims found))]
    · have zero := (surface.links vertex).heightIndex_eq_zero_of_regular (closed vertex) height strict regular
      apply Eq.trans _ zero.symm
      refine (sumFin_congr (right := fun _ => (0 : Int)) ?_).trans sumFin_zero
      intro index
      unfold entry
      rw [zero]
      by_cases claims : selected index = some vertex
      · exact ite_eq_left claims
      · exact ite_eq_right claims
  rw [census.signedCount_eq_sum, census.signedCount_eq_sum, ← sumFin_add]
  calc
    _ = sumFin (fun index => sumFin (entry index)) := sumFin_congr (fun index => (row index).symm)
    _ = sumFin (fun vertex => sumFin (fun index => entry index vertex)) := sumFin_swap entry
    _ = sumFin (owner.heightIndex height) := sumFin_congr column
    _ = owner.eulerCharacteristic := owner.heightIndex_sum height

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
