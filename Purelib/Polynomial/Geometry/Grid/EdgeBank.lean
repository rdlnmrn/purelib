module

public import Purelib.Polynomial.Geometry.Grid.Walks
public import Purelib.Data.List.Attach
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Components.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Materialized payload banks on the original positive grid edges

One finite traversal retains every increasing horizontal and vertical edge
payload. The original grid, exact endpoint key and entry type remain
parameters, and checked coverage refers to that same stored entry spine.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Polynomial

universe u

set_option genInjectivity false in
/-- A stored payload bank with exact ordered-endpoint coverage of every original positive grid edge.

The payload type retains its own mathematical owners. Coverage identifies
actual endpoint pairs in the materialized list, preserving the original
axis ordering and every occurrence of a supplied payload.
-/
structure EdgeBank {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
    (grid : ClearGrid polynomial ambient) (Entry : Type u)
    (key : Entry → Gaussian.Basic.Canonical × Gaussian.Basic.Canonical) where
  /-- The materialized original positive-edge payloads in their retained grid traversal order. -/
  entries : List Entry
  /-- Every original positive horizontal edge has its same ordered endpoint key in the stored bank. -/
  horizontal : ∀ interval ∈ grid.xIntervals, ∀ line ∈ grid.horizontal,
    (Gaussian.Components.Basic.point interval.lower.coordinate line.coordinate,
      Gaussian.Components.Basic.point interval.upper.coordinate line.coordinate) ∈ entries.map key
  /-- Every original positive vertical edge has its same ordered endpoint key in the stored bank. -/
  vertical : ∀ interval ∈ grid.yIntervals, ∀ line ∈ grid.vertical,
    (Gaussian.Components.Basic.point line.coordinate interval.lower.coordinate,
      Gaussian.Components.Basic.point line.coordinate interval.upper.coordinate) ∈ entries.map key

constructive_injectivity EdgeBank

namespace EdgeBank

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}

/-- Materialize each original positive grid-edge payload once and certify the same ordered endpoint coverage. -/
@[expose] def build (grid : ClearGrid polynomial ambient) {Entry : Type u}
    (key : Entry → Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (make : ∀ {start finish}, Walks.Edge grid start finish → Entry)
    (make_key : ∀ {start finish} (edge : Walks.Edge grid start finish), key (make edge) = (start, finish)) :
    EdgeBank grid Entry key := by
  let horizontal := grid.xIntervals.attach.flatMap fun interval =>
    grid.horizontal.attach.map fun line => make (.horizontal interval.val interval.property line.val line.property)
  let vertical := grid.yIntervals.attach.flatMap fun interval =>
    grid.vertical.attach.map fun line => make (.vertical interval.val interval.property line.val line.property)
  refine ⟨horizontal ++ vertical, ?_, ?_⟩
  · intro interval adjacent line member
    apply Map.mem_map.mpr
    refine ⟨make (.horizontal interval adjacent line member), Membership.mem_append.mpr (Or.inl ?_), make_key _⟩
    exact Flatten.mem_flatMap.mpr ⟨⟨interval, adjacent⟩, Attach.mem_attach _ _,
      Map.mem_map.mpr ⟨⟨line, member⟩, Attach.mem_attach _ _, rfl⟩⟩
  · intro interval adjacent line member
    apply Map.mem_map.mpr
    refine ⟨make (.vertical interval adjacent line member), Membership.mem_append.mpr (Or.inr ?_), make_key _⟩
    exact Flatten.mem_flatMap.mpr ⟨⟨interval, adjacent⟩, Attach.mem_attach _ _,
      Map.mem_map.mpr ⟨⟨line, member⟩, Attach.mem_attach _ _, rfl⟩⟩

/-- Every actual stored payload retains any property certified for the original edge constructor.

Membership selects its original horizontal or vertical occurrence in the
materialized traversal. The property applies to that same stored value,
without constructing another edge or searching by its endpoint key.
-/
theorem build_property (grid : ClearGrid polynomial ambient) {Entry : Type u}
    (key : Entry → Gaussian.Basic.Canonical × Gaussian.Basic.Canonical)
    (make : ∀ {start finish}, Walks.Edge grid start finish → Entry)
    (make_key : ∀ {start finish} (edge : Walks.Edge grid start finish), key (make edge) = (start, finish))
    (property : Entry → Prop)
    (make_property : ∀ {start finish} (edge : Walks.Edge grid start finish), property (make edge))
    (entry : Entry) (member : entry ∈ (build grid key make make_key).entries) : property entry := by
  change entry ∈
    (grid.xIntervals.attach.flatMap fun interval => grid.horizontal.attach.map fun line =>
      make (.horizontal interval.val interval.property line.val line.property)) ++
    (grid.yIntervals.attach.flatMap fun interval => grid.vertical.attach.map fun line =>
      make (.vertical interval.val interval.property line.val line.property)) at member
  rcases Membership.mem_append.mp member with horizontal | vertical
  · rcases Flatten.mem_flatMap.mp horizontal with ⟨interval, _, lineMember⟩
    rcases Map.mem_map.mp lineMember with ⟨line, _, same⟩
    exact same ▸ make_property (.horizontal interval.val interval.property line.val line.property)
  · rcases Flatten.mem_flatMap.mp vertical with ⟨interval, _, lineMember⟩
    rcases Map.mem_map.mp lineMember with ⟨line, _, same⟩
    exact same ▸ make_property (.vertical interval.val interval.property line.val line.property)

end EdgeBank

end Purelib.Polynomial.Geometry.Grid
