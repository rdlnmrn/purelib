module

public import Purelib.Roots.Continuation.ClearBoxPaths
public import Purelib.Polynomial.Geometry.Grid.Vertices
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Geometry.ClearPath

/-! Vertex membership for the literal clear-box route on a retained grid. -/

public section

namespace Purelib.Polynomial.Geometry.Grid.Extension

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Roots.Continuation

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}

/-- The literal retained clear-box route uses only endpoint coordinates from the same grid.

Its whole factory equation reduces the original zero, one or two-edge
construction. The actual possible corner combines the retained target's
real coordinate with the source's imaginary coordinate. No containing-edge
claim is inferred from box containment, and the supplied route is unchanged.
-/
theorem route_vertices {box : Box} (grid : ClearGrid polynomial ambient)
    (clearance : Clearance.Box.Region.RegionClearance polynomial box)
    (source target : Gaussian.Basic.Canonical) (first : box.Contains source) (last : box.Contains target)
    (route : ClearBoxPaths.Route polynomial box source target)
    (route_eq : route = ClearBoxPaths.Route.build clearance source target first last)
    (sourceOn : FromStates.ContainsVertex grid source) (targetOn : FromStates.ContainsVertex grid target) :
    FromStates.ContainsPathVertices grid route.path := by
  cases route_eq
  unfold ClearBoxPaths.Route.build
  split
  · rename_i same
    cases same
    exact sourceOn
  · dsimp only
    split
    · change FromStates.ContainsVertex grid source ∧ FromStates.ContainsVertex grid target
      exact ⟨sourceOn, targetOn⟩
    · split
      · change FromStates.ContainsVertex grid source ∧ FromStates.ContainsVertex grid target
        exact ⟨sourceOn, targetOn⟩
      · change FromStates.ContainsVertex grid source ∧
          FromStates.ContainsVertex grid (Gaussian.Components.Basic.point target.re source.im) ∧
          FromStates.ContainsVertex grid target
        exact ⟨sourceOn, ⟨targetOn.1, sourceOn.2⟩, targetOn⟩

end Purelib.Polynomial.Geometry.Grid.Extension
