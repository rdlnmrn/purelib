module

import Purelib.Geometry.Polygons.SignedArea.BoxChains

/-! # Ordered indexed side flux -/

namespace TestPurelib.Geometry.PolygonBoxFlux

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Polygons.SignedArea.CoordinateBoundary (edgeSum)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)

/-- The list repeats an edge, reverses it, and retains a zero-length edge. -/
private def occurrences : List (OrientedEdge 2) := [⟨0, 1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩]

/-- Two vertices on a horizontal line. -/
private def horizontalCoordinates (i : Fin 2) : Canonical :=
  ⟨if i.val = 0 then 0 else 2, 3⟩

/-- Two vertices on a vertical line. -/
private def verticalCoordinates (i : Fin 2) : Canonical :=
  ⟨4, if i.val = 0 then 0 else 2⟩

/-- The horizontal bridge applies to the original non-chain occurrence list. -/
private theorem horizontal_bridge :
    edgeSum horizontalCoordinates occurrences = -3 * IntervalFlux.displacement
      (occurrences.map (fun edge => ((horizontalCoordinates edge.start).re,
        (horizontalCoordinates edge.finish).re))) / 2 :=
  BoxChains.horizontal_displacement horizontalCoordinates 3 occurrences (fun _ _ => ⟨rfl, rfl⟩)

/-- The vertical bridge applies to the same original occurrence list. -/
private theorem vertical_bridge :
    edgeSum verticalCoordinates occurrences = 4 * IntervalFlux.displacement
      (occurrences.map (fun edge => ((verticalCoordinates edge.start).im,
        (verticalCoordinates edge.finish).im))) / 2 :=
  BoxChains.vertical_displacement verticalCoordinates 4 occurrences (fun _ _ => ⟨rfl, rfl⟩)

/-- The retained repeated and reversed occurrences have net displacement two. -/
private theorem horizontal_readback : edgeSum horizontalCoordinates occurrences = -3 := by decide

/-- The same occurrence pattern gives the vertical contribution four. -/
private theorem vertical_readback : edgeSum verticalCoordinates occurrences = 4 := by decide

end TestPurelib.Geometry.PolygonBoxFlux
