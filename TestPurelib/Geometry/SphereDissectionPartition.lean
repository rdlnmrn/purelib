module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Partition
import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Integral

/-!
# Original sphere dissection interiors

These ordinary imports specialize within-face separation and parameter
injectivity to the retained integral map and preparation banks. Boundary
collapse, cross-face multiplicity and physical integration are separate claims.
-/

namespace TestPurelib.Geometry.SphereDissectionPartition

open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Surfaces.Atlas (CellDisjoint CellInjective)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection

/-- Select the retained triangle map for the face's original quadrant. -/
private def triangles (face : Fin 8) := Cells.Integral.triangleMaps.get (Cells.quadrant face)

/-- Select the retained cap map for the face's original quadrant. -/
private def caps (face : Fin 8) := Cells.Integral.capMaps.get (Cells.quadrant face)

/-- Select the cap map's retained preparation at the same quadrant. -/
private def prepared (face : Fin 8) := Cells.Integral.preparations.get (Cells.quadrant face)

/-- The actual retained triangle and cap images are separated within each face. -/
example (word : List (Fin 8 × Fin 2)) :
    CellDisjoint Cells.position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word :=
  cells_disjoint prepared triangles caps (fun face => Cells.Integral.triangleMaps_get (Cells.quadrant face))
    (fun face => Cells.Integral.capMaps_get (Cells.quadrant face)) word

/-- The same original map occurrences have unique strict-interior parameters. -/
example (word : List (Fin 8 × Fin 2)) :
    CellInjective Cells.position (fun cell : Fin 8 × Fin 2 => cell.1)
      (fun _ => Box.unit) (cellMaps triangles caps) word :=
  cells_injective prepared triangles caps (fun face => Cells.Integral.triangleMaps_get (Cells.quadrant face))
    (fun face => Cells.Integral.capMaps_get (Cells.quadrant face)) word

end TestPurelib.Geometry.SphereDissectionPartition
