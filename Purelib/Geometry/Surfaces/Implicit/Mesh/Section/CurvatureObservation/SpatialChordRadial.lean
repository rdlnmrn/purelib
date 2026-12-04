module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.CurvatureObservation.SpatialChord
public import Purelib.Geometry.Rational.Box.Content
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! # Exact original radial area in the linearized physical fan -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings

open GaussMap (chordDeterminant chordDeterminant_hessianPrediction)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_succ)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Content (boxContent)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Both original independent convex weights read the exact radial parameter displacement. -/
@[expose] public def radialChord (center corner : Point Rational) : Point Rational :=
  ⟨corner.x * (1 - corner.y) - center.x * (1 - center.y), corner.x * corner.y - center.x * center.y⟩

/-- The two radial chord coordinates are the changes of the same original retained convex weights. -/
public theorem radialChord_eq (center corner : Point Rational) :
    radialChord center corner =
      ⟨radialWeights corner 1 - radialWeights center 1, radialWeights corner 2 - radialWeights center 2⟩ := by
  rw [(radialWeights_eq corner).2.1, (radialWeights_eq corner).2.2, (radialWeights_eq center).2.1,
    (radialWeights_eq center).2.2]
  rfl

/-- The closed original perimeter has exact doubled radial area, independent of the selected reference center. -/
public theorem radialFan_eq (cell : Box) (center : Point Rational) :
    sumFin (fun slot : Fin 4 =>
      chordDeterminant (radialChord center (cornerParameter cell slot))
        (radialChord center (cornerParameter cell (next slot)))) =
      boxContent cell * (cell.xLower + cell.xUpper) := by
  repeat rw [sumFin_succ]
  let a : Point Rational := ⟨cell.xLower, cell.yLower⟩
  let b : Point Rational := ⟨cell.xUpper, cell.yLower⟩
  let c : Point Rational := ⟨cell.xUpper, cell.yUpper⟩
  let d : Point Rational := ⟨cell.xLower, cell.yUpper⟩
  let piece := fun x y : Point Rational => chordDeterminant (radialChord center x) (radialChord center y)
  change piece a b + (piece b c + (piece c d + (piece d a + 0))) =
    boxContent cell * (cell.xLower + cell.xUpper)
  dsimp only [piece, a, b, c, d, radialChord, chordDeterminant, boxContent, Box.widthX, Box.widthY]
  ring1

/-- A fixed physical linearization maps the original radial fan with its exact signed determinant.

When the matrix columns are the two original corrected horizontal
tangents, this is the physical doubled-area prediction. The right-hand
factor is twice the original rectangle content times its midpoint scale.
-/
public theorem linearizedRadialFan_eq (cell : Box) (center : Point Rational) (frame : Matrix Rational) :
    sumFin (fun slot : Fin 4 =>
      let a := radialChord center (cornerParameter cell slot)
      let b := radialChord center (cornerParameter cell (next slot))
      chordDeterminant (Graph.hessianPrediction frame a.x a.y) (Graph.hessianPrediction frame b.x b.y)) =
      frame.determinant * (boxContent cell * (cell.xLower + cell.xUpper)) := by
  rw [← radialFan_eq cell center, ← sumFin_mul_left]
  exact sumFin_congr fun slot => chordDeterminant_hessianPrediction frame
    (radialChord center (cornerParameter cell slot)) (radialChord center (cornerParameter cell (next slot)))

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.CurvatureObservation.CornerCrossings
