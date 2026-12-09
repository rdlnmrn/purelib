module

public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Geometry.Rational.Affine.Segment.Directions
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Geometry.Grid.FramedClearGrid.BoundaryCells.Perimeter
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Exact coordinate length of the original signed native frame -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.List
open Purelib.Polynomial
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection (coordinateLength)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_eq_list_sum)
open Purelib.Data.Rat.Fraction (Rational)

variable {chosenDepth : Nat} {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors

variable {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes}

namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources

variable {assembly : Incidence meshes} {neighbors : faces.NeighborBank} {sides : sewing.Sides neighbors}
  {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid
    (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}

/-- The exact native dyadic key word has the enclosing square's coordinate perimeter.

The finite sum follows the saved word, with all original signed side
positions. Its value is independent of the grid spacing and dyadic depth.
-/
public theorem keys_sum_coordinateLength (saved : prepared.FrameSources frame walk) :
    (saved.keys.map (fun key => coordinateLength (key.2 - key.1))).sum = 8 * bank.radius := by
  let width (box : Box) : Rational := 2 * ((box.xUpper - box.xLower) + (box.yUpper - box.yLower))
  let lengthSum := fun keys : List (Canonical × Canonical) =>
    (keys.map (fun key => coordinateLength (key.2 - key.1))).sum
  have word : lengthSum saved.keys = width bank.ambient :=
    (congrArg lengthSum saved.keys_eq).trans
      ((congrArg (fun entries => lengthSum (entries.flatMap (fun entry => entry.2.edges chosenDepth entry.1.box)))
        saved.entries_eq).trans
        (AmbientFrame.boundaryCells_sum_refined_lengths frame chosenDepth saved.endpoints.1 saved.endpoints.2.1
          saved.endpoints.2.2.1 saved.endpoints.2.2.2))
  exact word.trans ((congrArg width bank.ambient_eq).trans (by
    change 2 * ((bank.radius - -bank.radius) + (bank.radius - -bank.radius)) = 8 * bank.radius
    ring1))

namespace SourceOccurrences

variable {saved : prepared.FrameSources frame walk}

/-- The same exact length bound reads the complete original source occurrence vector. -/
public theorem sum_key_coordinateLength (occurrences : saved.SourceOccurrences) :
    sumFin (fun source => coordinateLength ((occurrences.get source).key.2 - (occurrences.get source).key.1)) =
      8 * bank.radius := by
  let length (key : Canonical × Canonical) : Rational := coordinateLength (key.2 - key.1)
  let native := fun index : Fin saved.positions.length => length (occurrences.get index).key
  let indexed := fun index : Fin saved.positions.length =>
    length (saved.keys[(Fin.cast saved.positions_length index).val]'(Fin.cast saved.positions_length index).isLt)
  have each (index : Fin saved.positions.length) : native index = indexed index :=
    congrArg length (occurrences.key_eq index)
  exact (sumFin_eq_list_sum native).trans
    ((congrArg List.sum ((OfFn.Basic.ofFn_congr each).trans
      (OfFn.Basic.ofFn_map_cast saved.keys saved.positions_length length))).trans saved.keys_sum_coordinateLength)

end SourceOccurrences
end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
