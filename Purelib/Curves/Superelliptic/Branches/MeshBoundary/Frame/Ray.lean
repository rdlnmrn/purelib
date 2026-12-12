module

import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Location
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
public import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Data.Gaussian.Scale
import Purelib.Data.Rat.Fraction
import Purelib.Tactic.QuotientFreeOmega

/-! # Exact exterior ray intersection with the retained signed ordinary frame -/

namespace Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Square (corner edgePoint)
open Purelib.Geometry.Rational.Affine.Segment (line_im_of_eq line_re_of_eq)

/-- The original directed square slot determines the same oriented grid side. -/
@[expose] public def ofSquareSlot (slot : Fin 4) : GridSide :=
  ([GridSide.bottom, .right, .top, .left] : List GridSide).get slot

/-- An affine square ray hit lies on precisely the supporting line specified by its chosen slot.

At a shared corner the supplied original slot determines which of the two
valid incident side lines is used for the grid lookup.
-/
public theorem squarePoint_onLine (radius : Rational) (nonnegative : 0 ≤ radius) (slot : Fin 4)
    (clock : Rational) : (ofSquareSlot slot).OnLine (Box.symmetric radius nonnegative)
      (edgePoint radius slot clock) := by
  by_cases first : slot.val = 0
  · have same : slot = 0 := Fin.ext first
    subst slot
    exact line_im_of_eq (corner radius 0) (corner radius 1) rfl clock
  by_cases second : slot.val = 1
  · have same : slot = 1 := Fin.ext second
    subst slot
    exact line_re_of_eq (corner radius 1) (corner radius 2) rfl clock
  by_cases third : slot.val = 2
  · have same : slot = 2 := Fin.ext third
    subst slot
    exact line_im_of_eq (corner radius 2) (corner radius 3) rfl clock
  have bound := slot.isLt
  have same : slot = 3 := Fin.ext (by omega0)
  subst slot
  exact line_re_of_eq (corner radius 3) (corner radius 0) rfl clock

end Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps.GridSide

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Scale (scale)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid
open Purelib.Polynomial.Geometry.Grid.FramedClearGrid (AmbientFrame)
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors
namespace Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences

variable {chosenDepth sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : Roots.Power.Grid.FrameBank bank.grid degree}
  {edges : Roots.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}
  {sewing : exteriors.Sewing} {vertices : VertexBank refined} {identified : sewing.Vertices vertices}
  {meshes : identified.Meshes} {assembly : Incidence meshes} {neighbors : faces.NeighborBank}
  {sides : sewing.Sides neighbors} {prepared : assembly.BoundaryPreparation sides} {frame : AmbientFrame bank.grid}
  {walk : Walks.Walk bank.grid (point bank.ambient.xLower bank.ambient.yLower)
    (point bank.ambient.xLower bank.ambient.yLower)}
  {saved : prepared.FrameSources frame walk}

/-- An original exterior projection and its same actual signed fine source and clock. -/
@[expose] public def ExteriorRay (occurrences : saved.SourceOccurrences) (query : Canonical) : Type :=
  (projection : Box.Square.ExteriorSelection bank.radius query) ×
    (source : Fin saved.positions.length) ×
      {clock : Rational // (0 ≤ clock ∧ clock ≤ 1) ∧
        (occurrences.get source).point clock = scale projection.2.val.1 query ∧
        (GridSide.ofSquareSlot projection.1).FrameEdge bank.ambient (occurrences.get source).key}

/-- Intersect an exterior ray with the actual original signed fine frame.

The same original square selector retains its side, radial factor and
square clock. The fine lookup uses that selected side and returns the
actual stored ordinary occurrence and its own exact signed local clock.
At a corner it preserves the side chosen by the original selector.
-/
public def intersectExteriorRay (occurrences : saved.SourceOccurrences) (query : Canonical)
    (outside : ¬ bank.ambient.StrictContains query) : occurrences.ExteriorRay query := by
  let radius := bank.radius
  have positive : 0 < radius := bank.radius_positive
  let square := Box.symmetric radius positive.le
  have ambient : bank.ambient = square := bank.ambient_eq
  have exterior : ¬ square.StrictContains query :=
    Eq.mp (congrArg (fun box => ¬ box.StrictContains query) ambient) outside
  let projected := Box.Square.locateExterior radius positive query exterior
  let slot := projected.1
  let clock := projected.2.val.2
  let hit := Box.Square.edgePoint radius slot clock
  let side := GridSide.ofSquareSlot slot
  have unit : 0 ≤ clock ∧ clock ≤ 1 := ⟨projected.2.property.2.2.1, projected.2.property.2.2.2.1⟩
  have inside : bank.ambient.Contains hit :=
    Eq.mpr (congrArg (fun box => box.Contains hit) ambient) (Box.Square.edgePoint_inside positive.le slot unit)
  have line : side.OnLine bank.ambient hit :=
    Eq.mpr (congrArg (fun box => side.OnLine box hit) ambient)
      (GridSide.squarePoint_onLine radius positive.le slot clock)
  let located := occurrences.locateOnLine side inside line
  let source := located.1
  have read := located.2.property.2.1.trans projected.2.property.2.2.2.2
  exact ⟨projected, source, located.2.val, located.2.property.1, read, located.2.property.2.2⟩

end Sewing.Vertices.Meshes.Incidence.BoundaryPreparation.FrameSources.SourceOccurrences
end PuncturedFaces.CellMeshes.Refinement.Exteriors
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
