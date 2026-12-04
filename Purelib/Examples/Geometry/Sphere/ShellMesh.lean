module

public import Purelib.Geometry.Space.Sphere.Implicit
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation

/-!
# Preparing a tetrahedral mesh from the unit-sphere equation

The original box is cut into three closed slabs on each spatial axis.
The ordinary implicit checker certifies the resulting locations,
original polynomial signs and assembled linear section.
-/

namespace Purelib.Examples.Geometry.Sphere.ShellMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit

/-- The rational ambient box enclosing the entire unit sphere. -/
public def domain : Box :=
  ⟨fun _ => ⟨-3, 3, by decide +kernel⟩⟩

/-- Split every original leaf crossed by an interior cut perpendicular to the selected axis. -/
private def splitInside {box : Box} (partition : box.Partition) (axis : Fin 3)
    (coordinate : Rational) : box.Partition :=
  partition.refine fun child =>
    if below : (child.axis axis).lower < coordinate then
      if above : coordinate < (child.axis axis).upper then
        let cut : Box.Cut child := ⟨axis, coordinate, below, above⟩
        .split cut (.leaf cut.below) (.leaf cut.above)
      else .leaf child
    else .leaf child

/-- The original three-slab subdivision along all three axes. -/
public def partition : domain.Partition :=
  let cuts : List (Fin 3 × Rational) := [(0, -1/2), (0, 1/2), (1, -1/2), (1, 1/2), (2, -1/2), (2, 1/2)]
  cuts.foldl (fun subdivision cut => splitInside subdivision cut.1 cut.2) (.leaf _)

/-- The exact original geometric proposal and its exterior faces. -/
public def input : SectionInput domain :=
  SectionInput.ofPartition partition (BoundaryPartition.bisect domain [])

/-- Add the first-axis cut at −11/4 to each crossed shell leaf.

The cut refines the full outer negative slab. The refined input
retains the same original box and boundary subdivision.
-/
public def refinedInput : SectionInput domain :=
  SectionInput.ofPartition (splitInside partition 0 (-11/4)) input.boundary

/-- Split the negative slab at an active sphere latitude.

The new plane meets the original unit sphere. Its cut leaves are
conforming across the other two axes and retain the original boundary.
-/
public def activeRefinedInput : SectionInput domain :=
  SectionInput.ofPartition (splitInside partition 0 (-5/8)) input.boundary

/-- Resolve a small positive diagonal cube along the original sphere.

The two added coordinates on each axis leave the old central slab
signed while the diagonal cube's opposite corners straddle the original sphere.
-/
public def diagonalRefinedInput : SectionInput domain :=
  let cuts : List (Fin 3 × Rational) := [(0, 9/16), (0, 3/5), (1, 9/16), (1, 3/5), (2, 9/16), (2, 3/5)]
  SectionInput.ofPartition (cuts.foldl (fun subdivision cut => splitInside subdivision cut.1 cut.2) partition)
    input.boundary

/-- Run the ordinary implicit preparation with the original unit-sphere polynomial. -/
public def prepare : SectionInput.Outcome input equation :=
  input.prepare equation

end Purelib.Examples.Geometry.Sphere.ShellMesh
