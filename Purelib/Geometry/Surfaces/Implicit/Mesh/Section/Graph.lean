module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Neighborhood.Section
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift

/-! # Read a mesh face's original finite crossing in its covering graph -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Graph.Patch (NeighborhoodScale)
open Graph.Patch.NeighborhoodScale (CellChart PartitionCover)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {index : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
  {request : NeighborhoodScale equation box} {lifted : FaceLift prepared index weights} {depth : Nat}

/-- Read the retained chart at the lifted face's exact original tetrahedral index. -/
public def chart (lifted : FaceLift prepared index weights) (covered : PartitionCover request prepared.sections) :
    CellChart request (input.partition.leaves.get (divNat lifted.cell)) (modNat lifted.cell) :=
  ((covered.get (divNat lifted.cell)).get (modNat lifted.cell)).chartOfCrossing lifted.retained

namespace CrossingSample

/-- A retained crossing sample belongs to the cell that supplied its finite bracket. -/
public theorem inside_cell (sample : lifted.CrossingSample depth) :
    (input.partition.leaves.get (divNat lifted.cell)).Contains sample.point := by
  intro axis
  rw [sample.point_eq axis]
  exact (input.partition.leaves.get (divNat lifted.cell)).tetrahedron_contains
    (modNat lifted.cell) sample.barycentric axis

/-- A crossing sample belongs to its retained whole-cell chart. -/
public theorem inside_chart (sample : lifted.CrossingSample depth)
    (chart : CellChart request (input.partition.leaves.get (divNat lifted.cell)) (modNat lifted.cell)) :
    chart.val.box.Contains sample.point :=
  chart.property.contains sample.inside_cell

end CrossingSample
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
