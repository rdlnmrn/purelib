module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Filling
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Defect
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement.Seam.Frames

/-! # Occurrence star fillings under refinement

The original supplied star and its actual expanded old-vertex star retain
independent scans. Their full lifted contributions agree by the saved local
corner splits, not merely by equality of seam matrices.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence LinkOrder)
open Purelib.Topology.Surface.Triangulation.OccurrenceRefinement
  (vertex oldVertexLink orderVector_apply orders_vertex refinePath refinePath_closed_crossings)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction)

variable {vertexCount remaining : Nat} {owner : Stokes.Triangulation vertexCount (remaining + 1)}
  {gluing : Gluing owner} {inputs : VectorData FaceData (remaining + 1)} {parameter : Rational}

/-- The actual expanded old-vertex path has the original path's cached seam product.

The target path is the closed path of the expanded link, not a path selected
from its matrix. Its ordered spoke and half-edge crossings are those of the
original path refinement, and the local frame agreements compare their maps.
-/
theorem oldStar_matrix (incidence : OccurrenceIncidence gluing)
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor)
    {index : Fin vertexCount} {order : LinkOrder owner}
    (link : incidence.VertexLink index order) (closed : order.closed = true) :
    (SeamPath.Transport.ofPath
      (SeamBank.ofMatching (matching incidence original saved) (targetMap maps) (targetMap_positive maps positive))
      ((oldVertexLink incidence order index link).closedPath closed)).map =
    (SeamPath.Transport.ofPath (SeamBank.ofMatching original maps positive) (link.closedPath closed)).map := by
  let target := SeamBank.ofMatching (matching incidence original saved) (targetMap maps)
    (targetMap_positive maps positive)
  let expanded := (oldVertexLink incidence order index link).closedPath closed
  let refined := refinePath incidence (link.closedPath closed)
  have same : (SeamPath.Transport.ofPath target expanded).map =
      (SeamPath.Transport.ofPath target refined).map :=
    (SeamPath.Transport.ofPath target expanded).map_eq.trans
      ((SeamPath.matrix_crossings target expanded).trans
        ((congrArg (SeamPath.crossingsMatrix target)
          (refinePath_closed_crossings incidence order index link closed).symm).trans
            ((SeamPath.matrix_crossings target refined).symm.trans
              (SeamPath.Transport.ofPath target refined).map_eq.symm)))
  exact same.trans (matrix_eq_of_crossings incidence original saved maps positive
    (fun crossing => crossingAgreement_of_frames incidence original saved maps positive crossing
      (frameAgreement incidence original saved maps positive crossing)) (link.closedPath closed))

/-- The actual old-vertex star and its supplied original star have equal full lifted turns.

Each side retains its own occurrence link, seam bank and independently scanned
star. The target order is the expansion of the supplied original order and
uses the original local subdivisions and positive parameter maps.
-/
theorem oldStar_turn (incidence : OccurrenceIncidence gluing)
    (orders : Fin vertexCount → LinkOrder owner)
    (links : ∀ index, incidence.VertexLink index (orders index))
    (original : Matching incidence inputs) (saved : Locals original.bank)
    (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (index : Fin vertexCount)
    (closed : (orders index).closed = true)
    (sourceBank : SeamBank original (fun face => maps.get face) factorPositive)
    {sourceBase : Direction parameter}
    (sourceStar : SeamPath.Star original positive maps factorPositive (links index) closed sourceBank sourceBase)
    (targetBank : SeamBank (matching incidence original saved)
      (fun face => (commonParameter incidence orders links original saved positive maps factorPositive).maps.get face)
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive)
    {targetBase : Direction parameter}
    (targetStar : SeamPath.Star (matching incidence original saved) positive
      (commonParameter incidence orders links original saved positive maps factorPositive).maps
      (commonParameter incidence orders links original saved positive maps factorPositive).factor_positive
      (oldVertexLink incidence (orders index) index (links index)) closed targetBank targetBase) :
    (Filling.star (oldVertexLink incidence (orders index) index (links index)) closed targetStar).turn =
      (Filling.star (links index) closed sourceStar).turn := by
  rewrite (config := {transparency := .default}) [Filling.star_turn, Filling.star_turn]
  have same := vertexContribution_old incidence orders links original saved positive maps factorPositive index
  rewrite [orderVector_apply, orders_vertex] at same
  exact same

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Refinement

end
