module

public import Purelib.Geometry.Surfaces.Triangulation.Realization
public import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Geometry.Plane.Metric.Gram

/-!
# Actual planar seam admission from retained face banks

The original face inputs read one supplied global coordinate bank and Gram
form. Opposite original seam occurrences therefore read reversed actual
displacements. Their equal quadrances admit the existing face cache without
running any face preparation or corner normalization again.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount}

namespace FaceBank

/-- A retained planar face cache reads the quadrance of its same original global outgoing displacement. -/
theorem planar_quadrance (bank : FaceBank owner inputs) (positions : VectorData (Point Rational) vertexCount)
    (form : Gram Rational) (inputs_eq : ∀ index, inputs index = FaceData.ofPlanar owner positions index form)
    (index : Fin faceCount) (position : Fin 3) :
    (bank.get index).quadrances position =
      form.quadrance (Point.Vector.displacement
        (positions ((⟨index, position⟩ : Corner owner).vertex))
        (positions ((⟨index, position⟩ : Corner owner).next.vertex))) :=
  ((bank.get index).quadrance_eq position).trans
    (FaceData.ofPlanar_quadrance owner positions index form (inputs_eq index) (bank.get index).triangle position)

end FaceBank

namespace Realization

variable {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}

/-- Opposite original planar seam occurrences have equal readings in the same retained face quadrance bank. -/
theorem planar_matched (surface : Manifold gluing orders) (bank : FaceBank owner inputs)
    (positions : VectorData (Point Rational) vertexCount) (form : Gram Rational)
    (inputs_eq : ∀ index, inputs index = FaceData.ofPlanar owner positions index form)
    (cell : Fin owner.internalEdges.length) : MatchedEdge surface bank cell := by
  unfold MatchedEdge edgeQuadrance
  rewrite [bank.planar_quadrance positions form inputs_eq, bank.planar_quadrance positions form inputs_eq]
  have reversed := surface.incidence.mate_edge _ _ (surface.incidence.mate_internal_corner cell false)
  have start_eq := congrArg Stokes.OrientedEdge.start reversed
  have finish_eq := congrArg Stokes.OrientedEdge.finish reversed
  change (surface.incidence.corner (.interior cell true)).vertex =
    (surface.incidence.corner (.interior cell false)).next.vertex at start_eq
  change (surface.incidence.corner (.interior cell true)).next.vertex =
    (surface.incidence.corner (.interior cell false)).vertex at finish_eq
  rewrite [start_eq, finish_eq]
  exact form.quadrance_displacement_comm _ _

/-- Adopt an existing planar face bank by deriving every original seam equality from its actual coordinate relation. -/
@[expose] def ofPlanarBank (surface : Manifold gluing orders) (bank : FaceBank owner inputs)
    (positions : VectorData (Point Rational) vertexCount) (form : Gram Rational)
    (inputs_eq : ∀ index, inputs index = FaceData.ofPlanar owner positions index form) :
    Realization surface inputs := ofBank bank (planar_matched surface bank positions form inputs_eq)

/-- Planar seam admission keeps the exact original completed face bank literally. -/
theorem ofPlanarBank_bank (surface : Manifold gluing orders) (bank : FaceBank owner inputs)
    (positions : VectorData (Point Rational) vertexCount) (form : Gram Rational)
    (inputs_eq : ∀ index, inputs index = FaceData.ofPlanar owner positions index form) :
    (ofPlanarBank surface bank positions form inputs_eq).bank = bank := rfl

end Realization

end Purelib.Geometry.Surfaces.Triangulation
