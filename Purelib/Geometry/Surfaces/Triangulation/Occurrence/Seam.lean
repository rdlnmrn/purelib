module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence
public import Purelib.Geometry.Plane.Metric.Frame

/-! # Original occurrence metric transitions

Positive maps from the original face determinants to one common parameter
supply frames at the two actual occurrences of each matched cell. The target
axis is the opposite of its original outgoing edge. The matching supplies the
cached quadrance equality needed for the original Gram transition.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence.Matching

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Algebra.Quadratic

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

/-- Build a frame from the original cached face edge and its positive parameter map. -/
@[expose] def frame (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) :
    Gram.Frame (inputs corner.face).form (maps corner.face)
      ((matching.bank.get corner.face).triangle.edgeVectorAt corner.position) :=
  let face := matching.bank.get corner.face
  Gram.Frame.ofQuadrance (maps corner.face) (positive corner.face)
    (face.triangle.edgeVectorAt corner.position) (face.quadrances corner.position)
    (face.quadrance_eq corner.position) (by
      rewrite [face.quadrance_eq]
      exact (inputs corner.face).form.quadrance_pos face.positive _
        (face.triangle.edgeVectorAt_nonzero corner.position))

/-- Build the opposite edge frame using the same original cached quadrance. -/
@[expose] def oppositeFrame (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (corner : Corner owner) :
    Gram.Frame (inputs corner.face).form (maps corner.face)
      (opposite ((matching.bank.get corner.face).triangle.edgeVectorAt corner.position)) :=
  let face := matching.bank.get corner.face
  Gram.Frame.ofQuadrance (maps corner.face) (positive corner.face)
    (opposite (face.triangle.edgeVectorAt corner.position)) (face.quadrances corner.position)
    ((face.quadrance_eq corner.position).trans
      ((inputs corner.face).form.quadrance_halfTurn (face.triangle.edgeVectorAt corner.position)).symm) (by
      rewrite [face.quadrance_eq]
      exact (inputs corner.face).form.quadrance_pos face.positive _
        (face.triangle.edgeVectorAt_nonzero corner.position))

/-- Construct the original paired-cell transition from its two retained frame caches. -/
@[expose] def transition (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) :
    Gram.Frame.Transition (matching.frame maps positive (incidence.corner (.interior cell false)))
      (matching.oppositeFrame maps positive (incidence.corner (.interior cell true))) :=
  Gram.Frame.Transition.ofFrames _ _ (matching.matched cell)

/-- The original source edge maps to the opposite original target edge. -/
theorem transition_axis (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) :
    transform (matching.transition maps positive cell).map.matrix
      ((matching.bank.get (incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
        (incidence.corner (.interior cell false)).position) =
      opposite ((matching.bank.get (incidence.corner (.interior cell true)).face).triangle.edgeVectorAt
        (incidence.corner (.interior cell true)).position) :=
  (matching.transition maps positive cell).axis_eq

/-- The transition's isometry transports the original face parameters through the supplied common parameter. -/
theorem transition_parameterMap (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) :
    (matching.transition maps positive cell).isometry.parameterMap =
      (maps (incidence.corner (.interior cell false)).face).compose
        (maps (incidence.corner (.interior cell true)).face).inverse := by
  apply Pair.ParameterMap.ext
  change (matching.transition maps positive cell).isometry.factor =
    (maps (incidence.corner (.interior cell true)).face).factor⁻¹ *
      (maps (incidence.corner (.interior cell false)).face).factor
  exact (matching.transition maps positive cell).factor_readback.trans (Fraction.mul_comm _ _)

end Purelib.Geometry.Surfaces.Triangulation.Occurrence.Matching
