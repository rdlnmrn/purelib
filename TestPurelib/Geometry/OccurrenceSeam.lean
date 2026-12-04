module

import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam

/-! # Ordinary-import occurrence seam client -/

namespace TestPurelib.Geometry.OccurrenceSeam

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Plane.Point.Vector (opposite transform)
open Purelib.Algebra.Quadratic

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

example (matching : Occurrence.Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) :
    transform (matching.transition maps positive cell).map.matrix
      ((matching.bank.get (incidence.corner (.interior cell false)).face).triangle.edgeVectorAt
        (incidence.corner (.interior cell false)).position) =
      opposite ((matching.bank.get (incidence.corner (.interior cell true)).face).triangle.edgeVectorAt
        (incidence.corner (.interior cell true)).position) :=
  matching.transition_axis maps positive cell

example (matching : Occurrence.Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) :
    (matching.transition maps positive cell).isometry.parameterMap =
      (maps (incidence.corner (.interior cell false)).face).compose
        (maps (incidence.corner (.interior cell true)).face).inverse :=
  matching.transition_parameterMap maps positive cell

end TestPurelib.Geometry.OccurrenceSeam
