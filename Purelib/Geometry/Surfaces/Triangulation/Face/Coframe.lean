module
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Triangles.Metric.Lifted

import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum

import Purelib.Approximation.Gaussian.Sequence.Equivalence

import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation

import Purelib.Data.List.Map

public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Sewing.Observation

public import Purelib.Integration.Program.Gaussian.Admission.Reversal

import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Jacobian

public import Purelib.Geometry.Surfaces.Triangulation.Realization.Planar
public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
import Purelib.Geometry.Surfaces.Triangulation.Face
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Topology.Surface.Triangulation.Corner
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Topology.Polygon.Stokes
import Purelib.Geometry.Rational.Plane.Turn.Direction
import Purelib.Geometry.Rational.Plane.Turn.Lifted
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Permutation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.RationalFunctions.Multivariate.Identity
public import Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter.JacobianTriangle

/-! # Coframe geometry and sources on original faces

Original point and ray caches determine coframe-image boundary readings.
Retained programmes, observations and source controllers pay their angular words.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData

/-- Shared original coframe tables identify all six whole radial connectors of one actual local face.

The retained maps are the original side or following-vertex contractions;
the original face supplies their cyclic points and constant or affine
outgoing rays. Separate matrix and ray readbacks derive connector equality
at every rational time. No Jacobian, matched global metric, turn, source
or integrability hypothesis is used.
-/
theorem coframe_reflected {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount} {faceIndex : Fin faceCount} {data : FaceData}
    (face : Face owner faceIndex data) (base : Canonical)
    (points : Fin 6 → RationalMap)
    (pointOriginal :
      let vertex := fun position : Fin 3 =>
        (⟨(data.points position).x, (data.points position).y⟩ : Canonical)
      ∀ index, points index = RationalMap.Contraction.map base
        (if (JacobianTriangle.order index).1 then vertex (Corner.nextPosition (JacobianTriangle.order index).2)
          else vertex (JacobianTriangle.order index).2)
        (vertex (Corner.nextPosition (JacobianTriangle.order index).2)))
    (matrix : Matrix2 (Sparse Rational 2)) (composed : Fin 6 → Matrix2 (Sparse Rational 2))
    (rays : Fin 6 → Point (Sparse Rational 2)) (coordinates : Fin 6 → VectorData (Sparse Rational 2) 2)
    (original : ∀ index, Grid.Matrix.Realization (composed index) (rays index) (coordinates index))
    (matrixReading : ∀ (index : Fin 6) (parameters : Canonical),
      Matrix2.map (fun table => table.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)))
          (composed index) =
        Matrix2.map (fun table => table.eval (environment
          ((points index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) matrix)
    (rayReading : ∀ index (parameters : Canonical),
      let position := (JacobianTriangle.order index).2
      let left := face.triangle.edgeVectorAt position
      let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
      (⟨(rays index).x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
        (rays index).y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
        if (JacobianTriangle.order index).1 then
          ⟨(1 - parameters.im) * left.x + parameters.im * right.x,
            (1 - parameters.im) * left.y + parameters.im * right.y⟩ else left)
    (index : Fin 6) (time : Rational) :
    Grid.image (coordinates (JacobianTriangle.successor index) 0)
        (coordinates (JacobianTriangle.successor index) 1) ⟨time, 0⟩ =
      Grid.image (coordinates index 0) (coordinates index 1) ⟨time, 1⟩ := by
  let vertex := fun position : Fin 3 =>
    (⟨(data.points position).x, (data.points position).y⟩ : Canonical)
  let first := fun selected : Fin 6 =>
    if (JacobianTriangle.order selected).1 then vertex (Corner.nextPosition (JacobianTriangle.order selected).2)
      else vertex (JacobianTriangle.order selected).2
  let last := fun selected : Fin 6 => vertex (Corner.nextPosition (JacobianTriangle.order selected).2)
  have meets : first (JacobianTriangle.successor index) = last index := by
    rcases (by decide : ∀ selected : Fin 6,
      selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have pointMeeting :
      (points (JacobianTriangle.successor index)).eval (⟨time, 0⟩ : Point Rational) =
        (points index).eval (⟨time, 1⟩ : Point Rational) := by
    have firstRead := RationalMap.Contraction.eval base
      (first (JacobianTriangle.successor index)) (last (JacobianTriangle.successor index)) ⟨time, 0⟩
    have lastRead := RationalMap.Contraction.eval base (first index) (last index) ⟨time, 1⟩
    rewrite [RationalMap.Contraction.point_start, meets] at firstRead
    rewrite [RationalMap.Contraction.point_finish] at lastRead
    rewrite [pointOriginal, pointOriginal]
    change (RationalMap.Contraction.map base (first (JacobianTriangle.successor index))
      (last (JacobianTriangle.successor index))).eval (⟨time, 0⟩ : Point Rational) =
        (RationalMap.Contraction.map base (first index) (last index)).eval (⟨time, 1⟩ : Point Rational)
    rewrite [meets]
    exact firstRead.trans lastRead.symm
  let ray := fun selected : Fin 6 => fun time : Rational =>
    let position := (JacobianTriangle.order selected).2
    let left := face.triangle.edgeVectorAt position
    let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
    if (JacobianTriangle.order selected).1 then
      (⟨(1 - time) * left.x + time * right.x, (1 - time) * left.y + time * right.y⟩ : Point Rational)
    else left
  have rayStart (selected : Fin 6) : ray selected 0 =
      face.triangle.edgeVectorAt (JacobianTriangle.order selected).2 := by
    cases exterior : (JacobianTriangle.order selected).1 with
    | false => dsimp only [ray]; rewrite [exterior]; rfl
    | true =>
      dsimp only [ray]
      rewrite [exterior]
      apply Point.ext <;> change (1 - (0 : Rational)) * _ + 0 * _ = _ <;> ring1
  have rayFinish (selected : Fin 6) : ray selected 1 =
      if (JacobianTriangle.order selected).1 then
        face.triangle.edgeVectorAt (Corner.nextPosition (JacobianTriangle.order selected).2)
      else face.triangle.edgeVectorAt (JacobianTriangle.order selected).2 := by
    cases exterior : (JacobianTriangle.order selected).1 with
    | false => dsimp only [ray]; rewrite [exterior]; rfl
    | true =>
      dsimp only [ray]
      rewrite [exterior]
      change (⟨(1 - (1 : Rational)) * (face.triangle.edgeVectorAt (JacobianTriangle.order selected).2).x +
          1 * (face.triangle.edgeVectorAt (Corner.nextPosition (JacobianTriangle.order selected).2)).x,
        (1 - (1 : Rational)) * (face.triangle.edgeVectorAt (JacobianTriangle.order selected).2).y +
          1 * (face.triangle.edgeVectorAt (Corner.nextPosition (JacobianTriangle.order selected).2)).y⟩ :
          Point Rational) = face.triangle.edgeVectorAt (Corner.nextPosition (JacobianTriangle.order selected).2)
      apply Point.ext <;> ring1
  have rayMeeting : ray (JacobianTriangle.successor index) 0 = ray index 1 := by
    have next : face.triangle.edgeVectorAt (JacobianTriangle.order (JacobianTriangle.successor index)).2 =
        (if (JacobianTriangle.order index).1 then
          face.triangle.edgeVectorAt (Corner.nextPosition (JacobianTriangle.order index).2)
        else face.triangle.edgeVectorAt (JacobianTriangle.order index).2) := by
      rcases (by decide : ∀ selected : Fin 6,
        selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 ∨ selected = 4 ∨ selected = 5) index with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (rayStart _).trans (next.trans (rayFinish index).symm)
  have reading (selected : Fin 6) (parameters : Canonical) :
      Grid.image (coordinates selected 0) (coordinates selected 1) parameters =
        Point.Vector.transform
          (Matrix2.identityInterpolation
            (Matrix2.map (fun table => table.eval (environment
              ((points selected).eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) matrix) parameters.re)
          (ray selected parameters.im) := by
    have actual := original selected parameters
    change Grid.image (coordinates selected 0) (coordinates selected 1) parameters =
      Point.Vector.transform
        (Matrix2.identityInterpolation
          (Matrix2.map (fun table => table.eval
            (environment (⟨parameters.re, parameters.im⟩ : Point Rational))) (composed selected)) parameters.re)
        (⟨(rays selected).x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
          (rays selected).y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational)
        at actual
    rewrite [matrixReading, rayReading] at actual
    exact actual
  have actual := congrArg₂ (fun point vector : Point Rational => Point.Vector.transform
    (Matrix2.identityInterpolation (Matrix2.map (fun table => table.eval (environment point)) matrix) time)
    vector) pointMeeting rayMeeting
  exact (reading (JacobianTriangle.successor index) ⟨time, 0⟩).trans
    (actual.trans (reading index ⟨time, 1⟩).symm)

section ChartSide

open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point.RationalMap
open Purelib.Geometry.Plane.Point.RationalMap.Composition renaming Realization → MapRealization
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- A retained original face side identifies the genuine chart-image quotient velocity and its cleared scan field.

The face's original point and edge-vector readbacks derive the ray input.
Actual coordinate identities, signed rational cut jets, composition
certificates and denominator domains derive the velocity; no global
constant-metric realization, scanner turn or metric-at-base identity is
required. Zero cut speed remains an allowed geometric case.
-/
theorem chart_side_tangent {vertexCount faceCount : Nat}
    {owner : Stokes.Triangulation vertexCount faceCount} {faceIndex : Fin faceCount} {data : FaceData}
    (face : Face owner faceIndex data) (position : Fin 3)
    {map : RationalMap} (expressions : Expressions map) (base : Canonical)
    (actual : Grid.Jacobian.Contraction expressions base
      (⟨(data.points position).x, (data.points position).y⟩ : Canonical)
      (⟨(data.points (Corner.nextPosition position)).x, (data.points (Corner.nextPosition position)).y⟩ : Canonical)
      (face.triangle.edgeVectorAt position))
    {pathMap targetMap : RationalMap} {ordinate : Rational}
    {clearing : Source (environment pathMap)}
    (composition : MapRealization map pathMap clearing targetMap)
    (source : Horizontal pathMap ordinate) (target : Horizontal targetMap ordinate)
    (sourceDifferential : source.curve.Differential) (targetDifferential : target.curve.Differential)
    (sourceFirst : FirstDerivatives) (sourceEquations : FirstDerivatives.Equations pathMap sourceFirst)
    (targetFirst : FirstDerivatives) (targetEquations : FirstDerivatives.Equations targetMap targetFirst)
    (cut cutDerivative : RationalFunction 2) (cutOriginal : cutDerivative = cut.derivative 0)
    (firstIdentity : pathMap.x.Identity (RationalFunction.add (RationalFunction.constant (data.points position).x)
      (RationalFunction.mul cut (RationalFunction.constant
        ((data.points (Corner.nextPosition position)).x - (data.points position).x)))))
    (secondIdentity : pathMap.y.Identity (RationalFunction.add (RationalFunction.constant (data.points position).y)
      (RationalFunction.mul cut (RationalFunction.constant
        ((data.points (Corner.nextPosition position)).y - (data.points position).y)))))
    (time : Rational) (pathDefined : pathMap.Defined (⟨time, ordinate⟩ : Point Rational))
    (cutDefined : cut.Defined (environment (⟨time, ordinate⟩ : Point Rational)))
    (mapDefined : map.Defined (pathMap.eval (⟨time, ordinate⟩ : Point Rational))) :
    let parameter := cut.eval (environment (⟨time, ordinate⟩ : Point Rational))
    let square := actual.source.denominator.eval (environment (⟨1, parameter⟩ : Point Rational)) ^ 2
    0 < square ∧
      Point.Vector.scale square
        (⟨(targetDifferential.tangent time).re, (targetDifferential.tangent time).im⟩ : Point Rational) =
      Point.Vector.scale (cutDerivative.eval (environment (⟨time, ordinate⟩ : Point Rational)))
        (Grid.image (actual.coordinates 0) (actual.coordinates 1) ⟨1, parameter⟩) := by
  have ray : (⟨(data.points (Corner.nextPosition position)).x - (data.points position).x,
      (data.points (Corner.nextPosition position)).y - (data.points position).y⟩ : Point Rational) =
      Point.Vector.scale 1 (face.triangle.edgeVectorAt position) := by
    rewrite [Point.Vector.scale_one, face.edgeVector_readback]
    rfl
  have original := actual.terminal_tangent_of_realization composition source target sourceDifferential
    targetDifferential sourceFirst sourceEquations targetFirst targetEquations cut cutDerivative cutOriginal
    firstIdentity secondIdentity 1 ray time pathDefined cutDefined mapDefined
  have velocity := original.2
  rewrite [Fraction.Field.mul_one_direct] at velocity
  exact ⟨original.1, velocity⟩

end ChartSide

end Purelib.Geometry.Surfaces.Triangulation.Face

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- Complete observations retain each original programme at its actual face occurrence and signed side. -/
abbrev CoframeSourceObservations (programs : VectorData (VectorData RefinementProgram 4) 6) :=
  DependentVector (fun index => DependentVector (fun side => ((programs.get index).get side).Observation))

/-- An adjacent connector payment retains the same original descending top and following bottom heads. -/
abbrev CoframeConnectorSource {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) (index : Fin 6) :=
  NamedEquivalent (CoherentNamed.add ((observations.get index).get 2).output
    ((observations.get (JacobianTriangle.successor index)).get 0).output).name
    (CoherentNamed.Coherence.exact 0).name

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {faceIndex : Fin faceCount} {data : FaceData} (face : Face owner faceIndex data) (base : Canonical)
  (points : Fin 6 → RationalMap)
  (pointOriginal :
    let vertex := fun position : Fin 3 => (⟨(data.points position).x, (data.points position).y⟩ : Canonical)
    ∀ index, points index = RationalMap.Contraction.map base
      (if (JacobianTriangle.order index).1 then vertex (Corner.nextPosition (JacobianTriangle.order index).2)
        else vertex (JacobianTriangle.order index).2)
      (vertex (Corner.nextPosition (JacobianTriangle.order index).2)))
  (matrix : Matrix2 (Sparse Rational 2)) (composed : Fin 6 → Matrix2 (Sparse Rational 2))
  (rays : Fin 6 → Point (Sparse Rational 2)) (coordinates : Fin 6 → VectorData (Sparse Rational 2) 2)
  (original : ∀ index, Grid.Matrix.Realization (composed index) (rays index) (coordinates index))
  (matrixReading : ∀ (index : Fin 6) (parameters : Canonical),
    Matrix2.map (fun table => table.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)))
        (composed index) =
      Matrix2.map (fun table => table.eval (environment
        ((points index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) matrix)
  (rayReading : ∀ index (parameters : Canonical),
    let position := (JacobianTriangle.order index).2
    let left := face.triangle.edgeVectorAt position
    let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
    (⟨(rays index).x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
      (rays index).y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
      if (JacobianTriangle.order index).1 then
        ⟨(1 - parameters.im) * left.x + parameters.im * right.x,
          (1 - parameters.im) * left.y + parameters.im * right.y⟩ else left)
  (whole : (index : Fin 6) → Grid.WholeSides (coordinates index 0) (coordinates index 1) Box.unit)
  (parameter : Rational) (positive : 0 < parameter)
  (programs : VectorData (VectorData RefinementProgram 4) 6)
  (top : ∀ index, ((programs.get index).get 2).Admits (fun time =>
    (⟨Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives parameter time, 0⟩ : Canonical)))
  (bottom : ∀ index, ((programs.get index).get 0).Admits (fun time =>
    (⟨Path.turning ((whole index).edges 0) ((whole index).edges 0).derivatives parameter time, 0⟩ : Canonical)))
  (observations : CoframeSourceObservations programs)

include pointOriginal original matrixReading rayReading positive in
/-- Actual face coframe incidence derives the genuine signed polynomial connector coefficients.

The original varying coframe is read at each original contraction point.
Finite polynomial identity and affine derivative laws retain both original
whole-edge jets and their endpoint exclusions, including the true reversed
parameter speed. No programme or source comparison is an input.
-/
theorem coframe_connector_reversed (index : Fin 6) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨Path.turning ((whole (JacobianTriangle.successor index)).edges 0)
        ((whole (JacobianTriangle.successor index)).edges 0).derivatives parameter time, 0⟩ : Canonical) =
      -(⟨Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives
        parameter (1 - time), 0⟩ : Canonical) := by
  have reflected := face.coframe_reflected base points pointOriginal matrix composed rays coordinates original
    matrixReading rayReading index
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have coefficient := Grid.WholeSides.reflected_turning (whole index)
    (whole (JacobianTriangle.successor index)) reflected parameter positive (1 - time) after before
  rewrite [show (1 : Rational) - (1 - time) = time by ring1] at coefficient
  apply Basic.ext
  · change _ = -Path.turning ((whole index).edges 2) ((whole index).edges 2).derivatives
      parameter (1 - time)
    exact ((congrArg (fun value : Rational => -value) coefficient).trans (by ring1)).symm
  · change (0 : Rational) = -0
    ring1

/-- Original face coframe incidence pays one genuine adjacent source cancellation through saved controllers.

The original parameter maps, coframe composition, rays, whole restrictions
and coefficient admissions derive the signed reversed jets. Both complete
observations supply their actual output/geometric comparison pointers.
No source programme, observation, old head controller, winding or desired
cancellation is constructed or assumed. Varying coframes remain evaluated
at their original contraction points and their actual vertex endpoints.
-/
def coframe_connector_source (index : Fin 6) : CoframeConnectorSource observations index :=
  (top index).reverse_output_zero_ofHeadComparisons (bottom (JacobianTriangle.successor index))
    (coframe_connector_reversed face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive index)
    ((observations.get index).get 2).output ((observations.get (JacobianTriangle.successor index)).get 0).output
    ((observations.get index).get 2).geometric ((observations.get (JacobianTriangle.successor index)).get 0).geometric
    ((observations.get index).get 2).output_original
    ((observations.get (JacobianTriangle.successor index)).get 0).output_original
    ((observations.get index).get 2).geometric_original
    ((observations.get (JacobianTriangle.successor index)).get 0).geometric_original
    ((observations.get index).get 2).comparison ((observations.get (JacobianTriangle.successor index)).get 0).comparison
    ((observations.get index).get 2).comparison_original
    ((observations.get (JacobianTriangle.successor index)).get 0).comparison_original

/-- The complete pair factory consumes the exact two original observation controllers and signed coefficient proof. -/
theorem coframe_connector_source_factory (index : Fin 6) :
    coframe_connector_source face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations index =
  (top index).reverse_output_zero_ofHeadComparisons (bottom (JacobianTriangle.successor index))
    (coframe_connector_reversed face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive index)
    ((observations.get index).get 2).output ((observations.get (JacobianTriangle.successor index)).get 0).output
    ((observations.get index).get 2).geometric ((observations.get (JacobianTriangle.successor index)).get 0).geometric
    ((observations.get index).get 2).output_original
    ((observations.get (JacobianTriangle.successor index)).get 0).output_original
    ((observations.get index).get 2).geometric_original
    ((observations.get (JacobianTriangle.successor index)).get 0).geometric_original
    ((observations.get index).get 2).comparison ((observations.get (JacobianTriangle.successor index)).get 0).comparison
    ((observations.get index).get 2).comparison_original
    ((observations.get (JacobianTriangle.successor index)).get 0).comparison_original := by rfl

/-- The whole connector-source bank retains the same original programme and observation indices. -/
abbrev CoframeConnectorSources {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) := DependentVector (CoframeConnectorSource observations)

/-- Retain supplied whole or individual connector payments before constructing only absent original pairs.

The whole Some branch returns its actual supplied vector immediately.
Only None reads the supplied optional-entry thunk, once before the entry
producer. Each Some entry returns its actual supplied controller; only a missing
entry invokes the geometric connector producer once. All programme and
complete observation banks are already supplied outside these callbacks.
-/
def coframe_connector_sources (saved : Option (CoframeConnectorSources observations))
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource observations index))) :
    CoframeConnectorSources observations :=
  match saved with
  | some original => original
  | none =>
    let retained := entries ()
    DependentVector.ofFn fun index =>
    match retained.get index with
    | some original => original
    | none =>
        coframe_connector_source face base points pointOriginal matrix composed rays coordinates
          original matrixReading rayReading whole parameter positive programs top bottom observations
          index

/-- The complete optional-bank factory keeps its actual original branch order and per-entry producer. -/
theorem coframe_connector_sources_factory (saved : Option (CoframeConnectorSources observations))
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource observations index))) :
    coframe_connector_sources face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations saved entries =
      match saved with
      | some original => original
      | none =>
        let retained := entries ()
        DependentVector.ofFn fun index =>
        match retained.get index with
        | some original => original
        | none =>
            coframe_connector_source face base points pointOriginal matrix composed rays coordinates
              original matrixReading rayReading whole parameter positive programs top bottom observations
              index := by rfl

/-- A supplied whole vector remains the identical original cache without evaluating missing entries. -/
theorem coframe_connector_sources_some (saved : CoframeConnectorSources observations)
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource observations index))) :
    coframe_connector_sources face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations
      (some saved) entries = saved := by rfl

/-- A supplied original entry remains the identical controller on the absent-whole branch. -/
theorem coframe_connector_sources_entry_some
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource observations index)))
    (index : Fin 6) (saved : CoframeConnectorSource observations index)
    (entryOriginal : (entries ()).get index = some saved) :
    (coframe_connector_sources face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations
      none entries).get index = saved := by
  change (DependentVector.ofFn (fun selected =>
    match (entries ()).get selected with
    | some supplied => supplied
    | none => coframe_connector_source face base points pointOriginal matrix composed rays coordinates original
        matrixReading rayReading whole parameter positive programs top bottom observations selected)).get index =
    saved
  rewrite [DependentVector.ofFn_get, entryOriginal]
  rfl

/-- A genuinely missing entry invokes the same geometric producer on the same original programme parents. -/
theorem coframe_connector_sources_entry_none
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource observations index)))
    (index : Fin 6) (entryOriginal : (entries ()).get index = none) :
    (coframe_connector_sources face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations none entries).get index =
      coframe_connector_source face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations index := by
  change (DependentVector.ofFn (fun selected =>
    match (entries ()).get selected with
    | some supplied => supplied
    | none => coframe_connector_source face base points pointOriginal matrix composed rays coordinates original
        matrixReading rayReading whole parameter positive programs top bottom observations selected)).get index =
    coframe_connector_source face base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading whole parameter positive programs top bottom observations index
  rewrite [DependentVector.ofFn_get, entryOriginal]
  rfl

end Purelib.Geometry.Surfaces.Triangulation.Face

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box (PolynomialBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Family (SourceComparison)
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program.Gaussian.Cached.Basic (CachedProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- An original signed source occurrence keeps its face slot and original boundary side. -/
abbrev Occurrence := Fin 6 × Fin 4

/-- Read the original completed source head at the same retained bounded occurrence. -/
def head {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) (occurrence : Occurrence) : CoherentNamed :=
  ((observations.get occurrence.1).get occurrence.2).output

/-- The head reader returns the complete original observation output unchanged. -/
theorem head_observation {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) (occurrence : Occurrence) :
    head observations occurrence = ((observations.get occurrence.1).get occurrence.2).output := by rfl

/-- The original observation certificate identifies the same actual programme at every source occurrence. -/
theorem head_program {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) (occurrence : Occurrence) :
    head observations occurrence = (SourceComparison.occurrenceProgram programs occurrence).output :=
  ((observations.get occurrence.1).get occurrence.2).output_original

/-- The whole Green cache retains both independent area and original signed boundary operands. -/
abbrev Green {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) := SourceComparison.SumComparison locals JacobianTriangle.word

/-- Adopt an original whole Green tuple or construct the missing sum from genuine local paid comparisons.

The same original programme/head bank supplies every lookup. Local Green
certificates and their completed outputs remain unchanged. The Some branch
returns the actual supplied whole cache; None invokes only the existing
ordered observed-sum engine, sharing its completed tails.
-/
def green {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (saved : Option (Green locals)) : Green locals :=
  match saved with
  | some original => original
  | none => SourceComparison.sum_ofObservations locals (SourceComparison.occurrenceProgram programs)
      (fun _ => rfl) (head observations) (head_program observations) JacobianTriangle.word

/-- The complete observed Green factory preserves the original tuple or the same existing sum constructor. -/
theorem green_factory {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (saved : Option (Green locals)) : green locals observations saved =
      match saved with
      | some original => original
      | none => SourceComparison.sum_ofObservations locals (SourceComparison.occurrenceProgram programs)
          (fun _ => rfl) (head observations) (head_program observations) JacobianTriangle.word := by rfl

/-- A supplied original whole Green cache remains the identical retained tuple. -/
theorem green_some {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (saved : Green locals) : green locals observations (some saved) = saved := by rfl

/-- Each genuine zero-integrand payment retains the same original local area head. -/
abbrev AreaZero {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (index : Fin 6) :=
  NamedEquivalent (locals.get index).area.name (CoherentNamed.Coherence.exact 0).name

/-- A complete area-zero bank retains every original local Green area head as an index. -/
abbrev AreaZeros {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) := DependentVector (AreaZero locals)

variable {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
  (locals : SourceComparison.Bank areas programs)
  {horizontal vertical : Fin 6 → Nat → Sparse Rational 2}
  (families : (index : Fin 6) → Family (box := Box.unit) (horizontal index) (vertical index))
  (scales : Fin 6 → Rational)
  (integrates : ∀ index, Family.Integrates (families index) (fun _ => 0) (scales index) (areas.get index))
  (views : VectorData GeometricApproximation 6)
  (viewOriginal : ∀ index, views.get index = (areas.get index).geometric)

/-- Actual finite curl-zero certificates construct only missing original area payments.

Existing whole or per-entry payments return unchanged. Only a missing whole
bank reads its optional-entry cache thunk, once before the producer. A
missing entry uses its original Integrates certificate and supplied area
view with the same cached local head. No boundary-zero relation, source
programme, observer or desired whole integral is assumed or rebuilt.
-/
def area_zeros (saved : Option (AreaZeros locals))
    (entries : Unit → DependentVector (fun index => Option (AreaZero locals index))) : AreaZeros locals :=
  match saved with
  | some original => original
  | none =>
    let retained := entries ()
    DependentVector.ofFn fun index =>
      match retained.get index with
      | some original => original
      | none => (integrates index).zero_output_equivalent_ofObservations (locals.get index).area (views.get index)
          (locals.get index).area_eq (viewOriginal index)

/-- The complete area-payment factory retains all original entry/cache and finite-integrand operands. -/
theorem area_zeros_factory (saved : Option (AreaZeros locals))
    (entries : Unit → DependentVector (fun index => Option (AreaZero locals index))) :
    area_zeros locals families scales integrates views viewOriginal saved entries =
      match saved with
      | some original => original
      | none =>
        let retained := entries ()
        DependentVector.ofFn fun index =>
          match retained.get index with
          | some original => original
          | none =>
              (integrates index).zero_output_equivalent_ofObservations (locals.get index).area (views.get index)
                (locals.get index).area_eq (viewOriginal index) := by rfl

/-- A supplied whole area-zero bank remains unchanged before any optional cache is materialized. -/
theorem area_zeros_some (saved : AreaZeros locals)
    (entries : Unit → DependentVector (fun index => Option (AreaZero locals index))) :
    area_zeros locals families scales integrates views viewOriginal (some saved) entries = saved := by rfl

/-- Each already completed original area payment remains the same actual controller. -/
theorem area_zeros_entry_some
    (entries : Unit → DependentVector (fun index => Option (AreaZero locals index)))
    (index : Fin 6) (saved : AreaZero locals index) (entryOriginal : (entries ()).get index = some saved) :
    (area_zeros locals families scales integrates views viewOriginal none entries).get index = saved := by
  change (DependentVector.ofFn (fun selected =>
    match (entries ()).get selected with
    | some original => original
    | none =>
        (integrates selected).zero_output_equivalent_ofObservations (locals.get selected).area (views.get selected)
          (locals.get selected).area_eq (viewOriginal selected))).get index = saved
  rewrite [DependentVector.ofFn_get, entryOriginal]
  rfl

/-- A genuinely missing payment uses the exact original finite zero-curl source certificate. -/
theorem area_zeros_entry_none
    (entries : Unit → DependentVector (fun index => Option (AreaZero locals index)))
    (index : Fin 6) (entryOriginal : (entries ()).get index = none) :
    (area_zeros locals families scales integrates views viewOriginal none entries).get index =
      (integrates index).zero_output_equivalent_ofObservations (locals.get index).area (views.get index)
        (locals.get index).area_eq (viewOriginal index) := by
  change (DependentVector.ofFn (fun selected =>
    match (entries ()).get selected with
    | some original => original
    | none =>
        (integrates selected).zero_output_equivalent_ofObservations (locals.get selected).area (views.get selected)
          (locals.get selected).area_eq (viewOriginal selected))).get index = _
  rewrite [DependentVector.ofFn_get, entryOriginal]
  rfl

section Words

/-- The original complete inventory retains all four signed sides in each original occurrence. -/
@[expose] def inventory : List Occurrence :=
  JacobianTriangle.word.flatMap fun index => [(index, 0), (index, 1), (index, 2), (index, 3)]

/-- Terminal heads retain the six original face occurrences in forward order. -/
@[expose] def terminals : List Occurrence := JacobianTriangle.word.map fun index => (index, 1)

/-- Left heads retain the actual reverse occurrence order and their signed source orientation. -/
@[expose] def lefts : List Occurrence := [(5, 3), (4, 3), (3, 3), (2, 3), (1, 3), (0, 3)]

/-- The three surviving corner heads retain their distinct original vertex slots. -/
@[expose] def corners : List Occurrence := [(5, 3), (3, 3), (1, 3)]

/-- The outer word keeps both genuine terminal and signed left source operands. -/
@[expose] def outer : List Occurrence := terminals ++ lefts

/-- Scalar observation equations identify an actual word without constructing any programme output. -/
theorem output_word {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) (word : List Occurrence) :
    Sum.sumList (word.map (head observations)) =
      RefinementProgram.outputSum (word.map (SourceComparison.occurrenceProgram programs)) := by
  induction word with
  | nil => rfl
  | cons occurrence remaining prior => exact congrArg₂ CoherentNamed.add (head_program observations occurrence) prior

/-- The actual full Green boundary is the same original ordered signed occurrence word. -/
theorem green_boundary {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    {locals : SourceComparison.Bank areas programs} (retained : Green locals)
    (observations : CoframeSourceObservations programs) :
    retained.sides = Sum.sumList (inventory.map (head observations)) :=
  retained.sides_eq.trans ((congrArg RefinementProgram.outputSum
    (SourceComparison.lookup_programs programs (SourceComparison.occurrenceProgram programs)
      (fun _ => rfl) JacobianTriangle.word)).symm.trans (output_word observations inventory).symm)

/-- The original local Green tuple keeps its same completed four-head boundary fold. -/
theorem local_boundary {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (index : Fin 6) : (locals.get index).sides =
      Sum.sumList ([(index, 0), (index, 1), (index, 2), (index, 3)].map (head observations)) :=
  (locals.get index).sides_eq.trans
    (output_word observations [(index, 0), (index, 1), (index, 2), (index, 3)]).symm

/-- Actual local Green factors compare two supplied complete aggregate folds without rebuilding either.

The singleton area rows and original four-side rows keep their actual local
heads. The existing observed flattening builds only missing proper tails;
all original local comparisons and completed boundary folds are retained.
-/
def green_comparison {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (JacobianTriangle.word.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList (inventory.map (head observations))) :
    NamedEquivalent area.name sides.name :=
  let rows : VectorData (List (Fin 6)) 6 := vectorOfFn fun index => [index]
  let targets : VectorData (List Occurrence) 6 := vectorOfFn fun index =>
    [(index, 0), (index, 1), (index, 2), (index, 3)]
  SourceComparison.comparison_ofRows locals (head observations) (head_program observations)
    rows targets (vectorOfFn_apply _) (vectorOfFn_apply _) JacobianTriangle.word area sides areaOriginal sidesOriginal

/-- Adopt both original complete aggregate heads while constructing only their missing genuine Green factor. -/
def green_ofOutputs {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (JacobianTriangle.word.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList (inventory.map (head observations))) : Green locals :=
  SourceComparison.SumComparison.ofOutputs area sides areaOriginal
    (sidesOriginal.trans ((output_word observations inventory).trans (congrArg RefinementProgram.outputSum
      (SourceComparison.lookup_programs programs (SourceComparison.occurrenceProgram programs)
        (fun _ => rfl) JacobianTriangle.word))))
    (green_comparison locals observations area sides areaOriginal sidesOriginal)

/-- Both original aggregate objects are returned literally by the Green observed-output adopter. -/
theorem green_ofOutputs_outputs {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6}
    (locals : SourceComparison.Bank areas programs) (observations : CoframeSourceObservations programs)
    (area sides : CoherentNamed)
    (areaOriginal : area = Sum.sumList (JacobianTriangle.word.map fun index => (locals.get index).area))
    (sidesOriginal : sides = Sum.sumList (inventory.map (head observations))) :
    (green_ofOutputs locals observations area sides areaOriginal sidesOriginal).area = area ∧
      (green_ofOutputs locals observations area sides areaOriginal sidesOriginal).sides = sides := by
  apply SourceComparison.SumComparison.ofOutputs_outputs

/-- Genuine local zero-integrand payments pay the retained whole area, with no boundary balance premise. -/
def area_zero {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
    {locals : SourceComparison.Bank areas programs} (retained : Green locals) (zeros : AreaZeros locals)
    (saved : Option (NamedEquivalent retained.area.name (CoherentNamed.Coherence.exact 0).name)) :
    NamedEquivalent retained.area.name (CoherentNamed.Coherence.exact 0).name :=
  match saved with
  | some original => original
  | none =>
    let heads := fun index : Fin 6 => (locals.get index).area
    let rows : VectorData (List (Fin 6)) 6 := vectorOfFn fun index => [index]
    let emptyRows : VectorData (List (Fin 6)) 6 := vectorOfFn fun _ => []
    let meanings : DependentVector (fun index =>
        Sum.OutputComparison ((rows.get index).map heads) ((emptyRows.get index).map heads)) :=
      .ofFn fun index =>
        ⟨CoherentNamed.add (heads index) (CoherentNamed.Coherence.exact 0), CoherentNamed.Coherence.exact 0,
          ⟨(Arithmetic.Add.coherentAdd_zero_right (heads index)).trans (zeros.get index),
            by rewrite [vectorOfFn_apply]; rfl, by rewrite [vectorOfFn_apply]; rfl⟩⟩
    have first : retained.area = Sum.sumList
        ((JacobianTriangle.word.flatMap fun index => rows.get index).map heads) := retained.area_eq
    let compared := Sum.flatMap_ofObservations rows emptyRows heads heads meanings JacobianTriangle.word
      retained.area (CoherentNamed.Coherence.exact 0) first rfl
    have outputs := Sum.flatMap_ofObservations_original rows emptyRows heads heads meanings JacobianTriangle.word
      retained.area (CoherentNamed.Coherence.exact 0) first rfl
    Eq.mp (congrArg₂ (fun before after : CoherentNamed => NamedEquivalent before.name after.name)
      outputs.1 outputs.2) compared.2.2.val

/-- An already retained whole area payment remains the same controller before missing tails are considered. -/
theorem area_zero_some {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6} {locals : SourceComparison.Bank areas programs}
    (retained : Green locals) (zeros : AreaZeros locals)
    (saved : NamedEquivalent retained.area.name (CoherentNamed.Coherence.exact 0).name) :
    area_zero retained zeros (some saved) = saved := by rfl

/-- Genuine Green and area payments retain their exact order when paying the same signed boundary inventory. -/
def inventory_zero {areas : VectorData CachedProgram 6}
    {programs : VectorData (VectorData RefinementProgram 4) 6} {locals : SourceComparison.Bank areas programs}
    (retained : Green locals)
    (area : NamedEquivalent retained.area.name (CoherentNamed.Coherence.exact 0).name) :
    NamedEquivalent retained.sides.name (CoherentNamed.Coherence.exact 0).name :=
  retained.comparison.symm.trans area

end Words

section Sewing

open Purelib.Data.List
open Purelib.Data.Gaussian.Norm.Sum.Basic (gaussianSum_map_perm)

/-- Adjacent top/bottom rows keep the actual original successor incidence. -/
@[expose] def pairRows : VectorData (List Occurrence) 6 := vectorOfFn fun index =>
  [(index, 2), (JacobianTriangle.successor index, 0)]

/-- The internal word retains each true top followed by its original adjacent bottom. -/
@[expose] def pairWord : List Occurrence := JacobianTriangle.word.flatMap fun index => pairRows.get index

/-- All surviving source occurrences precede the genuine internal connector pairs. -/
@[expose] def ordered : List Occurrence := outer ++ pairWord

private def incidenceCheck := Permutation.certify inventory ordered
private theorem incidenceAccepted : incidenceCheck.isOk = true := by decide

private def incidenceCertificate : Permutation.Certificate inventory ordered :=
  match observed : incidenceCheck with
  | .ok certificate => certificate
  | .error _ => False.elim (by
      have accepted := incidenceAccepted
      rewrite [observed] at accepted
      cases accepted)

/-- The exact finite checker accounts for all 24 actual signed source occurrences once. -/
theorem incidence : List.Perm inventory ordered := incidenceCertificate.permutation

variable {programs : VectorData (VectorData RefinementProgram 4) 6}
  (observations : CoframeSourceObservations programs)

/-- Read the complete original sampling view at the same retained bounded source occurrence. -/
def view (occurrence : Occurrence) : GeometricApproximation :=
  ((observations.get occurrence.1).get occurrence.2).geometric

/-- Finite occurrence reordering consumes both original whole views and the saved head controllers.

Only the sample sums are permuted. Every original observation supplies its
unchanged output-to-geometric controller. Neither a canonical replacement
view nor an original observer or programme-output factory is constructed.
-/
def reorder (first last : CoherentNamed) (firstView lastView : GeometricApproximation)
    (firstOriginal : first = Sum.sumList (inventory.map (head observations)))
    (lastOriginal : last = Sum.sumList (ordered.map (head observations)))
    (firstViewOriginal : firstView = Sum.geometricList (inventory.map (view observations)))
    (lastViewOriginal : lastView = Sum.geometricList (ordered.map (view observations))) :
    NamedEquivalent first.name last.name := by
  let before := Sum.equivalent_geometric_ofHeadComparisons (head observations) (view observations)
    (fun occurrence => ((observations.get occurrence.1).get occurrence.2).comparison)
    inventory first firstView firstOriginal firstViewOriginal
  let after := Sum.equivalent_geometric_ofHeadComparisons (head observations) (view observations)
    (fun occurrence => ((observations.get occurrence.1).get occurrence.2).comparison)
    ordered last lastView lastOriginal lastViewOriginal
  have samples (stage : Nat) : firstView.sample stage = lastView.sample stage := by
    rewrite [firstViewOriginal, lastViewOriginal, Sum.geometricList_sample, Sum.geometricList_sample]
    have firstMap := Map.map_map (fun value : GeometricApproximation => value.sample stage)
      (view observations) inventory
    have lastMap := Map.map_map (fun value : GeometricApproximation => value.sample stage)
      (view observations) ordered
    rewrite [firstMap, lastMap]
    exact gaussianSum_map_perm (fun occurrence => (view observations occurrence).sample stage) incidence
  exact before.trans ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      firstView.toApproximation lastView.toApproximation samples)).trans after.symm)

/-- Construct a missing finite sewing factor from genuine paid adjacent source cancellations.

Both whole source operands are supplied with their original word equations.
Only the missing pair folds, proper tails and permutation factors are built.
All head comparisons come directly from the same completed observations.
-/
def sew_missing (connectors : CoframeConnectorSources observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (inventory.map (head observations)))
    (lastOriginal : last = Sum.sumList (outer.map (head observations))) :
    NamedEquivalent first.name last.name := by
  let heads := head observations
  let emptyRows : VectorData (List Occurrence) 6 := vectorOfFn fun _ => []
  let pairHeads : VectorData CoherentNamed 6 := vectorOfFn fun index =>
    Sum.sumList ((pairRows.get index).map heads)
  let meanings : DependentVector (fun index =>
      Sum.OutputComparison ((pairRows.get index).map heads) ((emptyRows.get index).map heads)) := .ofFn fun index =>
    let zero := CoherentNamed.Coherence.exact 0
    let top := heads (index, 2)
    let bottom := heads (JacobianTriangle.successor index, 0)
    let relation := (Congruence.coherentAdd_respects top top (CoherentNamed.add bottom zero) bottom
      (NamedEquivalent.refl top.name) (Arithmetic.Add.coherentAdd_zero_right bottom)).trans (connectors.get index)
    have actual : pairHeads.get index = CoherentNamed.add top (CoherentNamed.add bottom zero) := by
      rewrite [vectorOfFn_apply, pairRows, vectorOfFn_apply]
      rfl
    ⟨pairHeads.get index, zero, ⟨Eq.mp (congrArg
      (fun value : CoherentNamed => NamedEquivalent value.name zero.name) actual.symm) relation,
      by rewrite [vectorOfFn_apply]; rfl, by rewrite [vectorOfFn_apply]; rfl⟩⟩
  let paired := Sum.sumList (pairWord.map heads)
  let compared := Sum.flatMap_ofObservations pairRows emptyRows heads heads meanings JacobianTriangle.word
    paired (CoherentNamed.Coherence.exact 0) rfl rfl
  have outputs := Sum.flatMap_ofObservations_original pairRows emptyRows heads heads meanings JacobianTriangle.word
    paired (CoherentNamed.Coherence.exact 0) rfl rfl
  let pairedZero := Eq.mp (congrArg₂
    (fun before after : CoherentNamed => NamedEquivalent before.name after.name) outputs.1 outputs.2)
      compared.2.2.val
  let joined := Sum.sumList (ordered.map heads)
  let before := reorder observations first joined
    (Sum.geometricList (inventory.map (view observations)))
    (Sum.geometricList (ordered.map (view observations))) firstOriginal rfl rfl rfl
  let appended := Sum.append_ofObservations heads outer pairWord last paired joined lastOriginal rfl rfl
  exact before.trans (appended.trans
    ((Congruence.coherentAdd_respects last last paired (CoherentNamed.Coherence.exact 0)
      (NamedEquivalent.refl last.name) pairedZero).trans (Arithmetic.Add.coherentAdd_zero_right last)))

/-- Adopt a complete existing sewing factor before constructing any missing pair or permutation work. -/
def sew (connectors : CoframeConnectorSources observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (inventory.map (head observations)))
    (lastOriginal : last = Sum.sumList (outer.map (head observations)))
    (saved : Option (NamedEquivalent first.name last.name)) : NamedEquivalent first.name last.name :=
  match saved with
  | some original => original
  | none => sew_missing observations connectors first last firstOriginal lastOriginal

/-- The complete sewing factory retains the supplied factor or the same missing ordered-word constructor. -/
theorem sew_factory (connectors : CoframeConnectorSources observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (inventory.map (head observations)))
    (lastOriginal : last = Sum.sumList (outer.map (head observations)))
    (saved : Option (NamedEquivalent first.name last.name)) :
    sew observations connectors first last firstOriginal lastOriginal saved =
      match saved with
      | some original => original
      | none => sew_missing observations connectors first last firstOriginal lastOriginal := by rfl

/-- A completed original sewing controller returns unchanged before any absent fold is constructed. -/
theorem sew_some (connectors : CoframeConnectorSources observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (inventory.map (head observations)))
    (lastOriginal : last = Sum.sumList (outer.map (head observations)))
    (saved : NamedEquivalent first.name last.name) :
    sew observations connectors first last firstOriginal lastOriginal (some saved) = saved := by rfl

end Sewing

section CornerSources

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction.Order

/-- The three constant-ray sides keep their original bounded face occurrences. -/
@[expose] def sideCode (index : Fin 3) : Fin 6 := (.cons 0 (.cons 2 (.cons 4 .nil)) : VectorData (Fin 6) 3).get index

/-- Constant-ray first jets derive actual zero admission on the original signed left programme.

The matrix, constant ray, coordinate tables and whole polynomial edges are
the retained operands. The original parameter and both closed endpoint
exclusions remain explicit; reversal uses its genuine negative speed.
-/
theorem constant_left_admission (matrix : Matrix2 (Sparse Rational 2)) (ray : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2)
    (original : coordinates = Grid.Matrix.coefficients matrix
      (⟨Sparse.constant ray.x, Sparse.constant ray.y⟩ : Point (Sparse Rational 2)))
    (whole : Grid.WholeSides (coordinates.get 0) (coordinates.get 1) Box.unit)
    (parameter : Rational) (positive : 0 < parameter) (program : RefinementProgram)
    (admitted : program.Admits (fun time =>
      -(⟨Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter (1 - time), 0⟩ : Canonical))) :
    program.Admits (fun _ => (0 : Canonical)) := by
  apply admitted.congr
  intro time lower upper
  have after := Arithmetic.sub_nonneg_direct upper
  have before : 1 - time ≤ (1 : Rational) :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have coefficient := Grid.WholeSides.constant_left_turning matrix ray coordinates original whole
    parameter positive (1 - time) after before
  apply Purelib.Data.Gaussian.Basic.ext
  · change -Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter (1 - time) = 0
    rewrite [coefficient]
    ring1
  · change -(0 : Rational) = 0
    ring1

/-- Actual zero-coefficient admission pays the same original observation through its saved controller. -/
def constant_left_zero (matrix : Matrix2 (Sparse Rational 2)) (ray : Point Rational)
    (coordinates : VectorData (Sparse Rational 2) 2)
    (original : coordinates = Grid.Matrix.coefficients matrix
      (⟨Sparse.constant ray.x, Sparse.constant ray.y⟩ : Point (Sparse Rational 2)))
    (whole : Grid.WholeSides (coordinates.get 0) (coordinates.get 1) Box.unit)
    (parameter : Rational) (positive : 0 < parameter) (program : RefinementProgram)
    (admitted : program.Admits (fun time =>
      -(⟨Path.turning (whole.edges 3) (whole.edges 3).derivatives parameter (1 - time), 0⟩ : Canonical)))
    (observation : program.Observation) :
    NamedEquivalent observation.output.name (CoherentNamed.Coherence.exact 0).name :=
  RefinementProgram.Admits.output_equivalent_exact_ofObservation 0
    (constant_left_admission matrix ray coordinates original whole parameter positive program admitted) observation

/-- Actual side-zero payments retain all three original signed source heads as indices. -/
abbrev SideZeros {programs : VectorData (VectorData RefinementProgram 4) 6}
    (observations : CoframeSourceObservations programs) := DependentVector (fun index : Fin 3 =>
      NamedEquivalent (head observations (sideCode index, 3)).name (CoherentNamed.Coherence.exact 0).name)

variable {programs : VectorData (VectorData RefinementProgram 4) 6}
  (observations : CoframeSourceObservations programs)

/-- Actual zero side payments remove only the three constant-ray left occurrences.

The surviving word retains the three distinct corner programmes in their
original reverse order. Supplied whole folds remain unchanged; only the
missing paired row factors and proper tails are constructed.
-/
def left_corners_missing (zeros : SideZeros observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (lefts.map (head observations)))
    (lastOriginal : last = Sum.sumList (corners.map (head observations))) :
    NamedEquivalent first.name last.name := by
  let heads := head observations
  let reverse : VectorData (Fin 3) 3 := .cons 2 (.cons 1 (.cons 0 .nil))
  let odd : VectorData (Fin 6) 3 := .cons 5 (.cons 3 (.cons 1 .nil))
  let rows : VectorData (List Occurrence) 3 := vectorOfFn fun index =>
    [(odd.get index, 3), (sideCode (reverse.get index), 3)]
  let targets : VectorData (List Occurrence) 3 := vectorOfFn fun index => [(odd.get index, 3)]
  let meanings : DependentVector (fun index =>
      Sum.OutputComparison ((rows.get index).map heads) ((targets.get index).map heads)) := .ofFn fun index =>
    let corner := heads (odd.get index, 3)
    let side := heads (sideCode (reverse.get index), 3)
    let zero := CoherentNamed.Coherence.exact 0
    let relation := Congruence.coherentAdd_respects corner corner (CoherentNamed.add side zero) zero
      (NamedEquivalent.refl corner.name)
      ((Arithmetic.Add.coherentAdd_zero_right side).trans (zeros.get (reverse.get index)))
    ⟨CoherentNamed.add corner (CoherentNamed.add side zero), CoherentNamed.add corner zero,
      ⟨relation, by rewrite [vectorOfFn_apply]; rfl, by rewrite [vectorOfFn_apply]; rfl⟩⟩
  let word : List (Fin 3) := [0, 1, 2]
  have before : first = Sum.sumList ((word.flatMap fun index => rows.get index).map heads) := firstOriginal
  have after : last = Sum.sumList ((word.flatMap fun index => targets.get index).map heads) := lastOriginal
  let compared := Sum.flatMap_ofObservations rows targets heads heads meanings word first last before after
  have outputs := Sum.flatMap_ofObservations_original rows targets heads heads meanings word first last before after
  exact Eq.mp (congrArg₂ (fun before after : CoherentNamed => NamedEquivalent before.name after.name)
    outputs.1 outputs.2) compared.2.2.val

/-- Adopt a completed left/corner comparison before any missing row factor is constructed. -/
def left_corners (zeros : SideZeros observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (lefts.map (head observations)))
    (lastOriginal : last = Sum.sumList (corners.map (head observations)))
    (saved : Option (NamedEquivalent first.name last.name)) : NamedEquivalent first.name last.name :=
  match saved with
  | some original => original
  | none => left_corners_missing observations zeros first last firstOriginal lastOriginal

/-- The complete left-word factory keeps the original factor or the same genuine zero-side construction. -/
theorem left_corners_factory (zeros : SideZeros observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (lefts.map (head observations)))
    (lastOriginal : last = Sum.sumList (corners.map (head observations)))
    (saved : Option (NamedEquivalent first.name last.name)) :
    left_corners observations zeros first last firstOriginal lastOriginal saved =
      match saved with
      | some original => original
      | none => left_corners_missing observations zeros first last firstOriginal lastOriginal := by rfl

/-- An original completed left-word controller is returned directly before missing work. -/
theorem left_corners_some (zeros : SideZeros observations) (first last : CoherentNamed)
    (firstOriginal : first = Sum.sumList (lefts.map (head observations)))
    (lastOriginal : last = Sum.sumList (corners.map (head observations)))
    (saved : NamedEquivalent first.name last.name) :
    left_corners observations zeros first last firstOriginal lastOriginal (some saved) = saved := by rfl

end CornerSources

open Purelib.Data.List

/-- The original alternating six-occurrence inventory selects its three raw corners in forward cyclic order. -/
@[expose] def rawCornerCode : Fin 3 → Fin 6 :=
  (VectorData.cons 1 (.cons 3 (.cons 5 .nil)))

/-- The actual forward raw source word retains all three original corner positions. -/
@[expose] def rawWord : List (Fin 3) := [0, 1, 2]

/-- Signed left corners retain the same positions in reverse occurrence order. -/
@[expose] def rawReverseWord : List (Fin 3) := rawWord.reverse

section RawWords

variable {programs : VectorData (VectorData RefinementProgram 4) 6}
  (observations : CoframeSourceObservations programs)
  {rawPrograms : Fin 3 → RefinementProgram}
  (rawObservations : ∀ position, (rawPrograms position).Observation)

/-- Read each same complete original forward raw source observation's retained head. -/
def rawHead (position : Fin 3) : CoherentNamed := (rawObservations position).output

/-- Read the original raw source's saved geometric view rather than a new canonical sampler. -/
def rawView (position : Fin 3) : GeometricApproximation := (rawObservations position).geometric

/-- The raw head reader retains the complete original observation output. -/
theorem rawHead_observation {rawPrograms : Fin 3 → RefinementProgram}
    (rawObservations : ∀ position, (rawPrograms position).Observation) (position : Fin 3) :
    rawHead rawObservations position = (rawObservations position).output := by rfl

/-- The raw view reader retains the complete original observation geometric cache. -/
theorem rawView_observation {rawPrograms : Fin 3 → RefinementProgram}
    (rawObservations : ∀ position, (rawPrograms position).Observation) (position : Fin 3) :
    rawView rawObservations position = (rawObservations position).geometric := by rfl

/-- Local raw/left payments retain both original programme observations at their actual corner occurrences. -/
abbrev RawPairs := DependentVector fun position : Fin 3 => NamedEquivalent
  (CoherentNamed.add (rawHead rawObservations position)
    (head observations (rawCornerCode position, 3))).name (CoherentNamed.Coherence.exact 0).name

variable (pairs : RawPairs observations rawObservations)
  (forward reverse cornerOutput : CoherentNamed)
  (forwardOriginal : forward = Sum.sumList (rawWord.map (rawHead rawObservations)))
  (reverseOriginal : reverse = Sum.sumList (rawReverseWord.map (rawHead rawObservations)))
  (cornerOriginal : cornerOutput = Sum.sumList (corners.map (head observations)))
  (forwardGeometric reverseGeometric : GeometricApproximation)
  (forwardGeometricOriginal : forwardGeometric = Sum.geometricList (rawWord.map (rawView rawObservations)))
  (reverseGeometricOriginal : reverseGeometric = Sum.geometricList (rawReverseWord.map (rawView rawObservations)))
  (forwardCompared : NamedEquivalent forward.name forwardGeometric.toApproximation.toNamed)
  (reverseCompared : NamedEquivalent reverse.name reverseGeometric.toApproximation.toNamed)

/-- Genuine local reversal payments identify the signed three-left word with negative forward raw sources.

The original left word is ordered [5,3,1], while the independent forward
raw word is ordered [0,1,2]. Their actual saved folds and comparison
factors remain operands. Finite reordering and paid scalar negation
preserve both programme banks; no path reversal, period, count or desired
whole source relation is assumed.
-/
def raw_corners_compared : NamedEquivalent cornerOutput.name (CoherentNamed.neg forward).name := by
  have cornerWord : cornerOutput = Sum.sumList (rawReverseWord.map
      (fun position => head observations (rawCornerCode position, 3))) := cornerOriginal
  let reordered := Sum.reordering_ofComparisons (rawHead rawObservations) (rawView rawObservations)
    (Permutation.reverse rawWord) forward reverse forwardGeometric reverseGeometric
    forwardOriginal reverseOriginal forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared
  let scaled := Sum.scaled_ofObservations (rawHead rawObservations)
    (fun position => head observations (rawCornerCode position, 3)) (CoherentNamed.Coherence.exact (-1))
    (fun position => (equivalent_neg_of_add_zero (rawHead rawObservations position)
      (head observations (rawCornerCode position, 3)) (pairs.get position)).trans
        (Arithmetic.Mul.coherentMul_minus_one_left (rawHead rawObservations position)).symm)
    rawReverseWord reverse cornerOutput reverseOriginal cornerWord
  exact scaled.trans ((Arithmetic.Mul.coherentMul_minus_one_left reverse).trans
    (coherentNeg_respects reverse forward reordered.symm))

/-- The complete raw/left constructor retains the exact saved reordering and signed scaling association. -/
theorem raw_corners_compared_factory :
    raw_corners_compared observations rawObservations pairs forward reverse cornerOutput
      forwardOriginal reverseOriginal cornerOriginal forwardGeometric reverseGeometric
      forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared =
    let cornerWord : cornerOutput = Sum.sumList (rawReverseWord.map
      (fun position => head observations (rawCornerCode position, 3))) := cornerOriginal
    let reordered := Sum.reordering_ofComparisons (rawHead rawObservations) (rawView rawObservations)
      (Permutation.reverse rawWord) forward reverse forwardGeometric reverseGeometric
      forwardOriginal reverseOriginal forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared
    let scaled := Sum.scaled_ofObservations (rawHead rawObservations)
      (fun position => head observations (rawCornerCode position, 3)) (CoherentNamed.Coherence.exact (-1))
      (fun position => (equivalent_neg_of_add_zero (rawHead rawObservations position)
        (head observations (rawCornerCode position, 3)) (pairs.get position)).trans
          (Arithmetic.Mul.coherentMul_minus_one_left (rawHead rawObservations position)).symm)
      rawReverseWord reverse cornerOutput reverseOriginal cornerWord
    scaled.trans ((Arithmetic.Mul.coherentMul_minus_one_left reverse).trans
      (coherentNeg_respects reverse forward reordered.symm)) := by rfl

end RawWords

section WholeWord

variable {areas : VectorData CachedProgram 6} {programs : VectorData (VectorData RefinementProgram 4) 6}
  {locals : SourceComparison.Bank areas programs} (retained : Green locals)
  (observations : CoframeSourceObservations programs) (zeros : AreaZeros locals)
  (connectors : CoframeConnectorSources observations) (sideZeros : SideZeros observations)
  (outerOutput terminalOutput leftOutput cornerOutput : CoherentNamed)
  (outerOriginal : outerOutput = Sum.sumList (outer.map (head observations)))
  (terminalOriginal : terminalOutput = Sum.sumList (terminals.map (head observations)))
  (leftOriginal : leftOutput = Sum.sumList (lefts.map (head observations)))
  (cornerOriginal : cornerOutput = Sum.sumList (corners.map (head observations)))
  (savedArea : Option (NamedEquivalent retained.area.name (CoherentNamed.Coherence.exact 0).name))
  (savedSew : Option (NamedEquivalent retained.sides.name outerOutput.name))
  (savedLeft : Option (NamedEquivalent leftOutput.name cornerOutput.name))
  (savedSplit : Option (NamedEquivalent outerOutput.name (CoherentNamed.add terminalOutput leftOutput).name))

/-- Genuine finite Green and connector payments compare the six terminals with the signed three-corner word.

Actual zero-integrand certificates supply area payments; real adjacent
coefficients supply connector payments; constant-ray first jets supply
only the even left zeros. All four completed whole folds and original
programme/observation owners remain inputs. Optional retained factors are
adopted before missing work. No period, turn, Euler charge, physical/Trace
identification or desired whole-source balance is a premise.
-/
def compared : NamedEquivalent terminalOutput.name (CoherentNamed.neg cornerOutput).name :=
  let area := area_zero retained zeros savedArea
  let sewn := sew observations connectors retained.sides outerOutput (green_boundary retained observations)
    outerOriginal savedSew
  let outerZero := sewn.symm.trans (inventory_zero retained area)
  let left := left_corners observations sideZeros leftOutput cornerOutput leftOriginal cornerOriginal savedLeft
  let split := match savedSplit with
    | some original => original
    | none => Sum.append_ofObservations (head observations) terminals lefts terminalOutput leftOutput outerOutput
        terminalOriginal leftOriginal outerOriginal
  let splitZero := split.symm.trans outerZero
  let negative := equivalent_neg_of_add_zero leftOutput terminalOutput
    ((Arithmetic.Add.coherentAdd_comm leftOutput terminalOutput).trans splitZero)
  negative.trans (coherentNeg_respects leftOutput cornerOutput left)

/-- The whole comparison preserves the exact original area, sewing, left-word and append controller order. -/
theorem compared_factory :
    compared retained observations zeros connectors sideZeros outerOutput terminalOutput leftOutput cornerOutput
      outerOriginal terminalOriginal leftOriginal cornerOriginal savedArea savedSew savedLeft savedSplit =
    let area := area_zero retained zeros savedArea
    let sewn := sew observations connectors retained.sides outerOutput (green_boundary retained observations)
      outerOriginal savedSew
    let outerZero := sewn.symm.trans (inventory_zero retained area)
    let left := left_corners observations sideZeros leftOutput cornerOutput leftOriginal cornerOriginal savedLeft
    let split := match savedSplit with
      | some original => original
      | none => Sum.append_ofObservations (head observations) terminals lefts terminalOutput leftOutput outerOutput
          terminalOriginal leftOriginal outerOriginal
    let splitZero := split.symm.trans outerZero
    let negative := equivalent_neg_of_add_zero leftOutput terminalOutput
      ((Arithmetic.Add.coherentAdd_comm leftOutput terminalOutput).trans splitZero)
    negative.trans (coherentNeg_respects leftOutput cornerOutput left) := by rfl

variable {rawPrograms : Fin 3 → RefinementProgram}
  (rawObservations : ∀ position, (rawPrograms position).Observation)
  (pairs : RawPairs observations rawObservations)
  (forward reverse : CoherentNamed)
  (forwardOriginal : forward = Sum.sumList (rawWord.map (rawHead rawObservations)))
  (reverseOriginal : reverse = Sum.sumList (rawReverseWord.map (rawHead rawObservations)))
  (forwardGeometric reverseGeometric : GeometricApproximation)
  (forwardGeometricOriginal : forwardGeometric = Sum.geometricList (rawWord.map (rawView rawObservations)))
  (reverseGeometricOriginal : reverseGeometric = Sum.geometricList (rawReverseWord.map (rawView rawObservations)))
  (forwardCompared : NamedEquivalent forward.name forwardGeometric.toApproximation.toNamed)
  (reverseCompared : NamedEquivalent reverse.name reverseGeometric.toApproximation.toNamed)
  (savedGreen : Option (NamedEquivalent terminalOutput.name (CoherentNamed.neg cornerOutput).name))
  (savedRaw : Option (NamedEquivalent cornerOutput.name (CoherentNamed.neg forward).name))

/-- Actual Green and signed raw-corner payments identify the same six terminal sources with forward raw sources.

Whole Green and raw-word factors are adopted before their missing
constructors. Otherwise the original local Green, curl-zero and connector
banks derive the first factor, while actual local reversal payments and
saved raw-fold comparisons derive the second. Both original ordered
source words and programme observations remain inputs; no period, count,
Euler or desired whole-source balance is a required premise.
-/
def raw_compared : NamedEquivalent terminalOutput.name forward.name :=
  let green := match savedGreen with
    | some retained => retained
    | none => compared retained observations zeros connectors sideZeros
        outerOutput terminalOutput leftOutput cornerOutput
        outerOriginal terminalOriginal leftOriginal cornerOriginal savedArea savedSew savedLeft savedSplit
  let raw := match savedRaw with
    | some retained => retained
    | none => raw_corners_compared observations rawObservations pairs forward reverse cornerOutput
        forwardOriginal reverseOriginal cornerOriginal forwardGeometric reverseGeometric
        forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared
  green.trans ((coherentNeg_respects cornerOutput (CoherentNamed.neg forward) raw).trans
    (coherent_doubleNeg forward).symm)

/-- The complete signed-word factory retains its two cache branches and original paid composition order. -/
theorem raw_compared_factory :
    raw_compared retained observations zeros connectors sideZeros
        outerOutput terminalOutput leftOutput cornerOutput
      outerOriginal terminalOriginal leftOriginal cornerOriginal savedArea savedSew savedLeft savedSplit
      rawObservations pairs forward reverse forwardOriginal reverseOriginal forwardGeometric reverseGeometric
      forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared savedGreen savedRaw =
    let green := match savedGreen with
      | some original => original
      | none => compared retained observations zeros connectors sideZeros
        outerOutput terminalOutput leftOutput cornerOutput
          outerOriginal terminalOriginal leftOriginal cornerOriginal savedArea savedSew savedLeft savedSplit
    let raw := match savedRaw with
      | some original => original
      | none => raw_corners_compared observations rawObservations pairs forward reverse cornerOutput
          forwardOriginal reverseOriginal cornerOriginal forwardGeometric reverseGeometric
          forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared
    green.trans ((coherentNeg_respects cornerOutput (CoherentNamed.neg forward) raw).trans
      (coherent_doubleNeg forward).symm) := by rfl

/-- Two supplied whole factors are consumed without evaluating either missing-factor constructor. -/
theorem raw_compared_saved
    (green : NamedEquivalent terminalOutput.name (CoherentNamed.neg cornerOutput).name)
    (raw : NamedEquivalent cornerOutput.name (CoherentNamed.neg forward).name) :
    raw_compared retained observations zeros connectors sideZeros
        outerOutput terminalOutput leftOutput cornerOutput
      outerOriginal terminalOriginal leftOriginal cornerOriginal savedArea savedSew savedLeft savedSplit
      rawObservations pairs forward reverse forwardOriginal reverseOriginal forwardGeometric reverseGeometric
      forwardGeometricOriginal reverseGeometricOriginal forwardCompared reverseCompared (some green) (some raw) =
    green.trans ((coherentNeg_respects cornerOutput (CoherentNamed.neg forward) raw).trans
      (coherent_doubleNeg forward).symm) := by rfl

end WholeWord

end Purelib.Geometry.Surfaces.Triangulation.Face.CoframeSources

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Triangles.Metric (Dissection)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Topology.Chain
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Algebra.Quadratic (Pair)

section CoframeCalibration

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {faceIndex : Fin faceCount} {data : FaceData}
  (face : Face owner faceIndex data) (base : Canonical)
  (points : Fin 6 → RationalMap)
  (pointOriginal :
    let vertex := fun position : Fin 3 => (⟨(data.points position).x, (data.points position).y⟩ : Canonical)
    ∀ index, points index = RationalMap.Contraction.map base
      (if (JacobianTriangle.order index).1 then vertex (Corner.nextPosition (JacobianTriangle.order index).2)
        else vertex (JacobianTriangle.order index).2)
      (vertex (Corner.nextPosition (JacobianTriangle.order index).2)))
  (matrix : Matrix2 (Sparse Rational 2)) (composed : Fin 6 → Matrix2 (Sparse Rational 2))
  (rays : Fin 6 → Point (Sparse Rational 2)) (coordinates : Fin 6 → VectorData (Sparse Rational 2) 2)
  (original : ∀ index, Grid.Matrix.Realization (composed index) (rays index) (coordinates index))
  (matrixReading : ∀ (index : Fin 6) (parameters : Canonical),
    Matrix2.map (fun table => table.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)))
        (composed index) =
      Matrix2.map (fun table => table.eval (environment
        ((points index).eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) matrix)
  (rayReading : ∀ index (parameters : Canonical),
    let position := (JacobianTriangle.order index).2
    let left := face.triangle.edgeVectorAt position
    let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
    (⟨(rays index).x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
      (rays index).y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
      if (JacobianTriangle.order index).1 then
        ⟨(1 - parameters.im) * left.x + parameters.im * right.x,
          (1 - parameters.im) * left.y + parameters.im * right.y⟩ else left)
  (horizontalBounds verticalBounds : Fin 6 → Horner) (floors : Fin 6 → Rational)
  (prepared : ∀ index, Grid.Prepared Box.unit (coordinates index 0) (coordinates index 1)
    (horizontalBounds index) (verticalBounds index) (floors index))
  (proper : Box.unit.Proper) (canonical : ∀ index, Grid.CanonicalVertices (prepared index))
  (boundaries : ∀ index, Grid.FilledBoundary (prepared index) proper (canonical index))
  (whole : ∀ index, Grid.WholeSides (coordinates index 0) (coordinates index 1) Box.unit)
  (wholeOriginal : ∀ index, whole index = (boundaries index).whole)
  (triangle : Dissection Gram.euclidean (data.points 0) (data.points 1) (data.points 2))
  {referenceChange : Pair.ParameterMap Rational Gram.euclidean.determinant 1}
  (referenceFrame : Gram.Frame Gram.euclidean referenceChange (⟨1, 0⟩ : Point Rational))
  (referencePositive : 0 < referenceChange.factor) (referenceIdentity : referenceFrame.map.matrix = Matrix2.identity)

include face base points pointOriginal matrix composed rays coordinates original matrixReading rayReading
  horizontalBounds verticalBounds floors prepared proper canonical boundaries whole wholeOriginal
  triangle referenceFrame referencePositive referenceIdentity

/-- Six retained coframe boundary scans have one full lift from their actual local face geometry.

The coherent filled boundaries and genuine whole connectors transport the
six terminal scans to their forward raw sides. A separate Euclidean
dissection of the same original points calibrates those raw rays. The
original Face, metric, coframe, preparations and scans remain separate;
no global realization, prescribed turn or source reading is a premise.
-/
theorem coframe_turn :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => ((whole index).comparisons.get 1).traversal.turn) JacobianTriangle.word =
        Lifted.fullTurn (by decide : (0 : Rational) < 1) := by
  have unit (index : Fin 6) (side : Fin 4) :
      ((whole index).edges side).start = 0 ∧ ((whole index).edges side).stop = 1 := by
    rewrite [wholeOriginal index]
    exact (boundaries index).whole.unit side
  have interval (index : Fin 6) (side : Fin 4) :
      ((whole index).comparisons.get side).interval.lower = 0 ∧
        ((whole index).comparisons.get side).interval.upper = 1 :=
    ⟨((whole index).comparisons.get side).start_eq.trans (unit index side).1,
      ((whole index).comparisons.get side).stop_eq.trans (unit index side).2⟩
  have value (index : Fin 6) (side : Fin 4) (time : Rational) :
      Path.value ((whole index).edges side) 1 time =
        let point := Affine.line (Grid.WholeSides.start Box.unit side)
          (Grid.WholeSides.finish Box.unit side - Grid.WholeSides.start Box.unit side) time
        let image := Grid.image (coordinates index 0) (coordinates index 1) point
        (⟨image.x, image.y⟩ : Pair Rational 1) := by
    rewrite [wholeOriginal index]
    exact (boundaries index).whole.value side time
  have reflected (index : Fin 6) (time : Rational) :
      Path.value ((whole (JacobianTriangle.successor index)).edges 0) 1 time =
        Path.value ((whole index).edges 2) 1 (1 - time) := by
    have first := value (JacobianTriangle.successor index) 0 time
    have last := value index 2 (1 - time)
    have parameters := Grid.WholeSides.unit_parameters
    rewrite [parameters.1, parameters.2.1] at first
    rewrite [parameters.2.2.2.2.1, parameters.2.2.2.2.2.1] at last
    have bottom : Affine.line (⟨0, 0⟩ : Canonical) (⟨1, 0⟩ - ⟨0, 0⟩) time = ⟨time, 0⟩ := by
      apply Canonical.ext
      · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
        ring1
      · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
        ring1
    have top : Affine.line (⟨1, 1⟩ : Canonical) (⟨0, 1⟩ - ⟨1, 1⟩) (1 - time) = ⟨time, 1⟩ := by
      apply Canonical.ext
      · change (1 : Rational) + ((1 - time) * (0 - 1) - 0 * (1 - 1)) = time
        ring1
      · change (1 : Rational) + ((1 - time) * (1 - 1) + 0 * (0 - 1)) = 1
        ring1
    rewrite [bottom] at first
    rewrite [top] at last
    have actual := face.coframe_reflected base points pointOriginal matrix composed rays coordinates original
      matrixReading rayReading index time
    exact first.trans ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
      actual).trans last.symm)
  have boundary : Lifted.sum (by decide : (0 : Rational) < 1)
      (fun index => ((whole index).comparisons.get 1).traversal.turn) JacobianTriangle.word =
      Lifted.sum (by decide : (0 : Rational) < 1)
        (fun index => ((whole index).comparisons.get 3).traversal.turn) JacobianTriangle.word := by
    have actual := Grid.Filled.closed_connector_sum (by decide : (0 : Rational) < 1)
      JacobianTriangle.word (fun _ => Box.unit) (fun index => coordinates index 0)
      (fun index => coordinates index 1) horizontalBounds verticalBounds floors prepared
      (fun index => (boundaries index).filled) (fun index => (boundaries index).filled.originalComparisons)
      (fun _ => proper) canonical
      (fun index => (boundaries index).decomposed.val) (fun index => (boundaries index).decomposed.property)
      (fun index => (boundaries index).coded.val) (fun index => (boundaries index).coded.property)
      (fun index => (boundaries index).slots.val)
      (fun index side => Grid.FilledBoundary.selected (prepared index) proper (canonical index) (boundaries index) side)
      (fun index => (whole index).edges 0) (fun index => (whole index).edges 1)
      (fun index => (whole index).edges 2) (fun index => (whole index).edges 3)
      (fun index => (whole index).comparisons.get 0) (fun index => (whole index).comparisons.get 1)
      (fun index => (whole index).comparisons.get 2) (fun index => (whole index).comparisons.get 3)
      (fun index => (whole index).backward)
      (fun index => unit index 0) (fun index => unit index 1)
      (fun index => unit index 2) (fun index => unit index 3)
      (fun index time => value index 0 time) (fun index time => value index 1 time)
      (fun index time => value index 2 time)
      (fun index time => by
        change Path.value ((whole index).edges 3) 1 time = _
        have parameters := Grid.WholeSides.unit_parameters
        rewrite [value index 3 time, parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2]
        exact congrArg (fun point : Canonical =>
          let image := Grid.image (coordinates index 0) (coordinates index 1) point
          (⟨image.x, image.y⟩ : Pair Rational 1)) (Affine.line_reverse (⟨0, 1⟩ : Canonical) ⟨0, 0⟩ time))
      (fun index => (whole index).backward_original)
      JacobianTriangle.successor JacobianTriangle.successor_order (fun _ => 1) (fun _ _ => 1)
      (fun index => by rewrite [(interval (JacobianTriangle.successor index) 0).1, (interval index 2).2]; decide)
      (fun index => by rewrite [(interval (JacobianTriangle.successor index) 0).2, (interval index 2).1]; decide)
      (fun _ _ _ => by decide) (fun index time _ => (reflected index time).trans (Pair.scale_one _).symm)
    exact actual.1
  let ray (index : Fin 6) (time : Rational) : Point Rational :=
    let position := (JacobianTriangle.order index).2
    let left := face.triangle.edgeVectorAt position
    let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
    if (JacobianTriangle.order index).1 then
      ⟨(1 - time) * left.x + time * right.x, (1 - time) * left.y + time * right.y⟩ else left
  have raw (index : Fin 6) (time : Rational) :
      Path.value ((whole index).edges 3) 1 time = (⟨(ray index time).x, (ray index time).y⟩ : Pair Rational 1) := by
    have path := value index 3 time
    have parameters := Grid.WholeSides.unit_parameters
    rewrite [parameters.2.2.2.2.2.2.1, parameters.2.2.2.2.2.2.2] at path
    have parameter : Affine.line (⟨0, 0⟩ : Canonical) (⟨0, 1⟩ - ⟨0, 0⟩) time = ⟨0, time⟩ := by
      apply Canonical.ext
      · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
        ring1
      · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
        ring1
    rewrite [parameter] at path
    have field := original index (⟨0, time⟩ : Canonical)
    change Grid.image (coordinates index 0) (coordinates index 1) ⟨0, time⟩ =
      transform (Matrix2.identityInterpolation _ 0) _ at field
    rewrite [Matrix2.identityInterpolation_zero, Point.Vector.transform_identity] at field
    have actual : Grid.image (coordinates index 0) (coordinates index 1) ⟨0, time⟩ = ray index time :=
      field.trans (rayReading index (⟨0, time⟩ : Canonical))
    exact path.trans (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) actual)
  have edge (position : Fin 3) : triangle.edgeVectorAt position = face.triangle.edgeVectorAt position := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with rfl | rfl | rfl
    · exact triangle.first.left_eq.trans (face.edgeVector_readback 0).symm
    · exact triangle.second.left_eq.trans (face.edgeVector_readback 1).symm
    · exact triangle.third.left_eq.trans (face.edgeVector_readback 2).symm
  have right (position : Fin 3) : triangle.rightVectorAt position = face.triangle.rightVectorAt position := by
    rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with rfl | rfl | rfl
    · exact triangle.first.right_eq.trans (face.rightVector_readback 0).symm
    · exact triangle.second.right_eq.trans (face.rightVector_readback 1).symm
    · exact triangle.third.right_eq.trans (face.rightVector_readback 2).symm
  let side : Fin 3 → Fin 6 := fun position => Fin.cases 0 (fun rest => Fin.cases 2 (fun _ => 4) rest) position
  let exterior : Fin 3 → Fin 6 := fun position => Fin.cases 5 (fun rest => Fin.cases 1 (fun _ => 3) rest) position
  have sideValue (position : Fin 3) (time : Rational) :
      Path.value ((whole (side position)).edges 3) 1 time =
        let vector := transform referenceFrame.map.matrix (triangle.edgeVectorAt position)
        Pair.scale 1 ⟨vector.x, vector.y⟩ := by
    have rayValue : ray (side position) time = face.triangle.edgeVectorAt position := by
      rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
        rfl | rfl | rfl <;> rfl
    dsimp only
    rewrite [referenceIdentity, Point.Vector.transform_identity, edge]
    exact (raw (side position) time).trans ((congrArg
      (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) rayValue).trans
        (Pair.scale_one _).symm)
  have exteriorValue (position : Fin 3) (time : Rational) :
      Path.value ((whole (exterior position)).edges 3) 1 time =
        let first := transform referenceFrame.map.matrix (opposite (triangle.rightVectorAt position))
        let last := transform referenceFrame.map.matrix (triangle.edgeVectorAt position)
        Pair.scale 1 ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
    let previous := Corner.previousPosition position
    have incoming : opposite (triangle.rightVectorAt position) = face.triangle.edgeVectorAt previous := by
      have actual := face.next_rightVector previous
      rewrite [Corner.next_previous_position] at actual
      exact (congrArg opposite ((right position).trans actual)).trans (Point.Vector.opposite_opposite _)
    have rayValue : ray (exterior position) time =
        (⟨(1 - time) * (face.triangle.edgeVectorAt previous).x + time * (face.triangle.edgeVectorAt position).x,
          (1 - time) * (face.triangle.edgeVectorAt previous).y + time * (face.triangle.edgeVectorAt position).y⟩ :
          Point Rational) := by
      rcases (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position with
        rfl | rfl | rfl <;> rfl
    dsimp only
    rewrite [referenceIdentity, Point.Vector.transform_identity, Point.Vector.transform_identity, incoming, edge]
    have actual := (raw (exterior position) time).trans
      (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) rayValue)
    exact actual.trans (by apply Pair.ext <;> dsimp only [Pair.scale] <;> ring1)
  have reference := triangle.reference_scan_sum referenceFrame referencePositive
    (fun position => Lifted.positiveTurn Gram.euclidean_positive.2 (triangle.directionAt position))
    (fun _ => rfl) (fun index => (whole index).comparisons.get 3) side exterior
    (fun index => unit index 3) (fun _ => 1) (fun _ => 1)
    (fun _ => by decide) (fun _ => by decide) sideValue exteriorValue
  exact boundary.trans reference

/-- The same six terminal comparisons form their actual closed sample path and retain crossing one and raw index four.

Whole endpoint values are derived from the original point, ray and coframe
readbacks. The retained samples then telescope without changing their
initial direction or axis convention; the local full-lift calibration
supplies the crossing count and the original factor-four raw law.
-/
theorem coframe_readings :
    PathBoundary.PathEndpoints
      (fun index : Fin 6 => ((whole index).comparisons.get 1).traversal.initial.direction)
      (fun index : Fin 6 => ((whole index).comparisons.get 1).traversal.terminal.direction)
      JacobianTriangle.word
      ((whole 0).comparisons.get 1).traversal.initial.direction
      ((whole 0).comparisons.get 1).traversal.initial.direction ∧
    (JacobianTriangle.word.map
      (fun index => ((whole index).comparisons.get 1).traversal.crossings)).foldl Int.add 0 = 1 ∧
    (JacobianTriangle.word.map (fun index => ((whole index).edges 1).doubledWinding)).foldl Int.add 0 = 4 := by
  have interval (index : Fin 6) :
      ((whole index).comparisons.get 1).interval.lower = 0 ∧
        ((whole index).comparisons.get 1).interval.upper = 1 :=
    ⟨((whole index).comparisons.get 1).start_eq.trans ((whole index).unit 1).1,
      ((whole index).comparisons.get 1).stop_eq.trans ((whole index).unit 1).2⟩
  have endpoints (index : Fin 6) :
      Path.value ((whole (JacobianTriangle.successor index)).edges 1) (1 : Rational) 0 =
        Path.value ((whole index).edges 1) (1 : Rational) 1 := by
    have first := (whole (JacobianTriangle.successor index)).value 1 0
    have last := (whole index).value 1 1
    have parameters := Grid.WholeSides.unit_parameters
    rewrite [Affine.line_zero, parameters.2.2.1] at first
    rewrite [Affine.line_one, parameters.2.2.2.1] at last
    have actual := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
      (face.coframe_reflected base points pointOriginal matrix composed rays coordinates original
        matrixReading rayReading index 1)
    exact first.trans (actual.trans last.symm)
  have directions (index : Fin 6) :
      ((whole (JacobianTriangle.successor index)).comparisons.get 1).traversal.initial.direction =
        ((whole index).comparisons.get 1).traversal.terminal.direction := by
    apply Path.Sample.direction_eq_of_positive_scale ((whole index).comparisons.get 1).traversal.terminal
      ((whole (JacobianTriangle.successor index)).comparisons.get 1).traversal.initial 1 (by decide)
    rewrite [(interval (JacobianTriangle.successor index)).1, (interval index).2, Pair.scale_one]
    exact endpoints index
  have adjacent (index : Fin 5) :
      ((whole index.castSucc).comparisons.get 1).traversal.terminal.direction =
        ((whole index.succ).comparisons.get 1).traversal.initial.direction := by
    have next : JacobianTriangle.successor index.castSucc = index.succ :=
      (by decide : ∀ index : Fin 5, JacobianTriangle.successor index.castSucc = index.succ) index
    exact (directions index.castSucc).symm.trans
      (congrArg (fun entry => ((whole entry).comparisons.get 1).traversal.initial.direction) next)
  have path := PathBoundary.pathEndpoints_ofFn
    (fun index : Fin 6 => ((whole index).comparisons.get 1).traversal.initial.direction)
    (fun index : Fin 6 => ((whole index).comparisons.get 1).traversal.terminal.direction)
    (fun index : Fin 6 => index) adjacent
  have close : ((whole (Fin.last 5)).comparisons.get 1).traversal.terminal.direction =
      ((whole 0).comparisons.get 1).traversal.initial.direction := (directions 5).symm
  have closedPath := path.castFinish close
  have turn := face.coframe_turn base points pointOriginal matrix composed rays coordinates original
    matrixReading rayReading horizontalBounds verticalBounds floors prepared proper canonical boundaries whole
    wholeOriginal triangle referenceFrame referencePositive referenceIdentity
  have telescoped := Comparison.sum_initial_compose_turn
    (fun index : Fin 6 => (whole index).comparisons.get 1)
    (by decide : (0 : Rational) < 1) JacobianTriangle.word closedPath
  have turns := Lifted.compose_left_cancel _ _ _ telescoped
  have crossings : (JacobianTriangle.word.map
      (fun index => ((whole index).comparisons.get 1).traversal.crossings)).foldl Int.add 0 = 1 :=
    congrArg Lifted.winding (turns.symm.trans turn)
  refine ⟨closedPath, crossings, ?_⟩
  have raw := Comparison.closed_sum_raw
    (fun index : Fin 6 => (whole index).comparisons.get 1) JacobianTriangle.word closedPath
  exact raw.trans (congrArg (fun count : Int => 4 * count) crossings)

end CoframeCalibration

open Purelib.Data.Gaussian

/-- Every original coframe raw side reads its actual constant ray or affine corner chord.

The six whole restriction and scan banks remain the supplied original
owners. At the zero interpolation coordinate the actual coframe action
is the identity, while the tangent field retains its occurrence and
parameter. Changing the reading parameter only reuses those coordinates;
it asserts no multiplicative map between quadratic algebras.
-/
theorem coframe_raw_value {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
    {faceIndex : Fin faceCount} {data : FaceData} (face : Face owner faceIndex data)
    (matrices : Fin 6 → Matrix2 (Sparse Rational 2)) (rays : Fin 6 → Point (Sparse Rational 2))
    (coordinates : Fin 6 → VectorData (Sparse Rational 2) 2)
    (original : ∀ index, Grid.Matrix.Realization (matrices index) (rays index) (coordinates index))
    (rayReading : ∀ index (parameters : Canonical),
      let position := (JacobianTriangle.order index).2
      let left := face.triangle.edgeVectorAt position
      let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
      (⟨(rays index).x.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational)),
        (rays index).y.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))⟩ : Point Rational) =
        if (JacobianTriangle.order index).1 then
          ⟨(1 - parameters.im) * left.x + parameters.im * right.x,
            (1 - parameters.im) * left.y + parameters.im * right.y⟩ else left)
    (whole : ∀ index, Grid.WholeSides (coordinates index 0) (coordinates index 1) Box.unit)
    (index : Fin 6) (parameter time : Rational) :
    Path.value ((whole index).edges 3) parameter time =
      let position := (JacobianTriangle.order index).2
      let left := face.triangle.edgeVectorAt position
      let right := face.triangle.edgeVectorAt (Corner.nextPosition position)
      let vector : Point Rational := if (JacobianTriangle.order index).1 then
        ⟨(1 - time) * left.x + time * right.x, (1 - time) * left.y + time * right.y⟩ else left
      (⟨vector.x, vector.y⟩ : Pair Rational parameter) := by
  have location : Affine.line (Grid.WholeSides.start Box.unit 3)
      (Grid.WholeSides.finish Box.unit 3 - Grid.WholeSides.start Box.unit 3) time =
        (⟨0, time⟩ : Canonical) := by
    apply Basic.ext
    · change (0 : Rational) + (time * (0 - 0) - 0 * (1 - 0)) = 0
      ring1
    · change (0 : Rational) + (time * (1 - 0) + 0 * (0 - 0)) = time
      ring1
  have raw := (whole index).value 3 time
  rewrite [location] at raw
  have coordinate := (Grid.Matrix.reference_image (original index) (⟨0, time⟩ : Canonical) rfl).trans
    (rayReading index (⟨0, time⟩ : Canonical))
  have actual := raw.trans (congrArg (fun vector : Point Rational =>
    (⟨vector.x, vector.y⟩ : Pair Rational 1)) coordinate)
  exact Pair.ext (congrArg (fun vector : Pair Rational 1 => vector.re) actual)
    (congrArg (fun vector : Pair Rational 1 => vector.im) actual)

end Purelib.Geometry.Surfaces.Triangulation.Face

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Face

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector (transform opposite displacement)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Algebra.Quadratic (Pair)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {faceIndex : Fin faceCount} {data : FaceData} (face : Face owner faceIndex data)
  (position : Fin 3) (base : Canonical)
  (points : RationalMap)
  (pointsOriginal :
    let vertex : Canonical := ⟨(data.points position).x, (data.points position).y⟩
    points = RationalMap.Contraction.map base vertex vertex)
  (coframe composed : Matrix2 (Sparse Rational 2)) (rays : Point (Sparse Rational 2))
  (coordinates : VectorData (Sparse Rational 2) 2)
  (original : Grid.Matrix.Realization composed rays coordinates)
  (matrixReading : ∀ parameters : Canonical,
    Matrix2.map (fun table => table.eval (environment (⟨parameters.re, parameters.im⟩ : Point Rational))) composed =
      Matrix2.map (fun table => table.eval
        (environment (points.eval (⟨parameters.re, parameters.im⟩ : Point Rational)))) coframe)
  (rayReading : ∀ time : Rational,
    (⟨rays.x.eval (environment (⟨1, time⟩ : Point Rational)),
      rays.y.eval (environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) =
      let first := face.triangle.edgeVectorAt (Corner.previousPosition position)
      let last := face.triangle.edgeVectorAt position
      ⟨(1 - time) * first.x + time * last.x, (1 - time) * first.y + time * last.y⟩)
  (whole : Grid.WholeSides (coordinates 0) (coordinates 1) Box.unit)
  {form : Gram Rational} {parameter : Rational}
  {change : Pair.ParameterMap Rational form.determinant parameter} {axis : Point Rational}
  (frame : Gram.Frame form change axis) (factor : Rational)
  (matrixOriginal : Matrix2.map (fun table => table.eval (environment (data.points position))) coframe =
    Matrix2.scalarScale factor frame.map.matrix)

include pointsOriginal original matrixReading rayReading matrixOriginal in
/-- The same terminal coframe edge reads its actual scaled vertex-frame chord.

The original contraction, composed coefficient and ray tables supply the
whole restriction. Its fixed terminal point is the actual original vertex,
so the retained coframe matrix is read there. The frame's Gram form may
differ at every vertex; the original face form and all scans remain unchanged.
-/
theorem coframe_corner_value (time : Rational) :
    Path.value (whole.edges 1) parameter time =
      let first := transform frame.map.matrix (face.triangle.edgeVectorAt (Corner.previousPosition position))
      let last := transform frame.map.matrix (face.triangle.edgeVectorAt position)
      Pair.scale factor ⟨first.x + time * (last.x - first.x), first.y + time * (last.y - first.y)⟩ := by
  have parameterPoint : Affine.line (Grid.WholeSides.start Box.unit 1)
      (Grid.WholeSides.finish Box.unit 1 - Grid.WholeSides.start Box.unit 1) time = ⟨1, time⟩ := by
    have bounds := Grid.WholeSides.unit_parameters
    rewrite [bounds.2.2.1, bounds.2.2.2.1]
    apply Canonical.ext
    · change 1 + (time * (1 - 1) - 0 * (1 - 0)) = 1
      ring1
    · change 0 + (time * (1 - 0) + 0 * (1 - 1)) = time
      ring1
  have vertexPoint : points.eval (⟨1, time⟩ : Point Rational) = data.points position := by
    rewrite [pointsOriginal]
    have actual := RationalMap.Contraction.eval base
      (⟨(data.points position).x, (data.points position).y⟩ : Canonical)
      (⟨(data.points position).x, (data.points position).y⟩ : Canonical) (⟨1, time⟩ : Canonical)
    rewrite [RationalMap.Contraction.point_same, Affine.line_one] at actual
    exact actual
  have field := original (⟨1, time⟩ : Canonical)
  change Grid.image (coordinates 0) (coordinates 1) ⟨1, time⟩ = transform
    (Matrix2.identityInterpolation
      (Matrix2.map (fun table => table.eval (environment (⟨1, time⟩ : Point Rational))) composed) 1)
    (⟨rays.x.eval (environment (⟨1, time⟩ : Point Rational)),
      rays.y.eval (environment (⟨1, time⟩ : Point Rational))⟩ : Point Rational) at field
  rewrite [Matrix2.identityInterpolation_one, matrixReading (⟨1, time⟩ : Canonical),
    vertexPoint, matrixOriginal, rayReading] at field
  have actual := whole.value 1 time
  rewrite [parameterPoint] at actual
  have scalar (matrix : Matrix2 Rational) (first last : Point Rational) :
      (⟨(transform (Matrix2.scalarScale factor matrix)
        ⟨(1 - time) * first.x + time * last.x, (1 - time) * first.y + time * last.y⟩).x,
        (transform (Matrix2.scalarScale factor matrix)
        ⟨(1 - time) * first.x + time * last.x, (1 - time) * first.y + time * last.y⟩).y⟩ : Pair Rational 1) =
        let initial := transform matrix first
        let terminal := transform matrix last
        Pair.scale factor ⟨initial.x + time * (terminal.x - initial.x),
          initial.y + time * (terminal.y - initial.y)⟩ := by
    apply Pair.ext <;> dsimp only [transform, Matrix2.scalarScale, Pair.scale] <;> ring1
  have reading := actual.trans ((congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Pair Rational 1)) field).trans (scalar _ _ _))
  exact Pair.ext (congrArg (fun value : Pair Rational 1 => value.re) reading)
    (congrArg (fun value : Pair Rational 1 => value.im) reading)

include face pointsOriginal original matrixReading rayReading matrixOriginal in
/-- The original terminal corner scan complements its actual pointwise metric corner through the retained frame.

The supplied comparison, whole restriction and positive clearing are the
original owners. Both endpoint vectors are derived from the same cyclic
face points. No common face metric, triangle angle sum, side contribution
or total turn is supplied or discarded.
-/
theorem coframe_corner_turn (positive : form.Positive) (parameterPositive : 0 < parameter)
    (changePositive : 0 < change.factor) (factorPositive : 0 < factor)
    (corner : data.VertexCorner form position) (compared : Comparison (whole.edges 1) parameter) :
    compared.traversal.turn = Lifted.compose (Lifted.halfTurn parameterPositive)
      (Lifted.transport change changePositive parameterPositive (corner.lifted positive)).inverse := by
  have left : corner.left = face.triangle.edgeVectorAt position :=
    corner.left_eq.trans (face.edgeVector_readback position).symm
  have before : face.triangle.edgeVectorAt (Corner.previousPosition position) =
      displacement (data.points (Corner.previousPosition position)) (data.points position) := by
    have actual := face.edgeVector_readback (Corner.previousPosition position)
    rewrite [Corner.next_previous_position] at actual
    exact actual
  have right : opposite corner.right = face.triangle.edgeVectorAt (Corner.previousPosition position) :=
    (congrArg opposite (corner.right_eq.trans (Point.Vector.displacement_reverse _ _))).trans
      ((Point.Vector.opposite_opposite _).trans before.symm)
  apply Metric.Corner.exterior_scan_turn positive parameterPositive changePositive frame corner factor
    factorPositive compared (whole.unit 1).1 (whole.unit 1).2
  intro time
  rewrite [left, right]
  exact coframe_corner_value face position base points pointsOriginal coframe composed rays coordinates original
    matrixReading rayReading whole frame factor matrixOriginal time

end Purelib.Geometry.Surfaces.Triangulation.Face

end

end
