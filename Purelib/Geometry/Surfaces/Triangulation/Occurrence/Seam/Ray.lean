module

public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Winding
import Purelib.Geometry.Plane.Metric.Direction
import Purelib.Geometry.Triangles.Metric.Direction
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Rat.Fraction.Field

/-! # Rays along original occurrence seam paths

The ray reading uses the original face metric, outgoing edge and common
parameter map. The retained crossing matrices act on these same readings.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}

/-- Read two nonzero vectors in their original face metric and common parameter. -/
@[expose] def direction (bank : FaceBank owner inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (occurrence : Corner owner) (left right : Point Rational)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) : Direction parameter :=
  Direction.transport (maps.get occurrence.face)
    ((inputs occurrence.face).form.direction (bank.get occurrence.face).positive left right leftNonzero rightNonzero)

/-- Read a nonzero vector from the same original corner's outgoing edge. -/
@[expose] def ray (bank : FaceBank owner inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (occurrence : Corner owner) (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) : Direction parameter :=
  direction bank maps occurrence ((bank.get occurrence.face).triangle.edgeVectorAt occurrence.position) vector
    ((bank.get occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position) nonzero

/-- Equal corners and vectors give the same ray with their respective nonzero evidence. -/
theorem ray_congr (bank : FaceBank owner inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    {first last : Corner owner} (corner_eq : first = last) {left right : Point Rational} (vector_eq : left = right)
    (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    ray bank maps first left leftNonzero = ray bank maps last right rightNonzero := by
  cases corner_eq
  cases vector_eq
  rfl

/-- Equal vectors give the same reading with their respective nonzero evidence. -/
theorem direction_congr (bank : FaceBank owner inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (occurrence : Corner owner) {first second otherFirst otherSecond : Point Rational}
    (first_eq : first = otherFirst) (second_eq : second = otherSecond)
    (firstNonzero : first ≠ ⟨0, 0⟩) (secondNonzero : second ≠ ⟨0, 0⟩)
    (otherFirstNonzero : otherFirst ≠ ⟨0, 0⟩) (otherSecondNonzero : otherSecond ≠ ⟨0, 0⟩) :
    direction bank maps occurrence first second firstNonzero secondNonzero =
      direction bank maps occurrence otherFirst otherSecond otherFirstNonzero otherSecondNonzero := by
  cases first_eq
  cases second_eq
  rfl

/-- The cached original corner is the direction between its two original edge rays. -/
theorem corner_direction (bank : FaceBank owner inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (factorPositive : ∀ index, 0 < (maps.get index).factor) (occurrence : Corner owner) :
    (corner bank positive maps factorPositive occurrence).direction = direction bank maps occurrence
      ((bank.get occurrence.face).triangle.edgeVectorAt occurrence.position)
      ((bank.get occurrence.face).triangle.rightVectorAt occurrence.position)
      ((bank.get occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position)
      ((bank.get occurrence.face).triangle.rightVectorAt_nonzero occurrence.position) :=
  congrArg (Direction.transport (maps.get occurrence.face))
    (((bank.get occurrence.face).direction_eq occurrence.position).trans
      ((bank.get occurrence.face).triangle.directionAt_eq (bank.get occurrence.face).positive occurrence.position))

/-- Directions of three nonzero original vectors compose in the retained common parameter. -/
theorem direction_compose (bank : FaceBank owner inputs) (positive : 0 < parameter)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (occurrence : Corner owner) (first middle last : Point Rational)
    (firstNonzero : first ≠ ⟨0, 0⟩) (middleNonzero : middle ≠ ⟨0, 0⟩) (lastNonzero : last ≠ ⟨0, 0⟩) :
    Direction.multiply positive (direction bank maps occurrence first middle firstNonzero middleNonzero)
      (direction bank maps occurrence middle last middleNonzero lastNonzero) =
      direction bank maps occurrence first last firstNonzero lastNonzero :=
  (Direction.transport_multiply (maps.get occurrence.face)
    (bank.get occurrence.face).positive.2 positive _ _).symm.trans
    (congrArg (Direction.transport (maps.get occurrence.face))
      ((inputs occurrence.face).form.direction_compose (bank.get occurrence.face).positive
        first middle last firstNonzero middleNonzero lastNonzero))

/-- The original outgoing edge reads as the unit ray. -/
theorem ray_self (bank : FaceBank owner inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (occurrence : Corner owner) :
    ray bank maps occurrence ((bank.get occurrence.face).triangle.edgeVectorAt occurrence.position)
      ((bank.get occurrence.face).triangle.edgeVectorAt_nonzero occurrence.position) = Direction.one := by
  change Direction.transport (maps.get occurrence.face)
    ((inputs occurrence.face).form.direction (bank.get occurrence.face).positive
      ((bank.get occurrence.face).triangle.edgeVectorAt occurrence.position)
      ((bank.get occurrence.face).triangle.edgeVectorAt occurrence.position) _ _) = Direction.one
  exact (congrArg (Direction.transport (maps.get occurrence.face))
    ((inputs occurrence.face).form.direction_self (bank.get occurrence.face).positive _ _)).trans
      (Direction.transport_one _)

/-- The actual isometry and original face maps preserve a common direction reading. -/
theorem direction_isometry (bank : FaceBank owner inputs)
    (maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (first last : Corner owner) (map : Matrix2.Invertible Rational)
    (isometry : Gram.Isometry (inputs first.face).form (inputs last.face).form map)
    (parameterMap_eq : isometry.parameterMap = (maps.get first.face).compose (maps.get last.face).inverse)
    (left right : Point Rational) (leftNonzero : left ≠ ⟨0, 0⟩) (rightNonzero : right ≠ ⟨0, 0⟩) :
    direction bank maps last (transform map.matrix left) (transform map.matrix right)
      (Point.Vector.transform_nonzero map left leftNonzero) (Point.Vector.transform_nonzero map right rightNonzero) =
      direction bank maps first left right leftNonzero rightNonzero := by
  have transported := congrArg (Direction.transport (maps.get last.face))
    (isometry.direction (bank.get first.face).positive (bank.get last.face).positive
      left right leftNonzero rightNonzero)
  have returnMap : ((maps.get first.face).compose (maps.get last.face).inverse).compose (maps.get last.face) =
      maps.get first.face := by
    apply Pair.ParameterMap.ext
    change (maps.get last.face).factor * ((maps.get last.face).factor⁻¹ * (maps.get first.face).factor) =
      (maps.get first.face).factor
    rewrite [← Fraction.mul_assoc, Fraction.Field.mul_inv_cancel _ (maps.get last.face).nonzero]
    exact Fraction.one_mul _
  rewrite [parameterMap_eq, ← Direction.transport_compose, returnMap] at transported
  exact transported

namespace SeamBank

variable {matching : Matching incidence inputs}
  {maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter}
  {factorPositive : ∀ face, 0 < (maps face).factor}

/-- Each cached oriented map sends the original source edge to the opposite target edge. -/
theorem edge_readback (bank : SeamBank matching maps factorPositive) (cell : Fin owner.internalEdges.length)
    (reversed : Bool) :
    transform (bank.map cell reversed).matrix
      ((matching.bank.get (incidence.corner (.interior cell reversed)).face).triangle.edgeVectorAt
        (incidence.corner (.interior cell reversed)).position) =
      opposite ((matching.bank.get (incidence.corner (.interior cell (!reversed))).face).triangle.edgeVectorAt
        (incidence.corner (.interior cell (!reversed))).position) := by
  cases reversed with
  | false => exact (bank.transitions.get cell).axis_eq
  | true =>
      have recovered := congrArg (transform (bank.inverses.get cell).matrix) (bank.transitions.get cell).axis_eq
      rewrite [bank.inverses_eq, Point.Vector.transform_inverse_after, Point.Vector.transform_opposite] at recovered
      have reversed := congrArg opposite recovered
      rewrite [Point.Vector.opposite_opposite] at reversed
      change transform (bank.inverses.get cell).matrix _ = _
      rewrite [bank.inverses_eq]
      exact reversed.symm

/-- An oriented original crossing adds the actual target corner to the transported ray. -/
theorem ray_step (positive : 0 < parameter)
    (faceMaps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter))
    (facePositive : ∀ index, 0 < (faceMaps.get index).factor)
    (bank : SeamBank matching (fun face => faceMaps.get face) facePositive)
    (cell : Fin owner.internalEdges.length) (reversed : Bool)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ray matching.bank faceMaps (incidence.corner (.interior cell (!reversed))).next
        (transform (bank.map cell reversed).matrix vector)
        (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero) =
      Direction.multiply positive
        (corner matching.bank positive faceMaps facePositive
          (incidence.corner (.interior cell (!reversed))).next).direction
        (ray matching.bank faceMaps (incidence.corner (.interior cell reversed)) vector nonzero) := by
  let source := incidence.corner (.interior cell reversed)
  let target := incidence.corner (.interior cell (!reversed))
  let next := target.next
  let sourceFace := matching.bank.get source.face
  let targetFace := matching.bank.get target.face
  have incoming : transform (bank.map cell reversed).matrix
      (sourceFace.triangle.edgeVectorAt source.position) = targetFace.triangle.rightVectorAt next.position :=
    (bank.edge_readback cell reversed).trans (targetFace.next_rightVector target.position).symm
  have transported := direction_isometry matching.bank faceMaps source next (bank.map cell reversed)
    (bank.isometry cell reversed) (bank.parameterMap_eq cell reversed)
    (sourceFace.triangle.edgeVectorAt source.position) vector
    (sourceFace.triangle.edgeVectorAt_nonzero source.position) nonzero
  have nextReading := direction_compose matching.bank positive faceMaps next
    (targetFace.triangle.edgeVectorAt next.position) (targetFace.triangle.rightVectorAt next.position)
    (transform (bank.map cell reversed).matrix vector)
    (targetFace.triangle.edgeVectorAt_nonzero next.position) (targetFace.triangle.rightVectorAt_nonzero next.position)
    (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero)
  have moved : direction matching.bank faceMaps next (targetFace.triangle.rightVectorAt next.position)
      (transform (bank.map cell reversed).matrix vector) (targetFace.triangle.rightVectorAt_nonzero next.position)
      (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero) =
        ray matching.bank faceMaps source vector nonzero := by
    exact (direction_congr matching.bank faceMaps next incoming rfl
      (Point.Vector.transform_nonzero (bank.map cell reversed) _
        (sourceFace.triangle.edgeVectorAt_nonzero source.position))
      (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero)
      (targetFace.triangle.rightVectorAt_nonzero next.position)
      (Point.Vector.transform_nonzero (bank.map cell reversed) vector nonzero)).symm.trans transported
  exact nextReading.symm.trans (congrArg₂ (Direction.multiply positive)
    (corner_direction matching.bank positive faceMaps facePositive next).symm moved)

end SeamBank

namespace SeamPath

variable {matching : Matching incidence inputs}
  {positive : 0 < parameter}
  {maps : DependentVector (fun index => Pair.ParameterMap Rational (inputs index).form.determinant parameter)}
  {factorPositive : ∀ index, 0 < (maps.get index).factor}

/-- A checked original crossing adds its actual target corner to the ray. -/
theorem ray_crossing (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    {first next : Corner owner} (crossing : Incidence.Crossing incidence first next)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ray matching.bank maps next (transform (bank.map crossing.cell crossing.reversed).matrix vector)
      (Point.Vector.transform_nonzero (bank.map crossing.cell crossing.reversed) vector nonzero) =
      Direction.multiply positive (corner matching.bank positive maps factorPositive next).direction
        (ray matching.bank maps first vector nonzero) := by
  have reading := ray_congr matching.bank maps crossing.target_eq.symm rfl
    (Point.Vector.transform_nonzero (bank.map crossing.cell crossing.reversed) vector nonzero)
    (Point.Vector.transform_nonzero (bank.map crossing.cell crossing.reversed) vector nonzero)
  have sourceReading := ray_congr matching.bank maps crossing.source_eq rfl nonzero nonzero
  have targetAngle := congrArg
    (fun occurrence => (corner matching.bank positive maps factorPositive occurrence).direction) crossing.target_eq
  exact reading.trans ((bank.ray_step positive maps factorPositive crossing.cell crossing.reversed vector nonzero).trans
    (congrArg₂ (Direction.multiply positive) targetAngle sourceReading))

/-- The actual original path matrix acts by the ordered target-corner sum, including the empty path. -/
theorem ray_matrix (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    {first last : Corner owner} (path : Incidence.Path incidence first last)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ray matching.bank maps last (transform (matrix bank path).matrix vector)
      (Point.Vector.transform_nonzero (matrix bank path) vector nonzero) =
      Direction.multiply positive
        (Lifted.sum positive (corner matching.bank positive maps factorPositive) path.targets).direction
        (ray matching.bank maps first vector nonzero) := by
  induction path generalizing vector with
  | nil occurrence =>
      change ray matching.bank maps occurrence (transform (Matrix2.identity : Matrix2 Rational) vector) _ =
        Direction.multiply positive Direction.one (ray matching.bank maps occurrence vector nonzero)
      exact (ray_congr matching.bank maps rfl (Point.Vector.transform_identity vector) _ nonzero).trans
        (Direction.one_multiply positive _).symm
  | @cons source next target crossing tail retained =>
      let step := bank.map crossing.cell crossing.reversed
      let rest := matrix bank tail
      have reading := retained (transform step.matrix vector) (Point.Vector.transform_nonzero step vector nonzero)
      have stepReading := ray_crossing (positive := positive) bank crossing vector nonzero
      change ray matching.bank maps _ (transform (Matrix2.mul rest.matrix step.matrix) vector) _ = _
      have moved := Point.Vector.transform_mul rest.matrix step.matrix vector
      have initial := ray_congr matching.bank maps (first := target) (last := target) rfl moved
        (Point.Vector.transform_nonzero (Matrix2.Invertible.mul rest step) vector nonzero)
        (Point.Vector.transform_nonzero rest (transform step.matrix vector)
          (Point.Vector.transform_nonzero step vector nonzero))
      have composed := reading.trans (congrArg
        (Direction.multiply positive (Lifted.sum positive (corner matching.bank positive maps factorPositive)
          tail.targets).direction) stepReading)
      exact initial.trans (composed.trans ((Direction.multiply_assoc positive _ _ _).symm.trans
        (congrArg (fun value => Direction.multiply positive value (ray matching.bank maps source vector nonzero))
          (Direction.multiply_comm positive _ _))))

namespace Transport

/-- Any retained transport for the same original path acts by its target-corner sum. -/
theorem ray_path (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    {first last : Corner owner} (path : Incidence.Path incidence first last) (retained : Transport bank path)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    ray matching.bank maps last (transform retained.map.matrix vector)
      (Point.Vector.transform_nonzero retained.map vector nonzero) =
      Direction.multiply positive
        (Lifted.sum positive (corner matching.bank positive maps factorPositive) path.targets).direction
        (ray matching.bank maps first vector nonzero) := by
  have moved := congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) retained.map_eq
  exact (ray_congr matching.bank maps rfl moved _ _).trans (ray_matrix bank path vector nonzero)

/-- The independent corner scan started at the actual source ray ends at the transported ray. -/
theorem cornerPath_endpoint (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    {first last : Corner owner} (path : Incidence.Path incidence first last) (retained : Transport bank path)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩) :
    (cornerPath matching positive maps factorPositive path (ray matching.bank maps first vector nonzero)).terminal =
      ray matching.bank maps last (transform retained.map.matrix vector)
        (Point.Vector.transform_nonzero retained.map vector nonzero) := by
  exact (cornerPath_terminal matching positive maps factorPositive path _).trans
    ((Direction.multiply_comm positive _ _).trans (ray_path bank path retained vector nonzero).symm)

/-- Any independent realization of these original corner turns has the actual transported endpoint. -/
theorem cornerFrom_endpoint (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    {first last : Corner owner} (path : Incidence.Path incidence first last) (retained : Transport bank path)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (corners : Polygon.Turning.Realization positive (corner matching.bank positive maps factorPositive)
      (ray matching.bank maps first vector nonzero) path.targets) :
    corners.terminal = ray matching.bank maps last (transform retained.map.matrix vector)
      (Point.Vector.transform_nonzero retained.map vector nonzero) :=
  corners.terminal_eq.trans ((Direction.multiply_comm positive _ _).trans
    (ray_path bank path retained vector nonzero).symm)

/-- Scanning from the cached inverse image returns to the supplied original target ray. -/
theorem cornerInverse_endpoint (bank : SeamBank matching (fun face => maps.get face) factorPositive)
    {first last : Corner owner} (path : Incidence.Path incidence first last) (retained : Transport bank path)
    (vector : Point Rational) (nonzero : vector ≠ ⟨0, 0⟩)
    (corners : Polygon.Turning.Realization positive (corner matching.bank positive maps factorPositive)
      (ray matching.bank maps first (transform retained.map.inverse.matrix vector)
        (Point.Vector.transform_nonzero retained.map.inverse vector nonzero)) path.targets) :
    corners.terminal = ray matching.bank maps last vector nonzero :=
  (cornerFrom_endpoint bank path retained (transform retained.map.inverse.matrix vector)
    (Point.Vector.transform_nonzero retained.map.inverse vector nonzero) corners).trans
    (ray_congr matching.bank maps (first := last) (last := last) rfl
      (Point.Vector.transform_after_inverse retained.map vector)
      (Point.Vector.transform_nonzero retained.map (transform retained.map.inverse.matrix vector)
        (Point.Vector.transform_nonzero retained.map.inverse vector nonzero)) nonzero)

end Transport
end SeamPath

end Purelib.Geometry.Surfaces.Triangulation.Occurrence
end
