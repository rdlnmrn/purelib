module

public import Purelib.Geometry.Triangles.Metric.Lifted
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Topology.Polygon.Stokes
public import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained rational metric faces of original triangulations

The input keeps its original Gram form and three ordered local coordinates.
A checked face is indexed by its original topology owner, face position and
input. It retains the actual corner dissection and materialized direction and
edge-quadrance caches. Invalidity identifies the original metric minor or
oriented area; no global planar embedding is required.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation

open Purelib.Geometry
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

set_option genInjectivity false in
/-- One supplied intrinsic rational face chart keeps its original Gram form and ordered local coordinate bank. -/
structure FaceData where
  /-- The original supplied symmetric metric, including its original determinant cache. -/
  form : Gram Rational
  /-- The three actual local coordinates in the original cyclic face order. -/
  points : VectorData (Point Rational) 3

constructive_injectivity FaceData

namespace FaceData

/-- The actual original first-corner coordinate determinant of this supplied face input. -/
@[expose] def area (data : FaceData) : Rational :=
  positionDeterminant (displacement (data.points 0) (data.points 1))
    (displacement (data.points 0) (data.points 2))

/-- The exact three-corner dissection type at the original supplied metric and local coordinate bank. -/
@[expose] def Triangle (data : FaceData) : Type :=
  Triangles.Metric.Dissection data.form (data.points 0) (data.points 1) (data.points 2)

end FaceData

variable {vertexCount faceCount : Nat}

set_option genInjectivity false in
/-- A positive metric realization retains its actual original face, input and materialized corner caches. -/
structure Face (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin faceCount) (data : FaceData) where
  /-- The original supplied Gram form has positive leading minors. -/
  positive : data.form.Positive
  /-- The original supplied local coordinates have positive oriented area. -/
  oriented : 0 < data.area
  /-- The actual three original corner caches and their derived geometric partition. -/
  triangle : data.Triangle
  /-- The normalized original corner directions, materialized once in cyclic order. -/
  directions : VectorData (Direction data.form.determinant) 3
  /-- Each retained direction is the direction of that same actual original corner cache. -/
  direction_eq : ∀ position, directions position = triangle.directionAt position
  /-- The quadrances of the original cached outgoing edges, materialized once. -/
  quadrances : VectorData Rational 3
  /-- Every retained edge quadrance is evaluated from the same original metric and cached outgoing vector. -/
  quadrance_eq : ∀ position, quadrances position = data.form.quadrance (triangle.edgeVectorAt position)

constructive_injectivity Face

namespace Face

variable {owner : Stokes.Triangulation vertexCount faceCount} {index : Fin faceCount} {data : FaceData}

/-- The original cached outgoing vector reads the same input coordinates at consecutive cyclic positions. -/
theorem edgeVector_readback (face : Face owner index data) (position : Fin 3) :
    face.triangle.edgeVectorAt position =
      displacement (data.points position) (data.points (Corner.nextPosition position)) := by
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with first | second | third
  · cases first
    exact face.triangle.first.left_eq
  · cases second
    exact face.triangle.second.left_eq
  · cases third
    exact face.triangle.third.left_eq

/-- The original cached outgoing quadrance reads the same input coordinates at consecutive cyclic positions. -/
theorem quadrance_readback (face : Face owner index data) (position : Fin 3) :
    face.quadrances position = data.form.quadrance
      (displacement (data.points position) (data.points (Corner.nextPosition position))) := by
  rewrite [face.quadrance_eq]
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with first | second | third
  · cases first
    exact congrArg data.form.quadrance face.triangle.first.left_eq
  · cases second
    exact congrArg data.form.quadrance face.triangle.second.left_eq
  · cases third
    exact congrArg data.form.quadrance face.triangle.third.left_eq

/-- The actual incoming ray at the next original corner is opposite the same retained outgoing edge. -/
theorem next_rightVector (face : Face owner index data) (position : Fin 3) :
    face.triangle.rightVectorAt (Corner.nextPosition position) = Point.Vector.opposite
      (face.triangle.edgeVectorAt position) := by
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2) position
  rcases positions with first | second | third
  · cases first
    change face.triangle.second.right = Point.Vector.opposite face.triangle.first.left
    rewrite [face.triangle.second.right_eq, face.triangle.first.left_eq]
    exact Point.Vector.displacement_reverse _ _
  · cases second
    change face.triangle.third.right = Point.Vector.opposite face.triangle.second.left
    rewrite [face.triangle.third.right_eq, face.triangle.second.left_eq]
    exact Point.Vector.displacement_reverse _ _
  · cases third
    change face.triangle.first.right = Point.Vector.opposite face.triangle.third.left
    rewrite [face.triangle.first.right_eq, face.triangle.third.left_eq]
    exact Point.Vector.displacement_reverse _ _

/-- The actual retained incoming corner ray reads its same two original cyclic face points. -/
theorem rightVector_readback (face : Face owner index data) (position : Fin 3) :
    face.triangle.rightVectorAt position =
      displacement (data.points position) (data.points (Corner.previousPosition position)) := by
  have original := face.next_rightVector (Corner.previousPosition position)
  rewrite [Corner.next_previous_position, face.edgeVector_readback,
    Corner.next_previous_position] at original
  exact original.trans (Point.Vector.displacement_reverse _ _).symm

/-- Adopt the supplied exact original corner dissection and materialize its direction and quadrance caches. -/
@[expose] def ofTriangle (positive : data.form.Positive) (oriented : 0 < data.area)
    (triangle : data.Triangle) : Face owner index data :=
  let directions := vectorOfFn triangle.directionAt
  let quadrances := vectorOfFn (fun position => data.form.quadrance (triangle.edgeVectorAt position))
  { positive, oriented, triangle, directions
    direction_eq := vectorOfFn_apply triangle.directionAt
    quadrances
    quadrance_eq := vectorOfFn_apply (fun position => data.form.quadrance (triangle.edgeVectorAt position)) }

/-- Build the original corner dissection once and consume it for the retained direction and quadrance caches. -/
@[expose] def ofData (positive : data.form.Positive) (oriented : 0 < data.area) : Face owner index data :=
  let triangle : data.Triangle := Triangles.Metric.Dissection.ofVertices data.form positive
    (data.points 0) (data.points 1) (data.points 2) oriented
  ofTriangle positive oriented triangle

/-- Dissection adoption retains the exact supplied cache in the resulting original face realization. -/
theorem ofTriangle_triangle (positive : data.form.Positive) (oriented : 0 < data.area) (triangle : data.Triangle) :
    (ofTriangle (owner := owner) (index := index) positive oriented triangle).triangle = triangle := rfl

/-- Read the same retained original topological face position of the metric realization. -/
@[expose] def source (_face : Face owner index data) : Fin faceCount := index

/-- Read the normalized turn directly from the retained cyclic direction cache. -/
@[expose] def cornerTurn (face : Face owner index data) (position : Fin 3) : Lifted data.form.determinant :=
  Lifted.positiveTurn face.positive.2 (face.directions position)

/-- The retained direction cache gives the actual first original positive lifted corner. -/
theorem cornerTurn_first (face : Face owner index data) :
    face.cornerTurn 0 = face.triangle.first.lifted face.positive := by
  unfold cornerTurn
  exact congrArg (Lifted.positiveTurn face.positive.2)
    ((face.direction_eq 0).trans (face.triangle.directionAt_first))

/-- The retained direction cache gives the actual second original positive lifted corner. -/
theorem cornerTurn_second (face : Face owner index data) :
    face.cornerTurn 1 = face.triangle.second.lifted face.positive := by
  unfold cornerTurn
  exact congrArg (Lifted.positiveTurn face.positive.2)
    ((face.direction_eq 1).trans (face.triangle.directionAt_second))

/-- The retained direction cache gives the actual third original positive lifted corner. -/
theorem cornerTurn_third (face : Face owner index data) :
    face.cornerTurn 2 = face.triangle.third.lifted face.positive := by
  unfold cornerTurn
  exact congrArg (Lifted.positiveTurn face.positive.2)
    ((face.direction_eq 2).trans (face.triangle.directionAt_third))

/-- The three retained actual original corner directions compose to a lifted half turn. -/
theorem cornerTurns_halfTurn (face : Face owner index data) :
    Lifted.compose (Lifted.compose (face.cornerTurn 0) (face.cornerTurn 1)) (face.cornerTurn 2) =
      Lifted.halfTurn face.positive.2 := by
  rewrite [face.cornerTurn_first, face.cornerTurn_second, face.cornerTurn_third]
  exact face.triangle.liftedSum_eq_halfTurn face.positive

set_option genInjectivity false in
/-- Face preparation retains actual metric and orientation success or the specific original violated condition. -/
inductive Preparation (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin faceCount)
    (data : FaceData) where
  /-- The same original input has its positive metric face and actual retained corner caches. -/
  | face (value : Face owner index data)
  /-- The same original Gram form retains its own rejected principal-minor diagnostic. -/
  | metric (result : Gram.Preparation data.form) (violation : result.Rejected)
  /-- The original supplied local coordinate bank fails its positive-oriented-area condition. -/
  | orientation (area : Rational) (area_eq : area = data.area) (violation : area ≤ 0)

constructive_injectivity Preparation

namespace Preparation

/-- The retained original face-preparation result contains the successfully prepared original face. -/
@[expose] def Accepted : Preparation owner index data → Prop
  | .face _ => True
  | _ => False

/-- Decide the success constructor of the same retained original face outcome. -/
instance acceptedDecidable (result : Preparation owner index data) : Decidable result.Accepted := by
  cases result
  · exact .isTrue True.intro
  · exact .isFalse (fun impossible => impossible)
  · exact .isFalse (fun impossible => impossible)

/-- Read the actual cached prepared face from its retained successful original outcome. -/
@[expose] def value (result : Preparation owner index data) (accepted : result.Accepted) : Face owner index data :=
  match result with
  | .face prepared => prepared
  | .metric _ _ => False.elim accepted
  | .orientation _ _ _ => False.elim accepted

/-- Extracting an outcome equal to a successful original face returns that same stored face. -/
theorem value_of_face (result : Preparation owner index data) (accepted : result.Accepted)
    (prepared : Face owner index data) (same : result = .face prepared) : result.value accepted = prepared := by
  cases same
  rfl

end Preparation

/-- Check the actual original metric minors and oriented coordinate area before building the retained face caches. -/
@[expose] def prepare (owner : Stokes.Triangulation vertexCount faceCount) (index : Fin faceCount) (data : FaceData) :
    Preparation owner index data :=
  match data.form.prepare with
  | .positive positive =>
      let area := data.area
      if oriented : 0 < area then .face (ofData positive oriented)
      else .orientation area rfl (Arithmetic.le_of_not_gt_direct oriented)
  | result@(.nonpositiveFirst _) => .metric result (by subst result; exact True.intro)
  | result@(.nonpositiveDeterminant _ _) => .metric result (by subst result; exact True.intro)

/-- Admitted original metric and orientation conditions determine the same actual successful face procedure result. -/
theorem prepare_of_conditions (positive : data.form.Positive) (oriented : 0 < data.area) :
    prepare owner index data = .face (ofData positive oriented) := by
  unfold prepare
  rewrite [data.form.prepare_of_positive positive]
  dsimp only
  rewrite [dite_eq_left oriented]
  rfl

end Face

end Purelib.Geometry.Surfaces.Triangulation

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Triangles
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- A pointwise metric corner retains the same original face vertex and its two cyclic neighbours. -/
abbrev VertexCorner (data : FaceData) (form : Gram Rational) (position : Fin 3) :=
  Metric.Corner form (data.points position) (data.points (Corner.nextPosition position))
    (data.points (Corner.previousPosition position))

end Purelib.Geometry.Surfaces.Triangulation.FaceData

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Surface.Triangulation (Corner)

/-- The original three side curves retain their supplied domains and actual numbered face endpoints.

The curve getter, start and stop parameters, and domain predicates remain
indices of this proof-only view. Each outgoing side starts at its original
face vertex and stops at the next cyclic vertex. Parameter orientation,
signed tangent speed, whole-path zero exclusion and metric data remain
separate original evidence.
-/
abbrev SideEndpoints (data : FaceData) (curves : Fin 3 → RationalCurve)
    (starts stops : Fin 3 → Rational) (domains : Fin 3 → Rational → Prop) : Prop :=
  ∀ side, domains side (starts side) ∧ domains side (stops side) ∧
    (∀ time, domains side time → (curves side).denominatorAt time ≠ 0) ∧
    (curves side).point (starts side) = ⟨(data.points side).x, (data.points side).y⟩ ∧
    (curves side).point (stops side) =
      ⟨(data.points (Corner.nextPosition side)).x, (data.points (Corner.nextPosition side)).y⟩

namespace SideEndpoints

variable {data : FaceData} {curves : Fin 3 → RationalCurve} {starts stops : Fin 3 → Rational}
  {domains : Fin 3 → Rational → Prop}

/-- Adopt the supplied original domain and endpoint readbacks without constructing any side or derivative cache. -/
theorem ofReadbacks
    (defined : ∀ side time, domains side time → (curves side).denominatorAt time ≠ 0)
    (startDomain : ∀ side, domains side (starts side)) (stopDomain : ∀ side, domains side (stops side))
    (first : ∀ side, (curves side).point (starts side) = ⟨(data.points side).x, (data.points side).y⟩)
    (last : ∀ side, (curves side).point (stops side) =
      ⟨(data.points (Corner.nextPosition side)).x, (data.points (Corner.nextPosition side)).y⟩) :
    data.SideEndpoints curves starts stops domains :=
  fun side => ⟨startDomain side, stopDomain side, defined side, first side, last side⟩

/-- The complete proof factory retains the same original per-side domain and endpoint witnesses. -/
theorem ofReadbacks_factory
    (defined : ∀ side time, domains side time → (curves side).denominatorAt time ≠ 0)
    (startDomain : ∀ side, domains side (starts side)) (stopDomain : ∀ side, domains side (stops side))
    (first : ∀ side, (curves side).point (starts side) = ⟨(data.points side).x, (data.points side).y⟩)
    (last : ∀ side, (curves side).point (stops side) =
      ⟨(data.points (Corner.nextPosition side)).x, (data.points (Corner.nextPosition side)).y⟩) :
    ofReadbacks defined startDomain stopDomain first last =
      fun side => ⟨startDomain side, stopDomain side, defined side, first side, last side⟩ := by rfl

/-- The outgoing original side starts in its actual domain at the same numbered native face vertex. -/
theorem outgoing (value : data.SideEndpoints curves starts stops domains) (position : Fin 3) :
    domains position (starts position) ∧ (curves position).denominatorAt (starts position) ≠ 0 ∧
      (curves position).point (starts position) = ⟨(data.points position).x, (data.points position).y⟩ :=
  ⟨(value position).1, (value position).2.2.1 _ (value position).1, (value position).2.2.2.1⟩

/-- The original preceding side terminates in its own domain at the same actual native corner.

Only the original cyclic position law is used to identify the two bases.
The incoming side, stop parameter and denominator certificate remain its
own retained operands; no curve or endpoint is replaced.
-/
theorem incoming (value : data.SideEndpoints curves starts stops domains) (position : Fin 3) :
    domains (Corner.previousPosition position) (stops (Corner.previousPosition position)) ∧
      (curves (Corner.previousPosition position)).denominatorAt (stops (Corner.previousPosition position)) ≠ 0 ∧
      (curves (Corner.previousPosition position)).point (stops (Corner.previousPosition position)) =
        ⟨(data.points position).x, (data.points position).y⟩ := by
  have last := (value (Corner.previousPosition position)).2.2.2.2
  rewrite [Corner.next_previous_position] at last
  exact ⟨(value (Corner.previousPosition position)).2.1,
    (value (Corner.previousPosition position)).2.2.1 _ (value (Corner.previousPosition position)).2.1, last⟩

end SideEndpoints

end Purelib.Geometry.Surfaces.Triangulation.FaceData

end

public section

namespace Purelib.Geometry.Surfaces.Triangulation.FaceData

open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u

/-- Every original native face vertex has the physical image of its same global mesh vertex.

The original face inputs, physical position functions and global vertex
positions remain indices of this proof-only view. No metric, inverse,
curve, chart, tangent, domain or coverage cache is copied or constructed.
Physical vertex injectivity and chart compatibility are separate evidence.
-/
abbrev VertexImages {Ambient : Type u} {vertexCount faceCount : Nat}
    (owner : Stokes.Triangulation vertexCount faceCount) (inputs : VectorData FaceData faceCount)
    (position : Fin faceCount → Point Rational → Ambient) (vertices : Fin vertexCount → Ambient) : Prop :=
  ∀ corner : Corner owner,
    position corner.face ((inputs corner.face).points corner.position) = vertices corner.vertex

namespace VertexImages

variable {Ambient : Type u} {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {inputs : VectorData FaceData faceCount} {position : Fin faceCount → Point Rational → Ambient}
  {vertices : Fin vertexCount → Ambient}

/-- An original incident corner has the physical image of that same retained global vertex. -/
theorem at_vertex (value : VertexImages owner inputs position vertices) (corner : Corner owner)
    (vertex : Fin vertexCount) (same : corner.vertex = vertex) :
    position corner.face ((inputs corner.face).points corner.position) = vertices vertex :=
  (value corner).trans (congrArg vertices same)

/-- Actual outgoing and preceding incoming sides meet at the same original physical mesh vertex.

Both side objects retain their own start or stop parameter and original
domain certificate. Only their supplied native endpoint readbacks and
original physical vertex images are used. These are physical side points;
no neighbouring chord, glyph endpoint, tangent or metric is substituted.
-/
theorem endpoint_images (value : VertexImages owner inputs position vertices)
    (curves : Fin faceCount → Fin 3 → RationalCurve) (starts stops : Fin faceCount → Fin 3 → Rational)
    (domains : Fin faceCount → Fin 3 → Rational → Prop)
    (endpoints : ∀ face, (inputs face).SideEndpoints (curves face) (starts face) (stops face) (domains face))
    (corner : Corner owner) :
    position corner.face
        (⟨((curves corner.face corner.position).point (starts corner.face corner.position)).re,
          ((curves corner.face corner.position).point (starts corner.face corner.position)).im⟩ : Point Rational) =
        vertices corner.vertex ∧
      position corner.face
        (⟨((curves corner.face (Corner.previousPosition corner.position)).point
            (stops corner.face (Corner.previousPosition corner.position))).re,
          ((curves corner.face (Corner.previousPosition corner.position)).point
            (stops corner.face (Corner.previousPosition corner.position))).im⟩ : Point Rational) =
        vertices corner.vertex := by
  have outgoing := (endpoints corner.face).outgoing corner.position
  have incoming := (endpoints corner.face).incoming corner.position
  have point (native : Point Rational) :
      (⟨(⟨native.x, native.y⟩ : Purelib.Data.Gaussian.Basic.Canonical).re,
        (⟨native.x, native.y⟩ : Purelib.Data.Gaussian.Basic.Canonical).im⟩ : Point Rational) = native := by
    cases native
    rfl
  constructor
  · apply (congrArg (fun scalar => position corner.face (⟨scalar.re, scalar.im⟩ : Point Rational))
      outgoing.2.2).trans
    exact (congrArg (position corner.face) (point _)).trans (value corner)
  · apply (congrArg (fun scalar => position corner.face (⟨scalar.re, scalar.im⟩ : Point Rational))
      incoming.2.2).trans
    exact (congrArg (position corner.face) (point _)).trans (value corner)

end VertexImages

end Purelib.Geometry.Surfaces.Triangulation.FaceData

end
