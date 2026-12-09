module

public import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.PatchTrimGreenFilling
public import Purelib.Geometry.Rational.Polygon.Vertical.Exterior
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
public import Purelib.Integration.Energy.AffineTriangle
-- The face estimate reads the original signed triangle area and its three directed chord terms.
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord
import Purelib.Geometry.Surfaces.Implicit.Graph.Connection.Chord.Period
-- The exact edge readback uses the literal indexed exterior and the same cached lift construction.
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Check
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.Rat.Linear
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Original implicit graph curvature and exact directed polygon slope chords -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.PolygonGreen

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_succ)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear (sum_permutation)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Polygon.Vertical (BoundaryStep Region SourceSegment)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Polygon
open FirstAxisConnection
  (slopeTag chordPeriod chordPeriod_reverse triangleBoundaryPeriod signedTriangleArea
    triangleGreenAllowance triangleBoundaryPeriod_add_fullTurn_le)

variable {equation : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
  {first : DerivativeRanges equation ambient} {loops : List (List (Point Rational))}
  {region : Region loops} {patch : Patch equation ambient normal}

set_option genInjectivity false in
/-- Cache the original graph lift and its first-axis slope at a retained polygon vertex. -/
public structure VertexReading (patch : Patch equation ambient normal)
    (first : DerivativeRanges equation ambient) (depth : Nat) (tag : Canonical) where
  /-- The actual lower endpoint of the original graph's finite height bracket. -/
  point : Fin 3 → Rational
  /-- The lift uses the original graph and the retained polygon tag. -/
  point_eq : point = patch.taggedLift depth tag
  /-- The original first-axis slope coordinates of the lifted point. -/
  slope : Point Rational
  /-- The cached slope comes from the original ambient gradient. -/
  slope_eq : slope = slopeTag first normal point

/-- The one shared vertex table has the exact geometry of the polygon region. -/
public abbrev Vertices (patch : Patch equation ambient normal) (first : DerivativeRanges equation ambient)
    (depth : Nat) (region : Region loops) :=
  DependentVector fun index : Fin region.triangles.mesh.vertices.length =>
    VertexReading patch first depth (region.triangles.mesh.coordinate index)

/-- Read each retained input segment at its actual two endpoints after the region's sweep cuts. -/
public def sourceEdges (region : Region loops) : List (Canonical × Canonical) :=
  region.triangles.sourceTransitions.map fun transition => transition.1.endpoints

/-- Read the endpoints of each original source transition before any regrouping. -/
public theorem sourceEdges_eq (region : Region loops) : sourceEdges region =
    region.triangles.sourceTransitions.map (fun transition => transition.1.endpoints) := by
  unfold sourceEdges
  rfl

/-- The polygon's source split occurrences agree with the indexed mesh exterior. -/
private theorem sourceEdges_perm (region : Region loops) :
    List.Perm (sourceEdges region)
      (region.triangles.mesh.triangulation.boundary.map fun edge =>
        (region.triangles.mesh.coordinate edge.start, region.triangles.mesh.coordinate edge.finish)) := by
  let triangles := region.triangles
  let surface := region.surface
  let boundary := triangles.mesh.triangulation.boundary
  let components := surface.boundary.decomposition
  let slots := List.ofFn fun index : Fin boundary.length => index
  have word : List.Perm (components.components.flatMap (fun component => component.nodes)) slots :=
    Permutation.of_nodup_mem_iff components.unique
      (OfFn.Nodup.nodup_ofFn_of_injective fun _ _ same => same) components.covered
  have source : triangles.sourceSteps.map BoundaryStep.incoming = sourceEdges region := by
    unfold sourceEdges
    rw [triangles.sourceSteps_eq, Map.map_map]
    exact Map.map_congr_left (fun _ _ => rfl)
  have target : surface.exteriorSteps.map BoundaryStep.incoming =
      (components.components.flatMap (fun component => component.nodes)).map triangles.boundaryEdge := by
    rw [surface.exteriorSteps_eq, Map.map_map]
    change (surface.exteriorTransitions.map (triangles.boundaryEdge ∘ Prod.fst)) = _
    rw [← Map.map_map triangles.boundaryEdge Prod.fst surface.exteriorTransitions,
      surface.exteriorTransitions_first]
  let project (edge : Stokes.OrientedEdge triangles.mesh.vertices.length) :=
    (triangles.mesh.coordinate edge.start, triangles.mesh.coordinate edge.finish)
  have boundaryRead : slots.map triangles.boundaryEdge = boundary.map project := by
    calc
      _ = List.ofFn (fun index : Fin boundary.length => triangles.boundaryEdge index) := by
        unfold slots
        rw [OfFn.Basic.map_ofFn]
        rfl
      _ = (List.ofFn fun index : Fin boundary.length => boundary.get index).map project := by
        rw [OfFn.Basic.map_ofFn]
        apply OfFn.Basic.ofFn_congr
        intro index
        rfl
      _ = _ := congrArg (List.map project) (OfFn.Basic.ofFn_getElem boundary)
  have matching := Permutation.map BoundaryStep.incoming region.exterior
  rw [source, target] at matching
  have covered := Permutation.map triangles.boundaryEdge word
  rw [boundaryRead] at covered
  exact matching.trans covered

/-- An indexed edge reads both original slope caches in their given order. -/
private def edgeReading {depth : Nat} (vertices : Vertices patch first depth region) (grid : Quadrature)
    (edge : Stokes.OrientedEdge region.triangles.mesh.vertices.length) : Rational :=
  chordPeriod grid (vertices.get edge.start).slope (vertices.get edge.finish).slope

/-- The original index enumeration gives the same sum as its literal list. -/
private theorem sumFin_word : ∀ {count : Nat} (read : Fin count → Rational),
    sumFin read = (List.ofFn read).sum
  | 0, _ => rfl
  | count + 1, read => by
      rw [sumFin_succ, OfFn.Basic.ofFn_succ]
      exact congrArg (fun tail => read 0 + tail) (sumFin_word (fun index : Fin count => read index.succ))

/-- Opposite pairs in the original finite incidence have no slope-chord contribution. -/
private theorem paired_zero {count : Nat} (read : Stokes.OrientedEdge count → Rational)
    (anti : ∀ edge, read edge.reverse = -(read edge)) :
    ∀ pairs : List (Stokes.OrientedEdge count), ((Stokes.pairedEdgeOccurrences pairs).map read).sum = 0
  | [] => rfl
  | head :: tail => by
    change read head + (read head.reverse + ((Stokes.pairedEdgeOccurrences tail).map read).sum) = 0
    rw [anti head, paired_zero read anti tail]
    ring1

/-- The numeric face read uses the first exact indexed vertex as its density tag. -/
private def faceDensity {depth : Nat} (vertices : Vertices patch first depth region)
    (jet : PolynomialJet first) (grid : Quadrature) (index : Fin region.triangles.faces.length) : Rational :=
  jet.fullTurnValue normal grid (vertices.get (region.triangles.mesh.triangulation.faces index).first).point

/-- Index the same signed affine source triangle areas that are used by exact rectangle clipping. -/
private def faceMass (region : Region loops) (index : Fin region.triangles.faces.length) : Rational :=
  let face := region.triangles.faces[index.val]'index.isLt
  coordinateTriangleArea face.first face.second face.third

/-- The graph lift projects to the exact original polygon coordinate. -/
private theorem vertex_project {depth : Nat} (vertices : Vertices patch first depth region)
    (inside : ∀ index, patch.parameterBox.Contains (region.triangles.mesh.coordinate index))
    (index : Fin region.triangles.mesh.vertices.length) :
    patch.project (vertices.get index).point =
      ⟨(region.triangles.mesh.coordinate index).re, (region.triangles.mesh.coordinate index).im⟩ := by
  rw [(vertices.get index).point_eq, patch.taggedLift_eq depth _ (inside index)]
  exact patch.liftAt_project _ _ depth

/-- Each needed finite lift belongs to the ambient original graph chart. -/
private theorem vertex_inside {depth : Nat} (vertices : Vertices patch first depth region)
    (inside : ∀ index, patch.parameterBox.Contains (region.triangles.mesh.coordinate index))
    (index : Fin region.triangles.mesh.vertices.length) :
    ambient.Contains (vertices.get index).point := by
  rw [(vertices.get index).point_eq, patch.taggedLift_eq depth _ (inside index)]
  exact patch.liftAt_inside _ _ depth

/-- The exact local face fee uses the original three shared lift samples. -/
private def faceFee {depth : Nat} (vertices : Vertices patch first depth region)
    (jet : PolynomialJet first) (grid : Quadrature) (index : Fin region.triangles.faces.length) : Rational :=
  let face := region.triangles.mesh.triangulation.faces index
  triangleGreenAllowance patch jet grid (vertices.get face.first).point
    (vertices.get face.second).point (vertices.get face.third).point

/-- The three original finite lifts provide a local signed Gaussian and slope-chord comparison. -/
private theorem face_paid {depth : Nat} (vertices : Vertices patch first depth region)
    (inside : ∀ index, patch.parameterBox.Contains (region.triangles.mesh.coordinate index))
    (jet : PolynomialJet first) (grid : Quadrature) (index : Fin region.triangles.faces.length) :
    Fraction.abs (((region.triangles.mesh.triangulation.faces index).boundary.map (edgeReading vertices grid)).sum +
      faceMass region index * faceDensity vertices jet grid index) ≤ faceFee vertices jet grid index := by
  let mesh := region.triangles.mesh
  let face := mesh.triangulation.faces index
  let a := vertices.get face.first
  let b := vertices.get face.second
  let c := vertices.get face.third
  have pivot := patch.orientation.ne_zero (patch.gradient_pivot_mem first (vertex_inside vertices inside face.first))
  have faceBound := triangleBoundaryPeriod_add_fullTurn_le patch jet grid a.point b.point c.point pivot
  have coordinates := mesh.face_coordinates index
  have areaRead : signedTriangleArea (patch.project a.point) (patch.project b.point) (patch.project c.point) =
      faceMass region index := by
    change signedTriangleArea (patch.project (vertices.get face.first).point)
      (patch.project (vertices.get face.second).point) (patch.project (vertices.get face.third).point) = _
    rw [vertex_project vertices inside, vertex_project vertices inside, vertex_project vertices inside]
    unfold face
    rw [coordinates.1, coordinates.2.1, coordinates.2.2]
    unfold faceMass signedTriangleArea coordinateTriangleArea Point.Vector.displacement
    unfold positionDeterminant
    simp only [-eq_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  dsimp only at faceBound
  rw [areaRead, ← a.slope_eq, ← b.slope_eq, ← c.slope_eq] at faceBound
  change Fraction.abs (chordPeriod grid a.slope b.slope + (chordPeriod grid b.slope c.slope +
    (chordPeriod grid c.slope a.slope + 0)) + _) ≤ _
  exact (show Fraction.abs (chordPeriod grid a.slope b.slope + (chordPeriod grid b.slope c.slope +
      (chordPeriod grid c.slope a.slope + 0)) + faceMass region index * faceDensity vertices jet grid index) =
      Fraction.abs (triangleBoundaryPeriod grid a.slope b.slope c.slope +
        faceMass region index * jet.fullTurnValue normal grid a.point) by
    apply congrArg Fraction.abs
    unfold triangleBoundaryPeriod faceDensity
    ring1).trans_le faceBound

/-- The signed local chord readings sum to their actual indexed exterior word. -/
private theorem faceBoundary_eq {depth : Nat} (vertices : Vertices patch first depth region) (grid : Quadrature) :
    sumFin (fun index => ((region.triangles.mesh.triangulation.faces index).boundary.map
      (edgeReading vertices grid)).sum) =
      (region.triangles.mesh.triangulation.boundary.map (edgeReading vertices grid)).sum := by
  let mesh := region.triangles.mesh.triangulation
  let read := edgeReading vertices grid
  have fold (faces : List (Stokes.OrientedTriangle region.triangles.mesh.vertices.length)) :
      ((faces.flatMap Stokes.OrientedTriangle.boundary).map read).sum =
        (faces.map fun face => (face.boundary.map read).sum).sum := by
    induction faces with
    | nil => rfl
    | cons face tail ih =>
      rw [Flatten.flatMap_cons, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, ih]
      rfl
  have anti (edge : Stokes.OrientedEdge region.triangles.mesh.vertices.length) : read edge.reverse = -(read edge) :=
    chordPeriod_reverse grid _ _
  change sumFin (fun index => ((mesh.faces index).boundary.map read).sum) = (mesh.boundary.map read).sum
  rw [sumFin_word]
  change (List.ofFn ((fun face => (face.boundary.map read).sum) ∘ mesh.faces)).sum = _
  rw [← OfFn.Basic.map_ofFn, ← fold]
  change ((Stokes.triangleEdgeOccurrences mesh.faces).map read).sum = _
  rw [sum_permutation read mesh.incidence.toPerm, Map.map_append,
    Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, paired_zero read anti]
  ring1

set_option genInjectivity false in
/-- Inclusion, readback and Green error laws for `Reading`. -/
public structure ReadingLaws (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : Quadrature) (depth : Nat) (region : Region loops)
    (vertices : Vertices patch first depth region)
    (densities : Purelib.Data.Vector Rational region.triangles.faces.length)
    (nominalArea boundary fee : Rational) : Prop where
  /-- Every selected original finite lift is based on its genuine chart coordinate. -/
  inside : ∀ index, patch.parameterBox.Contains (region.triangles.mesh.coordinate index)
  /-- Each retained density uses the corresponding exact original lift. -/
  densities_eq (index : Fin region.triangles.faces.length) :
    densities index = jet.fullTurnValue normal grid
      (vertices.get (region.triangles.mesh.triangulation.faces index).first).point
  /-- Each weight is the original signed projected affine triangle area. -/
  nominalArea_eq : nominalArea = sumFin (fun index =>
    let face := region.triangles.faces.get index
    coordinateTriangleArea face.first face.second face.third * densities index)
  /-- The same boundary is the split original source word on the common graph patch. -/
  boundary_eq : boundary = ((sourceEdges region).map (liftedChord patch first grid depth)).sum
  /-- The fee is computed on the original shared tags of each face. -/
  fee_eq : fee = sumFin (fun index =>
    let face := region.triangles.mesh.triangulation.faces index
    triangleGreenAllowance patch jet grid (vertices.get face.first).point
      (vertices.get face.second).point (vertices.get face.third).point)
  /-- The original polygon area and directed chord boundary have the certified finite error. -/
  bound : Fraction.abs (nominalArea + boundary) ≤ fee

set_option genInjectivity false in
/-- Retain the exact projected polygon region, its actual original lifts and its signed Green reading. -/
public structure Reading (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : Quadrature) (depth : Nat) (region : Region loops) where
  /-- One shared cache of original lift/slopes for the region vertices. -/
  vertices : Vertices patch first depth region
  /-- The original normalized curvature read at each actual first face corner. -/
  densities : Purelib.Data.Vector Rational region.triangles.faces.length
  /-- The original weighted face anchors supply the polygon area reading. -/
  nominalArea : Rational
  /-- The cached signed endpoint reading on the exact polygon exterior. -/
  boundary : Rational
  /-- A jointly checked finite original Green fee. -/
  fee : Rational
  /-- Inclusion, readback and Green error laws for the retained caches. -/
  laws : ReadingLaws patch jet grid depth region vertices densities nominalArea boundary fee

namespace Reading

variable {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}

/-- Every selected original finite lift is based on its genuine chart coordinate. -/
public theorem inside (saved : Reading patch jet grid depth region) :
    ∀ index, patch.parameterBox.Contains (region.triangles.mesh.coordinate index) :=
  saved.laws.inside

/-- Each retained density uses the corresponding exact original lift. -/
public theorem densities_eq (saved : Reading patch jet grid depth region)
    (index : Fin region.triangles.faces.length) :
    saved.densities index = jet.fullTurnValue normal grid
      (saved.vertices.get (region.triangles.mesh.triangulation.faces index).first).point :=
  saved.laws.densities_eq index

/-- Each weight is the original signed projected affine triangle area. -/
public theorem nominalArea_eq (saved : Reading patch jet grid depth region) :
    saved.nominalArea = sumFin (fun index =>
      let face := region.triangles.faces.get index
      coordinateTriangleArea face.first face.second face.third * saved.densities index) :=
  saved.laws.nominalArea_eq

/-- The same boundary is the split original source word on the common graph patch. -/
public theorem boundary_eq (saved : Reading patch jet grid depth region) :
    saved.boundary = ((sourceEdges region).map (liftedChord patch first grid depth)).sum :=
  saved.laws.boundary_eq

/-- The fee is computed on the original shared tags of each face. -/
public theorem fee_eq (saved : Reading patch jet grid depth region) :
    saved.fee = sumFin (fun index =>
      let face := region.triangles.mesh.triangulation.faces index
      triangleGreenAllowance patch jet grid (saved.vertices.get face.first).point
        (saved.vertices.get face.second).point (saved.vertices.get face.third).point) :=
  saved.laws.fee_eq

/-- The original polygon area and directed chord boundary have the certified finite error. -/
public theorem bound (saved : Reading patch jet grid depth region) :
    Fraction.abs (saved.nominalArea + saved.boundary) ≤ saved.fee :=
  saved.laws.bound

end Reading

/-- A retained face's density uses the original finite lift of its first indexed corner. -/
public def Reading.density {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
    (saved : Reading patch jet grid depth region) (index : Fin region.triangles.faces.length) : Rational :=
  saved.densities index

/-- The first indexed corner of a face is its original retained graph tag. -/
public def Reading.anchor {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
    (saved : Reading patch jet grid depth region) (index : Fin region.triangles.faces.length) : Fin 3 → Rational :=
  (saved.vertices.get (region.triangles.mesh.triangulation.faces index).first).point

/-- The saved face anchor stays in the original ambient graph box. -/
public theorem Reading.anchor_inside {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
    (saved : Reading patch jet grid depth region) (index : Fin region.triangles.faces.length) :
    ambient.Contains (saved.anchor index) :=
  vertex_inside saved.vertices saved.inside (region.triangles.mesh.triangulation.faces index).first

/-- The cached face density is the original finite jet at its first shared lift. -/
public theorem Reading.density_eq {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
    (saved : Reading patch jet grid depth region) (index : Fin region.triangles.faces.length) :
    saved.density index = jet.fullTurnValue normal grid (saved.anchor index) :=
  saved.densities_eq index

/-- The cached area uses the independent original signed affine face weights. -/
public theorem Reading.nominalArea_faces {jet : PolynomialJet first} {grid : Quadrature} {depth : Nat}
    (saved : Reading patch jet grid depth region) :
    saved.nominalArea = sumFin (fun index =>
      let face := region.triangles.faces.get index
      coordinateTriangleArea face.first face.second face.third * saved.density index) :=
  saved.nominalArea_eq

set_option genInjectivity false in
/-- Preserve the original vertex that fails to be in the shared graph chart. -/
public inductive Inspection (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : Quadrature) (depth : Nat) (region : Region loops) where
  /-- The displayed physical vertex lies outside the original parent chart. -/
  | outside (index : Fin region.triangles.mesh.vertices.length)
      (failed : ¬ patch.parameterBox.Contains (region.triangles.mesh.coordinate index))
  /-- All original region faces have their shared finite Green reading. -/
  | ready (saved : Reading patch jet grid depth region)

/-- Prepare the original shared lifts and its signed polygon estimates without a new boundary choice. -/
public def inspect (patch : Patch equation ambient normal) (jet : PolynomialJet first)
    (grid : Quadrature) (depth : Nat) (region : Region loops) : Inspection patch jet grid depth region := by
  let mesh := region.triangles.mesh
  match Check.check (fun index => patch.parameterBox.Contains (mesh.coordinate index)) with
  | .invalid index failed => exact .outside index failed
  | .valid inside =>
    let vertices : Vertices patch first depth region := DependentVector.ofFn fun index =>
      let point := patch.prepareTaggedLift depth (mesh.coordinate index)
      ⟨point.val, point.property, slopeTag first normal point.val, rfl⟩
    let densities := vectorOfFn (faceDensity vertices jet grid)
    have densityEq (index : Fin region.triangles.faces.length) :
        densities index = faceDensity vertices jet grid index := vectorOfFn_apply _ _
    let area := sumFin (fun index => faceMass region index * densities index)
    let bank := mesh.triangulation
    let boundary := (bank.boundary.map (edgeReading vertices grid)).sum
    let fee := sumFin (faceFee vertices jet grid)
    have readBoundary : boundary = ((sourceEdges region).map (liftedChord patch first grid depth)).sum := by
      have exactRead (edge : Stokes.OrientedEdge mesh.vertices.length) :
          edgeReading vertices grid edge =
            liftedChord patch first grid depth (mesh.coordinate edge.start, mesh.coordinate edge.finish) := by
        unfold edgeReading vertices liftedChord
        rw [DependentVector.ofFn_get, DependentVector.ofFn_get]
      unfold boundary
      calc
        _ = (bank.boundary.map (fun edge =>
            liftedChord patch first grid depth (mesh.coordinate edge.start, mesh.coordinate edge.finish))).sum :=
          congrArg List.sum (Map.map_congr_left fun edge _ => exactRead edge)
        _ = _ := by
          let project (edge : Stokes.OrientedEdge mesh.vertices.length) :=
            (mesh.coordinate edge.start, mesh.coordinate edge.finish)
          let read := liftedChord patch first grid depth
          calc
            _ = ((bank.boundary.map project).map read).sum :=
              congrArg List.sum (Map.map_map read project bank.boundary).symm
            _ = _ := (sum_permutation read (sourceEdges_perm region)).symm
    have paid : Fraction.abs (area + boundary) ≤ fee := by
      let value index := (((bank.faces index).boundary.map (edgeReading vertices grid)).sum) +
        faceMass region index * faceDensity vertices jet grid index
      have faceBound := (abs_sumFin_le value).trans (sumFin_le (face_paid vertices inside jet grid))
      have same : sumFin value = area + boundary := by
        unfold value
        rw [sumFin_add, faceBoundary_eq vertices grid]
        have sameArea : sumFin (fun index => faceMass region index * faceDensity vertices jet grid index) = area :=
          sumFin_congr fun index => congrArg (fun density => faceMass region index * density) (densityEq index).symm
        rw [sameArea]
        unfold boundary
        ring1
      rw [same] at faceBound
      exact faceBound
    exact .ready ⟨vertices, densities, area, boundary, fee,
      ⟨inside, densityEq, rfl, readBoundary, rfl, paid⟩⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.PolygonGreen
