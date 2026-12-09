module
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Uniform

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Projection.Curvature
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Triangle.Orientation
-- Read the exact stored original corner projection and its single-vertex readback.
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Graph.Projection.Coverage
import Purelib.Algebra.FiniteSum.Fin

/-! # Original directed source strips and signed readings across both chart orientations -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles.ClippedTriangle (toCanonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Topology.Surface.Triangulation.Corner (nextPosition)
open Graph.Patch (triangleArea)
open Graph.Patch.Boundary (Subedge)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {ambient : Box} {normal : Fin 3}
  {chart : Graph.Patch equation ambient normal} {ranges : DerivativeRanges equation ambient}

namespace FaceCorners

variable {face : Fin prepared.flat.faceCount} {depth : Nat}

set_option genInjectivity false in
/-- A positively parametrized face with the signed original vertex order and original chart containment. -/
public structure Oriented (corners : FaceCorners prepared face depth)
    (chart : Graph.Patch equation ambient normal) where
  /-- The original ordered vertices are the exact retained corner samples in this chart. -/
  orientation : Triangle.Orientation (corners.parameter chart)
  /-- All vertices of this same normalized parameter triangle belong to the original chart. -/
  inside : ∀ slot, chart.Contains (orientation.triangle.vertex slot)

set_option genInjectivity false in
/-- Check orientation and graph containment without changing any physical face occurrence. -/
public inductive OrientationOutcome (corners : FaceCorners prepared face depth)
    (chart : Graph.Patch equation ambient normal) where
  /-- The displayed original corner is outside this chart's ambient box. -/
  | outside (slot : Fin 3) (failed : ¬ ambient.Contains (corners.get slot).point)
  /-- The actual original ordered projection has zero signed area. -/
  | zero (flat : Triangle.directedArea (corners.parameter chart) = 0)
  /-- Preserve the original sign and every directed side of the nondegenerate face. -/
  | oriented (saved : Oriented corners chart)

/-- Orient the actual original sampled face after checking all three original chart memberships. -/
public def inspectOrientation (corners : FaceCorners prepared face depth)
    (chart : Graph.Patch equation ambient normal) : corners.OrientationOutcome chart :=
  match corners.inspectChart ambient with
  | .invalid slot failed => .outside slot failed
  | .valid inside =>
    match Triangle.Orientation.inspect (corners.parameter chart) with
    | .zero flat => .zero flat
    | .oriented oriented => .oriented ⟨oriented, fun slot =>
        (oriented.vertex_eq slot).symm ▸ chart.project_inside
          (inside (Triangle.orientationSlot oriented.reversed slot))⟩

namespace OrientationOutcome

variable {corners : FaceCorners prepared face depth}

/-- Read whether the exact original chart projection supplied a nondegenerate face. -/
@[expose] public def Ready : corners.OrientationOutcome chart → Prop
  | .oriented _ => True
  | .outside .. | .zero _ => False

/-- Decide readiness from the retained original outcome. -/
public instance (saved : corners.OrientationOutcome chart) : Decidable saved.Ready := by
  cases saved
  · exact isFalse id
  · exact isFalse id
  · exact isTrue True.intro

/-- Read the exact normalized face from the successfully checked original occurrence. -/
public def orientedFace (saved : corners.OrientationOutcome chart) (ready : saved.Ready) :
    corners.Oriented chart :=
  match saved, ready with
  | .oriented ok, _ => ok
  | .outside .., bad | .zero _, bad => bad.elim

end OrientationOutcome

namespace Oriented

variable {corners : FaceCorners prepared face depth}

/-- Prepare the original directed strip, even when its normalized geometric edge has opposite orientation. -/
public def edgeBound (saved : corners.Oriented chart) (slot : Fin 3) (depth : Nat)
    (ranges : DerivativeRanges equation ambient) (residual : Rational) (nonnegative : 0 ≤ residual) :
    (edge : Subedge chart saved.orientation.triangle (saved.orientation.side slot)) × edge.Bound ranges residual :=
  let oriented := saved.orientation
  let edge := Subedge.prepare chart oriented.triangle (oriented.side slot) saved.inside oriented.clocks
    oriented.clocks_inside.1 oriented.clocks_inside.2 depth depth
  ⟨edge, edge.prepareBound ranges residual nonnegative⟩

/-- The directed strip uses the original rational clock along the exact original ordered source edge. -/
public theorem edgeBound_parameter (saved : corners.Oriented chart) (slot : Fin 3) (depth : Nat)
    (ranges : DerivativeRanges equation ambient) (residual : Rational) (nonnegative : 0 ≤ residual) (time : Rational) :
    saved.orientation.triangle.edge (saved.orientation.side slot)
        ((saved.edgeBound slot depth ranges residual nonnegative).1.originalClock time) =
      affineCombination (1 - time) (corners.parameter chart slot) time
        (corners.parameter chart (nextPosition slot)) := by
  unfold edgeBound Subedge.originalClock
  rw [Subedge.prepare_clocks]
  exact saved.orientation.edge_eq slot time

/-- The positively parametrized triangle as an ordinary plane triangle with its own vertex order. -/
public def coordinateFace (saved : corners.Oriented chart) : CoordinateTriangle :=
  ⟨toCanonical saved.orientation.triangle.first, toCanonical saved.orientation.triangle.second,
    toCanonical saved.orientation.triangle.third⟩

/-- Multiplying normalized parameter area by the retained sign recovers the original projected signed area. -/
public theorem area_eq (saved : corners.Oriented chart) :
    saved.orientation.factor * triangleArea saved.coordinateFace = triangleArea (corners.project chart) := by
  unfold coordinateFace FaceCorners.project
  rw [chart.projectedTriangle_eq]
  exact saved.orientation.signedArea_eq

end Oriented
end FaceCorners

namespace CornersBank

variable {count depth : Nat} {faces : Fin count → Fin prepared.flat.faceCount}

/-- Keep exact orientation outcomes for all original face occurrences, in their original displayed order. -/
public abbrev OrientationBank (bank : CornersBank prepared faces depth) (chart : Graph.Patch equation ambient normal) :=
  DependentVector (fun row => (bank.get row).OrientationOutcome chart)

/-- Check the exact ordered original bank in this chart without dropping any rejected face. -/
public def inspectOrientations (bank : CornersBank prepared faces depth)
    (chart : Graph.Patch equation ambient normal) : bank.OrientationBank chart :=
  DependentVector.ofFn (fun row => (bank.get row).inspectOrientation chart)

/-- Report the exact first original unsuccessful row while preserving every per-face outcome. -/
public def OrientationBank.verify {bank : CornersBank prepared faces depth}
    (saved : bank.OrientationBank chart) : Check (fun row => (saved.get row).Ready) :=
  Check.check fun row => (saved.get row).Ready

/-- Bound the selected original directed side occurrences with the same shared derivative cache.

Each indexed entry retains its two original clock endpoints even when
the positive parameter triangle reverses this side.
-/
public def OrientationBank.prepareStrips {bank : CornersBank prepared faces depth}
    (saved : bank.OrientationBank chart) (ready : ∀ row, (saved.get row).Ready)
    {size : Nat} (occurrences : Fin size → Fin count × Fin 3) (edgeDepth : Nat)
    (ranges : DerivativeRanges equation ambient) (residual : Rational) (nonnegative : 0 ≤ residual) :
    DependentVector (fun index =>
      let occurrence := occurrences index
      let orient := ((saved.get occurrence.1).orientedFace (ready occurrence.1)).orientation
      (edge : Subedge chart orient.triangle (orient.side occurrence.2)) × edge.Bound ranges residual) :=
  DependentVector.ofFn fun index =>
    let occurrence := occurrences index
    ((saved.get occurrence.1).orientedFace (ready occurrence.1)).edgeBound occurrence.2 edgeDepth
      ranges residual nonnegative

/-- Read the signed curvature of the actual normalized face bank using the retained original order signs. -/
public def normalizedSignedReading {bank : CornersBank prepared faces depth}
    (saved : bank.OrientationBank chart) (ready : ∀ row, (saved.get row).Ready)
    (jet : PolynomialJet ranges) (grid : QuarterPeriod.Quadrature) : Rational :=
  sumFin fun row =>
    let checked := (saved.get row).orientedFace (ready row)
    checked.orientation.factor * triangleArea checked.coordinateFace *
      chart.orientedFullTurnAt jet grid (((bank.get row).get 0).point)

/-- The normalized occurrence bank reads exactly the same signed sum at the same retained original tags. -/
public theorem normalizedSignedReading_eq {bank : CornersBank prepared faces depth}
    (saved : bank.OrientationBank chart) (ready : ∀ row, (saved.get row).Ready)
    (jet : PolynomialJet ranges) (grid : QuarterPeriod.Quadrature) :
    normalizedSignedReading saved ready jet grid = bank.signedReading chart jet grid := by
  unfold normalizedSignedReading signedReading
  apply sumFin_congr
  intro row
  dsimp only
  rw [((saved.get row).orientedFace (ready row)).area_eq]

end CornersBank
end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
