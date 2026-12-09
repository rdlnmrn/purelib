module

import Purelib.Geometry.Plane.Metric.Field.Pullback

public import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Pullback

import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric.Frame
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.RationalFunctions.Multivariate.Composition
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Topology.Chain.PathBoundary
import Purelib.RationalFunctions.Multivariate.Basic

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.Geometry.Plane.Metric.Positive
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.RationalFunctions.Multivariate.Identity
import Purelib.Geometry.Plane.Point.Affine

import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Scale
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Space.Sphere.Stereographic.Transition

import Purelib.RationalFunctions.Multivariate.Bounds

public import Purelib.Examples.Geometry.Sphere.Reference.Curved.Boundary
import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Transport

/-!
# Reference Curved Phi on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

set_option genInjectivity false in
/-- One retained quadrant keeps the same map, expression bank, varying pullback and genuine determinant density.

The coframe matrix consumes this same source field and signed density.
The original map and pullback remain parents; neither the reference input
nor its static form is replaced by this varying coefficient owner.
-/
public structure Row (quarter : Quadrant) where
  /-- The original quadrant chart map. -/
  map : RationalMap
  /-- The retained chart map equals the original sector triangle map. -/
  map_eq : map = Sector.Triangle.toSector quarter
  /-- The retained expression bank of the quadrant chart map. -/
  expressions : RationalMap.Expressions map
  /-- The pullback of the stereographic metric along the retained chart expressions. -/
  pullback : Field.Pullback Stereographic.metric expressions
  /-- The determinant density expression of the pullback. -/
  density : RationalFunction 2
  /-- The retained density equals the chart determinant times the composed stereographic factor. -/
  density_eq : density = RationalFunction.mul expressions.determinant pullback.composed.xx
  /-- The coframe matrix expressions consuming the source field and signed density. -/
  coframe : Matrix (RationalFunction 2)
  /-- The retained coframe equals the determinant-factor frame expressions. -/
  coframe_eq : coframe = DeterminantFactor.frameExpressions pullback.source density

/-- A supplied whole row is adopted before constructing only its missing original coupled caches. -/
private def prepareRow (quarter : Quadrant) (cached : Option (Row quarter)) : Row quarter :=
  match cached with
  | some retained => retained
  | none =>
    let map := Sector.Triangle.toSector quarter
    let expressions := RationalMap.Expressions.ofMap map
    let pullback := Field.Pullback.ofMap Stereographic.metric expressions
    let density := RationalFunction.mul expressions.determinant pullback.composed.xx
    let coframe := DeterminantFactor.frameExpressions pullback.source density
    ⟨map, rfl, expressions, pullback, density, rfl, coframe, rfl⟩

/-- Whole-row adoption retains every original map, partial table, composed coefficient and density operand. -/
private theorem prepareRow_saved (quarter : Quadrant) (retained : Row quarter) :
    prepareRow quarter (some retained) = retained := by rfl

/-- The absent row computes each genuinely missing map/expression/pullback/density/coframe cache once. -/
private theorem prepareRow_original (quarter : Quadrant) : prepareRow quarter none =
    let map := Sector.Triangle.toSector quarter
    let expressions := RationalMap.Expressions.ofMap map
    let pullback := Field.Pullback.ofMap Stereographic.metric expressions
    let density := RationalFunction.mul expressions.determinant pullback.composed.xx
    let coframe := DeterminantFactor.frameExpressions pullback.source density
    (⟨map, rfl, expressions, pullback, density, rfl, coframe, rfl⟩ : Row quarter) := by rfl

/-- The same bounded original quarter index owns each retained coupled row. -/
public abbrev Rows := DependentVector Row

/-- Adopt a whole saved spine before consulting per-quarter caches or constructing the four missing rows. -/
public def prepareRows (cached : Option Rows) (retained : DependentVector (fun quarter => Option (Row quarter))) :
    Rows :=
  match cached with
  | some saved => saved
  | none => .ofFn fun quarter => prepareRow quarter (retained.get quarter)

/-- Whole-spine adoption returns the same four retained coupled rows without another traversal. -/
private theorem prepareRows_saved (retained : DependentVector (fun quarter => Option (Row quarter)))
    (saved : Rows) : prepareRows (some saved) retained = saved := by rfl

/-- The absent spine is exactly the original dependent-vector constructor on its saved row choices. -/
private theorem prepareRows_original (retained : DependentVector (fun quarter => Option (Row quarter))) :
    prepareRows none retained = .ofFn (fun quarter => prepareRow quarter (retained.get quarter)) := by rfl

/-- The missing spine keeps each original quarter's own row-adoption result. -/
private theorem prepareRows_get (retained : DependentVector (fun quarter => Option (Row quarter)))
    (quarter : Quadrant) : (prepareRows none retained).get quarter = prepareRow quarter (retained.get quarter) := by
  dsimp only [prepareRows]
  exact DependentVector.ofFn_get _ quarter

/-- The one original target coframe retains the same sphere metric and determinant-density expressions. -/
public abbrev TargetCoframe : Type :=
  { matrix : Matrix (RationalFunction 2) //
    matrix = DeterminantFactor.frameExpressions Stereographic.metric Stereographic.density }

/-- Adopt the complete target coframe before constructing its genuinely missing expression tuple. -/
public def prepareTarget (cached : Option TargetCoframe) : TargetCoframe :=
  match cached with
  | some retained => retained
  | none => ⟨DeterminantFactor.frameExpressions Stereographic.metric Stereographic.density, rfl⟩

/-- The absent target is exactly the original symbolic canonical coframe factory. -/
private theorem prepareTarget_original : prepareTarget none =
    (⟨DeterminantFactor.frameExpressions Stereographic.metric Stereographic.density, rfl⟩ : TargetCoframe) := by rfl

/-- The supplied whole target coframe is retained without another coefficient constructor. -/
private theorem prepareTarget_saved (retained : TargetCoframe) : prepareTarget (some retained) = retained := by rfl

/-- The complete input is only the existing target/row paired container. -/
public abbrev Caches := TargetCoframe × Rows

/-- Whole-input adoption precedes target, spine and individual-row producers. -/
@[expose] public def complete (cached : Option Caches) (target : Option TargetCoframe) (rows : Option Rows)
    (retained : DependentVector (fun quarter => Option (Row quarter))) : Caches :=
  match cached with
  | some saved => saved
  | none => ⟨prepareTarget target, prepareRows rows retained⟩

/-- The absent complete pair adopts its target and row results through their existing constructors. -/
private theorem complete_original (target : Option TargetCoframe) (rows : Option Rows)
    (retained : DependentVector (fun quarter => Option (Row quarter))) :
    complete none target rows retained = (⟨prepareTarget target, prepareRows rows retained⟩ : Caches) := by rfl

/-- The same complete supplied cache pair is returned before any missing-data construction. -/
private theorem complete_saved (target : Option TargetCoframe) (rows : Option Rows)
    (retained : DependentVector (fun quarter => Option (Row quarter))) (saved : Caches) :
    complete (some saved) target rows retained = saved := by rfl

/-- Each actual saved map's own expression/pullback/density yields the regional positive factor. -/
public theorem density_on (quarter : Quadrant) (row : Row quarter) :
    DeterminantFactor.On row.pullback.source 1 row.density (Sector.Triangle.Contains quarter) := by
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  exact Sector.Triangle.density_on quarter expressions pullback density densityOriginal

/-- The four compact native metrics retained for the original quadrant rows. -/
@[expose] public def compactMetrics : VectorData Field 4 := vectorOfFn Sector.Triangle.compactMetric

/-- Each retained compact metric reads its original quadrant construction. -/
public theorem compactMetrics_get (quarter : Quadrant) :
    compactMetrics.get quarter = Sector.Triangle.compactMetric quarter :=
  vectorOfFn_apply _ quarter

/-- The retained compact metric has its positive density on the native triangle. -/
public theorem compact_density_on (quarter : Quadrant) :
    DeterminantFactor.On (compactMetrics.get quarter) 1
      (Sector.Triangle.compactDensity quarter (compactMetrics.get quarter))
      (Sector.Triangle.Contains quarter) := by
  rewrite [compactMetrics_get]
  exact Sector.Triangle.compactDensity_on quarter

/-- The retained source and compact field have the same three coefficient readings.

The identities use the row's original chart expressions and pullback rather
than constructing another geometric parent.
-/
public theorem compact_identities (quarter : Quadrant) (row : Row quarter) :
    row.pullback.source.xx.Identity (compactMetrics.get quarter).xx ∧
      row.pullback.source.xy.Identity (compactMetrics.get quarter).xy ∧
      row.pullback.source.yy.Identity (compactMetrics.get quarter).yy := by
  rewrite [compactMetrics_get]
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  exact Sector.Triangle.source_compact_identities quarter expressions pullback

/-- The compact field is admitted at every point of the retained native triangle. -/
public theorem compact_admitted (quarter : Quadrant) (row : Row quarter)
    (point : Point Rational) (inside : Sector.Triangle.Contains quarter point) :
    (compactMetrics.get quarter).Admitted point := by
  rewrite [compactMetrics_get]
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  exact Sector.Triangle.compactMetric_admitted_on quarter expressions pullback point inside

/-- Retain the four genuinely missing coupled phi rows and one target coframe outside all entry functions. -/
@[expose] public def caches : Caches := complete none none none (.ofFn fun _ => none)

/-- The whole original missing-cache construction is retained before any entry getter is evaluated. -/
private theorem caches_original : caches = complete none none none (.ofFn fun _ => none) := by rfl

/-- Materialize only a bounded lookup spine of the same saved map values for the original vertex-image API. -/
@[expose] public def maps : VectorData RationalMap 4 := vectorOfFn fun quarter => (caches.2.get quarter).map

/-- Each map lookup retains the same original coupled row's actual map value. -/
public theorem maps_original (quarter : Quadrant) : maps.get quarter = (caches.2.get quarter).map :=
  vectorOfFn_apply _ quarter

/-- The supplied original four map values retain their actual canonical reference-map equations. -/
public theorem maps_reference (quarter : Quadrant) : maps.get quarter = Sector.Triangle.toSector quarter :=
  (maps_original quarter).trans (caches.2.get quarter).map_eq

/-- The actual cached maps preserve the original mesh input coordinates and physical vertex labels. -/
public theorem vertex_images :
    FaceData.VertexImages Octahedron.owner Reference.inputs
      (fun face point => Cells.position face ((maps.get (Cells.quadrant face)).eval point))
      Cells.vertexPosition :=
  reference_vertex_images maps maps_reference

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Exterior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve.Canonical

/-- The same supplied exterior comparison samples its genuine incoming endpoint at its retained initial time. -/
private theorem initial_value {quarter : Quadrant} {position : Fin 3} (actual : View quarter position)
    (comparison : Scan actual) : Path.value (view actual).edge 1 comparison.interval.lower =
      (⟨(incoming quarter position).re, (incoming quarter position).im⟩ : Pair Rational 1) := by
  have time := comparison.start_eq.trans (Line.segment_edge_start _ _ (view actual))
  apply Pair.ext
  · change (view actual).edge.realPart.eval _ = _
    rewrite [time, Line.segment_edge_real]
    ring1
  · change (view actual).edge.imagPart.eval _ = _
    rewrite [time, Line.segment_edge_imaginary]
    ring1

/-- The same supplied exterior comparison samples its genuine outgoing endpoint at its retained terminal time. -/
private theorem terminal_value {quarter : Quadrant} {position : Fin 3} (actual : View quarter position)
    (comparison : Scan actual) : Path.value (view actual).edge 1 comparison.interval.upper =
      (⟨(outgoing quarter position).re, (outgoing quarter position).im⟩ : Pair Rational 1) := by
  have time := comparison.stop_eq.trans (Line.segment_edge_stop _ _ (view actual))
  apply Pair.ext
  · change (view actual).edge.realPart.eval _ = _
    rewrite [time, Line.segment_edge_real]
    ring1
  · change (view actual).edge.imagPart.eval _ = _
    rewrite [time, Line.segment_edge_imaginary]
    ring1

/-- The actual chronological exterior endpoint product retains both original formal tangent speeds. -/
private def endpointProduct (quarter : Quadrant) (position : Fin 3) : Pair Rational 1 :=
  (⟨(incoming quarter position).re, (incoming quarter position).im⟩ : Pair Rational 1).conjugate *
    ⟨(outgoing quarter position).re, (outgoing quarter position).im⟩

/-- Original numerical endpoint readbacks give the genuine exterior product without using a corner charge. -/
private theorem endpointProduct_value (quarter : Quadrant) (position : Fin 3) :
    endpointProduct quarter position = ⟨0, if position.val = 1 then 2 else 1⟩ := by
  have identity : endpointProduct quarter position =
      (⟨-(Corners.Scans.endpointProduct quarter position).re,
        (Corners.Scans.endpointProduct quarter position).im⟩ : Pair Rational 1) := by
    apply Pair.ext
    all_goals
      dsimp only [endpointProduct, incoming, outgoing, Corners.Scans.endpointProduct, Pair.conjugate]
      simp only [-eq_self, -iff_self, Pair.mul_re, Pair.mul_im, Basic.neg_re, Basic.neg_im]
      ring1
  apply identity.trans
  rewrite [Corners.Scans.endpointProduct_value]
  apply Pair.ext <;> ring1

/-- The genuine positive transverse exterior endpoint product is nonzero. -/
private theorem endpointProduct_nonzero (quarter : Quadrant) (position : Fin 3) :
    endpointProduct quarter position ≠ 0 := by
  rewrite [endpointProduct_value]
  exact (by decide : ∀ selected : Fin 3, (⟨0, if selected.val = 1 then 2 else 1⟩ : Pair Rational 1) ≠ 0) position

/-- The same retained exterior endpoint product normalizes to the positive transverse ray. -/
private theorem endpointProduct_direction (quarter : Quadrant) (position : Fin 3) :
    Direction.ofPair (endpointProduct quarter position) (endpointProduct_nonzero quarter position) =
      Direction.imaginary := by
  apply Direction.ext
  change Direction.normalizedPair (endpointProduct quarter position) = _
  rewrite [endpointProduct_value]
  exact (by decide : ∀ selected : Fin 3,
    Direction.normalizedPair (⟨0, if selected.val = 1 then 2 else 1⟩ : Pair Rational 1) =
      (Direction.imaginary : Direction 1).value) position

/-- The original independent exterior samples retain their own relative direction and normalization caches. -/
private theorem relative_direction {quarter : Quadrant} {position : Fin 3} (actual : View quarter position)
    (comparison : Scan actual) : Direction.multiply (by decide : (0 : Rational) < 1)
      comparison.traversal.initial.direction.conjugate comparison.traversal.terminal.direction =
        Direction.imaginary := by
  have product : (Path.value (view actual).edge 1 comparison.interval.lower).conjugate *
      Path.value (view actual).edge 1 comparison.interval.upper = endpointProduct quarter position := by
    rewrite [initial_value, terminal_value]
    rfl
  have nonzero : (Path.value (view actual).edge 1 comparison.interval.lower).conjugate *
      Path.value (view actual).edge 1 comparison.interval.upper ≠ 0 := by
    rewrite [product]
    exact endpointProduct_nonzero quarter position
  have saved := comparison.traversal.initial.relative_direction comparison.traversal.terminal (by decide) nonzero
  exact saved.trans ((Direction.ext (congrArg Direction.normalizedPair product)).trans
    (endpointProduct_direction quarter position))

/-- Every actual independently scanned chronological exterior has its full positive quarter lift, with cuts retained. -/
private theorem turn {quarter : Quadrant} {position : Fin 3} (actual : View quarter position)
    (comparison : Scan actual) : comparison.traversal.turn =
      Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
  have saved := Winding.Comparison.turn_of_affine (view actual).edge
    (incoming quarter position) (outgoing quarter position)
    (Line.segment_edge_real _ _ (view actual)) (Line.segment_edge_imaginary _ _ (view actual))
    (Line.segment_edge_start _ _ (view actual)) (Line.segment_edge_stop _ _ (view actual)) comparison
    (determinant quarter position)
  exact saved.trans (congrArg (Lifted.positiveTurn (by decide : (0 : Rational) < 1))
    (relative_direction actual comparison))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Exterior

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.RationalFunctions.Curve.Canonical

/-- The actual old axis velocity's independent scan has zero full lift from its whole constant coordinates. -/
private theorem turn {quarter : Quadrant} (actual : Preparation quarter) (comparison : Scan actual) :
    comparison.traversal.turn = Lifted.zero (by decide) := by
  apply Winding.Comparison.turn_of_constant (view actual).edge (Sector.base quarter)
  · intro time
    rewrite [Line.segment_edge_real]
    ring1
  · intro time
    rewrite [Line.segment_edge_imaginary]
    ring1

/-- Every retained radial velocity raw table has its same original constant axis value at every time. -/
private theorem value {quarter : Quadrant} (actual : Preparation quarter) (time : Rational) :
    Path.value (view actual).edge 1 time =
      (⟨(Sector.base quarter).re, (Sector.base quarter).im⟩ : Pair Rational 1) := by
  apply Pair.ext
  · change (view actual).edge.realPart.eval time = _
    rewrite [Line.segment_edge_real]
    ring1
  · change (view actual).edge.imagPart.eval time = _
    rewrite [Line.segment_edge_imaginary]
    ring1

end Purelib.Examples.Geometry.Sphere.Ordinary.Radial

namespace Purelib.Examples.Geometry.Sphere.Ordinary.TangentWord

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.Reference.Curved

/-- The original quarter labels retain the complete radial velocity cache family. -/
public abbrev Radials := DependentVector (fun quarter : Quadrant => Radial.Cache quarter)

/-- The original quarter/corner labels retain the complete chronological exterior cache family. -/
public abbrev Exteriors := DependentVector (fun quarter : Quadrant =>
  DependentVector (fun position : Fin 3 => Exterior.Cache quarter position))

/-- The two genuine missing-cache families use only the existing paired container. -/
public abbrev Inputs := Radials × Exteriors

/-- Adopt a supplied whole cache pair before preparing only the genuinely missing radial/exterior views. -/
private def prepareInputs (cached : Option Inputs) : Inputs :=
  match cached with
  | some retained => retained
  | none =>
    let radials : Radials := .ofFn fun quarter => Radial.complete quarter none
    let exteriors : Exteriors := .ofFn fun quarter => .ofFn fun position => Exterior.complete quarter position none
    ⟨radials, exteriors⟩

/-- A supplied full pair retains every original preparation, comparison and actual scan result unchanged. -/
private theorem prepareInputs_saved (retained : Inputs) : prepareInputs (some retained) = retained := by rfl

/-- The missing pair constructs each independently owned radial/exterior cache once through its original factory. -/
private theorem prepareInputs_original : prepareInputs none =
    (⟨(.ofFn fun quarter => Radial.complete quarter none),
      (.ofFn fun quarter => .ofFn fun position => Exterior.complete quarter position none)⟩ : Inputs) := by rfl

/-- Retain the actual four radial and twelve exterior caches outside all chronological entry callbacks. -/
public def inputs : Inputs := prepareInputs none

/-- Read the same whole retained radial cache family without another preparation or scan. -/
public abbrev radials : Radials := inputs.1

/-- Read the same whole retained exterior cache family without another curve, preparation or scan. -/
public abbrev exteriors : Exteriors := inputs.2

/-- Each original edge remains paired with its own complete independent comparison. -/
public abbrev Entry : Type := (edge : PolynomialEdge) × Winding.Comparison edge 1

/-- Read one same original constant radial velocity edge and its retained independent comparison. -/
private def radialEntry (quarter : Quadrant) : Entry :=
  let actual := radials.get quarter
  ⟨(Radial.view actual.1).edge, actual.2⟩

/-- Read one actual incoming-to-outgoing exterior and its same complete independent comparison. -/
private def exteriorEntry (quarter : Quadrant) (position : Fin 3) : Entry :=
  let actual := (exteriors.get quarter).get position
  ⟨(Exterior.view actual.1).edge, actual.2⟩

/-- Adopt the original arc velocity preparation and comparison without another curve or scan factory. -/
private def arcEntry (quarter : Quadrant) : Entry :=
  ⟨(Scans.views quarter).edge, Scans.comparisons.get quarter⟩

/-- The six actual chronological occurrences retain radial, exterior, arc, exterior, radial, exterior order. -/
private def entries (quarter : Quadrant) : DependentVector (fun _ : Fin 6 => Entry) :=
  .cons (radialEntry quarter) (.cons (exteriorEntry quarter 1)
    (.cons (arcEntry quarter) (.cons (exteriorEntry quarter 2)
      (.cons (radialEntry (Radial.returningQuarter quarter)) (.cons (exteriorEntry quarter 0) .nil)))))

/-- Retain the bounded entry spines once, leaving later getters as original-cache lookups. -/
public def words : DependentVector (fun _ : Quadrant => DependentVector (fun _ : Fin 6 => Entry)) :=
  .ofFn entries

/-- The retained exterior views meet the actual preceding/current formal side jets at every original mesh corner. -/
private theorem mesh_exterior (corner : Corner Octahedron.owner) :
    let actual := ((exteriors.get (Cells.quadrant corner.face)).get corner.position).1
    actual.1.val.point 0 = (Curvature.Faces.faceDifferential corner.previous).tangent 1 ∧
      actual.1.val.point 1 = (Curvature.Faces.faceDifferential corner).tangent 0 :=
  Exterior.endpoint_jets corner _

/-- Each retained word is exactly its original chronological entry spine. -/
private theorem words_original (quarter : Quadrant) : words.get quarter = entries quarter :=
  DependentVector.ofFn_get _ quarter

/-- Each actual word turn reads the same original comparison's complete lifted result. -/
@[expose] public def turn (quarter : Quadrant) (index : Fin 6) : Lifted 1 :=
  ((words.get quarter).get index).2.traversal.turn

/-- The constant radial entries and four genuine quarter turns retain their independently derived full lifts. -/
public theorem turns (quarter : Quadrant) :
    turn quarter 0 = Lifted.zero (by decide) ∧
      turn quarter 1 = Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) ∧
      turn quarter 2 = Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) ∧
      turn quarter 3 = Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) ∧
      turn quarter 4 = Lifted.zero (by decide) ∧
      turn quarter 5 = Lifted.positiveTurn (by decide) (Direction.imaginary : Direction 1) := by
  have saved (index : Fin 6) : turn quarter index = ((entries quarter).get index).2.traversal.turn :=
    congrArg (fun row : DependentVector (fun _ : Fin 6 => Entry) => (row.get index).2.traversal.turn)
      (words_original quarter)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (saved 0).trans
    exact Radial.turn (radials.get quarter).1 (radials.get quarter).2
  · apply (saved 1).trans
    exact Exterior.turn ((exteriors.get quarter).get 1).1 ((exteriors.get quarter).get 1).2
  · apply (saved 2).trans
    exact Scans.turn quarter
  · apply (saved 3).trans
    exact Exterior.turn ((exteriors.get quarter).get 2).1 ((exteriors.get quarter).get 2).2
  · apply (saved 4).trans
    exact Radial.turn (radials.get (Radial.returningQuarter quarter)).1
      (radials.get (Radial.returningQuarter quarter)).2
  · apply (saved 5).trans
    exact Exterior.turn ((exteriors.get quarter).get 0).1 ((exteriors.get quarter).get 0).2

/-- The actual finite chronological order contains its original six occurrence indices exactly once. -/
@[expose] public def order : List (Fin 6) := [0, 1, 2, 3, 4, 5]

/-- The original chronological tangent word has one full lift from its actual constant and proper-sector pieces. -/
public theorem full_turn (quarter : Quadrant) :
    Lifted.sum (by decide : (0 : Rational) < 1) (turn quarter) order = Lifted.fullTurn (by decide) := by
  let positive : (0 : Rational) < 1 := by decide
  let piece := Lifted.positiveTurn positive (Direction.imaginary : Direction 1)
  have four : Lifted.compose piece (Lifted.compose piece (Lifted.compose piece piece)) =
      Lifted.fullTurn positive := by
    apply Lifted.ext <;> decide
  have actual := turns quarter
  change Lifted.compose (turn quarter 0) (Lifted.compose (turn quarter 1)
    (Lifted.compose (turn quarter 2) (Lifted.compose (turn quarter 3)
      (Lifted.compose (turn quarter 4) (Lifted.compose (turn quarter 5) (Lifted.zero positive)))))) = _
  rewrite [actual.1, actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2.1, actual.2.2.2.2.2]
  rewrite [Lifted.zero_compose, Lifted.compose_zero, Lifted.zero_compose]
  exact four

/-- The same actual word retains its original polynomial edges as independent occurrence data. -/
@[expose] public def edge (quarter : Quadrant) (index : Fin 6) : PolynomialEdge :=
  ((words.get quarter).get index).1

/-- The word comparison getter selects the same retained full comparison, including both endpoint samples. -/
@[expose] public def comparison (quarter : Quadrant) (index : Fin 6) : Winding.Comparison (edge quarter index) 1 :=
  ((words.get quarter).get index).2

/-- The actual included initial raw sample is read from its own retained comparison interval. -/
private def startValue (quarter : Quadrant) (index : Fin 6) : Pair Rational 1 :=
  Path.value (edge quarter index) 1 (comparison quarter index).interval.lower

/-- The actual terminal raw sample is read from its own retained comparison interval. -/
private def finishValue (quarter : Quadrant) (index : Fin 6) : Pair Rational 1 :=
  Path.value (edge quarter index) 1 (comparison quarter index).interval.upper

/-- The bounded word spine preserves the same entry's complete initial raw sample. -/
private theorem start_original (quarter : Quadrant) (index : Fin 6) : startValue quarter index =
    Path.value ((entries quarter).get index).1 1 ((entries quarter).get index).2.interval.lower :=
  congrArg (fun row : DependentVector (fun _ : Fin 6 => Entry) =>
    Path.value (row.get index).1 1 (row.get index).2.interval.lower) (words_original quarter)

/-- The bounded word spine preserves the same entry's complete terminal raw sample. -/
private theorem finish_original (quarter : Quadrant) (index : Fin 6) : finishValue quarter index =
    Path.value ((entries quarter).get index).1 1 ((entries quarter).get index).2.interval.upper :=
  congrArg (fun row : DependentVector (fun _ : Fin 6 => Entry) =>
    Path.value (row.get index).1 1 (row.get index).2.interval.upper) (words_original quarter)

/-- Actual chronological raw endpoint incidence retains the arc's independent positive sixteen-fold clearing. -/
private theorem meetings (quarter : Quadrant) :
    finishValue quarter 0 = startValue quarter 1 ∧
      finishValue quarter 1 = startValue quarter 2 ∧
      finishValue quarter 2 = Pair.scale 16 (startValue quarter 3) ∧
      finishValue quarter 3 = startValue quarter 4 ∧
      finishValue quarter 4 = startValue quarter 5 ∧
      finishValue quarter 5 = startValue quarter 0 := by
  have firstTime : (Scans.comparisons.get quarter).interval.lower = 0 :=
    (Scans.comparisons.get quarter).start_eq.trans (Scans.views quarter).edge_start
  have lastTime : (Scans.comparisons.get quarter).interval.upper = 1 :=
    (Scans.comparisons.get quarter).stop_eq.trans (Scans.views quarter).edge_stop
  have exteriorStart (position : Fin 3) :=
    Exterior.initial_value ((exteriors.get quarter).get position).1 ((exteriors.get quarter).get position).2
  have exteriorFinish (position : Fin 3) :=
    Exterior.terminal_value ((exteriors.get quarter).get position).1 ((exteriors.get quarter).get position).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rewrite [finish_original, start_original]
    change Path.value (Radial.view (radials.get quarter).1).edge 1 _ =
      Path.value (Exterior.view ((exteriors.get quarter).get 1).1).edge 1 _
    rewrite [Radial.value]
    rewrite (config := {transparency := .default}) [exteriorStart 1]
    dsimp only [Exterior.incoming]
    rewrite [(Corners.actual_pair quarter 1).2]
    rewrite [ite_eq_right (by decide : ¬ (1 : Fin 3).val = 0), ite_eq_left (show (1 : Fin 3).val = 1 by rfl)]
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im,
      Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [finish_original, start_original]
    change Path.value (Exterior.view ((exteriors.get quarter).get 1).1).edge 1 _ =
      Path.value (Scans.views quarter).edge 1 (Scans.comparisons.get quarter).interval.lower
    rewrite (config := {transparency := .default}) [exteriorFinish 1]
    rewrite [firstTime, Scans.value]
    dsimp only [Exterior.outgoing]
    rewrite [(Corners.actual_pair quarter 1).1]
    rewrite [ite_eq_right (by decide : ¬ (1 : Fin 3).val = 0), ite_eq_left (show (1 : Fin 3).val = 1 by rfl)]
    apply Pair.ext <;> dsimp only [Pair.scale] <;>
      simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [finish_original, start_original]
    change Path.value (Scans.views quarter).edge 1 (Scans.comparisons.get quarter).interval.upper =
      Pair.scale 16 (Path.value (Exterior.view ((exteriors.get quarter).get 2).1).edge 1 _)
    rewrite [lastTime, Scans.value]
    rewrite (config := {transparency := .default}) [exteriorStart 2]
    dsimp only [Exterior.incoming]
    rewrite [(Corners.actual_pair quarter 2).2]
    rewrite [ite_eq_right (by decide : ¬ (2 : Fin 3).val = 0), ite_eq_right (by decide : ¬ (2 : Fin 3).val = 1)]
    apply Pair.ext <;> dsimp only [Pair.scale] <;>
      simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im, Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [finish_original, start_original]
    change Path.value (Exterior.view ((exteriors.get quarter).get 2).1).edge 1 _ =
      Path.value (Radial.view (radials.get (Radial.returningQuarter quarter)).1).edge 1 _
    rewrite (config := {transparency := .default}) [exteriorFinish 2]
    rewrite [Radial.value, Radial.returning_base, Scans.next_base]
    dsimp only [Exterior.outgoing]
    rewrite [(Corners.actual_pair quarter 2).1]
    rewrite [ite_eq_right (by decide : ¬ (2 : Fin 3).val = 0), ite_eq_right (by decide : ¬ (2 : Fin 3).val = 1)]
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im,
      Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [finish_original, start_original]
    change Path.value (Radial.view (radials.get (Radial.returningQuarter quarter)).1).edge 1 _ =
      Path.value (Exterior.view ((exteriors.get quarter).get 0).1).edge 1 _
    rewrite [Radial.value]
    rewrite (config := {transparency := .default}) [exteriorStart 0]
    rewrite [Radial.returning_base, Scans.next_base]
    dsimp only [Exterior.incoming]
    rewrite [(Corners.actual_pair quarter 0).2]
    rewrite [ite_eq_left (show (0 : Fin 3).val = 0 by rfl)]
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im,
      Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [finish_original, start_original]
    change Path.value (Exterior.view ((exteriors.get quarter).get 0).1).edge 1 _ =
      Path.value (Radial.view (radials.get quarter).1).edge 1 _
    rewrite (config := {transparency := .default}) [exteriorFinish 0]
    rewrite [Radial.value]
    dsimp only [Exterior.outgoing]
    rewrite [(Corners.actual_pair quarter 0).1]
    rewrite [ite_eq_left (show (0 : Fin 3).val = 0 by rfl)]
    apply Pair.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The initial direction remains that of the original independently normalized first sample. -/
@[expose] public def initial (quarter : Quadrant) (index : Fin 6) : Direction 1 :=
  (comparison quarter index).traversal.initial.direction

/-- The terminal direction remains that of the original independently normalized final sample. -/
@[expose] public def terminal (quarter : Quadrant) (index : Fin 6) : Direction 1 :=
  (comparison quarter index).traversal.terminal.direction

/-- Positive actual raw endpoint factors identify only the true consecutive sample rays. -/
public theorem direction_meetings (quarter : Quadrant) :
    terminal quarter 0 = initial quarter 1 ∧ terminal quarter 1 = initial quarter 2 ∧
      terminal quarter 2 = initial quarter 3 ∧ terminal quarter 3 = initial quarter 4 ∧
      terminal quarter 4 = initial quarter 5 ∧ terminal quarter 5 = initial quarter 0 := by
  have equal (first last : Fin 6) (values : finishValue quarter first = startValue quarter last) :
      terminal quarter first = initial quarter last :=
    Sample.direction_eq_of_positive_scale (comparison quarter last).traversal.initial
      (comparison quarter first).traversal.terminal 1 (by decide)
      (values.trans (Pair.scale_one _).symm)
  have actual := meetings quarter
  exact ⟨equal 0 1 actual.1, equal 1 2 actual.2.1,
    Sample.direction_eq_of_positive_scale (comparison quarter 3).traversal.initial
      (comparison quarter 2).traversal.terminal 16 (by decide) actual.2.2.1,
    equal 3 4 actual.2.2.2.1, equal 4 5 actual.2.2.2.2.1, equal 5 0 actual.2.2.2.2.2⟩

/-- The original six occurrence samples form a closed path in their actual chronological order. -/
private theorem closed_path (quarter : Quadrant) :
    PathEndpoints (initial quarter) (terminal quarter) order (initial quarter 0) (initial quarter 0) := by
  have joined := direction_meetings quarter
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.2.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.2.2.1.symm
  apply PathEndpoints.cons
  apply PathEndpoints.castStart joined.2.2.2.2.1.symm
  apply PathEndpoints.cons
  exact PathEndpoints.castFinish joined.2.2.2.2.2 (PathEndpoints.nil _)

/-- The actual independent six-crossing fold is one after its original closed endpoints and full lift are derived. -/
public theorem count_one (quarter : Quadrant) :
    (order.map (fun index => (comparison quarter index).traversal.crossings)).foldl Int.add 0 = 1 := by
  have counted := Winding.Comparison.sum_winding_of_path (comparison quarter)
    (by decide : (0 : Rational) < 1) order (closed_path quarter)
  have lifted := congrArg Lifted.winding (full_turn quarter)
  have same : Direction.branchCarry (initial quarter 0) (initial quarter 0) = 0 := by
    have identity := Direction.carry_one_right (by decide : (0 : Rational) < 1) (initial quarter 0)
    change Direction.branchCarry (initial quarter 0)
      (Direction.multiply (by decide) (initial quarter 0) Direction.one) = 0 at identity
    rewrite [Direction.multiply_one] at identity
    exact identity
  change (Lifted.sum (by decide) (turn quarter) order).winding = _ at counted
  rewrite [same] at counted
  change (Lifted.sum (by decide) (turn quarter) order).winding = 1 at lifted
  omega0

/-- The same original raw signed winding fold is four, retaining the actual factor-four normalization. -/
public theorem raw_four (quarter : Quadrant) :
    (order.map (fun index => (edge quarter index).doubledWinding)).foldl Int.add 0 = 4 := by
  have raw := Winding.Comparison.closed_sum_raw (comparison quarter) order (closed_path quarter)
  exact raw.trans ((congrArg (fun count : Int => 4 * count) (count_one quarter)).trans (by decide))

end Purelib.Examples.Geometry.Sphere.Ordinary.TangentWord

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- Read the same chronological raw ray preparation without rebuilding its curve or first bank. -/
@[expose] public def rays (quarter : Quadrant) : DependentVector (fun _ : Fin 6 =>
    (curve : RationalCurve) × Prepared curve 0 1) :=
  let radial := TangentWord.radials.get quarter
  let returning := TangentWord.radials.get (Radial.returningQuarter quarter)
  let exterior := TangentWord.exteriors.get quarter
  .cons ⟨_, Radial.view radial.1⟩ (.cons ⟨_, Exterior.view (exterior.get 1).1⟩
    (.cons ⟨_, Scans.views quarter⟩ (.cons ⟨_, Exterior.view (exterior.get 2).1⟩
      (.cons ⟨_, Radial.view returning.1⟩ (.cons ⟨_, Exterior.view (exterior.get 0).1⟩ .nil)))))

/-- The same chronological lookup retains the original independently compared raw edge. -/
public theorem ray_edge (quarter : Quadrant) (index : Fin 6) :
    ((rays quarter).get index).2.edge = TangentWord.edge quarter index := by
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  dsimp only [TangentWord.edge]
  rewrite [TangentWord.words_original]
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The old reflected-time cache already owns the forward arc velocity coordinate map. -/
private theorem arc_coordinates (quarter : Quadrant) :
    Reference.Seams.CommonTime.velocityMaps (Quadrant.reflected quarter) =
      (Scans.views quarter).rationalMap 0 := by
  have original := Reference.Seams.CommonTime.velocityMap_original (Quadrant.reflected quarter)
  rewrite [Quadrant.reflected_reflected] at original
  exact original.trans (Prepared.rationalMap_cast (velocityPreparations.get quarter)
    (curves_original quarter) 0).symm

/-- One coordinate conversion per actual radial velocity is shared by both chronological occurrences. -/
@[expose] public def radialCoordinates := DependentVector.ofFn fun quarter : Quadrant =>
  (⟨(Radial.view (TangentWord.radials.get quarter).1).rationalMap 0, rfl⟩ :
    { value : RationalMap // value = (Radial.view (TangentWord.radials.get quarter).1).rationalMap 0 })

/-- A supplied complete raw-coordinate family precedes the missing exterior conversions and old arc lookup. -/
public def prepareCoordinates (quarter : Quadrant) (cached : Option (DependentVector (fun index : Fin 6 =>
    { value : RationalMap // value = ((rays quarter).get index).2.rationalMap 0 }))) :
    DependentVector (fun index : Fin 6 =>
      { value : RationalMap // value = ((rays quarter).get index).2.rationalMap 0 }) :=
  match cached with
  | some retained => retained
  | none =>
    let exterior := TangentWord.exteriors.get quarter
    .cons (radialCoordinates.get quarter)
      (.cons ⟨(Exterior.view (exterior.get 1).1).rationalMap 0, rfl⟩
        (.cons ⟨Reference.Seams.CommonTime.velocityMaps (Quadrant.reflected quarter), arc_coordinates quarter⟩
          (.cons ⟨(Exterior.view (exterior.get 2).1).rationalMap 0, rfl⟩
            (.cons (radialCoordinates.get (Radial.returningQuarter quarter))
              (.cons ⟨(Exterior.view (exterior.get 0).1).rationalMap 0, rfl⟩ .nil)))))

/-- Whole-family adoption preserves the original arc map and every supplied coordinate cache. -/
private theorem prepareCoordinates_saved (quarter : Quadrant) (retained : DependentVector (fun index : Fin 6 =>
    { value : RationalMap // value = ((rays quarter).get index).2.rationalMap 0 })) :
    prepareCoordinates quarter (some retained) = retained := by rfl

/-- Retain all genuinely missing ray conversions once, outside every image-producing lookup. -/
@[expose] public def coordinates := DependentVector.ofFn fun quarter : Quadrant => prepareCoordinates quarter none

/-- The compact source-frame inverse action is retained once per quadrant, independently of the ray and base paths. -/
public def prepareSourceAction (quarter : Quadrant) (cached : Option
    { value : Matrix (RationalFunction 2) // value =
      Sector.Triangle.compactFrameAction (caches.2.get quarter).pullback }) :
    { value : Matrix (RationalFunction 2) // value =
      Sector.Triangle.compactFrameAction (caches.2.get quarter).pullback } :=
  match cached with
  | some retained => retained
  | none => ⟨Sector.Triangle.compactFrameAction (caches.2.get quarter).pullback, rfl⟩

/-- A supplied complete source action is adopted before multiplying either original matrix field. -/
private theorem prepareSourceAction_saved (quarter : Quadrant) (retained :
    { value : Matrix (RationalFunction 2) // value =
      Sector.Triangle.compactFrameAction (caches.2.get quarter).pullback }) :
    prepareSourceAction quarter (some retained) = retained := by rfl

/-- Construct the selected source coframe/inverse-Jacobian product. -/
@[expose] public def sourceAction (quarter : Quadrant) := prepareSourceAction quarter none

/-- A supplied complete image is adopted before constructing only its missing Horizontal, first bank and preparation. -/
private def prepareImage {curve : RationalCurve} (ray : Prepared curve 0 1)
    (matrix : Matrix (RationalFunction 2)) (coordinates : { value : RationalMap // value = ray.rationalMap 0 })
    (cached : Option ((image : Prepared.MatrixImage ray matrix) × Prepared image.horizontal.curve 0 1)) :
    (image : Prepared.MatrixImage ray matrix) × Prepared image.horizontal.curve 0 1 :=
  match cached with
  | some retained => retained
  | none =>
    let horizontal := RationalMap.Horizontal.ofMap (RationalMap.matrixAction matrix coordinates.val) 0
    let differential := RationalCurve.Differential.ofCurve horizontal.curve
    Prepared.prepareMatrixImageOfCaches coordinates horizontal differential

/-- Whole-image adoption retains all original map, clearing, derivative and preparation operands. -/
private theorem prepareImage_saved {curve : RationalCurve} (ray : Prepared curve 0 1)
    (matrix : Matrix (RationalFunction 2)) (coordinates : { value : RationalMap // value = ray.rationalMap 0 })
    (retained : (image : Prepared.MatrixImage ray matrix) × Prepared image.horizontal.curve 0 1) :
    prepareImage ray matrix coordinates (some retained) = retained := by rfl

/-- The absent branch constructs the same original guarded action and adopts its one actual Differential. -/
private theorem prepareImage_original {curve : RationalCurve} (ray : Prepared curve 0 1)
    (matrix : Matrix (RationalFunction 2)) (coordinates : { value : RationalMap // value = ray.rationalMap 0 }) :
    prepareImage ray matrix coordinates none =
      let horizontal := RationalMap.Horizontal.ofMap (RationalMap.matrixAction matrix coordinates.val) 0
      let differential := RationalCurve.Differential.ofCurve horizontal.curve
      Prepared.prepareMatrixImageOfCaches coordinates horizontal differential := by rfl

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The actual native side views retain the old outgoing radial, affine chord and returning radial owners. -/
public abbrev Positions (quarter : Quadrant) :=
  Prepared (boundaries.curve quarter 0) 0 1 × Prepared (chords quarter) 0 1 ×
    Prepared (boundaries.curve quarter 2) 0 1

/-- Adopt the whole side views first and reuse both already retained meridian preparations in the absent branch. -/
public def preparePositions (quarter : Quadrant) (cached : Option (Positions quarter)) : Positions quarter :=
  match cached with
  | some retained => retained
  | none =>
    let outgoing : Prepared (boundaries.curve quarter 0) 0 1 :=
      if same : quarter = 0 then same.symm ▸ Corners.Equator.meridianPrepared
      else Prepared.ofDifferential (Corners.radials.get quarter).1 0 1
    let chord := Prepared.ofDifferential (chordDifferentials.get quarter) 0 1
    let returning : Prepared (boundaries.curve quarter 2) 0 1 :=
      if same : quarter = 3 then same.symm ▸ Corners.Equator.returningPrepared
      else Prepared.ofDifferential (Corners.radials.get quarter).2 0 1
    ⟨outgoing, chord, returning⟩

/-- Supplying the side views returns their exact original preparations and first banks. -/
private theorem preparePositions_saved (quarter : Quadrant) (retained : Positions quarter) :
    preparePositions quarter (some retained) = retained := by rfl

/-- Retain only the missing side preparations once before any chronological positional lookup. -/
@[expose] public def positions := DependentVector.ofFn fun quarter : Quadrant => preparePositions quarter none

/-- Read the original whole side-view constructor at its bounded quarter. -/
public theorem positions_original (quarter : Quadrant) : positions.get quarter = preparePositions quarter none :=
  DependentVector.ofFn_get _ _

/-- The source-coordinate conversion retains the already supplied old chord differential literally. -/
public theorem inner_target_differential (quarter : Quadrant) :
    (positions.get quarter).2.1.differential = chordDifferentials.get quarter := by
  rewrite [positions_original]
  rfl

/-- The already retained outgoing meridian preparation is the actual original first side view. -/
private theorem outgoing_original : (positions.get 0).1 = Corners.Equator.meridianPrepared := by
  rewrite [positions_original]
  dsimp only [preparePositions]
  rewrite [dite_eq_left (show (0 : Quadrant) = 0 by rfl)]
  rfl

/-- The already retained returning meridian preparation is the actual original third side view. -/
private theorem returning_original : (positions.get 3).2.2 = Corners.Equator.returningPrepared := by
  rewrite [positions_original]
  dsimp only [preparePositions]
  rewrite [dite_eq_left (show (3 : Quadrant) = 3 by rfl)]
  rfl

/-- Retain the exact three positional coordinate caches, independently of all velocity and exterior rays. -/
public abbrev PositionCoordinates (quarter : Quadrant) :=
  { value : RationalMap // value = (positions.get quarter).1.rationalMap 0 } ×
    { value : RationalMap // value = (positions.get quarter).2.1.rationalMap 0 } ×
      { value : RationalMap // value = (positions.get quarter).2.2.rationalMap 0 }

/-- Adopt complete positional coordinates before reusing saved meridian compositions or converting missing sides. -/
public def preparePositionCoordinates (quarter : Quadrant) (cached : Option (PositionCoordinates quarter)) :
    PositionCoordinates quarter :=
  match cached with
  | some retained => retained
  | none =>
    let outgoing : { value : RationalMap // value = (positions.get quarter).1.rationalMap 0 } :=
      if same : quarter = 0 then same.symm ▸
        ⟨Corners.Equator.meridianImage.coordinates.val,
          Corners.Equator.meridianImage.coordinates.property.trans
            (congrArg (fun prepared => prepared.rationalMap 0) outgoing_original).symm⟩
      else ⟨(positions.get quarter).1.rationalMap 0, rfl⟩
    let chord := (positions.get quarter).2.1.rationalMap 0
    let returning : { value : RationalMap // value = (positions.get quarter).2.2.rationalMap 0 } :=
      if same : quarter = 3 then same.symm ▸
        ⟨Corners.Equator.returningImage.coordinates.val,
          Corners.Equator.returningImage.coordinates.property.trans
            (congrArg (fun prepared => prepared.rationalMap 0) returning_original).symm⟩
      else ⟨(positions.get quarter).2.2.rationalMap 0, rfl⟩
    ⟨outgoing, ⟨chord, rfl⟩, returning⟩

/-- Whole positional-coordinate adoption preserves every supplied original map and its source preparation. -/
private theorem preparePositionCoordinates_saved (quarter : Quadrant) (retained : PositionCoordinates quarter) :
    preparePositionCoordinates quarter (some retained) = retained := by rfl

/-- Retain missing native positional conversions once and adopt the original two meridian coordinate caches. -/
@[expose] public def positionCoordinates := DependentVector.ofFn fun quarter : Quadrant =>
  preparePositionCoordinates quarter none

/-- The stationary pole base uses a genuine zero position map, independently of its nonzero exterior ray. -/
@[expose] public def origin : RationalMap := ⟨RationalFunction.constant 0, RationalFunction.constant 0⟩

/-- The two actual positional spines preserve native affine sides and the old target arc at identical parameters. -/
@[expose] public def positionMaps (quarter : Quadrant) : VectorData RationalMap 6 × VectorData RationalMap 6 :=
  let sides := positionCoordinates.get quarter
  let first := (radialCoordinates.get quarter).val
  let last := (radialCoordinates.get (Quadrant.next quarter)).val
  let native := VectorData.cons sides.1.val (.cons first (.cons sides.2.1.val
    (.cons last (.cons sides.2.2.val (.cons origin .nil)))))
  let target := VectorData.cons sides.1.val (.cons first (.cons (Reference.Seams.CutMaps.curveMaps quarter)
    (.cons last (.cons sides.2.2.val (.cons origin .nil)))))
  ⟨native, target⟩

/-- Compose the supplied source action and the target coframe with their actual base paths. -/
public def matrixRowsFrom (quarter : Quadrant) (action : Matrix (RationalFunction 2)) :
    VectorData (Matrix (RationalFunction 2)) 6 × VectorData (Matrix (RationalFunction 2)) 6 :=
  let bases := positionMaps quarter
  ⟨vectorOfFn (fun index => Matrix.map
      (fun coefficient => coefficient.compose (Point.environment (bases.1.get index)))
      action),
    vectorOfFn (fun index => Matrix.map
      (fun coefficient => coefficient.compose (Point.environment (bases.2.get index))) caches.1.val)⟩

/-- The selected quadrant's source and target positional-composition matrices. -/
@[expose] public def matrices (quarter : Quadrant) :=
  let action := sourceAction quarter
  matrixRowsFrom quarter action.val

/-- The selected source action and its positional-composition rows share their original inputs. -/
public abbrev MatrixRows (quarter : Quadrant) :=
  (action : { value // value = (sourceAction quarter).val }) ×
    { value // value = matrixRowsFrom quarter action.val }

/-- The retained rows read back to the selected original positional-composition matrices. -/
public theorem MatrixRows.original (quarter : Quadrant) (rows : MatrixRows quarter) :
    rows.2.val = matrices quarter :=
  rows.2.property.trans (congrArg (matrixRowsFrom quarter) rows.1.property)

/-- Adopt the selected rows or construct them from one retained source action. -/
public def prepareMatrixRows (quarter : Quadrant) (cached : Option (MatrixRows quarter)) : MatrixRows quarter :=
  match cached with
  | some retained => retained
  | none =>
    let action := sourceAction quarter
    ⟨⟨action.val, rfl⟩, ⟨matrixRowsFrom quarter action.val, rfl⟩⟩

/-- Adopt an entire supplied image spine before preparing any missing source or target coframe image. -/
public def prepareImages (quarter : Quadrant) (target : Bool) (rows : MatrixRows quarter)
    (cached : Option (DependentVector (fun index : Fin 6 =>
      (image : Prepared.MatrixImage ((rays quarter).get index).2
        ((if target then (matrices quarter).2 else (matrices quarter).1).get index)) ×
        Prepared image.horizontal.curve 0 1))) :
    DependentVector (fun index : Fin 6 =>
      (image : Prepared.MatrixImage ((rays quarter).get index).2
        ((if target then (matrices quarter).2 else (matrices quarter).1).get index)) ×
        Prepared image.horizontal.curve 0 1) :=
  match cached with
  | some retained => retained
  | none =>
    let selectedRows := if target then rows.2.val.2 else rows.2.val.1
    let selectedCoordinates := coordinates.get quarter
    let selectedRays := rays quarter
    .ofFn fun index =>
      have original := congrArg (fun value => (if target then value.2 else value.1).get index)
        (MatrixRows.original quarter rows)
      Eq.mp (congrArg (fun matrix =>
        (image : Prepared.MatrixImage (selectedRays.get index).2 matrix) ×
          Prepared image.horizontal.curve 0 1) original)
        (prepareImage (selectedRays.get index).2 (selectedRows.get index)
          (selectedCoordinates.get index) none)

/-- A supplied image spine returns unchanged before inspecting the source or target entry matrices. -/
private theorem prepareImages_saved (quarter : Quadrant) (target : Bool) (rows : MatrixRows quarter)
    (retained : DependentVector (fun index : Fin 6 =>
      (image : Prepared.MatrixImage ((rays quarter).get index).2
        ((if target then (matrices quarter).2 else (matrices quarter).1).get index)) ×
        Prepared image.horizontal.curve 0 1)) : prepareImages quarter target rows (some retained) = retained := by rfl

/-- The absent image spine uses each same saved ray, coordinate map and already composed matrix exactly once. -/
private theorem prepareImages_original (quarter : Quadrant) (target : Bool) (rows : MatrixRows quarter) :
    prepareImages quarter target rows none =
      let selectedRows := if target then rows.2.val.2 else rows.2.val.1
      let selectedCoordinates := coordinates.get quarter
      let selectedRays := rays quarter
      .ofFn (fun index =>
        have original := congrArg (fun value => (if target then value.2 else value.1).get index)
          (MatrixRows.original quarter rows)
        Eq.mp (congrArg (fun matrix =>
          (image : Prepared.MatrixImage (selectedRays.get index).2 matrix) ×
            Prepared image.horizontal.curve 0 1) original)
          (prepareImage (selectedRays.get index).2 (selectedRows.get index)
            (selectedCoordinates.get index) none)) := by rfl

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The same inverse isometry and canonical source frame give the exact physical-ray norm.

The original two forms, positive parameter map, frame and invertible map
remain inputs. Conformality belongs to the target form; no triangularity
of the composite source-frame/inverse matrix is assumed.
-/
private theorem inverse_frame_norm {source target : Gram Rational}
    {change : Pair.ParameterMap Rational source.determinant 1}
    {map : Matrix.Invertible Rational} (isometry : Gram.Isometry source target map)
    (frame : Gram.Frame source change (⟨1, 0⟩ : Point Rational))
    (density : Rational) (conformal : target.matrix = Matrix.scalarScale density Matrix.identity)
    (vector : Point Rational) :
    let actual := transform frame.map.matrix (transform map.inverse.matrix vector)
    actual.x ^ 2 + actual.y ^ 2 = source.matrix.a * density * (vector.x ^ 2 + vector.y ^ 2) := by
  intro actual
  have same := frame.pairing (transform map.inverse.matrix vector) (transform map.inverse.matrix vector)
  have metric := isometry.inverse_pairing map.inverse rfl vector vector
  have quadrance : frame.quadrance = source.matrix.a := by
    exact frame.quadrance_eq.trans (by dsimp only [Gram.quadrance, Gram.pairing]; ring1)
  have norm : actual.x ^ 2 + actual.y ^ 2 =
      frame.quadrance * source.pairing (transform map.inverse.matrix vector) (transform map.inverse.matrix vector) := by
    exact (show actual.x ^ 2 + actual.y ^ 2 = actual.x * actual.x + 1 * actual.y * actual.y by ring1).trans same
  rewrite [norm, quadrance, metric]
  change source.matrix.a * (target.matrix.a * vector.x * vector.x + target.matrix.b * vector.x * vector.y +
    target.matrix.c * vector.y * vector.x + target.matrix.d * vector.y * vector.y) = _
  rewrite [conformal]
  dsimp only [Matrix.scalarScale, Matrix.identity]
  ring1

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)

/-- The retained phi row has its actual positive Jacobian factor at every original reference-triangle point. -/
public theorem map_positive (quarter : Quadrant) (row : Row quarter) (point : Point Rational)
    (inside : Sector.Triangle.Contains quarter point) {admitted : row.expressions.Admitted point}
    (data : RationalMap.Differential row.expressions point admitted) : 0 < data.factor := by
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  exact (Sector.Triangle.toSector_determinant_positive quarter expressions point inside).trans_eq
    data.factor_original.symm

/-- The same guarded source image reads the retained coframe applied to the original inverse-Jacobian ray.

Its base-position map is independent of the ray preparation. The genuine
map and metric domains derive the image denominator and both coordinates;
zero or stationary base positions are permitted.
-/
public theorem source_image_position {curve : RationalCurve} (quarter : Quadrant) (row : Row quarter)
    (ray : Prepared curve 0 1) (position : RationalMap)
    (action : { value : Matrix (RationalFunction 2) //
      value = Sector.Triangle.compactFrameAction row.pullback })
    (along : Matrix (RationalFunction 2))
    (original : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position)) action.val)
    (image : Prepared.MatrixImage ray along) (second : Prepared image.horizontal.curve 0 1)
    (time : Rational) (rayDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (inside : Sector.Triangle.Contains quarter (position.eval (⟨time, 0⟩ : Point Rational)))
    {mapAdmitted : row.expressions.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (mapData : RationalMap.Differential row.expressions (position.eval (⟨time, 0⟩ : Point Rational)) mapAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (sourceData : Field.Differential row.pullback.source (position.eval (⟨time, 0⟩ : Point Rational)) sourceAdmitted)
    (frame : Gram.Frame sourceData.form ((density_on quarter row).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational)) :
    image.horizontal.curve.denominatorAt time ≠ 0 ∧
      second.position 1 time =
        (let vector := transform frame.map.matrix (transform mapData.inverse (ray.chartPoint time))
         (⟨vector.x, vector.y⟩ : Pair Rational 1)) := by
  let point : Point Rational := ⟨time, 0⟩
  let base := position.eval point
  have coframeDefined : Matrix.RationalFunctions.Defined row.coframe (Point.environment base) := by
    rewrite [row.coframe_eq]
    exact (density_on quarter row).frameExpressions_defined base sourceAdmitted inside
  have inverseDefined := row.expressions.inverse_defined base mapAdmitted.1 mapAdmitted.2
  have actionDefined : Matrix.RationalFunctions.Defined action.val (Point.environment base) := by
    rewrite [action.property]
    exact Sector.Triangle.compactFrameAction_defined row.pullback base mapAdmitted.1
      (Stereographic.metric_admitted _).1
  have alongDefined : Matrix.RationalFunctions.Defined along (Point.environment point) := by
    rewrite [original]
    exact Matrix.RationalFunctions.defined_compose action.val (Point.environment position) _ _
      (position.coordinate_defined point positionDefined) (fun axis => (position.coordinate_eval point axis).symm)
      actionDefined
  have coframeValue : Matrix.RationalFunctions.eval (Point.environment base) row.coframe =
      frame.map.matrix := by
    rewrite [row.coframe_eq]
    rewrite [frame.first_axis_matrix]
    apply Matrix.ext
    · exact (congrArg (fun form : Gram Rational => form.matrix.a) sourceData.form_eq).symm
    · exact (congrArg (fun form : Gram Rational => form.matrix.b) sourceData.form_eq).symm
    · exact RationalFunction.eval_constant _ _
    · exact ((density_on quarter row).parameterMap_factor sourceData inside).symm
  have actionValue : Matrix.RationalFunctions.eval (Point.environment base) action.val =
      Matrix.mul frame.map.matrix mapData.inverse := by
    have oldDefined := Matrix.RationalFunctions.defined_mul (Point.environment base)
      row.coframe row.expressions.inverse coframeDefined inverseDefined
    have identities := Sector.Triangle.compactFrameAction_identities row.pullback
    rewrite [← row.density_eq, ← row.coframe_eq, ← action.property] at identities
    have same : Matrix.RationalFunctions.eval (Point.environment base) action.val =
        Matrix.RationalFunctions.eval (Point.environment base)
          (Matrix.mul row.coframe row.expressions.inverse) := by
      apply Matrix.ext
      · exact (identities.1.eval _ oldDefined.1 actionDefined.1).symm
      · exact (identities.2.1.eval _ oldDefined.2.1 actionDefined.2.1).symm
      · exact (identities.2.2.1.eval _ oldDefined.2.2.1 actionDefined.2.2.1).symm
      · exact (identities.2.2.2.eval _ oldDefined.2.2.2 actionDefined.2.2.2).symm
    exact same.trans ((Matrix.RationalFunctions.eval_mul _ _ _ coframeDefined inverseDefined).trans
      (congrArg₂ Matrix.mul coframeValue mapData.inverse_eval))
  have alongValue : Matrix.RationalFunctions.eval (Point.environment point) along =
      Matrix.mul frame.map.matrix mapData.inverse := by
    rewrite [original]
    exact (Matrix.RationalFunctions.eval_compose action.val (Point.environment position) _ _
      (position.coordinate_defined point positionDefined) (fun axis => (position.coordinate_eval point axis).symm)
      actionDefined).trans actionValue
  have actual := image.point time rayDefined alongDefined
  rewrite [alongValue, Point.Vector.transform_mul] at actual
  exact ⟨image.defined time rayDefined alongDefined,
    Pair.ext (congrArg Point.x actual) (congrArg Point.y actual)⟩

/-- Actual phi pullback data identify the same source image norm without a triangular-composite assumption. -/
public theorem source_image_norm {curve : RationalCurve} (quarter : Quadrant) (row : Row quarter)
    (ray : Prepared curve 0 1) (position : RationalMap)
    (action : { value : Matrix (RationalFunction 2) //
      value = Sector.Triangle.compactFrameAction row.pullback })
    (along : Matrix (RationalFunction 2))
    (original : along = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment position)) action.val)
    (image : Prepared.MatrixImage ray along) (second : Prepared image.horizontal.curve 0 1)
    (time : Rational) (rayDefined : curve.denominatorAt time ≠ 0)
    (positionDefined : position.Defined (⟨time, 0⟩ : Point Rational))
    (inside : Sector.Triangle.Contains quarter (position.eval (⟨time, 0⟩ : Point Rational)))
    {mapAdmitted : row.expressions.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (mapData : RationalMap.Differential row.expressions (position.eval (⟨time, 0⟩ : Point Rational)) mapAdmitted)
    {targetAdmitted : Stereographic.metric.Admitted mapData.image}
    (targetData : Field.Differential Stereographic.metric mapData.image targetAdmitted)
    {sourceAdmitted : row.pullback.source.Admitted (position.eval (⟨time, 0⟩ : Point Rational))}
    (sourceData : Field.Differential row.pullback.source (position.eval (⟨time, 0⟩ : Point Rational)) sourceAdmitted)
    (frame : Gram.Frame sourceData.form ((density_on quarter row).parameterMap sourceData inside)
      (⟨1, 0⟩ : Point Rational)) :
    (image.horizontal.curve.point time).normSq = sourceData.form.matrix.a *
      Stereographic.density.eval (Point.environment mapData.image) * (curve.point time).normSq := by
  have reading := (source_image_position quarter row ray position action along original image second time
    rayDefined positionDefined inside mapData sourceData frame).2
  have isometry : Gram.Isometry sourceData.form targetData.form mapData.invertible :=
    Gram.Isometry.ofPullback mapData.factor mapData.factor_eq (map_positive quarter row _ inside mapData)
      sourceData.form (row.pullback.source_cache mapData targetData sourceData) rfl
  have conformal : targetData.form.matrix = Matrix.scalarScale
      (Stereographic.density.eval (Point.environment mapData.image)) Matrix.identity := by
    have actual := targetData.form_eq.trans (Field.Conformal.formAt Stereographic.density mapData.image)
    rewrite [actual]
    apply Matrix.ext <;> dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix.scalarScale, Matrix.identity] <;> ring1
  have norm := inverse_frame_norm isometry frame _ conformal (ray.chartPoint time)
  rewrite [← mapData.inverse_original] at norm
  have real := congrArg Pair.re reading
  have imaginary := congrArg Pair.im reading
  change (image.horizontal.curve.point time).re = _ at real
  change (image.horizontal.curve.point time).im = _ at imaginary
  change (image.horizontal.curve.point time).re * (image.horizontal.curve.point time).re +
    (image.horizontal.curve.point time).im * (image.horizontal.curve.point time).im = _
  rewrite [real, imaginary]
  have pointNorm : (ray.chartPoint time).x ^ 2 + (ray.chartPoint time).y ^ 2 =
      (curve.point time).normSq := by
    change (curve.point time).re ^ 2 + (curve.point time).im ^ 2 =
      (curve.point time).re * (curve.point time).re + (curve.point time).im * (curve.point time).im
    ring1
  exact (show _ = _ from (by convert norm using 1; ring1)).trans
    (congrArg (fun value : Rational => sourceData.form.matrix.a *
      Stereographic.density.eval (Point.environment mapData.image) * value) pointNorm)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- The original coordinate subtype reads its same retained curve point and denominator domain. -/
public theorem coordinate_position {curve : Purelib.RationalFunctions.Curve.RationalCurve}
    (prepared : Prepared curve 0 1) (coordinates : { value : RationalMap // value = prepared.rationalMap 0 })
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    coordinates.val.Defined (⟨time, 0⟩ : Point Rational) ∧
      coordinates.val.eval (⟨time, 0⟩ : Point Rational) =
        (⟨(curve.point time).re, (curve.point time).im⟩ : Point Rational) := by
  rewrite [coordinates.property]
  exact ⟨prepared.rationalMap_defined 0 _ defined, prepared.rationalMap_eval 0 _ defined⟩

/-- The original radial coordinate cache has its same constant axis position at every parameter. -/
private theorem axis_position (quarter : Quadrant) (time : Rational) :
    (radialCoordinates.get quarter).val.Defined (⟨time, 0⟩ : Point Rational) ∧
      (radialCoordinates.get quarter).val.eval (⟨time, 0⟩ : Point Rational) = Quadrant.axis quarter := by
  have actual := coordinate_position (Radial.view (TangentWord.radials.get quarter).1)
    (radialCoordinates.get quarter) time (Line.segment_defined _ _ _)
  refine ⟨actual.1, actual.2.trans ?_⟩
  rewrite [Line.segment_point]
  apply Point.ext <;> dsimp only [Sector.base] <;> ring1

/-- The zero position map keeps its true denominator domains and origin value. -/
private theorem origin_position (time : Rational) :
    origin.Defined (⟨time, 0⟩ : Point Rational) ∧ origin.eval (⟨time, 0⟩ : Point Rational) = ⟨0, 0⟩ := by
  constructor
  · exact ⟨RationalFunction.defined_constant _ _, RationalFunction.defined_constant _ _⟩
  · exact Point.ext (RationalFunction.eval_constant _ _) (RationalFunction.eval_constant _ _)

/-- The six native base points are the same affine reference sides and stationary reference vertices in chronology. -/
@[expose] public def nativePoints (quarter : Quadrant) (time : Rational) : VectorData (Point Rational) 6 :=
  .cons (Sector.Triangle.parameterize quarter time 0)
    (.cons (Quadrant.axis quarter) (.cons (Sector.Triangle.parameterize quarter (1 - time) time)
      (.cons (Quadrant.axis (Quadrant.next quarter))
        (.cons (Sector.Triangle.parameterize quarter 0 (1 - time)) (.cons ⟨0, 0⟩ .nil)))))

/-- The six physical bases retain the original radial/arc/radial point owners and the same three stationary vertices. -/
public def targetPoints (quarter : Quadrant) (time : Rational) : VectorData (Point Rational) 6 :=
  .cons (boundaries.point quarter 0 time)
    (.cons (Quadrant.axis quarter) (.cons (boundaries.point quarter 1 time)
      (.cons (Quadrant.axis (Quadrant.next quarter))
        (.cons (boundaries.point quarter 2 time) (.cons ⟨0, 0⟩ .nil)))))

/-- Actual affine barycentric readback identifies the old outward radial position with the native reference edge. -/
public theorem native_outgoing (quarter : Quadrant) (time : Rational) :
    boundaries.point quarter 0 time = Sector.Triangle.parameterize quarter time 0 := by
  rewrite [boundaries.radial_out_point, Sector.Triangle.parameterize]
  apply Point.ext <;> dsimp only [Point.Vector.scale, Point.Affine.affineCombinationThree] <;> ring1

/-- Actual affine barycentric readback identifies the old returning radial position with the native reference edge. -/
public theorem native_returning (quarter : Quadrant) (time : Rational) :
    boundaries.point quarter 2 time = Sector.Triangle.parameterize quarter 0 (1 - time) := by
  rewrite [boundaries.radial_in_point, Sector.Triangle.parameterize]
  apply Point.ext <;> dsimp only [Point.Vector.scale, Point.Affine.affineCombinationThree] <;> ring1

/-- Every supplied native/target position map keeps its true domains and reads its actual chronological base.

The original preparations, meridian coordinate caches and old arc map are
read through their own factory equations. These are whole parameter laws,
independent of the nonzero rays and of all winding or source conclusions.
-/
public theorem position_maps (quarter : Quadrant) (index : Fin 6) (time : Rational) :
    ((positionMaps quarter).1.get index).Defined (⟨time, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).2.get index).Defined (⟨time, 0⟩ : Point Rational) ∧
      ((positionMaps quarter).1.get index).eval (⟨time, 0⟩ : Point Rational) = (nativePoints quarter time).get index ∧
      ((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational) =
        (targetPoints quarter time).get index := by
  let saved := positionCoordinates.get quarter
  have outgoing := coordinate_position (positions.get quarter).1 saved.1 time
    (boundaries.defined quarter 0 time)
  have returning := coordinate_position (positions.get quarter).2.2 saved.2.2 time
    (boundaries.defined quarter 2 time)
  have chordDefined : (chords quarter).denominatorAt time ≠ 0 := by
    rewrite [chord_original]
    exact Line.segment_defined _ _ _
  have chordMap := coordinate_position (positions.get quarter).2.1 saved.2.1 time chordDefined
  have chordValue := chordMap.2.trans (chord_point quarter time)
  have arc := coordinate_position (preparations.get quarter)
    ⟨Reference.Seams.CutMaps.curveMaps quarter, Reference.Seams.CutMaps.curve_original quarter⟩ time
    (boundaries.defined quarter 1 time)
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨outgoing.1, outgoing.1, outgoing.2.trans (native_outgoing quarter time), outgoing.2⟩
  · exact ⟨(axis_position quarter time).1, (axis_position quarter time).1,
      (axis_position quarter time).2, (axis_position quarter time).2⟩
  · exact ⟨chordMap.1, arc.1, chordValue, arc.2⟩
  · exact ⟨(axis_position (Quadrant.next quarter) time).1, (axis_position (Quadrant.next quarter) time).1,
      (axis_position (Quadrant.next quarter) time).2, (axis_position (Quadrant.next quarter) time).2⟩
  · exact ⟨returning.1, returning.1, returning.2.trans (native_returning quarter time), returning.2⟩
  · exact ⟨(origin_position time).1, (origin_position time).1,
      (origin_position time).2, (origin_position time).2⟩

/-- The actual retained phi sends every native chronological base to the same original physical base. -/
public theorem mapped_positions (quarter : Quadrant) (index : Fin 6) (time : Rational) :
    (caches.2.get quarter).map.eval (((positionMaps quarter).1.get index).eval
      (⟨time, 0⟩ : Point Rational)) =
        ((positionMaps quarter).2.get index).eval (⟨time, 0⟩ : Point Rational) := by
  have saved := position_maps quarter index time
  rewrite [(caches.2.get quarter).map_eq, saved.2.2.1, saved.2.2.2]
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Sector.Triangle.toSector_radial_out boundaries quarter time
  · exact (Sector.Triangle.toSector_vertices quarter).2.1
  · exact Sector.Triangle.toSector_arc boundaries quarter time
  · exact (Sector.Triangle.toSector_vertices quarter).2.2
  · exact Sector.Triangle.toSector_radial_in boundaries quarter time
  · exact (Sector.Triangle.toSector_vertices quarter).1

/-- Unit-time native side points and stationary bases lie in the same retained reference triangle. -/
public theorem native_inside (quarter : Quadrant) (index : Fin 6) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Sector.Triangle.Contains quarter (((positionMaps quarter).1.get index).eval
      (⟨time, 0⟩ : Point Rational)) := by
  rewrite [(position_maps quarter index time).2.2.1]
  have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have remainingUpper : 1 - time ≤ 1 :=
    (Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have firstVertex : Sector.Triangle.parameterize quarter 1 0 = Quadrant.axis quarter :=
    (by decide : ∀ quarter : Quadrant, Sector.Triangle.parameterize quarter 1 0 = Quadrant.axis quarter) quarter
  have lastVertex : Sector.Triangle.parameterize quarter 0 1 = Quadrant.axis (Quadrant.next quarter) :=
    (by decide : ∀ quarter : Quadrant,
      Sector.Triangle.parameterize quarter 0 1 = Quadrant.axis (Quadrant.next quarter)) quarter
  have pole : Sector.Triangle.parameterize quarter 0 0 = (⟨0, 0⟩ : Point Rational) :=
    (by decide : ∀ quarter : Quadrant, Sector.Triangle.parameterize quarter 0 0 = (⟨0, 0⟩ : Point Rational)) quarter
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Sector.Triangle.parameterize_contains quarter time 0 lower (by decide)
      ((show time + 0 = time by ring1).trans_le upper)
  · change Sector.Triangle.Contains quarter (Quadrant.axis quarter)
    exact firstVertex ▸ Sector.Triangle.parameterize_contains quarter 1 0 (by decide) (by decide) (by decide)
  · exact Sector.Triangle.parameterize_contains quarter (1 - time) time remaining lower
      ((show 1 - time + time = 1 by ring1).le)
  · change Sector.Triangle.Contains quarter (Quadrant.axis (Quadrant.next quarter))
    exact lastVertex ▸ Sector.Triangle.parameterize_contains quarter 0 1 (by decide) (by decide) (by decide)
  · exact Sector.Triangle.parameterize_contains quarter 0 (1 - time) (by decide) remaining
      ((show 0 + (1 - time) = 1 - time by ring1).trans_le remainingUpper)
  · change Sector.Triangle.Contains quarter (⟨0, 0⟩ : Point Rational)
    exact pole ▸ Sector.Triangle.parameterize_contains quarter 0 0 (by decide) (by decide) (by decide)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- Every original chronological ray keeps its genuine curve denominator, independently of its base position. -/
public theorem ray_defined (quarter : Quadrant) (index : Fin 6) (time : Rational) :
    ((rays quarter).get index).1.denominatorAt time ≠ 0 := by
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Line.segment_defined _ _ _
  · exact Line.segment_defined _ _ _
  · exact (preparations.get quarter).differential.tangentCurve_defined time (boundaries.defined quarter 1 time)
  · exact Line.segment_defined _ _ _
  · exact Line.segment_defined _ _ _
  · exact Line.segment_defined _ _ _

/-- Each source matrix lookup retains the same cached inverse-Jacobian/coframe product and its native base path. -/
public theorem source_matrix (quarter : Quadrant) (index : Fin 6) :
    (matrices quarter).1.get index = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment ((positionMaps quarter).1.get index)))
      (sourceAction quarter).val := by
  change (vectorOfFn (fun i => Matrix.map
    (fun coefficient => coefficient.compose (Point.environment ((positionMaps quarter).1.get i)))
      (sourceAction quarter).val)).get index = _
  exact vectorOfFn_apply _ index

/-- Each target matrix lookup retains the same one target coframe and its actual physical base path. -/
public theorem target_matrix (quarter : Quadrant) (index : Fin 6) :
    (matrices quarter).2.get index = Matrix.map
      (fun coefficient => coefficient.compose (Point.environment ((positionMaps quarter).2.get index)))
      caches.1.val := by
  change (vectorOfFn (fun i => Matrix.map
    (fun coefficient => coefficient.compose (Point.environment ((positionMaps quarter).2.get i)))
      caches.1.val)).get index = _
  exact vectorOfFn_apply _ index

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.Ordinary

/-- The original circle denominator quadrance has its uniform unit floor on the whole real parameter line. -/
private theorem arc_denominator_lower (quarter : Quadrant) (time : Rational) :
    1 ≤ ((boundaries.curve quarter 1).denominatorAt time).normSq := by
  rewrite [boundaries.arc_curve, Circle.circle_denominatorAt]
  have lower : 1 ≤ time ^ 2 + 1 :=
    (show (1 : Rational) = 0 + 1 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct time) (Basic.le_refl 1))
  have bound := Arithmetic.mul_le_mul_direct lower lower (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans lower)
  change 1 ≤ (time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0
  exact (show (1 : Rational) = 1 * 1 by ring1).trans_le (bound.trans_eq (by ring1))

/-- The original circle denominator quadrance is at most four on the actual unit interval. -/
public theorem arc_denominator_upper (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((boundaries.curve quarter 1).denominatorAt time).normSq ≤ 4 := by
  rewrite [boundaries.arc_curve, Circle.circle_denominatorAt]
  have square : time ^ 2 ≤ 1 :=
    (show time ^ 2 = time * time by ring1).trans_le
      ((Arithmetic.mul_le_mul_direct upper upper lower (by decide : (0 : Rational) ≤ 1)).trans_eq (by ring1))
  have bound : time ^ 2 + 1 ≤ 2 :=
    (Arithmetic.add_le_add_direct square (Basic.le_refl 1)).trans_eq (by decide)
  have nonnegative : 0 ≤ time ^ 2 + 1 :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct time) (by decide : (0 : Rational) ≤ 1))
  have product := Arithmetic.mul_le_mul_direct bound bound nonnegative (by decide : (0 : Rational) ≤ 2)
  change (time ^ 2 + 1) * (time ^ 2 + 1) + 0 * 0 ≤ 4
  exact (show _ = (time ^ 2 + 1) * (time ^ 2 + 1) by ring1).trans_le
    (product.trans_eq (by decide))

/-- Every retained chronological ray denominator has a unit quadrance floor. -/
private theorem ray_denominator_lower (quarter : Quadrant) (index : Fin 6) (time : Rational) :
    1 ≤ (((rays quarter).get index).1.denominatorAt time).normSq := by
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · rewrite [show ((rays quarter).get 0).1 = Line.segment (Sector.base quarter) (Sector.base quarter) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  · rewrite [show ((rays quarter).get 1).1 =
        Line.segment (Exterior.incoming quarter 1) (Exterior.outgoing quarter 1) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  · change 1 ≤ ((preparations.get quarter).differential.tangentCurve.denominatorAt time).normSq
    rewrite [RationalCurve.Differential.tangentCurve_denominatorAt, Canonical.normSq_mul]
    exact (show (1 : Rational) = 1 * 1 by ring1).trans_le
      (Arithmetic.mul_le_mul_direct (arc_denominator_lower quarter time) (arc_denominator_lower quarter time)
        (by decide) ((by decide : (0 : Rational) ≤ 1).trans (arc_denominator_lower quarter time)))
  · rewrite [show ((rays quarter).get 3).1 =
        Line.segment (Exterior.incoming quarter 2) (Exterior.outgoing quarter 2) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  · rewrite [show ((rays quarter).get 4).1 =
        Line.segment (Sector.base (Radial.returningQuarter quarter)) (Sector.base (Radial.returningQuarter quarter))
        by rfl, Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  · rewrite [show ((rays quarter).get 5).1 =
        Line.segment (Exterior.incoming quarter 0) (Exterior.outgoing quarter 0) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)

/-- The same raw ray denominator quadrances have the genuine uniform upper bound sixteen on unit time. -/
private theorem ray_denominator_upper (quarter : Quadrant) (index : Fin 6) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (((rays quarter).get index).1.denominatorAt time).normSq ≤ 16 := by
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · rewrite [show ((rays quarter).get 0).1 = Line.segment (Sector.base quarter) (Sector.base quarter) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Canonical).normSq ≤ (16 : Rational))
  · rewrite [show ((rays quarter).get 1).1 =
        Line.segment (Exterior.incoming quarter 1) (Exterior.outgoing quarter 1) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Canonical).normSq ≤ (16 : Rational))
  · change ((preparations.get quarter).differential.tangentCurve.denominatorAt time).normSq ≤ 16
    rewrite [RationalCurve.Differential.tangentCurve_denominatorAt, Canonical.normSq_mul]
    exact (Arithmetic.mul_le_mul_direct (arc_denominator_upper quarter time lower upper)
      (arc_denominator_upper quarter time lower upper) (Canonical.normSq_nonneg _) (by decide)).trans_eq
        (by decide : (4 : Rational) * 4 = 16)
  · rewrite [show ((rays quarter).get 3).1 =
        Line.segment (Exterior.incoming quarter 2) (Exterior.outgoing quarter 2) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Canonical).normSq ≤ (16 : Rational))
  · rewrite [show ((rays quarter).get 4).1 =
        Line.segment (Sector.base (Radial.returningQuarter quarter)) (Sector.base (Radial.returningQuarter quarter))
        by rfl, Line.segment_denominator]
    exact (by decide : (1 : Canonical).normSq ≤ (16 : Rational))
  · rewrite [show ((rays quarter).get 5).1 =
        Line.segment (Exterior.incoming quarter 0) (Exterior.outgoing quarter 0) by rfl,
      Line.segment_denominator]
    exact (by decide : (1 : Canonical).normSq ≤ (16 : Rational))

/-- The actual saved ray coordinate denominator reads the original curve quadrance and is therefore at least one. -/
private theorem ray_coordinate_denominator (quarter : Quadrant) (index : Fin 6) (time : Rational) (axis : Fin 2) :
    1 ≤ (Point.environment ((coordinates.get quarter).get index).val axis).denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  rewrite [((coordinates.get quarter).get index).property,
    ((rays quarter).get index).2.rationalMap_denominator]
  exact ray_denominator_lower quarter index time

/-- The round-sphere coefficient's original raw denominator has its structural unit floor at every plane point. -/
private theorem sphere_density_denominator (point : Point Rational) :
    1 ≤ Stereographic.density.denominator.eval (Point.environment point) := by
  have unit : Stereographic.denominator.denominator.eval (Point.environment point) = 1 := by
    dsimp only [Stereographic.denominator, Stereographic.radiusSquared, RationalFunction.add, RationalFunction.mul,
      RationalFunction.constant, RationalFunction.coordinate, RationalFunction.ofPolynomial]
    simp only [Sparse.eval_mul, Sparse.eval_constant]
    ring1
  have numerator : Stereographic.denominator.numerator.eval (Point.environment point) =
      1 + point.x * point.x + point.y * point.y := by
    exact (RationalFunction.numerator_eval _ _ (Stereographic.denominator_defined point)).trans
      (by rewrite [unit, Stereographic.denominator_eval]; ring1)
  have floor : 1 ≤ 1 + point.x * point.x + point.y * point.y :=
    (show (1 : Rational) = 1 + 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct (Basic.le_refl 1)
          ((Arithmetic.sq_nonneg_direct point.x).trans_eq (by ring1)))
        ((Arithmetic.sq_nonneg_direct point.y).trans_eq (by ring1)))
  have product := Arithmetic.mul_le_mul_direct floor floor (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans floor)
  dsimp only [Stereographic.density, RationalFunction.div, RationalFunction.mul, RationalFunction.inv,
    RationalFunction.constant, RationalFunction.ofPolynomial]
  rewrite [Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_mul, numerator]
  exact (show (1 : Rational) = 1 * 1 by ring1).trans_le (product.trans_eq (by ring1))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- Four scalar floors refer to the actual unreduced entries of one retained matrix field. -/
public abbrev MatrixDenominators (matrix : Matrix (RationalFunction 2)) (point : Point Rational)
    (floor : Rational) : Prop :=
  floor ≤ matrix.a.denominator.eval (Point.environment point) ∧
    floor ≤ matrix.b.denominator.eval (Point.environment point) ∧
      floor ≤ matrix.c.denominator.eval (Point.environment point) ∧
        floor ≤ matrix.d.denominator.eval (Point.environment point)

/-- Original quotient multiplication retains the product of two genuine nonnegative denominator floors. -/
private theorem mul_denominator_floor (first last : RationalFunction 2) (point : Point Rational)
    (left right : Rational) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (firstLower : left ≤ first.denominator.eval (Point.environment point))
    (lastLower : right ≤ last.denominator.eval (Point.environment point)) :
    left * right ≤ (RationalFunction.mul first last).denominator.eval (Point.environment point) := by
  change _ ≤ (Sparse.mul first.denominator last.denominator).eval _
  rewrite [Sparse.eval_mul]
  exact Arithmetic.mul_le_mul_direct firstLower lastLower rightNonnegative (leftNonnegative.trans firstLower)

/-- Original quotient addition retains the product of its two actual denominator floors. -/
private theorem add_denominator_floor (first last : RationalFunction 2) (point : Point Rational)
    (left right : Rational) (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (firstLower : left ≤ first.denominator.eval (Point.environment point))
    (lastLower : right ≤ last.denominator.eval (Point.environment point)) :
    left * right ≤ (RationalFunction.add first last).denominator.eval (Point.environment point) := by
  change _ ≤ (Sparse.mul first.denominator last.denominator).eval _
  rewrite [Sparse.eval_mul]
  exact Arithmetic.mul_le_mul_direct firstLower lastLower rightNonnegative (leftNonnegative.trans firstLower)

/-- Actual positive coordinate floors preserve a supplied outer raw denominator floor in literal composition. -/
private theorem compose_denominator_floor (input : RationalFunction 2) (position : RationalMap)
    (point : Point Rational) (floor : Rational) (nonnegative : 0 ≤ floor)
    (coordinates : ∀ axis, 1 ≤ (Point.environment position axis).denominator.eval (Point.environment point))
    (outer : floor ≤ input.denominator.eval (Point.environment (position.eval point))) :
    floor ≤ (input.compose (Point.environment position)).denominator.eval (Point.environment point) := by
  have same := input.denominator.eval_congr (Point.environment (position.eval point))
    (fun axis => (Point.environment position axis).eval (Point.environment point)) (position.coordinate_eval point)
  have actual := outer.trans_eq same
  exact actual.trans (input.compose_denominator_lower (Point.environment position) (Point.environment point)
    coordinates (nonnegative.trans actual))

/-- All actual forward phi coordinate denominators have their structural unit floor. -/
public theorem phi_coordinate_denominator (quarter : Quadrant) (point : Point Rational) (axis : Fin 2) :
    1 ≤ (Point.environment (Sector.Triangle.toSector quarter) axis).denominator.eval (Point.environment point) := by
  have floor : 1 ≤ 1 + (Quadrant.unrotate quarter point).y * (Quadrant.unrotate quarter point).y :=
    (show (1 : Rational) = 1 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl 1)
        ((Arithmetic.sq_nonneg_direct _).trans_eq (by ring1)))
  have cases : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide
  rcases cases axis with rfl | rfl
  · exact floor.trans_eq (Sector.Triangle.toSector_denominator_eval quarter point).symm
  · change 1 ≤ (Sector.Triangle.toSector quarter).y.denominator.eval (Point.environment point)
    rewrite [← Sector.Triangle.toSector_denominators]
    exact floor.trans_eq (Sector.Triangle.toSector_denominator_eval quarter point).symm

/-- The supplied formal first bank inherits the raw coordinate floors through its literal quotient-rule squares. -/
private theorem jacobian_denominators (quarter : Quadrant)
    (expressions : RationalMap.Expressions (Sector.Triangle.toSector quarter)) (point : Point Rational) :
    MatrixDenominators expressions.jacobian point 1 := by
  have first (direction axis : Fin 2) :
      1 ≤ ((expressions.first.get direction).get axis).denominator.eval (Point.environment point) := by
    rewrite [expressions.first_eq]
    exact RationalFunction.derivative_denominator_one_le _ _ _ (phi_coordinate_denominator quarter point axis)
  rewrite [expressions.jacobian_eq]
  exact ⟨first 0 0, first 1 0, first 0 1, first 1 1⟩

/-- The original composed sphere field retains unit raw denominators on the same actual phi map. -/
private theorem composed_denominators (quarter : Quadrant)
    (expressions : RationalMap.Expressions (Sector.Triangle.toSector quarter))
    (pullback : Field.Pullback Stereographic.metric expressions) (point : Point Rational) :
    MatrixDenominators pullback.composed.matrixExpressions point 1 := by
  have density := compose_denominator_floor Stereographic.density (Sector.Triangle.toSector quarter) point 1
    (by decide) (phi_coordinate_denominator quarter point) (sphere_density_denominator _)
  have zero := compose_denominator_floor (RationalFunction.constant 0) (Sector.Triangle.toSector quarter) point 1
    (by decide) (phi_coordinate_denominator quarter point) (by
      change 1 ≤ (Sparse.constant 1 : Sparse Rational 2).eval _
      rewrite [Sparse.eval_constant]
      exact Basic.le_refl 1)
  rewrite [pullback.composed_eq]
  exact ⟨density, zero, zero, density⟩

/-- The retained curvature density has a unit denominator floor at every original reference point. -/
public theorem row_density_denominator (quarter : Quadrant) (row : Row quarter) (point : Point Rational) :
    1 ≤ row.density.denominator.eval (Point.environment point) := by
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  let jacobian := expressions.jacobian
  let environment := Point.environment point
  have floor := jacobian_denominators quarter expressions point
  have diagonal := RationalFunction.mul_denominator_one_le jacobian.a jacobian.d environment floor.1 floor.2.2.2
  have cross := RationalFunction.mul_denominator_one_le jacobian.b jacobian.c environment floor.2.1 floor.2.2.1
  have determinant := RationalFunction.add_denominator_one_le (RationalFunction.mul jacobian.a jacobian.d)
    (RationalFunction.neg (RationalFunction.mul jacobian.b jacobian.c)) environment diagonal cross
  change 1 ≤ density.denominator.eval environment
  rw [densityOriginal]
  apply RationalFunction.mul_denominator_one_le
  · rw [expressions.determinant_eq]
    exact determinant
  · exact (composed_denominators quarter expressions pullback point).1

/-- At every original reference point the retained density reads the spherical coefficient times the true Jacobian. -/
public theorem row_density_eval (quarter : Quadrant) (row : Row quarter) (point : Point Rational) :
    row.density.eval (Point.environment point) =
      row.expressions.determinant.eval (Point.environment point) *
        Stereographic.density.eval (Point.environment (row.map.eval point)) := by
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  change density.eval (Point.environment point) = expressions.determinant.eval (Point.environment point) *
    Stereographic.density.eval (Point.environment ((Sector.Triangle.toSector quarter).eval point))
  rw [densityOriginal, RationalFunction.eval_mul]
  apply congrArg (expressions.determinant.eval (Point.environment point) * ·)
  have composed : pullback.composed.xx =
      Stereographic.density.compose (Point.environment (Sector.Triangle.toSector quarter)) :=
    congrArg Field.xx pullback.composed_eq
  rw [composed]
  let forward := Sector.Triangle.toSector quarter
  have coordinates := forward.coordinate_eval point
  have domain := forward.coordinate_defined point (Sector.Triangle.toSector_defined quarter point)
  exact (RationalFunction.eval_compose _ _ _ domain
    (RationalFunction.defined_congr Stereographic.density _ _ coordinates
      (Stereographic.density_defined (forward.eval point)))).trans
    (RationalFunction.eval_congr Stereographic.density _ _ (fun direction => (coordinates direction).symm))

/-- The compact source action retains a unit raw denominator floor at every native point. -/
public theorem source_action_denominators (quarter : Quadrant) (point : Point Rational) :
    MatrixDenominators (sourceAction quarter).val point (1 / 4) := by
  rewrite [(sourceAction quarter).property]
  let row := caches.2.get quarter
  change MatrixDenominators (Sector.Triangle.compactFrameAction row.pullback) point (1 / 4)
  rcases row with ⟨map, original, expressions, pullback, density, densityOriginal, coframe, coframeOriginal⟩
  cases original
  have jacobian := jacobian_denominators quarter expressions point
  have coefficient := (composed_denominators quarter expressions pullback point).1
  have first := RationalFunction.mul_denominator_one_le _ _ _ coefficient jacobian.1
  have second := RationalFunction.mul_denominator_one_le _ _ _ coefficient jacobian.2.2.1
  have smaller : (1 / 4 : Rational) ≤ 1 := by decide
  exact ⟨smaller.trans first, smaller.trans second, smaller.trans second, smaller.trans first⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.LinearAlgebra.Coordinates2 (Matrix)

/-- The same saved conversion denominator inherits its actual curve-quadrance floor. -/
private theorem cached_coordinate_denominator {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (coordinates : { value : RationalMap // value = prepared.rationalMap 0 }) (time : Rational)
    (lower : 1 ≤ (curve.denominatorAt time).normSq) (axis : Fin 2) :
    1 ≤ (Point.environment coordinates.val axis).denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  rewrite [coordinates.property, prepared.rationalMap_denominator]
  exact lower

/-- Both original native and physical positional spines retain coordinate denominator floors of one. -/
private theorem position_denominators (quarter : Quadrant) (index : Fin 6) (time : Rational) (axis : Fin 2) :
    1 ≤ (Point.environment ((positionMaps quarter).1.get index) axis).denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) ∧
      1 ≤ (Point.environment ((positionMaps quarter).2.get index) axis).denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) := by
  let saved := positionCoordinates.get quarter
  have outgoing : 1 ≤ ((boundaries.curve quarter 0).denominatorAt time).normSq := by
    rewrite [boundaries.radial_out_curve, Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  have returning : 1 ≤ ((boundaries.curve quarter 2).denominatorAt time).normSq := by
    rewrite [boundaries.radial_in_curve, Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  have chord : 1 ≤ ((chords quarter).denominatorAt time).normSq := by
    rewrite [chord_original, Line.segment_denominator]
    exact (by decide : (1 : Rational) ≤ (1 : Canonical).normSq)
  have axisLower (selected : Quadrant) :
      1 ≤ (Point.environment (radialCoordinates.get selected).val axis).denominator.eval
        (Point.environment (⟨time, 0⟩ : Point Rational)) :=
    cached_coordinate_denominator _ _ time (by rewrite [Line.segment_denominator]; decide) axis
  have originLower : 1 ≤ (Point.environment origin axis).denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := by
    have cases : ∀ axis : Fin 2, axis = 0 ∨ axis = 1 := by decide
    rcases cases axis with rfl | rfl <;>
      change 1 ≤ (Sparse.constant 1 :
        Sparse Rational 2).eval _
    all_goals rewrite [Sparse.eval_constant]; exact Basic.le_refl 1
  have cases : ∀ index : Fin 6, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 := by decide
  rcases cases index with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨cached_coordinate_denominator _ saved.1 time outgoing axis,
      cached_coordinate_denominator _ saved.1 time outgoing axis⟩
  · exact ⟨axisLower quarter, axisLower quarter⟩
  · exact ⟨cached_coordinate_denominator _ saved.2.1 time chord axis,
      cached_coordinate_denominator (preparations.get quarter)
        ⟨Reference.Seams.CutMaps.curveMaps quarter, Reference.Seams.CutMaps.curve_original quarter⟩ time
        (arc_denominator_lower quarter time) axis⟩
  · exact ⟨axisLower (Quadrant.next quarter), axisLower (Quadrant.next quarter)⟩
  · exact ⟨cached_coordinate_denominator _ saved.2.2 time returning axis,
      cached_coordinate_denominator _ saved.2.2 time returning axis⟩
  · exact ⟨originLower, originLower⟩

/-- Literal composition preserves four actual outer denominator floors through the saved positional coordinates. -/
private theorem matrix_composed_denominators (matrix : Matrix (RationalFunction 2)) (position : RationalMap)
    (point : Point Rational) (floor : Rational) (nonnegative : 0 ≤ floor)
    (coordinates : ∀ axis, 1 ≤ (Point.environment position axis).denominator.eval (Point.environment point))
    (outer : MatrixDenominators matrix (position.eval point) floor) :
    MatrixDenominators (Matrix.map (fun coefficient => coefficient.compose (Point.environment position)) matrix)
      point floor :=
  ⟨compose_denominator_floor _ _ _ _ nonnegative coordinates outer.1,
    compose_denominator_floor _ _ _ _ nonnegative coordinates outer.2.1,
    compose_denominator_floor _ _ _ _ nonnegative coordinates outer.2.2.1,
    compose_denominator_floor _ _ _ _ nonnegative coordinates outer.2.2.2⟩

/-- The one saved target coframe has unit raw denominator floors at every actual physical base. -/
private theorem target_coframe_denominators (point : Point Rational) :
    MatrixDenominators caches.1.val point 1 := by
  rewrite [caches.1.property]
  have zero : 1 ≤ (RationalFunction.constant 0 : RationalFunction 2).denominator.eval
      (Point.environment point) := by
    change 1 ≤ (Sparse.constant 1 :
      Sparse Rational 2).eval _
    rewrite [Sparse.eval_constant]
    exact Basic.le_refl 1
  exact ⟨sphere_density_denominator point, zero, zero, sphere_density_denominator point⟩

/-- The actual composed source entry matrices retain their structural quarter-unit floors on unit time. -/
private theorem source_matrix_denominators (quarter : Quadrant) (index : Fin 6) (time : Rational)
    (_lower : 0 ≤ time) (_upper : time ≤ 1) :
    MatrixDenominators ((matrices quarter).1.get index) (⟨time, 0⟩ : Point Rational) (1 / 4) := by
  rewrite [source_matrix]
  exact matrix_composed_denominators _ _ _ _ (by decide)
    (fun axis => (position_denominators quarter index time axis).1)
    (source_action_denominators quarter _)

/-- The actual composed target entry matrices retain their structural unit floors, independently of ray positions. -/
private theorem target_matrix_denominators (quarter : Quadrant) (index : Fin 6) (time : Rational) :
    MatrixDenominators ((matrices quarter).2.get index) (⟨time, 0⟩ : Point Rational) 1 := by
  rewrite [target_matrix]
  exact matrix_composed_denominators _ _ _ _ (by decide)
    (fun axis => (position_denominators quarter index time axis).2) (target_coframe_denominators _)

/-- The two literal action coordinates retain the square of the original common entry floor. -/
private theorem action_denominators (matrix : Matrix (RationalFunction 2)) (coordinates : RationalMap)
    (point : Point Rational) (floor : Rational) (nonnegative : 0 ≤ floor)
    (matrixLower : MatrixDenominators matrix point floor)
    (coordinateLower : ∀ axis, 1 ≤ (Point.environment coordinates axis).denominator.eval (Point.environment point)) :
    floor * floor ≤ (RationalMap.matrixAction matrix coordinates).x.denominator.eval (Point.environment point) ∧
      floor * floor ≤ (RationalMap.matrixAction matrix coordinates).y.denominator.eval (Point.environment point) := by
  have product (input : RationalFunction 2) (axis : Fin 2)
      (lower : floor ≤ input.denominator.eval (Point.environment point)) :
      floor ≤ (RationalFunction.mul input (Point.environment coordinates axis)).denominator.eval
        (Point.environment point) :=
    (show floor = floor * 1 by ring1).trans_le
      (mul_denominator_floor _ _ point floor 1 nonnegative (by decide) lower (coordinateLower axis))
  exact ⟨add_denominator_floor _ _ point floor floor nonnegative nonnegative
      (product _ 0 matrixLower.1) (product _ 1 matrixLower.2.1),
    add_denominator_floor _ _ point floor floor nonnegative nonnegative
      (product _ 0 matrixLower.2.2.1) (product _ 1 matrixLower.2.2.2)⟩

/-- Every actual source-image Horizontal has a genuine uniform denominator quadrance floor of one over 65536. -/
public theorem source_image_denominator (quarter : Quadrant) (index : Fin 6)
    (image : Prepared.MatrixImage ((rays quarter).get index).2 ((matrices quarter).1.get index))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 16) ^ 2 * (1 / 16) ^ 2 ≤ (image.horizontal.curve.denominatorAt time).normSq := by
  have coordinates := cached_coordinate_denominator ((rays quarter).get index).2 image.coordinates time
    (ray_denominator_lower quarter index time)
  have actual := action_denominators _ image.coordinates.val (⟨time, 0⟩ : Point Rational) (1 / 4) (by decide)
    (source_matrix_denominators quarter index time lower upper) coordinates
  have scalar : (1 / 16 : Rational) = (1 / 4) * (1 / 4) := by decide
  have first : 1 / 16 ≤
      (RationalMap.matrixAction ((matrices quarter).1.get index) image.coordinates.val).x.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := scalar.trans_le actual.1
  have last : 1 / 16 ≤
      (RationalMap.matrixAction ((matrices quarter).1.get index) image.coordinates.val).y.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := scalar.trans_le actual.2
  have firstSquare := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 16) first 2
  have lastSquare := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1 / 16) last 2
  exact image.horizontal.denominator_sq_lower time ((1 / 16) ^ 2) ((1 / 16) ^ 2)
    (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _) firstSquare lastSquare

/-- Every actual target-image Horizontal has its genuine uniform unit denominator quadrance floor. -/
public theorem target_image_denominator (quarter : Quadrant) (index : Fin 6)
    (image : Prepared.MatrixImage ((rays quarter).get index).2 ((matrices quarter).2.get index))
    (time : Rational) : 1 ≤ (image.horizontal.curve.denominatorAt time).normSq := by
  have coordinates := cached_coordinate_denominator ((rays quarter).get index).2 image.coordinates time
    (ray_denominator_lower quarter index time)
  have actual := action_denominators _ image.coordinates.val (⟨time, 0⟩ : Point Rational) 1 (by decide)
    (target_matrix_denominators quarter index time) coordinates
  have first : 1 ≤ (RationalMap.matrixAction ((matrices quarter).2.get index) image.coordinates.val).x.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := (by decide : (1 : Rational) = 1 * 1).trans_le actual.1
  have last : 1 ≤ (RationalMap.matrixAction ((matrices quarter).2.get index) image.coordinates.val).y.denominator.eval
      (Point.environment (⟨time, 0⟩ : Point Rational)) := (by decide : (1 : Rational) = 1 * 1).trans_le actual.2
  have firstSquare := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) first 2
  have lastSquare := Arithmetic.pow_le_pow_direct (by decide : (0 : Rational) ≤ 1) last 2
  exact (by decide : (1 : Rational) = 1 ^ 2 * 1 ^ 2).trans_le
    (image.horizontal.denominator_sq_lower time (1 ^ 2) (1 ^ 2)
      (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _) firstSquare lastSquare)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Phi
