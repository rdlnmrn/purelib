module

public import Purelib.Examples.Geometry.Sphere.StellarMesh
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams
public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Vertex.Chart
import Purelib.Geometry.Plane.Metric.Field.Pullback
import Purelib.Geometry.Plane.Metric.Field.Pullback.SharedDenominator
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Metric.Admission
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Geometry.Plane.Point.RationalMap.Composition.SharedDenominator
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Reflected
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle.Adjacent
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Tactic.Ring

/-! # Actual directed sphere chart maps on each generated stellar seam -/

namespace Purelib.Examples.Geometry.Sphere.StellarMesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.RationalMap.Composition
open Purelib.Geometry.Plane.Point.Vector (transform_identity)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Atlas
open Purelib.Geometry.Plane.Metric (Field Gram)
open Purelib.Data.Rat.Fraction.Order
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Vector (DependentVector)

/-- Cached partial-derivative banks for the four forward sector-triangle maps. -/
private def toSectorExpressions :
    DependentVector fun quarter : Quadrant => RationalMap.Expressions (Sector.Triangle.toSector quarter) :=
  .ofFn fun quarter => RationalMap.Expressions.ofMap (Sector.Triangle.toSector quarter)

/-- Stereographic metric pullback along one forward sector-triangle map. -/
private def toSectorPullback (quarter : Quadrant) :
    Field.Pullback Stereographic.metric (toSectorExpressions.get quarter) :=
  Field.Pullback.ofMap Stereographic.metric (toSectorExpressions.get quarter)

/-- The composite map from one quadrant's native triangle into the opposite stereographic hemisphere. -/
private def overlapMap (quarter : Quadrant) : RationalMap :=
  Transition.map.compose (Sector.Triangle.toSector quarter)

/-- Cached partial-derivative banks for the four crossed hemisphere overlap maps, evaluated on demand in parallel. -/
private def overlapExpressions :
    Thunk (DependentVector fun quarter : Quadrant => RationalMap.Expressions (overlapMap quarter)) :=
  Thunk.mk fun _ => DependentVector.ofFnParallelWith 4 fun quarter => RationalMap.Expressions.ofMap (overlapMap quarter)

/-- Each forward sector-triangle map is admitted with positive Jacobian determinant on its domain. -/
private theorem toSector_admitted (quarter : Quadrant) (point : Point Rational)
    (domain : Sector.Triangle.Contains quarter point) :
    (toSectorExpressions.get quarter).Admitted point :=
  ⟨Sector.Triangle.toSector_defined quarter point,
    (Sector.Triangle.toSector_determinant_positive quarter (toSectorExpressions.get quarter) point domain).ne'⟩

/-- Equal original hemisphere choices retain exactly the same physical inverse reading. -/
private theorem same_coordinates (first last : Fin 8) (same : first.val < 4 ↔ last.val < 4)
    (point : Point Rational) : Cells.coordinates last (Cells.position first point) = point := by
  rw [Cells.coordinates_original]
  dsimp only [Cells.position]
  by_cases primary : first.val < 4
  · rw [ite_eq_left primary, ite_eq_left (same.mp primary)]
    exact Stereographic.inverse_position point
  · rw [ite_eq_right primary, ite_eq_right (fun yes => primary (same.mpr yes))]
    exact Opposite.inverse_position point

/-- Distinct original hemisphere choices use the rational overlap on the closed-disk intersection. -/
private theorem overlap_coordinates (first last : Fin 8) (different : ¬ (first.val < 4 ↔ last.val < 4))
    (point : Point Rational) (sector : Cells.Contains first point)
    (member : Cells.Region last (Cells.position first point)) :
    Transition.map.Defined point ∧ Transition.map.eval point = Cells.coordinates last (Cells.position first point) := by
  by_cases primary : first.val < 4
  · have opposite : ¬ last.val < 4 := fun yes => different ⟨fun _ => yes, fun _ => primary⟩
    have target := member.1
    dsimp only [Cells.position] at target
    rw [ite_eq_left primary, ite_eq_right opposite] at target
    have original := Stereographic.chart_transition point sector.1 target
    rw [Cells.coordinates_original]
    dsimp only [Cells.position]
    rw [ite_eq_right opposite, ite_eq_left primary]
    exact original
  · have opposite : last.val < 4 := by
      by_cases yes : last.val < 4
      · exact yes
      · exact False.elim (different ⟨fun h => False.elim (primary h), fun h => False.elim (yes h)⟩)
    have target := member.1
    dsimp only [Cells.position] at target
    rw [ite_eq_right primary, ite_eq_left opposite] at target
    have original := Opposite.chart_transition point sector.1 target
    rw [Cells.coordinates_original]
    dsimp only [Cells.position]
    rw [ite_eq_left opposite, ite_eq_right primary]
    exact original

/-- A genuinely crossed hemisphere intersection has positive original squared radius. -/
private theorem overlap_positive (first last : Fin 8) (different : ¬ (first.val < 4 ↔ last.val < 4))
    (point : Point Rational) (sector : Cells.Contains first point)
    (member : Cells.Region last (Cells.position first point)) : Transition.Overlap point := by
  by_cases primary : first.val < 4
  · have opposite : ¬ last.val < 4 := fun yes => different ⟨fun _ => yes, fun _ => primary⟩
    have target := member.1
    dsimp only [Cells.position] at target
    rw [ite_eq_left primary, ite_eq_right opposite] at target
    have equator := Basic.le_antisymm _ _
      ((Stereographic.disk_iff_lower point).mp sector.1) target.2
    have circle := (Stereographic.circle_iff_equator point).mpr equator
    change 0 < radiusSquared.eval (Point.environment point)
    rw [circle]
    decide
  · have opposite : last.val < 4 := by
      by_cases yes : last.val < 4
      · exact yes
      · exact False.elim (different ⟨fun h => False.elim (primary h), fun h => False.elim (yes h)⟩)
    have target := member.1
    dsimp only [Cells.position] at target
    rw [ite_eq_right primary, ite_eq_left opposite] at target
    have equator := Basic.le_antisymm _ _
      target.2 ((Opposite.disk_iff_upper point).mp sector.1)
    have circle := (Opposite.circle_iff_equator point).mpr equator
    change 0 < radiusSquared.eval (Point.environment point)
    rw [circle]
    decide

/-- The genuine original map and its partials select the same saved source or crossed phi row. -/
private def hemisphereProgram (first last : Fin 8) : (map : RationalMap) × RationalMap.Expressions map :=
  let quarter := Cells.quadrant first
  if first.val < 4 ↔ last.val < 4 then
    ⟨Sector.Triangle.toSector quarter, toSectorExpressions.get quarter⟩
  else ⟨overlapMap quarter, overlapExpressions.get.get quarter⟩

/-- The original directed coordinates of the selected hemisphere transition. -/
private abbrev hemisphereMap (first last : Fin 8) : RationalMap := (hemisphereProgram first last).1

/-- Both native charts in the same hemisphere use the original stereographic coordinates. -/
private theorem sameHemisphere_readback (first last : Fin 8) (point : Point Rational)
    (same : first.val < 4 ↔ last.val < 4) :
    (Sector.Triangle.toSector (Cells.quadrant first)).eval point =
      Cells.coordinates last (charts.position first point) := by
  rw [position_readback]
  exact (same_coordinates first last same _).symm

/-- Opposite native charts use the genuine original transition on its covered physical overlap. -/
private theorem crossedHemisphere_readback (first last : Fin 8) (point : Point Rational)
    (inside : (charts.triangles first).Contains point) (member : charts.regions last (charts.position first point))
    (different : ¬ (first.val < 4 ↔ last.val < 4)) :
    let native := (Sector.Triangle.toSector (Cells.quadrant first)).eval point
    Transition.Overlap native ∧
      Transition.map.eval native = Cells.coordinates last (charts.position first point) := by
  let quarter := Cells.quadrant first
  have inSource : Sector.Contains quarter ((Sector.Triangle.toSector quarter).eval point) :=
    (Sector.Triangle.chart quarter).image_mem point (parameter_mem first point inside)
  rw [region_readback, position_readback] at member
  rw [position_readback]
  exact ⟨overlap_positive first last different _ inSource member,
    (overlap_coordinates first last different _ inSource member).2⟩

/-- Both original hemisphere choices read the exact same physical point in the target stereographic coordinates. -/
private theorem hemisphereMap_readback (first last : Fin 8) (point : Point Rational)
    (inside : (charts.triangles first).Contains point) (member : charts.regions last (charts.position first point)) :
    (hemisphereMap first last).Defined point ∧
      (hemisphereMap first last).eval point = Cells.coordinates last (charts.position first point) := by
  let quarter := Cells.quadrant first
  have defined := Sector.Triangle.toSector_defined quarter point
  dsimp only [hemisphereMap, hemisphereProgram]
  by_cases same : first.val < 4 ↔ last.val < 4
  · rw [ite_eq_left same]
    exact ⟨defined, sameHemisphere_readback first last point same⟩
  · rw [ite_eq_right same]
    have crossed := crossedHemisphere_readback first last point inside member same
    have overlap := Transition.map_defined _ crossed.1
    exact ⟨RationalMap.compose_defined _ _ _ defined overlap,
      (RationalMap.compose_eval _ _ _ defined overlap).trans crossed.2⟩

/-- Retain the same native hemisphere transition with its compact common denominator. -/
private def seamHemisphere (first last : Fin 8) :
    {map : RationalMap // map.x.denominator = map.y.denominator ∧
      ∀ point, (charts.triangles first).Contains point → charts.regions last (charts.position first point) →
        map.Defined point ∧ map.eval point = Cells.coordinates last (charts.position first point)} := by
  let quarter := Cells.quadrant first
  let original := Sector.Triangle.toSector quarter
  have shared := Sector.Triangle.toSector_denominators quarter
  by_cases same : first.val < 4 ↔ last.val < 4
  · exact ⟨original, shared, fun point _ _ =>
      ⟨Sector.Triangle.toSector_defined quarter point, sameHemisphere_readback first last point same⟩⟩
  · refine ⟨withSharedDenominator Transition.map original shared,
      withSharedDenominator_denominators Transition.map original shared rfl, fun point inside member => ?_⟩
    have crossed := crossedHemisphere_readback first last point inside member same
    have read := withSharedDenominator_read Transition.map original shared point
      (Sector.Triangle.toSector_defined quarter point) (Transition.map_defined _ crossed.1)
    exact ⟨read.1, read.2.trans crossed.2⟩

/-- The same original face position needs only the identity chart map on an inserted seam. -/
private def selfChange (face : Fin 8) : {map : RationalMap // charts.Overlap face face map} := by
  let map := RationalMap.Affine.ofMatrix Matrix.identity ⟨0, 0⟩
  refine ⟨map, fun point inside _ => ⟨RationalMap.Affine.defined _ _ _, ?_⟩⟩
  have value : map.eval point = point := by
    unfold map
    rewrite [RationalMap.Affine.eval, transform_identity]
    apply Point.ext <;> dsimp only [Purelib.Geometry.Plane.Point.Affine.translationPoint] <;> ring1
  exact value.trans ((charts.chart face).coordinates_position point inside).symm

/-- The reflected original target uses the direct degree-four native transition. -/
private def reflectedChange (first last : Fin 8) (different : ¬ (first.val < 4 ↔ last.val < 4))
    (reflected : Cells.quadrant last = Quadrant.reflected (Cells.quadrant first)) :
    {map : RationalMap // charts.Overlap first last map} := by
  let quarter := Cells.quadrant first
  refine ⟨Sector.Triangle.reflectedTransition quarter, fun point inside member => ?_⟩
  have actual := crossedHemisphere_readback first last point inside member different
  have retained : Cells.Region last (charts.position first point) :=
    Eq.mp (region_readback last (charts.position first point)) member
  have native : Sector.Contains (Cells.quadrant last)
      (Transition.map.eval ((Sector.Triangle.toSector quarter).eval point)) :=
    Eq.mpr (congrArg (Sector.Contains (Cells.quadrant last)) actual.2)
      ((Cells.chart last).coordinates_mem _ retained)
  have read := Sector.Triangle.reflectedTransition_read quarter point actual.1 (reflected ▸ native)
  refine ⟨read.1, read.2.trans ?_⟩
  rw [← reflected, actual.2, coordinates_readback]

/-- Read a compact adjacent map through the same actual stereographic hemisphere. -/
private def adjacentChange (first last : Fin 8) (same : first.val < 4 ↔ last.val < 4) (map : RationalMap)
    (read : ∀ point,
      Sector.Contains (Cells.quadrant last) ((Sector.Triangle.toSector (Cells.quadrant first)).eval point) →
      map.Defined point ∧ map.eval point = (Sector.Triangle.fromSector (Cells.quadrant last)).eval
        ((Sector.Triangle.toSector (Cells.quadrant first)).eval point)) :
    {map : RationalMap // charts.Overlap first last map} := by
  refine ⟨map, fun point _ member => ?_⟩
  have original := sameHemisphere_readback first last point same
  have retained : Cells.Region last (charts.position first point) :=
    Eq.mp (region_readback last (charts.position first point)) member
  have covered : Sector.Contains (Cells.quadrant last) ((Sector.Triangle.toSector (Cells.quadrant first)).eval point) :=
    Eq.mpr (congrArg (Sector.Contains (Cells.quadrant last)) original) ((Cells.chart last).coordinates_mem _ retained)
  have actual := read point covered
  refine ⟨actual.1, actual.2.trans ?_⟩
  rw [original, coordinates_readback]

/-- The general original maps retain the same geometric readback on other chart combinations. -/
private def composeChange (first last : Fin 8) : {map : RationalMap // charts.Overlap first last map} := by
  let target := Cells.quadrant last
  let inverse := Sector.Triangle.fromSector target
  let source := seamHemisphere first last
  refine ⟨withSharedDenominator inverse source.val source.property.1, fun point inside member => ?_⟩
  have prior := source.property.2 point inside member
  have retained : Cells.Region last (charts.position first point) :=
    Eq.mp (region_readback last (charts.position first point)) member
  have native : Sector.Contains target (source.val.eval point) :=
    Eq.mpr (congrArg (Sector.Contains target) prior.2)
      ((Cells.chart last).coordinates_mem _ retained)
  have read := withSharedDenominator_read inverse source.val source.property.1 point prior.1
    (Sector.Triangle.fromSector_defined target _ native)
  refine ⟨read.1, read.2.trans ?_⟩
  rw [prior.2, coordinates_readback]

/-- Construct an original directed sphere chart transition in the native triangle coordinates.

Original adjacent or reflected sphere charts use their exact compact
transition. Other chart pairs use the original maps and target sector
inverse. An inserted seam in one chart uses its identity.
-/
public def chartChange (first last : Fin 8) : {map : RationalMap // charts.Overlap first last map} := by
  by_cases same : first = last
  · subst last
    exact selfChange first
  · let quarter := Cells.quadrant first
    by_cases hemisphere : first.val < 4 ↔ last.val < 4
    · by_cases next : Cells.quadrant last = Quadrant.next quarter
      · refine adjacentChange first last hemisphere (Sector.Triangle.adjacentNext quarter) ?_
        intro point covered
        have read := Sector.Triangle.adjacentNext_read quarter point (next ▸ covered)
        exact ⟨read.1, read.2.trans (by rw [next])⟩
      · by_cases previous : Cells.quadrant last = Sector.Triangle.previousQuadrant quarter
        · refine adjacentChange first last hemisphere (Sector.Triangle.adjacentPrevious quarter) ?_
          intro point covered
          have read := Sector.Triangle.adjacentPrevious_read quarter point (previous ▸ covered)
          exact ⟨read.1, read.2.trans (by rw [previous])⟩
        · exact composeChange first last
    · by_cases reflected : Cells.quadrant last = Quadrant.reflected quarter
      · exact reflectedChange first last hemisphere reflected
      · exact composeChange first last

/-- Read either orientation of every actual seam of any generated sphere mesh. -/
public def seamChanges {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (reverse : Bool) (edge : Fin supplied.owner.internalEdges.length) : supplied.SeamChange edge reverse :=
  chartChange (supplied.seamChart edge reverse) (supplied.seamChart edge (!reverse))

/-- Check the exact actual metric pullback for an original sphere seam with compact denominators.

The actual source edge endpoint and its paired clock image supply the
original map and target-field domains. If the compact coefficient
identities are unresolved, the original literal check can still run.
-/
@[noinline] public def checkedSeamMetric {vertices faces : Nat}
    (supplied : Stellar.Mesh Octahedron.owner charts vertices faces) (edge : Fin supplied.owner.internalEdges.length) :
    Option (PLift (supplied.SeamMetricIdentity edge (seamChanges supplied false edge))) := by
  let forward := seamChanges supplied false edge
  let time : Rational := 0
  let point := supplied.seamPoint edge false time
  let first := supplied.surface.incidence.corner (.interior edge false)
  let last := supplied.surface.incidence.corner (.interior edge true)
  let mateTime := supplied.clock first time
  let paired := supplied.seamPoint edge true mateTime
  have firstTime : 0 ≤ time := by decide +kernel
  have lastTime : time ≤ 1 := by decide +kernel
  have actual := supplied.seamChange_point edge false forward time firstTime lastTime
  change forward.val.Defined point ∧ forward.val.eval point = paired at actual
  have mate := supplied.surface.incidence.mate_internal_corner edge false
  have clock := supplied.clock_bounds first last mate time firstTime lastTime
  have inside : (charts.triangles (supplied.seamChart edge true)).Contains paired :=
    supplied.contained last.face paired
      ((supplied.triangles last.face).edge_contains last.position mateTime clock.1 clock.2)
  let target := supplied.seamChart edge true
  have admitted : (charts.observed target).Defined (forward.val.eval point) := by
    rw [metric_readback, actual.2]
    exact ((Sector.Triangle.compactMetricAdmission (Cells.quadrant target)).admitted
      paired (parameter_mem target paired inside)).1
  exact Field.Pullback.compareShared (charts.observed (supplied.seamChart edge false))
    (charts.observed target) forward.val point actual.1 admitted

/-- The original compact chart and its retained phi pullback have identical Gram readbacks. -/
private theorem compactForm (first : Fin 8) (point : Point Rational)
    (inside : (charts.triangles first).Contains point) :
    (charts.observed first).formAt point = (toSectorPullback (Cells.quadrant first)).source.formAt point := by
  let quarter := Cells.quadrant first
  let expressions := toSectorExpressions.get quarter
  let pullback := toSectorPullback quarter
  have native := parameter_mem first point inside
  let datum := RationalMap.Differential.ofPoint expressions point (toSector_admitted quarter point native)
  have original := pullback.source_admitted datum (Stereographic.metric_admitted datum.image)
  have compact := Sector.Triangle.compactMetric_admitted_on quarter expressions pullback point native
  have identities := Sector.Triangle.source_compact_identities quarter expressions pullback
  rw [metric_readback]
  apply Gram.eq_of_matrix_eq
  apply Matrix.ext
  · exact (identities.1.eval _ original.1.1 compact.1.1).symm
  · exact (identities.2.1.eval _ original.1.2.1 compact.1.2.1).symm
  · exact (identities.2.1.eval _ original.1.2.1 compact.1.2.1).symm
  · exact (identities.2.2.eval _ original.1.2.2 compact.1.2.2).symm

/-- Actual composite partials retain a positive product of the original overlap and phi determinants. -/
private theorem overlap_determinant (quarter : Quadrant) (point : Point Rational)
    (domain : Sector.Triangle.Contains quarter point)
    (overlap : Transition.Overlap ((Sector.Triangle.toSector quarter).eval point)) :
    0 < (overlapExpressions.get.get quarter).determinant.eval (Point.environment point) := by
  have identity := RationalMap.Expressions.determinant_compose Transition.expressions
    (toSectorExpressions.get quarter) (overlapExpressions.get.get quarter) point
    (Sector.Triangle.toSector_defined quarter point) (Transition.map_defined _ overlap)
  exact identity.symm ▸ Arithmetic.mul_pos_direct
    (Transition.determinant_positive _ overlap)
    (Sector.Triangle.toSector_determinant_positive quarter (toSectorExpressions.get quarter) point domain)

/-- The original direct crossed pullback reads the same native form at its genuine chart-domain point. -/
private theorem overlap_form (quarter : Quadrant) (point : Point Rational)
    (overlap : Transition.Overlap ((Sector.Triangle.toSector quarter).eval point)) :
    (toSectorPullback quarter).source.formAt point =
      (Stereographic.metric.formAt ((overlapMap quarter).eval point)).pullback
        (Matrix.RationalFunctions.eval (Point.environment point) (overlapExpressions.get.get quarter).jacobian) := by
  let expressions := toSectorExpressions.get quarter
  let pullback := toSectorPullback quarter
  let partials := overlapExpressions.get.get quarter
  let direct := Field.Pullback.ofMap Stereographic.metric partials
  have mapDomain := Sector.Triangle.toSector_defined quarter point
  have outerDomain := Transition.map_defined _ overlap
  let outerData := RationalMap.Differential.ofPoint Transition.expressions
    ((Sector.Triangle.toSector quarter).eval point) (Transition.admitted _ overlap)
  have forms := Transition.source_form outerData overlap
  have compared := Field.Pullback.source_form_compose_of_metric Transition.pullback pullback direct point
    mapDomain outerDomain (RationalMap.compose_defined _ _ _ mapDomain outerDomain)
    (Stereographic.metric_admitted _).1 (Stereographic.metric_admitted _).1 forms.symm
    (RationalMap.compose_eval _ _ _ mapDomain outerDomain)
    (RationalMap.Expressions.jacobian_compose Transition.expressions expressions partials point mapDomain outerDomain)
  exact compared.trans (direct.source_form point
    (RationalMap.compose_defined _ _ _ mapDomain outerDomain) (Stereographic.metric_admitted _).1)

/-- The two actual kinds of hemisphere overlap retain the original positive determinant and common Gram pullback. -/
private theorem hemisphereMetric (first last : Fin 8) (point : Point Rational)
    (inside : (charts.triangles first).Contains point) (member : Cells.Region last (charts.position first point)) :
    let program := hemisphereProgram first last
    let env := Purelib.Geometry.Plane.Point.environment point
    0 < program.2.determinant.eval env ∧
      (charts.observed first).formAt point =
        (Stereographic.metric.formAt (program.1.eval point)).pullback
          (Matrix.RationalFunctions.eval env program.2.jacobian) := by
  let quarter := Cells.quadrant first
  let native := (Sector.Triangle.toSector quarter).eval point
  have domain := parameter_mem first point inside
  have atCommon : Cells.Region last (Cells.position first native) := (position_readback first point) ▸ member
  have inSource : Sector.Contains quarter native := (Sector.Triangle.chart quarter).image_mem point domain
  have original := compactForm first point inside
  dsimp only [hemisphereProgram]
  by_cases same : first.val < 4 ↔ last.val < 4
  · rw [ite_eq_left same]
    exact ⟨Sector.Triangle.toSector_determinant_positive quarter (toSectorExpressions.get quarter) point domain,
      original.trans ((toSectorPullback quarter).source_form point
        (Sector.Triangle.toSector_defined quarter point) (Stereographic.metric_admitted native).1)⟩
  · rw [ite_eq_right same]
    have overlap := overlap_positive first last same native inSource atCommon
    exact ⟨overlap_determinant quarter point domain overlap,
      original.trans (overlap_form quarter point overlap)⟩

/-- Choose the original hemisphere of the actual checked link's representative for any refined vertex. -/
private def commonFace {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (vertex : Fin vertices) : Fin 8 :=
  supplied.source (supplied.surface.links vertex).first.face

/-- The representative's actual image belongs to its original spherical cell. -/
private theorem representative_mem {vertices faces : Nat}
    (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (vertex : Fin vertices) : Cells.Region (commonFace supplied vertex) (supplied.vertexImage vertex) := by
  let corner := (supplied.surface.links vertex).first
  let face := supplied.source corner.face
  let point := supplied.cornerPoint corner
  have covered := (charts.chart face).image_mem point (supplied.cornerInside corner)
  exact Eq.mp (region_readback face (charts.position face point)) covered

/-- The original representative hemisphere supplies the actual common chart of each generated sphere vertex. -/
private def commonChart {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (vertex : Fin vertices) : supplied.VertexChart vertex :=
  let face := commonFace supplied vertex
  { domain := Cells.Contains face
    region := Cells.Region face
    position := Cells.position face
    coordinates := Cells.coordinates face
    chart := Cells.chart face
    inside := representative_mem supplied vertex
    metric := Stereographic.metric
    expressions := Field.Expressions.ofMetric Stereographic.metric
    admitted := Stereographic.metric_admitted _ }

/-- The actual incident sphere corner maps to the same retained common point with its positive pullback. -/
private def cornerChange {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces)
    (corner : Corner supplied.owner) : Stellar.Mesh.CornerTransition corner (commonChart supplied corner.vertex) := by
  let first := supplied.source corner.face
  let last := commonFace supplied corner.vertex
  let program := hemisphereProgram first last
  let point := supplied.cornerPoint corner
  let common := commonChart supplied corner.vertex
  have transition : Purelib.Geometry.Surfaces.Atlas.Transition (charts.position first) common.coordinates
      (charts.triangles first).Contains common.region program.1 := by
    intro parameter inside member
    change Cells.Region last (charts.position first parameter) at member
    exact hemisphereMap_readback first last parameter inside
      (Eq.mpr (region_readback last (charts.position first parameter)) member)
  have physical : charts.position first point = supplied.vertexImage corner.vertex :=
    supplied.cornerImage_eq_vertexImage corner
  have member : Cells.Region last (charts.position first point) := physical.symm ▸ common.inside
  have domain := supplied.cornerInside corner
  have mapped := transition point domain member
  have metric := hemisphereMetric first last point domain member
  have admission : program.2.Admitted point := ⟨mapped.1, metric.1.ne'⟩
  let datum := RationalMap.Differential.ofPoint program.2 point admission
  have positive : 0 < datum.factor := metric.1.trans_eq datum.factor_original.symm
  have image : program.1.eval point = common.point :=
    mapped.2.trans (congrArg common.coordinates physical)
  refine ⟨program.1, transition, program.2, admission, datum, positive, ?_⟩
  have form : (charts.observed first).formAt point = (common.metric.formAt common.point).pullback datum.jacobian := by
    refine metric.2.trans ?_
    rewrite [datum.jacobian_eq, image]
    rfl
  exact form

/-- Use the original actual coordinate and Gram data for every incident corner of any generated sphere mesh.

The representative chart depends on the checked link of the original mesh
vertex. Both the old octahedral vertices and new interior vertices consume
their own physical points and the same retained hemisphere maps.
-/
public def vertexProgram {vertices faces : Nat} (supplied : Stellar.Mesh Octahedron.owner charts vertices faces) :
    supplied.VertexChartProgram :=
  ⟨commonChart supplied, cornerChange supplied⟩

end Purelib.Examples.Geometry.Sphere.StellarMesh
