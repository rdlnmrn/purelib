module

import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Radial
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Radial
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Family
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Chart.Metric.Family
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Request
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Request
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Period.Seams.ClockOrder
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Program
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar.Quadrature.Program
import Purelib.Calculus.Jet.Progressive.First.Arithmetic
meta import Purelib.Calculus.Jet.Progressive.First.Arithmetic
import Purelib.Calculus.Jet.Progressive.First.Transcendental
meta import Purelib.Calculus.Jet.Progressive.First.Transcendental
import Purelib.Approximation.Gaussian.Name.Coherent
meta import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Comparison
meta import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Period.Comparison
import Purelib.Topology.Surface.Triangulation.Quadrilateral
meta import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Tactic.Ring

/-! # Retained metric outcomes on positively oriented triangular charts -/

namespace TestPurelib.Geometry.StellarChartMetric

open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar

/-- A unit-corner chart with the enclosure's lower anchor in its closed triangle. -/
private def lowerTriangle : Triangle := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- A unit-corner chart with the same enclosure and the lower anchor outside its closed triangle. -/
private def upperTriangle : Triangle := ⟨⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩, by decide +kernel⟩

/-- A varying metric with a nonsquare determinant at the first original vertex. -/
private def varying : Field := ⟨.constant 1, .constant 0, .add (.constant 2) (.coordinate 0)⟩

/-- The constant nonsquare principal-minor field has a depth-zero certificate. -/
private def constant : Field := ⟨.constant 1, .constant 0, .constant 2⟩

/-- The first original coefficient fails positive definiteness at the sampled anchor. -/
private def indefinite : Field := ⟨.constant (-1), .constant 0, .constant 1⟩

/-- The second principal coefficient depends on both original coordinates of the upper triangle. -/
private def upperMetric : Field :=
  ⟨.constant 1, .constant 0, .add (.constant (-1 / 2)) (.add (.coordinate 0) (.coordinate 1))⟩

#guard match lowerTriangle.checkMetric constant 0 with
  | .certified saved => 0 < (lowerTriangle.metricAdmission saved).determinantLower
  | _ => False

#guard match lowerTriangle.checkMetric varying 0 with
  | .inconclusive report => report.unresolved.length > 0
  | _ => False

#guard match lowerTriangle.checkMetric indefinite 0 with
  | .invalid witness _ => witness.point = ⟨0, 0⟩
  | _ => False

#guard match upperTriangle.checkMetric indefinite 0 with
  | .enclosureObstruction witness _ => witness.point = ⟨0, 0⟩
  | _ => False

#guard match upperTriangle.checkMetric upperMetric 0 with
  | .enclosureObstruction witness _ => witness.point = ⟨0, 0⟩
  | _ => False

#guard match upperTriangle.checkRadialMetric constant 0 with
  | .certified saved => 0 < (upperTriangle.radialMetricAdmission saved).determinantLower
  | _ => False

#guard match upperTriangle.checkRadialMetric upperMetric 2 with
  | .inconclusive report => report.unresolved.length > 0
  | _ => False

#guard match upperTriangle.checkRadialMetric indefinite 0 with
  | .invalid witness => upperTriangle.radialMap.eval witness.point = ⟨1, 0⟩
  | _ => False

/-- Two exact affine charts cover the lower and upper parameter triangles of the unit square. -/
private def charts (upper : Field) : Charts 2 (Point Rational) (fun _ => Field) :=
  let triangles := fun face : Fin 2 => if face.val = 0 then lowerTriangle else upperTriangle
  ⟨triangles, fun _ point => point, fun _ point => point, fun face => (triangles face).Contains,
    fun _ => ⟨fun _ inside => inside, fun _ inside => inside, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun face => if face.val = 0 then constant else upper⟩

/-- Both classified rows retain their exact positive lower bounds. -/
private def familyCertified : Bool :=
  let family := charts ⟨.constant 1, .constant 0, .constant 3⟩
  let checked := family.prepareMetric 0
  match checked.2 with
  | .certified paid =>
    let lower := Charts.MetricInspection.chartAdmission family checked.1 paid 0
    let upper := Charts.MetricInspection.chartAdmission family checked.1 paid 1
    decide (lower.determinantLower = 2 ∧ upper.determinantLower = 3)
  | .invalid .. | .inconclusive .. => false

/-- The only unresolved chart keeps its original index and nonempty obligations. -/
private def familyInconclusive : Bool :=
  let checked := (charts upperMetric).prepareMetric 2
  match checked.2 with
  | .inconclusive [pending] _ _ _ =>
    decide (pending.1.val = 1 ∧ 0 < pending.2.unresolved.length)
  | _ => false

/-- The failed upper-chart witness reads back to its actual original parameter vertex. -/
private def familyInvalid : Bool :=
  let family := charts indefinite
  let checked := family.prepareMetric 0
  match checked.2 with
  | .invalid face witness recorded =>
    let point := Charts.MetricInspection.invalidPoint family checked.1 face witness recorded
    decide (face.val = 1 ∧ point.val = ⟨1, 0⟩)
  | .certified .. | .inconclusive .. => false

#guard familyCertified
#guard familyInconclusive
#guard familyInvalid

open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The same lower and upper charts with their vertices ordered by the disk's original corners. -/
private def squareChart (face : Fin 2) : Triangle :=
  if face = 0 then ⟨lowerTriangle.second, lowerTriangle.third, lowerTriangle.first, by decide +kernel⟩
  else upperTriangle

/-- The original disk has the same unit square images and exactly its reversed diagonal clock. -/
private def squareMesh (lower upper : Field) : Mesh Quadrilateral.disk
    (charts := ⟨squareChart, fun _ point => point, fun _ point => point, fun face => (squareChart face).Contains,
      fun _ => ⟨fun _ inside => inside, fun _ inside => inside, fun _ _ => rfl, fun _ _ => rfl⟩,
      fun face => if face.val = 0 then lower else upper⟩) 4 2 :=
  Mesh.initial Quadrilateral.surface (fun _ time => 1 - time)
    (fun _ _ _ _ lower upper => ⟨Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_nonneg_direct upper,
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by decide +kernel)⟩)
    (fun _ _ _ => by decide +kernel)
    (by
      have cases : ∀ first last : Fin 6,
          Quadrilateral.surface.incidence.mate (Corner.ofCode Quadrilateral.disk first) =
            some (Corner.ofCode Quadrilateral.disk last) →
          (first = 0 ∧ last = 5) ∨ (first = 5 ∧ last = 0) := by decide +kernel
      intro first last mates time _ _
      rw [← first.ofCode_code, ← last.ofCode_code] at mates ⊢
      rcases cases first.code last.code mates with ⟨firstCode, lastCode⟩ | ⟨firstCode, lastCode⟩
      · rw [firstCode, lastCode]
        change (⟨(1 - time) * 1 + time * 0, (1 - time) * 0 + time * 1⟩ : Point Rational) =
          ⟨(1 - (1 - time)) * 0 + (1 - time) * 1, (1 - (1 - time)) * 1 + (1 - time) * 0⟩
        apply Point.ext <;> ring1
      · rw [firstCode, lastCode]
        change (⟨(1 - time) * 0 + time * 1, (1 - time) * 1 + time * 0⟩ : Point Rational) =
          ⟨(1 - (1 - time)) * 1 + (1 - time) * 0, (1 - (1 - time)) * 0 + (1 - time) * 1⟩
        apply Point.ext <;> ring1)

open Purelib.RationalFunctions.Multivariate (RationalFunction)

/-- The exact original chart coordinate identity. -/
private def squareIdentity : RationalMap := ⟨.coordinate 0, .coordinate 1⟩

/-- The original identity quotient reads the same parameter everywhere. -/
private theorem squareIdentity_read (point : Point Rational) :
    squareIdentity.Defined point ∧ squareIdentity.eval point = point :=
  ⟨⟨RationalFunction.defined_ofPolynomial _ _, RationalFunction.defined_ofPolynomial _ _⟩,
    Point.ext (RationalFunction.eval_coordinate _ 0) (RationalFunction.eval_coordinate _ 1)⟩

/-- Both submitted coordinate maps are the identity in the original planar square. -/
private def squareChange (lower upper : Field) (reverse : Bool)
    (edge : Fin (squareMesh lower upper).owner.internalEdges.length) :
    (squareMesh lower upper).SeamChange edge reverse :=
  ⟨squareIdentity, fun point _ _ => squareIdentity_read point⟩

open Purelib.Approximation.Gaussian.Observation (Request)

/-- The two original faces and their actual paired metric produce their signed Euler certificate. -/
private def meshPeriodPreparation : Bool :=
  let mesh := squareMesh constant constant
  let saved := mesh.prepareAtlasPeriod 0 (squareChange constant constant false)
  let grid := Quadrature.build 2
  let clock := Quadrature.build 2
  let request := Request.ofPositive 1 (by decide +kernel)
  match saved.request grid clock request with
  | .observed _ _ reading (.paid ..) =>
    let lower := reading.observations.get 0
    let upper := reading.observations.get 1
    decide (saved.face.unresolved = [] ∧ saved.unresolvedSeams = [] ∧
      lower.areaInTurns = 0 ∧ upper.areaInTurns = 0 ∧
      0 < lower.totals.corners ∧ 0 < upper.totals.corners ∧ lower.period = upper.period ∧
      reading.samples.area = 0 ∧ reading.samples.smooth = 0 ∧ reading.samples.corners = reading.samples.total)
  | _ => false

/-- A bad original region field is retained at its actual second face. -/
private def meshPeriodInvalid : Bool :=
  let mesh := squareMesh constant indefinite
  let saved := mesh.prepareAtlasPeriod 0 (squareChange constant indefinite false)
  match saved.face.entries.get 1 with
  | .sources _ (.invalid ..) _ => decide (saved.face.unresolved = [1])
  | _ => false

/-- Two separately admitted fields whose exact overlap differs remain unresolved at the actual diagonal. -/
private def meshSeamInconclusive : Bool :=
  let different : Field := ⟨.constant 1, .constant 0, .constant 3⟩
  let mesh := squareMesh constant different
  let saved := mesh.prepareAtlasPeriod 0 (squareChange constant different false)
  let request := Request.ofPositive 1 (by decide +kernel)
  match saved.request (Quadrature.build 2) (Quadrature.build 2) request with
  | .seam edge _ => decide (edge.val = 0 ∧ saved.face.unresolved = [] ∧ saved.unresolvedSeams = [edge])
  | _ => false

open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces (PeriodSamples)

/-- Two actual selected metrics on the same original mesh use the independent common Euler value. -/
private def meshMetricComparison : Bool :=
  let different : Field := ⟨.constant 1, .constant 0, .constant 3⟩
  let first := (squareMesh constant constant).prepareAtlasPeriod 0 (squareChange constant constant false)
  let last := (squareMesh different different).prepareAtlasPeriod 0 (squareChange different different false)
  let grid := Quadrature.build 2
  let clock := Quadrature.build 2
  let target := Request.ofPositive 4 (by decide +kernel)
  let budget := PeriodSamples.comparisonRequest target
  match first.request grid clock budget, last.request grid clock budget with
  | .observed _ _ before (.paid _ _ _ left), .observed _ _ after (.paid _ _ _ right) =>
    have _accuracy := PeriodSamples.compareMetrics before.samples after.samples target left right
    decide (before.samples.total ≠ after.samples.total ∧
      (before.samples.total - after.samples.total) ^ 2 < target.targetSq)
  | _, _ => false

/-- A coarse finite atlas sample retains its actual residual when it misses a tighter request. -/
private def meshNumericalInconclusive : Bool :=
  let mesh := squareMesh constant constant
  let saved := mesh.prepareAtlasPeriod 0 (squareChange constant constant false)
  let denominator : Rational := (32 : Rational) ^ 4
  have positive : 0 < denominator :=
    Purelib.Data.Rat.Fraction.Order.Arithmetic.pow_pos_direct (by decide +kernel) 4
  let target := Request.ofPositive (1 / denominator)
    (Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct (by decide +kernel) positive)
  match saved.request (Quadrature.build 2) (Quadrature.build 2) target with
  | .observed _ _ reading (.inconclusive allowance _ _) =>
    decide (0 < allowance ∧ allowance = reading.samples.allowance)
  | _ => false

/-- A varying determinant enters the actual signed atlas reading through both original chart metrics. -/
private def meshVarying : Bool :=
  let field : Field :=
    ⟨.constant 1, .constant 0, .add (.constant 2) (.mul (.constant (1 / 16)) (.coordinate 0))⟩
  let mesh := squareMesh field field
  let saved := mesh.prepareAtlasPeriod 1 (squareChange field field false)
  let target := Request.ofPositive 1 (by decide +kernel)
  match saved.readRequested (squareChange field field true) none target with
  | .paid result =>
    let samples := result.reading.samples
    decide (samples.area ≠ 0 ∧ samples.smooth ≠ 0 ∧ samples.corners ≠ 0)
  | _ => false

/-- The original diagonal clock is recovered from the actual chart map and the opposite edge. -/
private def meshSeamClock : Bool :=
  let mesh := squareMesh constant constant
  let edge : Fin mesh.owner.internalEdges.length := ⟨0, by decide +kernel⟩
  let change := squareChange constant constant false edge
  let program := mesh.seamClockProgram edge false change
  let time := Purelib.Data.Gaussian.Cast.Path.ofCoordinate (1 / 3)
  let rates := mesh.prepareSeamClockRates edge false change
  let inverse := mesh.prepareSeamClockRates edge true (squareChange constant constant true edge)
  let original := mesh.seamClockProgram_preimage edge false change (2 / 3) (by decide +kernel) (by decide +kernel)
  decide (program.eval time = ⟨2 / 3, 0⟩ ∧ program.derivativeEval time = ⟨-1, 0⟩ ∧
    original.val = 1 / 3 ∧ 0 < rates.1.floor ∧ 0 < rates.2.slope ∧ 0 < rates.2.remainder ∧
    0 < inverse.1.floor ∧ 0 < inverse.2.slope)

/-- The two original overlap programs prove that the exact paired diagonal clock reverses order. -/
example (first last : Rational) (lower : 0 ≤ first) (upper : last ≤ 1) (ordered : first ≤ last) :
    1 - last ≤ 1 - first := by
  let mesh := squareMesh constant constant
  let edge : Fin mesh.owner.internalEdges.length := ⟨0, by decide +kernel⟩
  let forward := squareChange constant constant false edge
  let backward := squareChange constant constant true edge
  exact mesh.seamClock_nonincreasing (mesh.prepareSeamClockRates edge false forward)
    (mesh.prepareSeamClockRates edge true backward) lower upper ordered

#guard meshPeriodPreparation
#guard meshPeriodInvalid
#guard meshSeamInconclusive
#guard meshMetricComparison
#guard meshNumericalInconclusive
#guard meshVarying
#guard meshSeamClock

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Calculus.Jet.Progressive.First.Provenance (JetData)

/-- The physical graph point retains the exact base coordinates and the height's original jet. -/
private abbrev GraphPoint := Point Rational × JetData

/-- The graph of the coherent exponential uses the genuine named value as its height.

The projected coordinates are retained exactly and the same height program
supplies its horizontal derivative. The vertical derivative is zero.
-/
private def graphPosition (point : Point Rational) : GraphPoint :=
  ⟨point, (JetData.independent (CoherentNamed.Coherence.exact ⟨point.x, 0⟩)).exponential⟩

/-- Two original charts of the named graph with an independently prescribed intrinsic metric.

The intrinsic metric is the constant nonsquare diagonal field in the base
coordinates. It is chosen on the surface and does not use the Euclidean
metric of the ambient graph embedding.
-/
private def graphCharts : Charts 2 GraphPoint (fun _ => Field) :=
  ⟨squareChart, fun _ => graphPosition, fun _ => Prod.fst,
    fun face point => (squareChart face).Contains point.1 ∧ graphPosition point.1 = point,
    fun _ => ⟨fun _ inside => ⟨inside, rfl⟩, fun _ inside => inside.1, fun _ _ => rfl, fun _ inside => inside.2⟩,
    fun _ => constant⟩

/-- The original diagonal pairs exactly equal physical graph points by its checked reverse clock. -/
private def graphMesh : Mesh Quadrilateral.disk graphCharts 4 2 :=
  let planar := squareMesh constant constant
  Mesh.initial Quadrilateral.surface planar.clock planar.clock_bounds planar.clock_endpoints
    (fun first last mates time lo hi => congrArg graphPosition (planar.clock_agrees first last mates time lo hi))

/-- The actual chart inverses make all original parameter transitions the same exact identity. -/
private def graphChange {vertices faces : Nat} (mesh : Mesh Quadrilateral.disk graphCharts vertices faces)
    (reverse : Bool) (edge : Fin mesh.owner.internalEdges.length) : mesh.SeamChange edge reverse :=
  ⟨squareIdentity, fun point _ _ => squareIdentity_read point⟩

/-- Read an original channel of the physical graph point at the actual mesh parameter. -/
private def graphChannel (read : JetData → CoherentNamed) : graphCharts.Coefficient :=
  fun face _ point _ => read (graphCharts.position face point).2

/-- Both original graph jets pay their own certified stage requests at generated child tags. -/
private def graphJets : Bool :=
  let mesh := graphMesh.atDepth 1
  let target := Request.ofPositive 1 (by decide +kernel)
  let check (read : JetData → CoherentNamed) :=
    let source := graphChannel read
    let saved := mesh.requestCoefficient source 0 0 target
    let stage := saved.1.stage
    let later := mesh.readCoefficient source 0 (stage + 1)
    have _paid := saved.2.property (stage + 1) (Nat.le_succ _) later
    decide (0 < stage ∧ 0 < saved.2.val.total ∧ (later.total - saved.2.val.total) ^ 2 < target.targetSq)
  check JetData.value && check JetData.slope

/-- The generated graph cells admit their intrinsic metric and pay the original sewn Gauss–Bonnet reading. -/
private def graphPeriod : Bool :=
  let mesh := graphMesh.atDepth 1
  let saved := mesh.prepareAtlasPeriod 0 (graphChange mesh false)
  let target := Request.ofPositive 1 (by decide +kernel)
  match saved.request (Quadrature.build 2) (Quadrature.build 2) target with
  | .observed _ _ reading (.paid ..) =>
    decide (mesh.owner.eulerCharacteristic = 1 ∧ saved.face.unresolved = [] ∧ saved.unresolvedSeams = [] ∧
      reading.samples.area = 0 ∧ reading.samples.smooth = 0 ∧ 0 < reading.samples.corners)
  | _ => false

/-- The original graph charts select their own bounded period and clock grids through the public reader. -/
private def graphPeriodRequested : Bool :=
  let saved := graphMesh.prepareAtlasPeriod 0 (graphChange graphMesh false)
  let target := Request.ofPositive 1 (by decide +kernel)
  match saved.readRequested (graphChange graphMesh true) none target with
  | .paid result =>
    let samples := result.reading.samples
    decide (graphMesh.surface.interiorVertices.isEmpty = true ∧ graphMesh.owner.eulerCharacteristic = 1 ∧
      samples.area = 0 ∧ samples.smooth = 0 ∧ (samples.total - 1) ^ 2 < target.targetSq)
  | _ => false

#guard graphJets
#guard graphPeriod
#guard graphPeriodRequested

end TestPurelib.Geometry.StellarChartMetric
