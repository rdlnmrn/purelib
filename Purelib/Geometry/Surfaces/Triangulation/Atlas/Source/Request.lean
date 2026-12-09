module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces
public import Purelib.Approximation.Gaussian.Equivalence.Observation
public import Purelib.Approximation.Gaussian.Observation.Transcript
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Requested quantitative atlas source readings

The same assembled source and retained Euler-period target keep independent
chronological recordings. Actual requests refine each saved state once;
existing finite comparison records compare their retained cached readings.
The visible radii and selected tail samples pay the original squared target.
Physical coverage and area interpretation are separate.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence.Observation (Reading)
open Purelib.Approximation.Gaussian.Observation.Source (Recording)
open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Bounds

/-- Reserve a strict visible radius budget for each original independently recorded reading. -/
@[expose] def readingRequest (request : Request) : Request :=
  Request.ofPositive (request.targetSq / 8 / 8)
    (Quarter.eighth_pos
      (Quarter.eighth_pos request.positive))

/-- Two genuine request results retain their distinct original process owners and chronological parents. -/
abbrev RequestResults (left right : CoherentNamed)
    (leftPrevious : Recording left.name.process left.name.state)
    (rightPrevious : Recording right.name.process right.name.state) (request : Request) :=
  Recording.RequestResult leftPrevious (readingRequest request) ×
    Recording.RequestResult rightPrevious (readingRequest request)

/-- Adopt supplied request results before refining only the two missing original chronological sources. -/
def prepareRequestResults (left right : CoherentNamed)
    (leftPrevious : Recording left.name.process left.name.state)
    (rightPrevious : Recording right.name.process right.name.state) (request : Request)
    (cached : Option (RequestResults left right leftPrevious rightPrevious request)) :
    RequestResults left right leftPrevious rightPrevious request :=
  match cached with
  | some retained => retained
  | none => ⟨leftPrevious.prepareRequest (readingRequest request),
      rightPrevious.prepareRequest (readingRequest request)⟩

/-- A complete original two-request cache is returned literally. -/
theorem prepareRequestResults_saved (left right : CoherentNamed)
    (leftPrevious : Recording left.name.process left.name.state)
    (rightPrevious : Recording right.name.process right.name.state) (request : Request)
    (retained : RequestResults left right leftPrevious rightPrevious request) :
    prepareRequestResults left right leftPrevious rightPrevious request (some retained) = retained := by rfl

/-- Original request results and one existing finite reading comparison retain the paid total squared error.

The comparison keeps both original readings, based views, selected sample
indices, samples, residual and bound. The two chronological request results
retain the independent histories and exact enclosures used by that bound.
-/
abbrev Requests (left right : CoherentNamed)
    (leftPrevious : Recording left.name.process left.name.state)
    (rightPrevious : Recording right.name.process right.name.state) (request : Request) :=
  (results : RequestResults left right leftPrevious rightPrevious request) ×
    {comparison : Equivalence.Observation.Comparison
      (Reading.ofObservation left results.1.snapshot.state results.1.snapshot.observation)
      (Reading.ofObservation right results.2.snapshot.state results.2.snapshot.observation) (request.targetSq / 8) //
      comparison.bound < request.targetSq}

namespace Requests

variable {left right : CoherentNamed}
    {leftPrevious : Recording left.name.process left.name.state}
    {rightPrevious : Recording right.name.process right.name.state} {request : Request}

/-- Read both same retained chronological request results without refining either process again. -/
@[expose] def results (completed : Requests left right leftPrevious rightPrevious request) :
    RequestResults left right leftPrevious rightPrevious request := completed.1

/-- Read the same finite comparison, including both independent sample indices and cached numerical readings. -/
@[expose] def comparison (completed : Requests left right leftPrevious rightPrevious request) :
    Equivalence.Observation.Comparison
      (Reading.ofObservation left completed.results.1.snapshot.state completed.results.1.snapshot.observation)
      (Reading.ofObservation right completed.results.2.snapshot.state completed.results.2.snapshot.observation)
      (request.targetSq / 8) := completed.2.val

/-- The actual original reading residual pays the caller's original positive squared allowance. -/
theorem accurate (completed : Requests left right leftPrevious rightPrevious request) :
    Norm.Basic.normSq completed.comparison.residual < request.targetSq :=
  completed.comparison.residual_le.trans_lt completed.2.property

/-- The selected original tail samples pay their separate comparison budget at their actual independent indices. -/
theorem samples_accurate (completed : Requests left right leftPrevious rightPrevious request) :
    Norm.Basic.normSq (completed.comparison.leftSample - completed.comparison.rightSample) < request.targetSq / 8 := by
  rewrite [completed.comparison.leftSample_eq, completed.comparison.rightSample_eq]
  exact completed.comparison.tail.close (Nat.le_refl _) (Nat.le_refl _)

/-- Both actual recorded enclosures pay the visible budgets used in the total comparison estimate. -/
theorem enclosures_accurate (completed : Requests left right leftPrevious rightPrevious request) :
    completed.results.1.occurrence.reply.radiusSq < request.targetSq / 8 / 8 ∧
      completed.results.2.occurrence.reply.radiusSq < request.targetSq / 8 / 8 := by
  constructor
  · have paid := completed.results.1.occurrence.accurate
    rewrite [completed.results.1.questionEq] at paid
    exact paid
  · have paid := completed.results.2.occurrence.accurate
    rewrite [completed.results.2.questionEq] at paid
    exact paid

end Requests

/-- A saved request result's cached ball pays its exact original reading budget. -/
private theorem request_radius {original : CoherentNamed}
    {previous : Recording original.name.process original.name.state} {request : Request}
    (result : Recording.RequestResult previous (readingRequest request)) :
    (Reading.ofObservation original result.snapshot.state result.snapshot.observation).radius <
      request.targetSq / 8 / 8 := by
  have paid := result.occurrence.accurate
  rewrite [result.questionEq] at paid
  have same : result.occurrence.reply = result.snapshot.observation.ball :=
    congrArg Observation.Source.Occurrence.reply result.occurrenceEq
  exact Eq.mp (congrArg (fun ball => ball.radiusSq < request.targetSq / 8 / 8) same) paid

/-- Compare the same two paid cached readings with the original controller and finite radius budget. -/
def compareRequests {left right : CoherentNamed}
    {leftPrevious : Recording left.name.process left.name.state}
    {rightPrevious : Recording right.name.process right.name.state} {request : Request}
    (equivalent : Equivalence.NamedEquivalent left.name right.name)
    (results : RequestResults left right leftPrevious rightPrevious request) :
    Requests left right leftPrevious rightPrevious request := by
  let leftReading := Reading.ofObservation left results.1.snapshot.state results.1.snapshot.observation
  let rightReading := Reading.ofObservation right results.2.snapshot.state results.2.snapshot.observation
  let comparison := Equivalence.Observation.Comparison.build leftReading rightReading equivalent
    (request.targetSq / 8) (Quarter.eighth_pos request.positive)
  have paid : comparison.bound < request.targetSq := by
    rewrite [comparison.bound_eq]
    have leftPaid := request_radius results.1
    have rightPaid := request_radius results.2
    have estimate := Order.Arithmetic.add_lt_add_right_direct
      (Order.Arithmetic.mul_lt_mul_of_pos_left_direct (Cast.Order.natCast_pos_direct (n := 16) (by decide))
        (Order.Arithmetic.add_lt_add_direct leftPaid rightPaid)) (4 * (request.targetSq / 8))
    have scalar : 16 * (request.targetSq / 8 / 8 + request.targetSq / 8 / 8) + 4 * (request.targetSq / 8) =
        request.targetSq := by
      have nonzeroEight : (8 : Rational) ≠ 0 :=
        (Cast.Order.natCast_pos_direct (n := 8) (by decide)).ne'
      have first := Field.div_mul_cancel_of_ne (request.targetSq / 8) 8 nonzeroEight
      have last := Field.div_mul_cancel_of_ne request.targetSq 8 nonzeroEight
      have polynomial (small : Rational) :
          16 * (small + small) + 4 * (small * 8) = (small * 8) * 8 := by ring1
      exact (congrArg (fun tail =>
        16 * (request.targetSq / 8 / 8 + request.targetSq / 8 / 8) + 4 * tail) first.symm).trans
          ((polynomial (request.targetSq / 8 / 8)).trans ((congrArg (fun tail => tail * 8) first).trans last))
    exact Eq.mp (congrArg (fun upper =>
      16 * (leftReading.radius + rightReading.radius) + 4 * (request.targetSq / 8) < upper) scalar) estimate
  exact ⟨results, ⟨comparison, paid⟩⟩

/-- The paid comparison retains both supplied chronological request results literally. -/
theorem compareRequests_results {left right : CoherentNamed}
    {leftPrevious : Recording left.name.process left.name.state}
    {rightPrevious : Recording right.name.process right.name.state} {request : Request}
    (equivalent : Equivalence.NamedEquivalent left.name right.name)
    (results : RequestResults left right leftPrevious rightPrevious request) :
    (compareRequests equivalent results).results = results := by rfl

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold Corner CornerEnumeration)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {parameter : Rational}

section Assembly

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Column (LinkInputs)
open Purelib.Approximation.Gaussian.Arithmetic

universe u

variable {Ambient : Type u}
  {chartInputs : VectorData FaceData faceCount} {vertices : Fin vertexCount → Ambient}
  {commonPoints : VectorData (Point Rational) vertexCount}
  {commonPosition : Fin vertexCount → Point Rational → Ambient}
  {maps : Corner owner → RationalMap} {expressions : ∀ corner, RationalMap.Expressions (maps corner)}
  {mapAdmitted : ∀ corner : Corner owner, (expressions corner).Admitted
    ((chartInputs corner.face).points corner.position)}
  {mapData : ∀ corner, RationalMap.Differential (expressions corner)
    ((chartInputs corner.face).points corner.position) (mapAdmitted corner)}
  {nativeMetrics : Corner owner → Field}
  {sourceAdmitted : ∀ corner : Corner owner, (nativeMetrics corner).Admitted
    ((chartInputs corner.face).points corner.position)}
  {sourceData : ∀ corner, Field.Differential (nativeMetrics corner)
    ((chartInputs corner.face).points corner.position) (sourceAdmitted corner)}
  {metrics : Fin vertexCount → Field}
  {commonAdmitted : ∀ vertex, (metrics vertex).Admitted (commonPoints vertex)}
  {commonData : ∀ vertex, Field.Differential (metrics vertex) (commonPoints vertex) (commonAdmitted vertex)}
  {native : ∀ corner, Metric.Sector (sourceData corner).form}
  {column : Vertex.Column (points := fun corner => (chartInputs corner.face).points corner.position)
      (vertices := vertices) (commonPoints := commonPoints)
    (commonPosition := commonPosition) (mapData := mapData) (sourceData := sourceData)
    (commonData := commonData) (native := native)}

/-- Derive a requested finite comparison from the genuine assembled atlas sources and retain its controller.

The returned pair retains the original assembly comparison as data beside
its request callback, so construction precedes every callback execution.
Each call adopts existing exact request results or
advances its two independent original recordings once. The original
observation comparison pays the supplied squared tolerance using those
same cached readings; no model stages are identified and no coverage
or physical interpretation is asserted.
-/
@[noinline] def assemble_requests {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (family : LinkInputs.Family column surface)
    (headOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerHead index = cornerHead faces ((orders vertex).corners[index.val]'index.isLt))
    (viewOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerView index = cornerView faces ((orders vertex).corners[index.val]'index.isLt))
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (facePeriods : ∀ face, NamedEquivalent (faces face).word.period.periodView.1.name period.name)
    (vertexPeriods : ∀ vertex, NamedEquivalent (family vertex).sources.periodHead.name period.name)
    (vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner))
    (cachedBalance : Option (Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold))
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn fun face : Fin faceCount => face))
    (curvatureViews intrinsicViews : Fin faceCount → GeometricApproximation)
    (curvatureFold : Additive.Sum.ObservedFold (fun face => (faces face).curvatureHead) curvatureViews
      (List.ofFn fun face : Fin faceCount => face))
    (intrinsicFold : Additive.Sum.ObservedFold (fun face => (faces face).intrinsicHead) intrinsicViews
      (List.ofFn fun face : Fin faceCount => face))
    (sideInventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (outerSides : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) surface.incidence.boundaryCorners)
    (reversals : SideReversals faces surface.incidence.internalCornerPairs)
    (defects : LinkInputs.Defects family half) (defectViews boundaryViews : Fin vertexCount → GeometricApproximation)
    (defectFold : Additive.Sum.ObservedFold defects.val defectViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (boundaryVertices : Additive.Sum.ObservedFold (fun vertex => (family vertex).boundaryHead) boundaryViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (output : CoherentNamed)
    (outputOriginal : output = CoherentNamed.add (CoherentNamed.add curvatureFold.value outerSides.value)
      boundaryVertices.value) (target : CoherentNamed)
    (targetOriginal : target = Additive.Multiple.intMultiple owner.eulerCharacteristic period) :
    Equivalence.NamedEquivalent output.name target.name ×
      (∀ (leftPrevious : Recording output.name.process output.name.state)
        (rightPrevious : Recording target.name.process target.name.state) (request : Request),
        Option (RequestResults output target leftPrevious rightPrevious request) →
          Requests output target leftPrevious rightPrevious request) :=
  let equivalent := assemble surface enumeration faces family headOriginal viewOriginal half period twiceHalf
    facePeriods vertexPeriods vertexFold faceFold cachedBalance excesses excessViews excessFold
    curvatureViews intrinsicViews curvatureFold intrinsicFold sideInventory outerSides reversals
    defects defectViews boundaryViews defectFold boundaryVertices output outputOriginal
  let retained : Equivalence.NamedEquivalent output.name target.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => Equivalence.NamedEquivalent output.name head.name)
      targetOriginal) equivalent
  ⟨retained, fun leftPrevious rightPrevious request cached =>
    compareRequests retained (prepareRequestResults output target leftPrevious rightPrevious request cached)⟩

namespace Faces

/-- Actual mixed-face assembly retains its derived source comparison and pays original chronological requests.

Both original face construction routes use the same corner, seam and
source-fold engines. The resulting controller is built once before its
callback adopts saved request results or advances the two original
recordings. Physical region meanings and multiplicity remain separate.
-/
@[noinline] def assemble_requests {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (faces : Fin faceCount → FaceInputs parameter)
    (family : LinkInputs.Family column surface)
    (headOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerHead index = cornerHead faces ((orders vertex).corners[index.val]'index.isLt))
    (viewOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerView index = cornerView faces ((orders vertex).corners[index.val]'index.isLt))
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (facePeriods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (vertexPeriods : ∀ vertex, NamedEquivalent (family vertex).sources.periodHead.name period.name)
    (vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner))
    (cachedBalance : Option (Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold))
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn fun face : Fin faceCount => face))
    (curvatureViews intrinsicViews : Fin faceCount → GeometricApproximation)
    (curvatureFold : Additive.Sum.ObservedFold (fun face => (faces face).curvatureHead) curvatureViews
      (List.ofFn fun face : Fin faceCount => face))
    (intrinsicFold : Additive.Sum.ObservedFold (fun face => (faces face).intrinsicHead) intrinsicViews
      (List.ofFn fun face : Fin faceCount => face))
    (sideInventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (outerSides : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) surface.incidence.boundaryCorners)
    (reversals : SideReversals faces surface.incidence.internalCornerPairs)
    (defects : LinkInputs.Defects family half) (defectViews boundaryViews : Fin vertexCount → GeometricApproximation)
    (defectFold : Additive.Sum.ObservedFold defects.val defectViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (boundaryVertices : Additive.Sum.ObservedFold (fun vertex => (family vertex).boundaryHead) boundaryViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (output : CoherentNamed)
    (outputOriginal : output = CoherentNamed.add (CoherentNamed.add curvatureFold.value outerSides.value)
      boundaryVertices.value) (target : CoherentNamed)
    (targetOriginal : target = Additive.Multiple.intMultiple owner.eulerCharacteristic period) :
    Equivalence.NamedEquivalent output.name target.name ×
      (∀ (leftPrevious : Recording output.name.process output.name.state)
        (rightPrevious : Recording target.name.process target.name.state) (request : Request),
        Option (RequestResults output target leftPrevious rightPrevious request) →
          Requests output target leftPrevious rightPrevious request) :=
  let equivalent := assemble surface enumeration faces family headOriginal viewOriginal half period twiceHalf
    facePeriods vertexPeriods vertexFold faceFold cachedBalance excesses excessViews excessFold
    curvatureViews intrinsicViews curvatureFold intrinsicFold sideInventory outerSides reversals
    defects defectViews boundaryViews defectFold boundaryVertices output outputOriginal
  let retained : Equivalence.NamedEquivalent output.name target.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => Equivalence.NamedEquivalent output.name head.name)
      targetOriginal) equivalent
  ⟨retained, fun leftPrevious rightPrevious request cached =>
    compareRequests retained (prepareRequestResults output target leftPrevious rightPrevious request cached)⟩

/-- Retained mixed-face readings derive the same source total before its original chronological requests.

The original word rows feed the cache-adopting physical assembly once.
Its retained comparison then serves the existing request callback, which
adopts completed results before advancing either original recording.
-/
@[noinline] def assemble_requests_from {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (faces : Fin faceCount → FaceInputs parameter) (rows : Readings faces)
    (family : LinkInputs.Family column surface)
    (headOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerHead index = cornerHead faces ((orders vertex).corners[index.val]'index.isLt))
    (viewOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerView index = cornerView faces ((orders vertex).corners[index.val]'index.isLt))
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (facePeriods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (vertexPeriods : ∀ vertex, NamedEquivalent (family vertex).sources.periodHead.name period.name)
    (vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices)
    (faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner))
    (cachedBalance : Option (Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold))
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn fun face : Fin faceCount => face))
    (curvatureViews intrinsicViews : Fin faceCount → GeometricApproximation)
    (curvatureFold : Additive.Sum.ObservedFold (fun face => (faces face).curvatureHead) curvatureViews
      (List.ofFn fun face : Fin faceCount => face))
    (intrinsicFold : Additive.Sum.ObservedFold (fun face => (faces face).intrinsicHead) intrinsicViews
      (List.ofFn fun face : Fin faceCount => face))
    (sideInventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (outerSides : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) surface.incidence.boundaryCorners)
    (reversals : SideReversals faces surface.incidence.internalCornerPairs)
    (defects : LinkInputs.Defects family half) (defectViews boundaryViews : Fin vertexCount → GeometricApproximation)
    (defectFold : Additive.Sum.ObservedFold defects.val defectViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (boundaryVertices : Additive.Sum.ObservedFold (fun vertex => (family vertex).boundaryHead) boundaryViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (output : CoherentNamed)
    (outputOriginal : output = CoherentNamed.add (CoherentNamed.add curvatureFold.value outerSides.value)
      boundaryVertices.value) (target : CoherentNamed)
    (targetOriginal : target = Additive.Multiple.intMultiple owner.eulerCharacteristic period) :
    Equivalence.NamedEquivalent output.name target.name ×
      (∀ (leftPrevious : Recording output.name.process output.name.state)
        (rightPrevious : Recording target.name.process target.name.state) (request : Request),
        Option (RequestResults output target leftPrevious rightPrevious request) →
          Requests output target leftPrevious rightPrevious request) :=
  let equivalent := assemble_from surface enumeration faces rows family headOriginal viewOriginal half period twiceHalf
    facePeriods vertexPeriods vertexFold faceFold cachedBalance excesses excessViews excessFold
    curvatureViews intrinsicViews curvatureFold intrinsicFold sideInventory outerSides reversals
    defects defectViews boundaryViews defectFold boundaryVertices output outputOriginal
  let retained : Equivalence.NamedEquivalent output.name target.name :=
    Eq.mpr (congrArg (fun head : CoherentNamed => Equivalence.NamedEquivalent output.name head.name)
      targetOriginal) equivalent
  ⟨retained, fun leftPrevious rightPrevious request cached =>
    compareRequests retained (prepareRequestResults output target leftPrevious rightPrevious request cached)⟩

end Faces

end Assembly

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

end
