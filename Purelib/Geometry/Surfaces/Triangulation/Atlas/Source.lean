module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Source
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Approximation.Gaussian.Arithmetic.Add

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
public import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Combination

/-!
# Original face sources on a finite atlas

Actual local face construction inputs supply curvature and intrinsic source
comparisons. Their original three-corner observations adopt the mesh's own
bounded occurrences. Independent local half units are compared through their
retained period controllers; no chronological source or period is identified.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing Incidence LinkOrder Manifold Corner CornerEnumeration)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Vector (DependentVector)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {parameter : Rational}

/-- Read an original face's retained physical corner head at the same bounded mesh occurrence. -/
@[expose] def cornerHead (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (corner : Corner owner) : CoherentNamed := (faces corner.face).cornerHead corner.position

/-- Read the same original corner's retained geometric observation cache. -/
@[expose] def cornerView (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (corner : Corner owner) : GeometricApproximation := (faces corner.face).cornerView corner.position

/-- Adopt the complete original three-corner fold at its same face's actual mesh occurrences.

Only the finite occurrence indices change. The supplied whole head,
geometric whole and comparison controller remain the original values.
-/
def cornerFold (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter) (face : Fin faceCount) :
    Additive.Sum.ObservedFold (cornerHead (owner := owner) faces) (cornerView faces)
      (Corner.faceEnumeration owner face) :=
  let retained := (faces face).cornerFold
  ⟨retained.value, retained.geometric, retained.relation, retained.value_eq, retained.geometric_eq⟩

/-- Read an original intrinsic side output at the same bounded mesh occurrence. -/
@[expose] def sideHead (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (corner : Corner owner) : CoherentNamed := (faces corner.face).sideHead corner.position

/-- Read the same original intrinsic side's complete geometric observation cache. -/
@[expose] def sideView (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (corner : Corner owner) : GeometricApproximation := (faces corner.face).sideView corner.position

/-- Adopt the complete original intrinsic side fold in its actual face occurrence order. -/
def sideFold (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter) (face : Fin faceCount) :
    Additive.Sum.ObservedFold (sideHead (owner := owner) faces) (sideView faces)
      (Corner.faceEnumeration owner face) :=
  let retained := (faces face).sideFold
  ⟨retained.value, retained.geometric, retained.relation, retained.value_eq, retained.geometric_eq⟩

/-- The adopted corner fold retains the literal original whole output. -/
theorem cornerFold_head (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter) (face : Fin faceCount) :
    (cornerFold (owner := owner) faces face).value = (faces face).cornerSum := by rfl

/-- The adopted side fold retains the literal original whole output. -/
theorem sideFold_head (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter) (face : Fin faceCount) :
    (sideFold (owner := owner) faces face).value = (faces face).intrinsicHead := by rfl

/-- Two genuine twice-half controllers compare independent original half heads through their retained periods.

The original face period and the chosen total period retain independent
observations and chronological starts. Their supplied period controller
and scalar cancellation compare the half units without an equality of
programmes, outputs, model stages or source owners.
-/
def half_equivalent (face : CoframeSources.PhysicalInputs parameter) (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : NamedEquivalent face.word.period.periodView.1.name period.name) :
    NamedEquivalent face.cornerExcess.half.name half.name :=
  (Additive.Multiple.half_of_twice face.cornerExcess.half face.word.period.periodView.1
      face.cornerExcess.twiceHalf).trans
    ((Product.Congruence.coherentMul_respects face.word.period.periodView.1 period
      (CoherentNamed.Coherence.exact (1 / 2)) (CoherentNamed.Coherence.exact (1 / 2))
      periods (NamedEquivalent.refl _)).trans (Additive.Multiple.half_of_twice half period twiceHalf).symm)

/-- An exact cache view retains the same face corner wholes and a chosen common half subtraction. -/
abbrev FaceExcesses (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter) (half : CoherentNamed) :=
  {heads : VectorData CoherentNamed faceCount // ∀ face,
    heads face = CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg half)}

/-- Adopt a complete face-excess bank before constructing only missing common-unit arithmetic.

Each original face's own excess and unit remain in its physical input.
The missing heads subtract the chosen common half from the same retained
corner whole. No source programme, observation or whole fold is replayed.
-/
def prepareFaceExcesses (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter) (half : CoherentNamed)
    (cached : Option (FaceExcesses faces half)) : FaceExcesses faces half :=
  match cached with
  | some retained => retained
  | none => ⟨vectorOfFn (fun face => CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg half)),
      fun face => vectorOfFn_apply _ face⟩

/-- A supplied complete face-excess bank is adopted literally. -/
theorem prepareFaceExcesses_saved (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (half : CoherentNamed) (retained : FaceExcesses faces half) :
    prepareFaceExcesses faces half (some retained) = retained := by rfl

/-- Actual retained face constructions derive their common-unit excess comparisons.

Each original local physical comparison is obtained from its retained
construction inputs. Only the half unit is transported through the
independent original period comparison; the native face's excess,
curvature, intrinsic whole and corner observations remain retained.
-/
def face_excess (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).word.period.periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (face : Fin faceCount) :
    NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name := by
  have units := half_equivalent (faces face) half period twiceHalf (periods face)
  have original : NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg half)).name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent (excesses.val face).name head.name)
      (NamedEquivalent.refl _) (excesses.property face)
  have changed := Sum.Congruence.coherentAdd_respects (faces face).cornerSum (faces face).cornerSum
    (CoherentNamed.neg half) (CoherentNamed.neg (faces face).cornerExcess.half) (NamedEquivalent.refl _)
    (Additive.coherentNeg_respects half (faces face).cornerExcess.half units.symm)
  have native : NamedEquivalent
      (CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg (faces face).cornerExcess.half)).name
      (faces face).excessHead.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent
      (CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg (faces face).cornerExcess.half)).name
        head.name)
      (NamedEquivalent.refl _) (faces face).cornerExcess.excessOriginal.symm
  exact original.trans (changed.trans (native.trans (faces face).curvature_geodesic_excess))

/-- The actual face source inputs derive their same global curvature and intrinsic excess.

The original corner occurrence folds, native periods and all local source
construction inputs remain operands. Independent period controllers supply
the unit transports. The finite corner balance receives only local
comparisons derived here, rather than desired local source meanings.
-/
def curvature_excess {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {surface : Manifold gluing orders} {enumeration : CornerEnumeration surface}
    (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    {half period : CoherentNamed}
    {vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices}
    {faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner)}
    (balance : Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).word.period.periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn (fun face : Fin faceCount => face)))
    (curvatureWhole intrinsicWhole : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).curvatureHead)))
    (intrinsicOriginal : intrinsicWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).intrinsicHead))) :
    NamedEquivalent (CoherentNamed.add curvatureWhole intrinsicWhole).name balance.excess.name := by
  let locals := DependentVector.ofFn (cornerFold (owner := owner) faces)
  have localOriginal (face : Fin faceCount) : excesses.val face =
      CoherentNamed.add (locals.get face).value (CoherentNamed.neg half) :=
    (excesses.property face).trans
      (congrArg (fun head => CoherentNamed.add head (CoherentNamed.neg half))
        ((congrArg (fun fold => fold.value) (DependentVector.ofFn_get (cornerFold (owner := owner) faces) face)).trans
          (cornerFold_head faces face)).symm)
  exact balance.curvature_of_faces locals excesses.val localOriginal excessViews excessFold
    (fun face => (faces face).curvatureHead) (fun face => (faces face).intrinsicHead)
    (face_excess faces half period twiceHalf periods excesses) curvatureWhole intrinsicWhole
    curvatureOriginal intrinsicOriginal

/-- The complete original intrinsic occurrence fold groups into its same retained face-side wholes.

The existing corner-group operation consumes the exact original local
side folds. Both supplied whole heads remain unchanged, and every side
keeps its original face and bounded position.
-/
def intrinsic_inventory (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (inventory : Additive.Sum.ObservedFold (sideHead (owner := owner) faces) (sideView faces)
      (Corner.faceBlocks owner))
    (grouped : CoherentNamed)
    (groupedOriginal : grouped = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).intrinsicHead))) :
    NamedEquivalent inventory.value.name grouped.name := by
  let locals := DependentVector.ofFn (sideFold (owner := owner) faces)
  have heads (face : Fin faceCount) : (locals.get face).value = (faces face).intrinsicHead :=
    (congrArg (fun fold => fold.value) (DependentVector.ofFn_get (sideFold (owner := owner) faces) face)).trans
      (sideFold_head faces face)
  have groupedReadback : grouped = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (locals.get face).value)) :=
    groupedOriginal.trans (congrArg Additive.Sum.sumList (Map.map_congr_left
      (function := fun face => (faces face).intrinsicHead) (other := fun face => (locals.get face).value)
      (values := List.ofFn (fun face : Fin faceCount => face)) (fun face _ => (heads face).symm)))
  exact Expression.Source.corner_groups (Corner.faceEnumeration owner) (sideHead faces) (sideView faces)
    locals inventory.value grouped inventory.value_eq groupedReadback

/-- Read the same original intrinsic programme assigned to a bounded face-side occurrence. -/
@[expose] def sideProgram (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (corner : Corner owner) : RefinementProgram :=
  ((faces corner.face).sides corner.position).intrinsicProgram

/-- Read that original programme's complete observation without invoking its observation factory. -/
@[expose] def sideObservation (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (corner : Corner owner) : (sideProgram faces corner).Observation :=
  ((faces corner.face).sides corner.position).intrinsicObservation

/-- Genuine charted reverse-jet inputs retain both original face-side programmes and metric owners. -/
abbrev SideReversals (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (pairs : List (Corner owner × Corner owner)) :=
  ∀ seam : Geodesic.Source.InternalPair pairs,
    Geodesic.Source.ChartedReversal (faces seam.val.2.face).physicalMetric.connection
      (faces seam.val.1.face).physicalMetric.connection (faces seam.val.2.face).physicalMetric.factor
      (faces seam.val.1.face).physicalMetric.factor
      ((faces seam.val.1.face).sides seam.val.1.position).data
      ((faces seam.val.2.face).sides seam.val.2.position).data
      ((faces seam.val.1.face).sides seam.val.1.position).acceleration
      ((faces seam.val.2.face).sides seam.val.2.position).acceleration
      0 1 0 1 (sideProgram faces seam.val.1) (sideProgram faces seam.val.2)

/-- Actual retained charted side jets sew the original complete intrinsic inventory to its original outer fold.

Independent source admissions and actual metric/curve jets derive each
internal cancellation. The original incidence permutation, ordered outer
occurrences and both complete folds remain operands; no cancellation or
whole-boundary comparison is supplied as a premise.
-/
def sewn_sides (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (pairs : List (Corner owner × Corner owner)) (reversals : SideReversals faces pairs)
    (outer : List (Corner owner))
    (incidence : List.Perm (Corner.faceBlocks owner) (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (inventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (boundary : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) outer) :
    NamedEquivalent inventory.value.name boundary.value.name :=
  Geodesic.Source.sewn_of_reversals (sideProgram faces)
    (fun corner => ((faces corner.face).sides corner.position).curve)
    (fun corner => ((faces corner.face).sides corner.position).data)
    (fun corner => ((faces corner.face).sides corner.position).acceleration)
    (fun _ => 0) (fun _ => 1) (fun corner => (faces corner.face).physicalMetric.metric)
    (fun corner => (faces corner.face).physicalMetric.partials)
    (fun corner => (faces corner.face).physicalMetric.connection)
    (fun corner => (faces corner.face).physicalMetric.density)
    (fun corner => (faces corner.face).physicalMetric.factor)
    pairs reversals (sideObservation faces) (Corner.faceBlocks owner) outer incidence inventory.value boundary.value
    (RefinementProgram.observedFold_output (sideProgram faces) (sideObservation faces) _ inventory)
    (RefinementProgram.observedFold_output (sideProgram faces) (sideObservation faces) _ boundary)

section Incidence

variable {gluing : Gluing owner}

/-- Checked original incidence sews the complete intrinsic source inventory to its raw boundary-bank fold.

The retained tables derive the face-to-boundary/internal-corner permutation.
Actual charted side reversals supply the two independent metric and curve
chains. Both original complete folds and all programme observations remain
operands; no permutation or source-cancellation comparison is an input.
-/
def sewn_sides_of_incidence (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (checked : Incidence gluing) (reversals : SideReversals faces checked.internalCornerPairs)
    (inventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (boundary : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) checked.boundaryCorners) :
    NamedEquivalent inventory.value.name boundary.value.name :=
  sewn_sides faces checked.internalCornerPairs reversals checked.boundaryCorners
    checked.corner_occurrence_permutation inventory boundary

/-- Incidence sewing is the same original side-sewing constructor on the exact supplied complete observations. -/
theorem sewn_sides_of_incidence_original (faces : Fin faceCount → CoframeSources.PhysicalInputs parameter)
    (checked : Incidence gluing) (reversals : SideReversals faces checked.internalCornerPairs)
    (inventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (boundary : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) checked.boundaryCorners) :
    sewn_sides_of_incidence faces checked reversals inventory boundary =
      sewn_sides faces checked.internalCornerPairs reversals checked.boundaryCorners
        checked.corner_occurrence_permutation inventory boundary := by rfl

end Incidence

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

/-- Actual face, vertex and charted-seam constructions derive the original atlas source total.

Face construction methods derive curvature and intrinsic excess, genuine
closed or open vertex inputs derive the original boundary heads, and
the original incidence tables select the charted reversals and outer
side fold. Literal occurrence bindings adopt the same saved corner
observations in both orders. The chosen total period compares independent
native units through their retained controllers. All whole folds and the
optional complete corner balance are adopted without source replay;
physical coverage and area-programme interpretation remain separate.
-/
@[noinline] def assemble {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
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
      boundaryVertices.value) :
    NamedEquivalent output.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name := by
  let balance := Expression.Source.prepareCornerBalance surface enumeration half period twiceHalf
    (cornerHead faces) (cornerView faces) vertexFold faceFold cachedBalance
  have intrinsic := intrinsic_inventory faces sideInventory intrinsicFold.value intrinsicFold.value_eq
  have sewn := intrinsic.symm.trans (sewn_sides_of_incidence faces surface.incidence reversals
    sideInventory outerSides)
  have facesMeaning := curvature_excess faces balance twiceHalf facePeriods excesses excessViews excessFold
    curvatureFold.value intrinsicFold.value curvatureFold.value_eq intrinsicFold.value_eq
  have physical := (Sum.Congruence.coherentAdd_respects curvatureFold.value curvatureFold.value
    outerSides.value intrinsicFold.value (NamedEquivalent.refl _) sewn.symm).trans facesMeaning
  let locals := DependentVector.ofFn
    (LinkInputs.cornerFold family (cornerHead faces) (cornerView faces) headOriginal viewOriginal)
  have localOriginal (vertex : Fin vertexCount) : defects.val vertex = CoherentNamed.add
      (Additive.Multiple.intMultiple (Expression.unitWeight (orders := orders) vertex) half)
      (CoherentNamed.neg (locals.get vertex).value) :=
    (defects.property vertex).trans
      (congrArg (fun head => CoherentNamed.add
        (Additive.Multiple.intMultiple (Expression.unitWeight (orders := orders) vertex) half)
        (CoherentNamed.neg head))
          ((congrArg (fun fold => fold.value) (DependentVector.ofFn_get
            (LinkInputs.cornerFold family (cornerHead faces) (cornerView faces) headOriginal viewOriginal)
              vertex)).trans
              (LinkInputs.cornerFold_original family (cornerHead faces) (cornerView faces)
                headOriginal viewOriginal vertex).1).symm)
  have defectsMeaning := balance.defect_of_vertices locals defects.val localOriginal defectViews defectFold
  have boundaryMeaning := (LinkInputs.boundary_sum family half period twiceHalf vertexPeriods defects
    defectViews boundaryViews defectFold boundaryVertices).symm.trans defectsMeaning
  have combined := (Sum.Congruence.coherentAdd_respects (CoherentNamed.add curvatureFold.value outerSides.value)
    balance.excess boundaryVertices.value balance.defect physical boundaryMeaning).trans
      (Add.coherentAdd_comm balance.excess balance.defect)
  have total : NamedEquivalent (CoherentNamed.add balance.defect balance.excess).name balance.total.name :=
    Eq.ndrec (motive := fun head : CoherentNamed =>
      NamedEquivalent (CoherentNamed.add balance.defect balance.excess).name head.name)
        (NamedEquivalent.refl _) balance.total_original.symm
  exact Eq.mpr (congrArg (fun head : CoherentNamed =>
    NamedEquivalent head.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name) outputOriginal)
      (combined.trans (total.trans balance.meaning))

end Assembly

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

end
