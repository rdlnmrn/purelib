module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path.Source.Word
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Vertex.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Sewing
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Data.List.Map
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Combination

/-!
# Finite-atlas sources from original affine and independent coframe faces

The two actual construction routes retain their original nominal inputs.
The selected route derives each local physical comparison before existing
corner balance and charted seam operations assemble the original sources.
Unit transports, physical coverage and signed cell multiplicity remain
independent evidence.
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

variable {parameter : Rational}

set_option genInjectivity false in
/-- The original affine face or independent coframe face with its actual exterior selection. -/
inductive FaceInputs (parameter : Rational) where
  /-- The original physical source in a common parameter. -/
  | inl (original : CoframeSources.PhysicalInputs parameter)
  /-- The original coframe source with its selected exterior. -/
  | inr {kind : CoframeSources.WordPhysicalInputs.BoundaryKind}
      (original : CoframeSources.WordPhysicalInputs parameter kind)

namespace FaceInputs

open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)

/-- The same original physical metric field. -/
@[expose] def metric (input : FaceInputs parameter) : Field :=
  match input with
  | .inl retained => retained.physicalMetric.metric
  | .inr retained => retained.physicalMetric.metric

/-- The retained first expressions of that same original metric. -/
@[expose] def metricPartials (input : FaceInputs parameter) : Field.Expressions input.metric :=
  match input with
  | .inl retained => retained.physicalMetric.partials
  | .inr retained => retained.physicalMetric.partials

/-- The retained original connection-expression chain. -/
@[expose] def connectionExpressions (input : FaceInputs parameter) :
    Metric.Connection.Expressions input.metric input.metricPartials :=
  match input with
  | .inl retained => retained.physicalMetric.connection
  | .inr retained => retained.physicalMetric.connection

/-- The original determinant-density expression. -/
@[expose] def density (input : FaceInputs parameter) : RationalFunction 2 :=
  match input with
  | .inl retained => retained.physicalMetric.density
  | .inr retained => retained.physicalMetric.density

/-- The same original local determinant factorization. -/
theorem factor (input : FaceInputs parameter) :
    Field.DeterminantFactor.Factorization input.metric parameter input.density :=
  match input with
  | .inl retained => retained.physicalMetric.factor
  | .inr retained => retained.physicalMetric.factor

/-- The three actual original positional side curves. -/
@[expose] def sideCurves (input : FaceInputs parameter) : Fin 3 → RationalCurve :=
  match input with
  | .inl retained => fun position => (retained.sides position).curve
  | .inr retained => fun position => (retained.sides position).curve

/-- The retained differentials of those same original side curves. -/
@[expose] def sideData (input : FaceInputs parameter) : ∀ position, (input.sideCurves position).Differential :=
  match input with
  | .inl retained => fun position => (retained.sides position).data
  | .inr retained => fun position => (retained.sides position).data

/-- The retained original acceleration differentials. -/
@[expose] def accelerations (input : FaceInputs parameter) :
    ∀ position, (input.sideData position).tangentCurve.Differential :=
  match input with
  | .inl retained => fun position => (retained.sides position).acceleration
  | .inr retained => fun position => (retained.sides position).acceleration

/-- The three original intrinsic source programmes. -/
@[expose] def intrinsicPrograms (input : FaceInputs parameter) : Fin 3 → RefinementProgram :=
  match input with
  | .inl retained => fun position => (retained.sides position).intrinsicProgram
  | .inr retained => fun position => (retained.sides position).intrinsicProgram

/-- Their same complete original observations. -/
@[expose] def intrinsicObservations (input : FaceInputs parameter) :
    ∀ position, (input.intrinsicPrograms position).Observation :=
  match input with
  | .inl retained => fun position => (retained.sides position).intrinsicObservation
  | .inr retained => fun position => (retained.sides position).intrinsicObservation

/-- The actual original corner heads at their bounded positions. -/
@[expose] def cornerHead (input : FaceInputs parameter) : Fin 3 → CoherentNamed :=
  match input with
  | .inl retained => retained.cornerHead
  | .inr retained => retained.cornerHead

/-- The same original geometric corner streams. -/
@[expose] def cornerView (input : FaceInputs parameter) : Fin 3 → GeometricApproximation :=
  match input with
  | .inl retained => retained.cornerView
  | .inr retained => retained.cornerView

/-- The complete original corner whole output. -/
@[expose] def cornerSum (input : FaceInputs parameter) : CoherentNamed :=
  match input with
  | .inl retained => retained.cornerSum
  | .inr retained => retained.cornerSum

/-- The whole original corner fold is adopted without recomputing its controller. -/
@[expose] def cornerFold (input : FaceInputs parameter) :
    Additive.Sum.ObservedFold input.cornerHead input.cornerView [0, 1, 2] :=
  match input with
  | .inl retained => retained.cornerFold
  | .inr retained => retained.cornerFold

/-- The same original intrinsic output heads. -/
@[expose] def sideHead (input : FaceInputs parameter) (position : Fin 3) : CoherentNamed :=
  (input.intrinsicObservations position).output

/-- The same original intrinsic geometric streams. -/
@[expose] def sideView (input : FaceInputs parameter) (position : Fin 3) : GeometricApproximation :=
  (input.intrinsicObservations position).geometric

/-- The complete original intrinsic whole output. -/
@[expose] def intrinsicHead (input : FaceInputs parameter) : CoherentNamed :=
  match input with
  | .inl retained => retained.intrinsicHead
  | .inr retained => retained.intrinsicHead

/-- The whole original intrinsic fold is adopted without recomputing its controller. -/
@[expose] def sideFold (input : FaceInputs parameter) :
    Additive.Sum.ObservedFold input.sideHead input.sideView [0, 1, 2] :=
  match input with
  | .inl retained => retained.sideFold
  | .inr retained => retained.sideFold

/-- The same original positive-curvature source output. -/
@[expose] def curvatureHead (input : FaceInputs parameter) : CoherentNamed :=
  match input with
  | .inl retained => retained.curvatureHead
  | .inr retained => retained.curvatureHead

/-- The retained original local half-period head. -/
@[expose] def half (input : FaceInputs parameter) : CoherentNamed :=
  match input with
  | .inl retained => retained.cornerExcess.half
  | .inr retained => retained.cornerExcess.half

/-- The original canonical period output and geometric stream. -/
@[expose] def periodView (input : FaceInputs parameter) : CoherentNamed × GeometricApproximation :=
  match input with
  | .inl retained => retained.word.period.periodView
  | .inr retained => retained.word.periodView

/-- The retained original twice-half controller. -/
@[expose] def twiceHalf (input : FaceInputs parameter) :
    NamedEquivalent (CoherentNamed.add input.half input.half).name input.periodView.1.name :=
  match input with
  | .inl retained => retained.cornerExcess.twiceHalf
  | .inr retained => retained.cornerExcess.twiceHalf

/-- The retained original face-excess head. -/
@[expose] def excessHead (input : FaceInputs parameter) : CoherentNamed :=
  match input with
  | .inl retained => retained.excessHead
  | .inr retained => retained.excessHead

/-- The same original excess subtracts its own half from its original corner whole. -/
theorem excessOriginal (input : FaceInputs parameter) :
    input.excessHead = CoherentNamed.add input.cornerSum (CoherentNamed.neg input.half) := by
  cases input with
  | inl retained => exact retained.cornerExcess.excessOriginal
  | inr retained => exact retained.cornerExcess.excessOriginal

/-- The selected original corner fold retains its same whole head. -/
theorem cornerFold_head (input : FaceInputs parameter) : input.cornerFold.value = input.cornerSum := by
  cases input <;> rfl

/-- The selected original side fold retains its same whole head. -/
theorem sideFold_head (input : FaceInputs parameter) : input.sideFold.value = input.intrinsicHead := by
  cases input <;> rfl

/-- The independent-word route retains its exact original reading vector; the affine route needs no new cache. -/
abbrev Readings (input : FaceInputs parameter) : Type 1 :=
  match input with
  | .inl _ => PUnit
  | .inr retained => retained.word.wordInputs.Readings

/-- Adopt the complete saved face reading cache before selecting or constructing any entry. -/
@[noinline] def prepareReadings (input : FaceInputs parameter) (cached : Option input.Readings) : input.Readings :=
  match cached with
  | some retained => retained
  | none =>
    match input with
    | .inl _ => PUnit.unit
    | .inr retained => retained.word.wordInputs.readings

/-- A saved complete face reading cache is returned literally. -/
theorem prepareReadings_saved (input : FaceInputs parameter) (retained : input.Readings) :
    input.prepareReadings (some retained) = retained := by rfl

/-- The missing independent-word cache is the original word input's reading-vector factory. -/
theorem prepareReadings_word (input : CoframeSources.WordPhysicalInputs parameter) :
    prepareReadings (FaceInputs.inr input : FaceInputs parameter) none = input.word.wordInputs.readings := by rfl

/-- Derive the physical face excess from the same retained original word readings.

The affine route uses its existing operation. The independent-word route
passes the actual saved vector to its original physical source operation;
no entry, source observation or period controller is prepared here.
-/
@[noinline] def curvature_geodesic_excess_from (input : FaceInputs parameter) : input.Readings →
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name :=
  match input with
  | .inl retained => fun _ => retained.curvature_geodesic_excess
  | .inr (kind := .singleton) retained => fun rows => retained.curvature_geodesic_excess_from rows
  | .inr (kind := .grouped) retained => fun rows => retained.curvature_geodesic_excess_grouped_from rows

/-- The independent mixed route consumes exactly the supplied original reading-vector controller. -/
theorem curvature_geodesic_excess_from_word (input : CoframeSources.WordPhysicalInputs parameter)
    (rows : input.word.wordInputs.Readings) :
    curvature_geodesic_excess_from (FaceInputs.inr input : FaceInputs parameter) rows =
      input.curvature_geodesic_excess_from rows := by rfl

/-- The grouped route adopts the same original saved angular readings and grouped physical bank. -/
theorem curvature_geodesic_excess_from_grouped
    (input : CoframeSources.WordPhysicalInputs parameter .grouped) (rows : input.word.wordInputs.Readings) :
    curvature_geodesic_excess_from (FaceInputs.inr input) rows =
      input.curvature_geodesic_excess_grouped_from rows := by rfl

/-- The affine mixed route keeps its original physical controller. -/
theorem curvature_geodesic_excess_from_affine (input : CoframeSources.PhysicalInputs parameter)
    (rows : Readings (FaceInputs.inl input : FaceInputs parameter)) :
    curvature_geodesic_excess_from (FaceInputs.inl input : FaceInputs parameter) rows =
      input.curvature_geodesic_excess := by rfl

/-- Each actual construction route derives its local physical excess from its retained inputs. -/
@[noinline] def curvature_geodesic_excess (input : FaceInputs parameter) :
    NamedEquivalent input.excessHead.name (CoherentNamed.add input.curvatureHead input.intrinsicHead).name :=
  match input with
  | .inl retained => retained.curvature_geodesic_excess
  | .inr (kind := .singleton) retained => retained.curvature_geodesic_excess
  | .inr (kind := .grouped) retained =>
    retained.curvature_geodesic_excess_grouped_from retained.word.wordInputs.readings

end FaceInputs

namespace Faces

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

/-- The original face indices retain each selected route's complete reading cache. -/
abbrev Readings (faces : Fin faceCount → FaceInputs parameter) :=
  DependentVector (fun face => (faces face).Readings)

/-- Optional reading caches retain those same original face indices. -/
abbrev ReadingOptions (faces : Fin faceCount → FaceInputs parameter) :=
  DependentVector (fun face => Option (faces face).Readings)

/-- Adopt a complete family first, otherwise prepare only missing original face reading vectors. -/
@[noinline] def prepareReadings (faces : Fin faceCount → FaceInputs parameter) (options : ReadingOptions faces)
    (cached : Option (Readings faces)) : Readings faces :=
  match cached with
  | some retained => retained
  | none => DependentVector.ofFn (fun face => (faces face).prepareReadings (options.get face))

/-- A saved complete face family is adopted before any per-face projection. -/
theorem prepareReadings_saved (faces : Fin faceCount → FaceInputs parameter) (options : ReadingOptions faces)
    (retained : Readings faces) : prepareReadings faces options (some retained) = retained := by rfl

/-- The missing family stores exactly the original per-face cache-adopting operations once. -/
theorem prepareReadings_none (faces : Fin faceCount → FaceInputs parameter) (options : ReadingOptions faces) :
    prepareReadings faces options none =
      DependentVector.ofFn (fun face => (faces face).prepareReadings (options.get face)) := by rfl

/-- Read an original face's retained physical corner head at the same bounded mesh occurrence. -/
@[expose] def cornerHead (faces : Fin faceCount → FaceInputs parameter)
    (corner : Corner owner) : CoherentNamed := (faces corner.face).cornerHead corner.position

/-- Read the same original corner's retained geometric observation cache. -/
@[expose] def cornerView (faces : Fin faceCount → FaceInputs parameter)
    (corner : Corner owner) : GeometricApproximation := (faces corner.face).cornerView corner.position

/-- Adopt the complete original three-corner fold at its same face's actual mesh occurrences.

Only the finite occurrence indices change. The supplied whole head,
geometric whole and comparison controller remain the original values.
-/
def cornerFold (faces : Fin faceCount → FaceInputs parameter) (face : Fin faceCount) :
    Additive.Sum.ObservedFold (cornerHead (owner := owner) faces) (cornerView faces)
      (Corner.faceEnumeration owner face) :=
  let retained := (faces face).cornerFold
  ⟨retained.value, retained.geometric, retained.relation, retained.value_eq, retained.geometric_eq⟩

/-- Read an original intrinsic side output at the same bounded mesh occurrence. -/
@[expose] def sideHead (faces : Fin faceCount → FaceInputs parameter)
    (corner : Corner owner) : CoherentNamed := (faces corner.face).sideHead corner.position

/-- Read the same original intrinsic side's complete geometric observation cache. -/
@[expose] def sideView (faces : Fin faceCount → FaceInputs parameter)
    (corner : Corner owner) : GeometricApproximation := (faces corner.face).sideView corner.position

/-- Adopt the complete original intrinsic side fold in its actual face occurrence order. -/
def sideFold (faces : Fin faceCount → FaceInputs parameter) (face : Fin faceCount) :
    Additive.Sum.ObservedFold (sideHead (owner := owner) faces) (sideView faces)
      (Corner.faceEnumeration owner face) :=
  let retained := (faces face).sideFold
  ⟨retained.value, retained.geometric, retained.relation, retained.value_eq, retained.geometric_eq⟩

/-- The adopted corner fold retains the literal original whole output. -/
theorem cornerFold_head (faces : Fin faceCount → FaceInputs parameter) (face : Fin faceCount) :
    (cornerFold (owner := owner) faces face).value = (faces face).cornerSum :=
  FaceInputs.cornerFold_head (faces face)

/-- The adopted side fold retains the literal original whole output. -/
theorem sideFold_head (faces : Fin faceCount → FaceInputs parameter) (face : Fin faceCount) :
    (sideFold (owner := owner) faces face).value = (faces face).intrinsicHead :=
  FaceInputs.sideFold_head (faces face)

/-- Two genuine twice-half controllers compare independent original half heads through their retained periods.

The original face period and the chosen total period retain independent
observations and chronological starts. Their supplied period controller
and scalar cancellation compare the half units without an equality of
programmes, outputs, model stages or source owners.
-/
def half_equivalent (face : FaceInputs parameter) (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : NamedEquivalent face.periodView.1.name period.name) :
    NamedEquivalent face.half.name half.name :=
  (Additive.Multiple.half_of_twice face.half face.periodView.1 face.twiceHalf).trans
    ((Product.Congruence.coherentMul_respects face.periodView.1 period
      (CoherentNamed.Coherence.exact (1 / 2)) (CoherentNamed.Coherence.exact (1 / 2))
      periods (NamedEquivalent.refl _)).trans (Additive.Multiple.half_of_twice half period twiceHalf).symm)

/-- An exact cache view retains the same face corner wholes and a chosen common half subtraction. -/
abbrev FaceExcesses (faces : Fin faceCount → FaceInputs parameter) (half : CoherentNamed) :=
  {heads : VectorData CoherentNamed faceCount // ∀ face,
    heads face = CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg half)}

/-- Adopt a complete face-excess bank before constructing only missing common-unit arithmetic.

Each original face's own excess and unit remain in its physical input.
The missing heads subtract the chosen common half from the same retained
corner whole. No source programme, observation or whole fold is replayed.
-/
def prepareFaceExcesses (faces : Fin faceCount → FaceInputs parameter) (half : CoherentNamed)
    (cached : Option (FaceExcesses faces half)) : FaceExcesses faces half :=
  match cached with
  | some retained => retained
  | none => ⟨vectorOfFn (fun face => CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg half)),
      fun face => vectorOfFn_apply _ face⟩

/-- A supplied complete face-excess bank is adopted literally. -/
theorem prepareFaceExcesses_saved (faces : Fin faceCount → FaceInputs parameter)
    (half : CoherentNamed) (retained : FaceExcesses faces half) :
    prepareFaceExcesses faces half (some retained) = retained := by rfl

/-- Transport one derived original physical face comparison to the retained common half unit. -/
private def faceExcess (faces : Fin faceCount → FaceInputs parameter)
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (face : Fin faceCount)
    (localMeaning : NamedEquivalent (faces face).excessHead.name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name) :
    NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name := by
  have units := half_equivalent (faces face) half period twiceHalf (periods face)
  have original : NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg half)).name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent (excesses.val face).name head.name)
      (NamedEquivalent.refl _) (excesses.property face)
  have changed := Sum.Congruence.coherentAdd_respects (faces face).cornerSum (faces face).cornerSum
    (CoherentNamed.neg half) (CoherentNamed.neg (faces face).half) (NamedEquivalent.refl _)
    (Additive.coherentNeg_respects half (faces face).half units.symm)
  have native : NamedEquivalent
      (CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg (faces face).half)).name
      (faces face).excessHead.name :=
    Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent
      (CoherentNamed.add (faces face).cornerSum (CoherentNamed.neg (faces face).half)).name head.name)
      (NamedEquivalent.refl _) (faces face).excessOriginal.symm
  exact original.trans (changed.trans (native.trans localMeaning))

/-- Actual retained face constructions derive their common-unit excess comparisons.

Each original local physical comparison is obtained from its retained
construction inputs. Only the half unit is transported through the
independent original period comparison; the native face's excess,
curvature, intrinsic whole and corner observations remain retained.
-/
def face_excess (faces : Fin faceCount → FaceInputs parameter)
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (face : Fin faceCount) :
    NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name :=
  faceExcess faces half period twiceHalf periods excesses face
    ((faces face).curvature_geodesic_excess)

/-- Derive the common-unit face excess using its same retained original reading vector. -/
def face_excess_from (faces : Fin faceCount → FaceInputs parameter) (rows : Readings faces)
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (face : Fin faceCount) :
    NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name :=
  faceExcess faces half period twiceHalf periods excesses face
    ((faces face).curvature_geodesic_excess_from (rows.get face))

/-- Fold derived local face comparisons through the same original corner balance and whole outputs. -/
private def curvatureExcess {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {surface : Manifold gluing orders} {enumeration : CornerEnumeration surface}
    (faces : Fin faceCount → FaceInputs parameter)
    {half period : CoherentNamed}
    {vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices}
    {faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner)}
    (balance : Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold)
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn (fun face : Fin faceCount => face)))
    (curvatureWhole intrinsicWhole : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).curvatureHead)))
    (intrinsicOriginal : intrinsicWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).intrinsicHead)))
    (localMeaning : ∀ face, NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name) :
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
    localMeaning curvatureWhole intrinsicWhole
    curvatureOriginal intrinsicOriginal

/-- The actual face source inputs derive their same global curvature and intrinsic excess.

The original corner occurrence folds, native periods and all local source
construction inputs remain operands. Independent period controllers supply
the unit transports. The finite corner balance receives only local
comparisons derived here, rather than desired local source meanings.
-/
def curvature_excess {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {surface : Manifold gluing orders} {enumeration : CornerEnumeration surface}
    (faces : Fin faceCount → FaceInputs parameter)
    {half period : CoherentNamed}
    {vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices}
    {faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner)}
    (balance : Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn (fun face : Fin faceCount => face)))
    (curvatureWhole intrinsicWhole : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).curvatureHead)))
    (intrinsicOriginal : intrinsicWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).intrinsicHead))) :
    NamedEquivalent (CoherentNamed.add curvatureWhole intrinsicWhole).name balance.excess.name :=
  curvatureExcess faces balance excesses excessViews excessFold curvatureWhole intrinsicWhole curvatureOriginal
    intrinsicOriginal
    (face_excess faces half period twiceHalf periods excesses)

/-- Fold the actual retained face readings into the same original curvature and intrinsic wholes. -/
def curvature_excess_from {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    {surface : Manifold gluing orders} {enumeration : CornerEnumeration surface}
    (faces : Fin faceCount → FaceInputs parameter) (rows : Readings faces)
    {half period : CoherentNamed}
    {vertexFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) enumeration.vertices}
    {faceFold : Additive.Sum.ObservedFold (cornerHead faces) (cornerView faces) (Corner.faceBlocks owner)}
    (balance : Expression.Source.CornerBalance surface enumeration half period
      (cornerHead faces) (cornerView faces) vertexFold faceFold)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
    (periods : ∀ face, NamedEquivalent (faces face).periodView.1.name period.name)
    (excesses : FaceExcesses faces half) (excessViews : Fin faceCount → GeometricApproximation)
    (excessFold : Additive.Sum.ObservedFold excesses.val excessViews
      (List.ofFn (fun face : Fin faceCount => face)))
    (curvatureWhole intrinsicWhole : CoherentNamed)
    (curvatureOriginal : curvatureWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).curvatureHead)))
    (intrinsicOriginal : intrinsicWhole = Additive.Sum.sumList
      ((List.ofFn (fun face : Fin faceCount => face)).map (fun face => (faces face).intrinsicHead))) :
    NamedEquivalent (CoherentNamed.add curvatureWhole intrinsicWhole).name balance.excess.name :=
  curvatureExcess faces balance excesses excessViews excessFold curvatureWhole intrinsicWhole curvatureOriginal
    intrinsicOriginal
    (face_excess_from faces rows half period twiceHalf periods excesses)

/-- The complete original intrinsic occurrence fold groups into its same retained face-side wholes.

The existing corner-group operation consumes the exact original local
side folds. Both supplied whole heads remain unchanged, and every side
keeps its original face and bounded position.
-/
def intrinsic_inventory (faces : Fin faceCount → FaceInputs parameter)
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
@[expose] def sideProgram (faces : Fin faceCount → FaceInputs parameter)
    (corner : Corner owner) : RefinementProgram := (faces corner.face).intrinsicPrograms corner.position

/-- Read that original programme's complete observation without invoking its observation factory. -/
@[expose] def sideObservation (faces : Fin faceCount → FaceInputs parameter)
    (corner : Corner owner) : (sideProgram faces corner).Observation :=
  (faces corner.face).intrinsicObservations corner.position

/-- Genuine charted reverse-jet inputs retain both original face-side programmes and metric owners. -/
abbrev SideReversals (faces : Fin faceCount → FaceInputs parameter)
    (pairs : List (Corner owner × Corner owner))
    (unitMaps : Geodesic.Source.InternalPair pairs → Rational → Rational := fun _ unit => 1 - unit)
    (unitTangents : Geodesic.Source.InternalPair pairs → Rational → Rational := fun _ _ => -1) :=
  ∀ seam : Geodesic.Source.InternalPair pairs,
    Geodesic.Source.ChartedReversal (faces seam.val.2.face).connectionExpressions
      (faces seam.val.1.face).connectionExpressions (faces seam.val.2.face).factor (faces seam.val.1.face).factor
      ((faces seam.val.1.face).sideData seam.val.1.position) ((faces seam.val.2.face).sideData seam.val.2.position)
      ((faces seam.val.1.face).accelerations seam.val.1.position)
      ((faces seam.val.2.face).accelerations seam.val.2.position)
      0 1 0 1 (sideProgram faces seam.val.1) (sideProgram faces seam.val.2) (unitMaps seam) (unitTangents seam)

/-- Actual retained charted side jets sew the original complete intrinsic inventory to its original outer fold.

Independent source admissions and actual metric/curve jets derive each
internal cancellation. The original incidence permutation, ordered outer
occurrences and both complete folds remain operands; no cancellation or
whole-boundary comparison is supplied as a premise.
-/
def sewn_sides (faces : Fin faceCount → FaceInputs parameter)
    (pairs : List (Corner owner × Corner owner)) (reversals : SideReversals faces pairs)
    (outer : List (Corner owner))
    (incidence : List.Perm (Corner.faceBlocks owner) (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (inventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (boundary : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) outer) :
    NamedEquivalent inventory.value.name boundary.value.name :=
  Geodesic.Source.sewn_of_reversals (sideProgram faces)
    (fun corner => (faces corner.face).sideCurves corner.position)
    (fun corner => (faces corner.face).sideData corner.position)
    (fun corner => (faces corner.face).accelerations corner.position)
    (fun _ => 0) (fun _ => 1) (fun corner => (faces corner.face).metric)
    (fun corner => (faces corner.face).metricPartials)
    (fun corner => (faces corner.face).connectionExpressions)
    (fun corner => (faces corner.face).density) (fun corner => (faces corner.face).factor)
    pairs reversals (sideObservation faces) (Corner.faceBlocks owner) outer incidence inventory.value boundary.value
    (RefinementProgram.observedFold_output (sideProgram faces) (sideObservation faces) _ inventory)
    (RefinementProgram.observedFold_output (sideProgram faces) (sideObservation faces) _ boundary)

/-- Actual descending chart jets sew the original side inventory with their finite parameter payments.

Both original source programmes and all complete observations remain
retained operands. Genuine metric and curve jets derive the signed
coefficient chain; exchanged unit endpoints and finite Taylor bounds
pay the original descending reparameterization comparison.
-/
def sewn_sides_parameterized (faces : Fin faceCount → FaceInputs parameter)
    (pairs : List (Corner owner × Corner owner))
    (unitMaps unitTangents : Geodesic.Source.InternalPair pairs → Rational → Rational)
    (reversals : SideReversals faces pairs unitMaps unitTangents)
    (initial : ∀ seam, unitMaps seam 0 = 1) (terminal : ∀ seam, unitMaps seam 1 = 0)
    (inside : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → 0 ≤ unitMaps seam unit ∧ unitMaps seam unit ≤ 1)
    (tangentBounds displacementBounds remainderBounds : Geodesic.Source.InternalPair pairs → Rational)
    (tangentNonnegative : ∀ seam, 0 ≤ tangentBounds seam)
    (remainderNonnegative : ∀ seam, 0 ≤ remainderBounds seam)
    (tangent_le : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → unitTangents seam unit ^ 2 ≤ tangentBounds seam)
    (displacement : ∀ seam first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMaps seam first - unitMaps seam last) ^ 2 ≤ displacementBounds seam * (first - last) ^ 2)
    (remainder : ∀ seam first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMaps seam first - unitMaps seam last - unitTangents seam last * (first - last)) ^ 2 ≤
        remainderBounds seam * (first - last) ^ 4)
    (outer : List (Corner owner))
    (incidence : List.Perm (Corner.faceBlocks owner) (outer ++ pairs.flatMap (fun pair => [pair.1, pair.2])))
    (inventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (boundary : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) outer) :
    NamedEquivalent inventory.value.name boundary.value.name :=
  Geodesic.Source.sewn_of_parameterized_reversals (sideProgram faces)
    (fun corner => (faces corner.face).sideCurves corner.position)
    (fun corner => (faces corner.face).sideData corner.position)
    (fun corner => (faces corner.face).accelerations corner.position)
    (fun _ => 0) (fun _ => 1) (fun corner => (faces corner.face).metric)
    (fun corner => (faces corner.face).metricPartials)
    (fun corner => (faces corner.face).connectionExpressions)
    (fun corner => (faces corner.face).density) (fun corner => (faces corner.face).factor)
    pairs unitMaps unitTangents reversals initial terminal inside tangentBounds displacementBounds remainderBounds
    tangentNonnegative remainderNonnegative tangent_le displacement remainder (sideObservation faces)
    (Corner.faceBlocks owner) outer incidence inventory.value boundary.value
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
def sewn_sides_of_incidence (faces : Fin faceCount → FaceInputs parameter)
    (checked : Incidence gluing) (reversals : SideReversals faces checked.internalCornerPairs)
    (inventory : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) (Corner.faceBlocks owner))
    (boundary : Additive.Sum.ObservedFold (sideHead faces) (sideView faces) checked.boundaryCorners) :
    NamedEquivalent inventory.value.name boundary.value.name :=
  sewn_sides faces checked.internalCornerPairs reversals checked.boundaryCorners
    checked.corner_occurrence_permutation inventory boundary

/-- Incidence sewing is the same original side-sewing constructor on the exact supplied complete observations. -/
theorem sewn_sides_of_incidence_original (faces : Fin faceCount → FaceInputs parameter)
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

/-- Assemble derived face comparisons through the unchanged vertex, side and corner-balance operations. -/
@[noinline] private def assembleSources {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (surface : Manifold gluing orders) (enumeration : CornerEnumeration surface)
    (faces : Fin faceCount → FaceInputs parameter)
    (family : LinkInputs.Family column surface)
    (headOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerHead index = cornerHead faces ((orders vertex).corners[index.val]'index.isLt))
    (viewOriginal : ∀ vertex (index : Fin (orders vertex).corners.length),
      (family vertex).sources.cornerView index = cornerView faces ((orders vertex).corners[index.val]'index.isLt))
    (half period : CoherentNamed)
    (twiceHalf : NamedEquivalent (CoherentNamed.add half half).name period.name)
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
    (sewnSides : NamedEquivalent sideInventory.value.name outerSides.value.name)
    (defects : LinkInputs.Defects family half) (defectViews boundaryViews : Fin vertexCount → GeometricApproximation)
    (defectFold : Additive.Sum.ObservedFold defects.val defectViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (boundaryVertices : Additive.Sum.ObservedFold (fun vertex => (family vertex).boundaryHead) boundaryViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (output : CoherentNamed)
    (outputOriginal : output = CoherentNamed.add (CoherentNamed.add curvatureFold.value outerSides.value)
      boundaryVertices.value)
    (localMeaning : ∀ face, NamedEquivalent (excesses.val face).name
      (CoherentNamed.add (faces face).curvatureHead (faces face).intrinsicHead).name) :
    NamedEquivalent output.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name := by
  let balance := Expression.Source.prepareCornerBalance surface enumeration half period twiceHalf
    (cornerHead faces) (cornerView faces) vertexFold faceFold cachedBalance
  have intrinsic := intrinsic_inventory faces sideInventory intrinsicFold.value intrinsicFold.value_eq
  have sewn := intrinsic.symm.trans sewnSides
  have facesMeaning := curvatureExcess faces balance excesses excessViews excessFold
    curvatureFold.value intrinsicFold.value curvatureFold.value_eq intrinsicFold.value_eq localMeaning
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
      boundaryVertices.value) :
    NamedEquivalent output.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name :=
  assembleSources surface enumeration faces family headOriginal viewOriginal half period twiceHalf vertexPeriods
    vertexFold
    faceFold cachedBalance excesses excessViews excessFold curvatureViews intrinsicViews curvatureFold
    intrinsicFold sideInventory outerSides
    (sewn_sides_of_incidence faces surface.incidence reversals sideInventory outerSides)
    defects defectViews boundaryViews defectFold
    boundaryVertices output outputOriginal
    (face_excess faces half period twiceHalf facePeriods excesses)

/-- Assemble the original atlas sources using the same retained face reading family.

The independent-word faces consume their actual saved entry vectors.
All original corner, intrinsic, boundary and balance folds remain operands
of the same assembly schema; no local source result is supplied publicly.
-/
@[noinline] def assemble_from {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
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
      boundaryVertices.value) :
    NamedEquivalent output.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name :=
  assembleSources surface enumeration faces family headOriginal viewOriginal half period twiceHalf vertexPeriods
    vertexFold
    faceFold cachedBalance excesses excessViews excessFold curvatureViews intrinsicViews curvatureFold
    intrinsicFold sideInventory outerSides
    (sewn_sides_of_incidence faces surface.incidence reversals sideInventory outerSides)
    defects defectViews boundaryViews defectFold
    boundaryVertices output outputOriginal
    (face_excess_from faces rows half period twiceHalf facePeriods excesses)

/-- Saved face readings and genuine descending charted seams derive the original atlas source total.

The original corner, intrinsic, curvature and boundary folds are adopted
by the same assembly schema. Each paired source uses its actual chart
jets and paid nonlinear unit map; the local face comparison is derived
from the supplied original reading family.
-/
@[noinline] def assemble_parameterized_from {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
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
    (unitMaps unitTangents : Geodesic.Source.InternalPair surface.incidence.internalCornerPairs → Rational → Rational)
    (reversals : SideReversals faces surface.incidence.internalCornerPairs unitMaps unitTangents)
    (initial : ∀ seam, unitMaps seam 0 = 1) (terminal : ∀ seam, unitMaps seam 1 = 0)
    (inside : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → 0 ≤ unitMaps seam unit ∧ unitMaps seam unit ≤ 1)
    (tangentBounds displacementBounds remainderBounds :
      Geodesic.Source.InternalPair surface.incidence.internalCornerPairs → Rational)
    (tangentNonnegative : ∀ seam, 0 ≤ tangentBounds seam)
    (remainderNonnegative : ∀ seam, 0 ≤ remainderBounds seam)
    (tangent_le : ∀ seam unit, 0 ≤ unit → unit ≤ 1 → unitTangents seam unit ^ 2 ≤ tangentBounds seam)
    (displacement : ∀ seam first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMaps seam first - unitMaps seam last) ^ 2 ≤ displacementBounds seam * (first - last) ^ 2)
    (remainder : ∀ seam first last, 0 ≤ first → first ≤ 1 → 0 ≤ last → last ≤ 1 →
      (unitMaps seam first - unitMaps seam last - unitTangents seam last * (first - last)) ^ 2 ≤
        remainderBounds seam * (first - last) ^ 4)
    (defects : LinkInputs.Defects family half) (defectViews boundaryViews : Fin vertexCount → GeometricApproximation)
    (defectFold : Additive.Sum.ObservedFold defects.val defectViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (boundaryVertices : Additive.Sum.ObservedFold (fun vertex => (family vertex).boundaryHead) boundaryViews
      (List.ofFn fun vertex : Fin vertexCount => vertex))
    (output : CoherentNamed)
    (outputOriginal : output = CoherentNamed.add (CoherentNamed.add curvatureFold.value outerSides.value)
      boundaryVertices.value) :
    NamedEquivalent output.name (Additive.Multiple.intMultiple owner.eulerCharacteristic period).name :=
  assembleSources surface enumeration faces family headOriginal viewOriginal half period twiceHalf vertexPeriods
    vertexFold
    faceFold cachedBalance excesses excessViews excessFold curvatureViews intrinsicViews curvatureFold
    intrinsicFold sideInventory outerSides
    (sewn_sides_parameterized faces surface.incidence.internalCornerPairs unitMaps unitTangents reversals
      initial terminal inside tangentBounds displacementBounds remainderBounds tangentNonnegative remainderNonnegative
      tangent_le displacement remainder surface.incidence.boundaryCorners
      surface.incidence.corner_occurrence_permutation sideInventory outerSides)
    defects defectViews boundaryViews defectFold
    boundaryVertices output outputOriginal
    (face_excess_from faces rows half period twiceHalf facePeriods excesses)

end Assembly

end Faces

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source

end
