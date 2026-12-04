module

import Purelib.Data.Nat.Order
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceTopMissing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceStationary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Angular

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawBackwards
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontalReversal
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontalAttachment

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceZero

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceHorizontal
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeNorth.AngularSourceBoundary

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.North.Mesh

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
public import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Integration.Program.Gaussian.Reversal
public import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

namespace Coframe.Triangle.Angular.Source.Boundary.Connectors

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum

/-- The original stationary physical source retains its same completed exact-zero coefficient payment. -/
public abbrev stationaryZero := North.Angular.Source.Zero.stationaryMeaning

/-- Both genuine stationary source coefficients pay the first actual adjacent top/bottom pair. -/
private def stationaryPair : NamedEquivalent
    (CoherentNamed.add Stationary.observation.output Stationary.observation.output).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Congruence.coherentAdd_respects _ _ _ _ stationaryZero stationaryZero).trans
    (Add.coherentAdd_zero_right (CoherentNamed.Coherence.exact 0))

/-- The actual North bottom's independent original programme is retained through its own saved zero-source factor. -/
private def northBottomPair : NamedEquivalent
    (CoherentNamed.add Stationary.observation.output
      (North.Angular.Source.Boundary.observations.get 0).output).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Congruence.coherentAdd_respects _ _ _ _ stationaryZero (North.Angular.Source.Zero.meanings.get 0)).trans
    (Add.coherentAdd_zero_right (CoherentNamed.Coherence.exact 0))

/-- Each actual connector payment keeps the descending top followed by its true next original increasing bottom. -/
@[expose] public def Meaning (index : Fin 6) := NamedEquivalent
  (CoherentNamed.add (heads index 2) (heads (JacobianTriangle.successor index) 0)).name
  (CoherentNamed.Coherence.exact 0).name

/-- Retain all six actual adjacent source cancellations, adopting every existing nonstationary payment unchanged. -/
public def meanings : DependentVector Meaning :=
  .cons stationaryPair (.cons northBottomPair
    (.cons North.Angular.Source.Horizontal.Attachment.cancellation
      (.cons (Top.Missing.cancellations.get 0)
        (.cons (Top.Missing.cancellations.get 1) (.cons stationaryPair .nil)))))

/-- The complete connector bank keeps its exact original zero-source and reverse-substitution factor choices. -/
private theorem meanings_original : meanings =
    .cons stationaryPair (.cons northBottomPair
      (.cons North.Angular.Source.Horizontal.Attachment.cancellation
        (.cons (Top.Missing.cancellations.get 0)
          (.cons (Top.Missing.cancellations.get 1) (.cons stationaryPair .nil))))) := by rfl

/-- The old North-top/neighbor payment remains the identical completed controller at its actual occurrence. -/
private theorem north_original : HEq (meanings.get 2)
    North.Angular.Source.Horizontal.Attachment.cancellation := by rfl

/-- Both newly required top reversals keep their identical retained completed cancellation controllers. -/
private theorem missing_original : HEq (meanings.get 3) (Top.Missing.cancellations.get 0) ∧
    HEq (meanings.get 4) (Top.Missing.cancellations.get 1) := ⟨HEq.rfl, HEq.rfl⟩

/-- The genuine reversed stationary programme admits the zero coefficient by its actual signed substitution. -/
private theorem reversed_stationary_admitted : (Raw.Backwards.programs.get 2).Admits
    (fun _ => (0 : Canonical)) := by
  change Stationary.program.reverseParameter.Admits (fun _ => (0 : Canonical))
  apply Stationary.admitted.reverseParameter.congr
  intro time _ _
  apply Basic.ext <;> change -(0 : _) = 0 <;> ring1

/-- Construct only the missing reversed-stationary zero factor using its same saved complete observation. -/
private def reversedStationaryZero : NamedEquivalent (Raw.Backwards.observations.get 2).output.name
    (CoherentNamed.Coherence.exact 0).name :=
  reversed_stationary_admitted.output_equivalent_exact_ofObservation 0 (Raw.Backwards.observations.get 2)

/-- The reversed-stationary factor retains the actual original reverse programme, admission and complete observer. -/
private theorem reversed_zero_original : reversedStationaryZero =
    reversed_stationary_admitted.output_equivalent_exact_ofObservation 0 (Raw.Backwards.observations.get 2) := by rfl

/-- The old North-left and reversed raw stationary heads have their real paid zero-source relation. -/
public def northLeftCompared : NamedEquivalent (heads 2 3).name (Raw.Backwards.lastHead 2).name :=
  stationaryZero.trans reversedStationaryZero.symm

/-- Each left-source relation retains both actual nominal source heads, including the distinct old North-left owner. -/
@[expose]
public def LeftMeaning (index : Fin 6) := NamedEquivalent (heads index 3).name (Raw.Backwards.lastHead index).name

/-- Assemble six index-dependent entries in their original order. -/
public def sixEntries {family : Fin 6 → Type} (first : family 0) (second : family 1)
    (third : family 2) (fourth : family 3) (fifth : family 4) (sixth : family 5) :
    DependentVector family :=
  .cons first (.cons second (.cons third (.cons fourth (.cons fifth (.cons sixth .nil)))))

/-- Non-North lefts retain original heads; North consumes its actual saved/new constant-source factors. -/
@[expose] public def leftMeanings : DependentVector LeftMeaning :=
  sixEntries (NamedEquivalent.refl (heads 0 3).name) (NamedEquivalent.refl (heads 1 3).name)
    northLeftCompared (NamedEquivalent.refl (heads 3 3).name) (NamedEquivalent.refl (heads 4 3).name)
    (NamedEquivalent.refl (heads 5 3).name)

/-- The complete left-source adopter keeps the exact old heads and sole genuinely paid North transport. -/
private theorem leftMeanings_original : leftMeanings =
    .cons (NamedEquivalent.refl (heads 0 3).name) (.cons (NamedEquivalent.refl (heads 1 3).name)
      (.cons northLeftCompared (.cons (NamedEquivalent.refl (heads 3 3).name)
        (.cons (NamedEquivalent.refl (heads 4 3).name)
          (.cons (NamedEquivalent.refl (heads 5 3).name) .nil))))) := by rfl

open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
open Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe
open Purelib.Geometry.Surfaces.Triangulation (Face)
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Vector (DependentVector)

/-- Existing original form admissions read the same complete retained polynomial image coefficients. -/
public theorem actual_coefficients (index : Fin 6) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Box.bottomCoefficient Box.unit ((Angular.forms.get index).get 0) time =
      (⟨Path.turning ((Triangle.whole index).edges 0)
        ((Triangle.whole index).edges 0).derivatives 1 time, 0⟩ : Canonical) ∧
    Box.rightCoefficient Box.unit ((Angular.forms.get index).get 1) time =
      (⟨Path.turning ((Triangle.whole index).edges 1)
        ((Triangle.whole index).edges 1).derivatives 1 time, 0⟩ : Canonical) ∧
    Box.topCoefficient Box.unit ((Angular.forms.get index).get 0) time =
      (⟨Path.turning ((Triangle.whole index).edges 2)
        ((Triangle.whole index).edges 2).derivatives 1 time, 0⟩ : Canonical) ∧
    Box.leftCoefficient Box.unit ((Angular.forms.get index).get 1) time =
      (⟨-Path.turning ((Triangle.whole index).edges 3)
        ((Triangle.whole index).edges 3).derivatives 1 (1 - time), 0⟩ : Canonical) :=
  Grid.WholeSides.angular_coefficients (Triangle.whole index) (Angular.images.get index)
    (Angular.image_original index) (Angular.firsts.get index) (Angular.first_equations index)
    (Angular.norms.get index) (Angular.forms.get index) (Angular.form_original index) 1 (by decide)
    (fun point _ => Angular.norm_defined index ⟨point.re, point.im⟩) (Angular.norm_nonzero index)
    (fun point _ => (Angular.norm_value index ⟨point.re, point.im⟩).trans
      (by dsimp only [Pair.norm]; ring1)) time lower upper

/-- The same original descending top source programmes admit their actual retained image-edge jets. -/
private theorem top_image (index : Fin 6) : ((Boundary.programs.get index).get 2).Admits (fun time =>
    (⟨Path.turning ((Triangle.whole index).edges 2)
      ((Triangle.whole index).edges 2).derivatives 1 time, 0⟩ : Canonical)) :=
  (Boundary.top index).congr (fun time lower upper => (actual_coefficients index time lower upper).2.2.1)

/-- The same original increasing bottom source programmes admit their actual retained image-edge jets. -/
private theorem bottom_image (index : Fin 6) : ((Boundary.programs.get index).get 0).Admits (fun time =>
    (⟨Path.turning ((Triangle.whole index).edges 0)
      ((Triangle.whole index).edges 0).derivatives 1 time, 0⟩ : Canonical)) :=
  (Boundary.bottom index).congr (fun time lower upper => (actual_coefficients index time lower upper).1)

/-- The original six completed connector payments are the exact geometric source bank type. -/
private abbrev cached : CoframeConnectorSources Boundary.observations := meanings

/-- Adopt the entire old paid bank before any individual missing-payment branch is evaluated. -/
public def adopted
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource Boundary.observations index))) :=
  Triangle.original.coframe_connector_sources (⟨0, 0⟩ : Canonical) Triangle.pointMaps
    Triangle.pointMaps_original Coframe.retained.2 Triangle.matrices Triangle.rays Triangle.coordinates
    Triangle.realized (fun selected parameters => (Triangle.matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((Triangle.pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    Triangle.rays_original Triangle.whole 1 (by decide) Boundary.programs top_image bottom_image
    Boundary.observations (some cached) entries

/-- The same original bank, heads and every saved controller survive the general face adopter literally. -/
private theorem adopted_original
    (entries : Unit → DependentVector (fun index => Option (CoframeConnectorSource Boundary.observations index))) :
    adopted entries = meanings :=
  Triangle.original.coframe_connector_sources_some (⟨0, 0⟩ : Canonical) Triangle.pointMaps
    Triangle.pointMaps_original Coframe.retained.2 Triangle.matrices Triangle.rays Triangle.coordinates
    Triangle.realized (fun selected parameters => (Triangle.matrix_value selected parameters).2.trans
      (Coframe.matrix_value ((Triangle.pointMaps selected).eval
        (⟨parameters.re, parameters.im⟩ : Point Rational))).2.symm)
    Triangle.rays_original Triangle.whole 1 (by decide) Boundary.programs top_image bottom_image
    Boundary.observations cached entries

/-- The completed actual face view retains the entire old bank before its optional-entry thunk can run. -/
@[expose] public def faceMeanings : CoframeConnectorSources Boundary.observations :=
  adopted (fun _ => DependentVector.ofFn fun index => some (meanings.get index))

/-- Every original controller remains the exact cached entry after the generic geometric face view. -/
private theorem faceMeanings_original : faceMeanings = meanings := adopted_original _

/-- Each scalar original connector getter keeps its complete old operational value. -/
private theorem faceMeaning_original (index : Fin 6) : faceMeanings.get index = meanings.get index :=
  congrArg (fun bank : CoframeConnectorSources Boundary.observations => bank.get index) faceMeanings_original


end Coframe.Triangle.Angular.Source.Boundary.Connectors

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
