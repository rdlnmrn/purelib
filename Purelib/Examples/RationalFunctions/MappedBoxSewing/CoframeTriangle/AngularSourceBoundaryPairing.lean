module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Angular

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadial

import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle

import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Point.Basic
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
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

namespace Coframe.Triangle.Angular.Source.Boundary

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

/-- The old forward raw programme admits its same whole edge through the retained polynomial identity. -/
private theorem rawCornerAdmitted (position : Fin 3) : (Raw.Corners.sources.get position).program.Admits
    (fun time => (⟨Path.turning ((whole (Raw.Corners.codes.get position)).edges 3)
      ((whole (Raw.Corners.codes.get position)).edges 3).derivatives 1 time, 0⟩ : Canonical)) :=
  (Raw.Corners.original_admitted position).congr (fun time _ _ =>
    congrArg (fun edge => (⟨Path.turning edge edge.derivatives 1 time, 0⟩ : Canonical))
      (Raw.Corners.edge_original position))

/-- One missing paid corner pairing keeps the original forward raw and signed left programme observations. -/
public def rawCornerReverseCompared (position : Fin 3) : NamedEquivalent
    (CoherentNamed.add (Raw.Corners.observations.get position).output
      ((observations.get (Raw.Corners.codes.get position)).get 3).output).name
      (CoherentNamed.Coherence.exact 0).name :=
  Grid.WholeSides.left_reverse_output_zero_ofObservations (whole (Raw.Corners.codes.get position))
    (images.get (Raw.Corners.codes.get position)) (image_original _)
    (firsts.get (Raw.Corners.codes.get position)) (first_equations _)
    (norms.get (Raw.Corners.codes.get position)) (forms.get (Raw.Corners.codes.get position))
    (form_original _) 1 (by decide)
    (fun point _inside => norm_defined _ (⟨point.re, point.im⟩ : Point Rational))
    (norm_nonzero _) (fun point _inside => (norm_value _ (⟨point.re, point.im⟩ : Point Rational)).trans (by
      let image := (images.get (Raw.Corners.codes.get position)).eval (⟨point.re, point.im⟩ : Point Rational)
      change image.x * image.x + image.y * image.y = image.x * image.x + 1 * image.y * image.y
      ring1))
    (Raw.Corners.sources.get position).program ((programs.get (Raw.Corners.codes.get position)).get 3)
    (rawCornerAdmitted position) (left (Raw.Corners.codes.get position))
    (Raw.Corners.observations.get position) ((observations.get (Raw.Corners.codes.get position)).get 3)

/-- Only the three absent corner pairing controllers are retained once, outside the actual word consumer. -/
@[expose] public def rawCornerReverseComparisons : DependentVector fun position : Fin 3 => NamedEquivalent
    (CoherentNamed.add (Raw.Corners.observations.get position).output
      ((observations.get (Raw.Corners.codes.get position)).get 3).output).name
      (CoherentNamed.Coherence.exact 0).name := .ofFn rawCornerReverseCompared

/-- Each completed factor is exactly its same genuine geometry-to-reversal constructor. -/
private theorem rawCornerReverseComparison_original (position : Fin 3) :
    rawCornerReverseComparisons.get position = rawCornerReverseCompared position :=
  DependentVector.ofFn_get _ position

/-- The forward source keeps its exact old preparation and complete observation, without a new line owner. -/
private theorem rawCornerParents_retained (position : Fin 3) :
    Raw.Radial.segmentObservation position = Raw.Corners.observations.get position ∧
      HEq (Raw.Radial.segmentPreparation position) (Raw.Corners.preparations.get position) :=
  ⟨Raw.Radial.segmentObservation_retained position, Raw.Radial.segmentPreparation_retained position⟩

end Coframe.Triangle.Angular.Source.Boundary

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
