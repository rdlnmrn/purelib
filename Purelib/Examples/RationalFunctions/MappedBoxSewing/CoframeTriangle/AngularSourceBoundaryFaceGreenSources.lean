module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryFaceGreen
import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryPairing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.RawRadialCanonicalRawWord

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryPeriod

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundary
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundaryConnectors
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSourceBoundarySewing

import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularSource

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Coframe.Triangle.Raw

import Purelib.Approximation.Gaussian.Coherent.Additive
public import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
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

namespace Coframe.Triangle.Angular.Source.Boundary.FaceGreen

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Geometry.Surfaces.Triangulation.Face
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Raw.Radial.Canonical

/-- Each entry is the same complete original forward raw observation with its original programme index. -/
public def rawObservations (position : Fin 3) :
    (Raw.Boundary.programs.get (Raw.Corners.codes.get position)).Observation :=
  Raw.Boundary.observations.get (Raw.Corners.codes.get position)

/-- Every selected complete observation remains the original corner tuple in the old six-programme bank. -/
private theorem raw_observation_retained (position : Fin 3) :
    HEq (rawObservations position) (Raw.Corners.observations.get position) := by
  refine Fin.cases HEq.rfl (fun next => Fin.cases HEq.rfl (fun last => Fin.cases HEq.rfl
    (fun empty => Fin.elim0 empty) last) next) position

/-- The selected whole output is exactly the old corner observation's saved head. -/
private theorem raw_output (position : Fin 3) : (rawObservations position).output =
    (Raw.Corners.observations.get position).output := by
  refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
    (fun empty => Fin.elim0 empty) last) next) position

/-- The selected geometric sampler is exactly the old corner observation's saved view. -/
private theorem raw_geometric (position : Fin 3) : (rawObservations position).geometric =
    (Raw.Corners.observations.get position).geometric := by
  refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
    (fun empty => Fin.elim0 empty) last) next) position

/-- The bounded signed-corner selector is the exact original coframe occurrence map. -/
private theorem raw_code (position : Fin 3) : Raw.Corners.codes.get position =
    CoframeSources.rawCornerCode position := by
  refine Fin.cases rfl (fun next => Fin.cases rfl (fun last => Fin.cases rfl
    (fun empty => Fin.elim0 empty) last) next) position

/-- The genuine occurrence and reader equations identify the complete original pair certificate type. -/
private theorem raw_pair_type (position : Fin 3) :
    NamedEquivalent
      (CoherentNamed.add (Raw.Corners.observations.get position).output
        ((observations.get (Raw.Corners.codes.get position)).get 3).output).name
      (CoherentNamed.Coherence.exact 0).name =
    NamedEquivalent
      (CoherentNamed.add (CoframeSources.rawHead rawObservations position)
        (CoframeSources.head observations (CoframeSources.rawCornerCode position, 3))).name
      (CoherentNamed.Coherence.exact 0).name :=
  congrArg₂ (fun first last : CoherentNamed => NamedEquivalent (CoherentNamed.add first last).name
    (CoherentNamed.Coherence.exact 0).name)
    ((raw_output position).symm.trans (CoframeSources.rawHead_observation rawObservations position).symm)
    ((congrArg (fun code : Fin 6 => ((observations.get code).get 3).output) (raw_code position)).trans
      (CoframeSources.head_observation observations (CoframeSources.rawCornerCode position, 3)).symm)

/-- Reindex only the already completed raw/left factors, preserving both original observation parents. -/
public def rawPairs : CoframeSources.RawPairs observations rawObservations := .ofFn fun position =>
  Eq.mp (raw_pair_type position) (rawCornerReverseComparisons.get position)

/-- Each selected factor is the complete original paid pair after only its actual occurrence-index transport. -/
private theorem raw_pair_retained (position : Fin 3) : HEq (rawPairs.get position)
    (rawCornerReverseComparisons.get position) := by
  have retained {first last : Type} (same : first = last) (value : first) : HEq (Eq.mp same value) value := by
    cases same
    rfl
  change HEq ((DependentVector.ofFn _).get position) _
  rewrite [DependentVector.ofFn_get]
  exact retained (raw_pair_type position) (rawCornerReverseComparisons.get position)

/-- The original cached head is the exact public raw source reader. -/
private theorem raw_head (position : Fin 3) : RawWord.head position =
    CoframeSources.rawHead rawObservations position :=
  (raw_output position).symm.trans (CoframeSources.rawHead_observation rawObservations position).symm

/-- The original cached geometric view is the exact public raw source reader. -/
private theorem raw_view (position : Fin 3) : RawWord.view position =
    CoframeSources.rawView rawObservations position :=
  (raw_geometric position).symm.trans (CoframeSources.rawView_observation rawObservations position).symm

/-- The original forward whole fold keeps every raw programme observation in its actual cyclic order. -/
public theorem raw_forward_original : RawWord.forwardFolds.value =
    Sum.sumList (CoframeSources.rawWord.map (CoframeSources.rawHead rawObservations)) :=
  RawWord.forwardFolds.value_eq.trans (congrArg Sum.sumList
    (Map.map_congr_left (function := RawWord.head) (other := CoframeSources.rawHead rawObservations)
      (values := CoframeSources.rawWord) (fun position _ => raw_head position)))

/-- The original reverse-order fold changes occurrence order while retaining the same forward programmes. -/
public theorem raw_reverse_original : RawWord.reverseFolds.value =
    Sum.sumList (CoframeSources.rawReverseWord.map (CoframeSources.rawHead rawObservations)) :=
  RawWord.reverseFolds.value_eq.trans (congrArg Sum.sumList
    (Map.map_congr_left (function := RawWord.head) (other := CoframeSources.rawHead rawObservations)
      (values := CoframeSources.rawReverseWord) (fun position _ => raw_head position)))

/-- The forward sampler fold is the same saved geometric fold over the original raw views. -/
public theorem raw_forward_geometric : RawWord.forwardFolds.geometric =
    Sum.geometricList (CoframeSources.rawWord.map (CoframeSources.rawView rawObservations)) :=
  RawWord.forwardFolds.geometric_eq.trans (congrArg Sum.geometricList
    (Map.map_congr_left (function := RawWord.view) (other := CoframeSources.rawView rawObservations)
      (values := CoframeSources.rawWord) (fun position _ => raw_view position)))

/-- The reverse sampler fold retains the same original view cache at every reversed occurrence. -/
public theorem raw_reverse_geometric : RawWord.reverseFolds.geometric =
    Sum.geometricList (CoframeSources.rawReverseWord.map (CoframeSources.rawView rawObservations)) :=
  RawWord.reverseFolds.geometric_eq.trans (congrArg Sum.geometricList
    (Map.map_congr_left (function := RawWord.view) (other := CoframeSources.rawView rawObservations)
      (values := CoframeSources.rawReverseWord) (fun position _ => raw_view position)))

/-- Only the missing signed-word payment is constructed from the same three saved raw/left factors and folds. -/
public def rawCompared : NamedEquivalent cornerOutput.name (CoherentNamed.neg RawWord.forwardFolds.value).name :=
  CoframeSources.raw_corners_compared observations rawObservations rawPairs
    RawWord.forwardFolds.value RawWord.reverseFolds.value cornerOutput
    raw_forward_original raw_reverse_original rfl RawWord.forwardFolds.geometric RawWord.reverseFolds.geometric
    raw_forward_geometric raw_reverse_geometric RawWord.forwardFolds.relation RawWord.reverseFolds.relation

/-- The six terminal sources consume the old Green factor and the completed actual raw-word factor without replay. -/
@[expose] public def terminalRaw : NamedEquivalent Period.output.name RawWord.forwardFolds.value.name :=
  CoframeSources.raw_compared localGreen observations zeros Connectors.faceMeanings sideZeros
    Sewing.outerOutput Period.output Period.leftOutput cornerOutput
    outer_original terminal_original left_original rfl
    (some areaZero) (some sewing) none (some Period.split)
    rawObservations rawPairs RawWord.forwardFolds.value RawWord.reverseFolds.value
    raw_forward_original raw_reverse_original RawWord.forwardFolds.geometric RawWord.reverseFolds.geometric
    raw_forward_geometric raw_reverse_geometric RawWord.forwardFolds.relation RawWord.reverseFolds.relation
    (some compared) (some rawCompared)

/-- The actual whole comparison is exactly the cached two-factor branch with its paid double-negation removal. -/
private theorem terminal_raw_original : terminalRaw =
    compared.trans ((coherentNeg_respects cornerOutput (CoherentNamed.neg RawWord.forwardFolds.value)
      rawCompared).trans (coherent_doubleNeg RawWord.forwardFolds.value).symm) :=
  CoframeSources.raw_compared_saved localGreen observations zeros Connectors.faceMeanings sideZeros
    Sewing.outerOutput Period.output Period.leftOutput cornerOutput
    outer_original terminal_original left_original rfl
    (some areaZero) (some sewing) none (some Period.split)
    rawObservations rawPairs RawWord.forwardFolds.value RawWord.reverseFolds.value
    raw_forward_original raw_reverse_original RawWord.forwardFolds.geometric RawWord.reverseFolds.geometric
    raw_forward_geometric raw_reverse_geometric RawWord.forwardFolds.relation RawWord.reverseFolds.relation
    compared rawCompared

end Coframe.Triangle.Angular.Source.Boundary.FaceGreen

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
