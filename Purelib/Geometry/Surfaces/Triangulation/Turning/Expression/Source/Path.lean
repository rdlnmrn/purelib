module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Path
public import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source

/-!
# Operational sources on the independently constructed Euler reference

The original total expression and its actual independently scanned path stay
retained. Its geometric closing law supplies one complete common endpoint
anchor. Genuine source production follows that same signed refinement, and
the independent corner enumeration derives its actual period coefficient.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold CornerEnumeration)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Geometry.Rational.Polygon.Turning.Realization renaming Refinement → CoordinateRefinement
open Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement renaming Sources → RefinementSources
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
  {inputs : VectorData FaceData faceCount} {surface : Manifold gluing orders}
  {realization : Triangulation.Realization surface inputs} {parameter : Rational}

/-- An exact view retains the original total expression, its actual path and both literal constructor readbacks. -/
abbrev Reference (common : CommonParameter realization.bank parameter) :=
  (value : Expression realization.bank) ×
    {actual : CoordinateRefinement.TurnPath common.positive Direction.one (value.evaluate common) //
      value = Expression.totalContribution (orders := orders) ∧ actual = Expression.path common value Direction.one}

/-- Materialize only the missing original total reference expression and its independently scanned path once. -/
def reference (common : CommonParameter realization.bank parameter) : Reference common :=
  let value : Expression realization.bank := Expression.totalContribution (orders := orders)
  let actual := Expression.path common value Direction.one
  ⟨value, actual, rfl, rfl⟩

namespace Reference

variable {common : CommonParameter realization.bank parameter}

/-- Read the same original retained signed contribution expression. -/
abbrev value (actual : Reference common) := actual.1

/-- Read the same original independently scanned reference path without replaying its construction. -/
abbrev path (actual : Reference common) := actual.2.val

/-- Adopt the original planar reference's expression and path pointers without constructing either again. -/
def ofPlanar {positions : VectorData (Point Rational) vertexCount} {form : Gram Rational}
    (original : PlanarReference surface positions form) : Reference original.common :=
  ⟨original.expression, original.path, original.expression_eq, original.path_eq⟩

/-- The independent original corner enumeration proves closure of the same retained total reference path. -/
theorem terminal (actual : Reference common) (enumeration : CornerEnumeration surface) :
    actual.path.terminal = Direction.one :=
  (congrArg (fun path => path.terminal) actual.2.property.2).trans
    ((congrArg (fun value => (Expression.path common value Direction.one).terminal)
      actual.2.property.1).trans (Expression.total_path_terminal common enumeration Direction.one))

/-- The same actual reference scanner reads the independently constructed original Euler characteristic. -/
theorem crossings (actual : Reference common) (enumeration : CornerEnumeration surface) :
    actual.path.original.crossings = owner.eulerCharacteristic :=
  (congrArg (fun path => path.original.crossings) actual.2.property.2).trans
    ((congrArg (fun value => (Expression.path common value Direction.one).original.crossings)
      actual.2.property.1).trans (Expression.total_path_crossings common enumeration))

/-- Transport only the true terminal index of the original retained reference to its actual initial ray. -/
def closedPath (actual : Reference common) (enumeration : CornerEnumeration surface) :
    CoordinateRefinement common.positive (Direction.one : Direction parameter) Direction.one actual.path.points :=
  actual.path.original.cast rfl (actual.terminal enumeration)

/-- The closed index transport retains the complete original independent scanner count. -/
private theorem closedPath_crossings_proof (actual : Reference common) (enumeration : CornerEnumeration surface) :
    (actual.closedPath enumeration).crossings = actual.path.original.crossings :=
  CoordinateRefinement.crossings_cast rfl (actual.terminal enumeration) actual.path.original

/-- The same closed reference cache has the independent Euler scanner integer. -/
theorem closedPath_crossings (actual : Reference common) (enumeration : CornerEnumeration surface) :
    (actual.closedPath enumeration).crossings = owner.eulerCharacteristic :=
  (closedPath_crossings_proof actual enumeration).trans (actual.crossings enumeration)

set_option genInjectivity false in
/-- Actual source data retain one complete endpoint anchor and both original source-tree and observation payloads. -/
structure Observation (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation) where
  /-- The complete endpoint observation anchored at the included positive-real ray. -/
  anchor : Diamond.Source.Endpoint.Observation canonical period Direction.one
  /-- The materialized source tree over the closed original reference path. -/
  sources : RefinementSources canonical period false (actual.closedPath enumeration) anchor anchor
  /-- The prepared source observation over that same closed reference path and source tree. -/
  observation : RefinementSources.Observation (canonical := canonical) (period := period) (negative := false)
    (actual.closedPath enumeration) sources

/-- Produce sources on the same original closed reference with a supplied complete endpoint observation.

Only the missing source tree and its observation are constructed. The
original expression, independent path, canonical data and complete anchor
remain the actual supplied parents of the resulting tuple.
-/
def observeOfAnchor (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period Direction.one) :
    Observation actual enumeration canonical period :=
  let retained := actual.closedPath enumeration
  let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
    (negative := false) retained anchor anchor
  let observed := RefinementSources.prepare canonical period periodOutput periodGeometric quarterHeads quartersOriginal
    (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) retained sources
  ⟨anchor, sources, observed⟩

/-- The supplied anchor and complete produced source tuple retain their original constructor equation. -/
private theorem observeOfAnchor_original_proof (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period Direction.one) :
    observeOfAnchor actual enumeration canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal anchor =
    (let retained := actual.closedPath enumeration
     let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
       (negative := false) retained anchor anchor
     let observed := RefinementSources.prepare canonical period periodOutput periodGeometric
       quarterHeads quartersOriginal
       (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) retained sources
     ⟨anchor, sources, observed⟩) := rfl

/-- Read the complete original closed-reference source tuple for every supplied input. -/
theorem observeOfAnchor_original (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period Direction.one) :
    observeOfAnchor actual enumeration canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal anchor =
    (let retained := actual.closedPath enumeration
     let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
       (negative := false) retained anchor anchor
     let observed := RefinementSources.prepare canonical period periodOutput periodGeometric
       quarterHeads quartersOriginal
       (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) retained sources
     ⟨anchor, sources, observed⟩) :=
  observeOfAnchor_original_proof actual enumeration canonical period periodOutput periodGeometric
    quarterHeads quartersOriginal anchor

/-- The closed-reference source producer retains its same supplied complete endpoint observation. -/
theorem observeOfAnchor_anchor (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output)
    (anchor : Diamond.Source.Endpoint.Observation canonical period Direction.one) :
    (observeOfAnchor actual enumeration canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal anchor).anchor = anchor :=
  congrArg (fun value : Observation actual enumeration canonical period => value.anchor)
    (observeOfAnchor_original actual enumeration canonical period periodOutput periodGeometric
      quarterHeads quartersOriginal anchor)

/-- Materialize genuine sources on the same closed original reference using one shared complete endpoint anchor. -/
def observe (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    Observation actual enumeration canonical period :=
  let anchor := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads quartersOriginal Direction.one
  observeOfAnchor actual enumeration canonical period periodOutput periodGeometric
    quarterHeads quartersOriginal anchor

/-- Delegation retains the complete original reference-source factory result for every input. -/
private theorem observe_original_proof (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    observe actual enumeration canonical period periodOutput periodGeometric quarterHeads quartersOriginal =
    (let retained := actual.closedPath enumeration
     let anchor := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads
       quartersOriginal Direction.one
     let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
       (negative := false) retained anchor anchor
     let observed := RefinementSources.prepare canonical period periodOutput periodGeometric
       quarterHeads quartersOriginal
       (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) retained sources
     ⟨anchor, sources, observed⟩) := rfl

/-- The original closed-reference producer preserves all endpoint, source and observation payloads. -/
theorem observe_original (actual : Reference common) (enumeration : CornerEnumeration surface)
    (canonical : Diamond.Source parameter) (period : CoherentNamed × GeometricApproximation)
    (periodOutput : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word)
    (quarterHeads : VectorData CoherentNamed 4)
    (quartersOriginal : ∀ entry, quarterHeads entry = (canonical.programs entry).output) :
    observe actual enumeration canonical period periodOutput periodGeometric quarterHeads quartersOriginal =
    (let retained := actual.closedPath enumeration
     let anchor := Diamond.Source.Endpoint.Observation.prepare canonical period quarterHeads
       quartersOriginal Direction.one
     let sources := RefinementSources.materialize canonical period quarterHeads quartersOriginal
       (negative := false) retained anchor anchor
     let observed := RefinementSources.prepare canonical period periodOutput periodGeometric
       quarterHeads quartersOriginal
       (negative := false) (firstAnchor := anchor) (lastAnchor := anchor) retained sources
     ⟨anchor, sources, observed⟩) :=
  observe_original_proof actual enumeration canonical period periodOutput periodGeometric quarterHeads quartersOriginal

namespace Observation

variable {actual : Reference common} {enumeration : CornerEnumeration surface}
  {canonical : Diamond.Source parameter} {period : CoherentNamed × GeometricApproximation}

/-- Read the same complete original source output fold without producing another source or observation. -/
abbrev output (observed : Observation actual enumeration canonical period) := observed.observation.output

/-- The cached source coefficient is the independent original Euler integer. -/
theorem crossings (observed : Observation actual enumeration canonical period) :
    observed.observation.crossings = owner.eulerCharacteristic :=
  observed.observation.crossings_original.trans (actual.closedPath_crossings enumeration)

/-- The total-reference source output is its independently proved Euler multiple of the same canonical period. -/
def reading (observed : Observation actual enumeration canonical period) :
    NamedEquivalent observed.output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (owner.eulerCharacteristic : Canonical)) period.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent observed.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period.1).name)
    observed.observation.closed observed.crossings

end Observation

end Reference

end Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source
