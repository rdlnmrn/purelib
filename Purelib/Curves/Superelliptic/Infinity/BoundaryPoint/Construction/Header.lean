module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Observation
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Realization
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame
import Purelib.Data.Nat.Positive
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Retained boundary points and their original frame headers

A point retains its original source, roots, input bank, matching, signed
observation and complete original frame. The header reads those exact fields.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-! The original higher-point cache retains roots, signed observations and
one original frame realization for the ordered component-payment fold. -/

section ComponentPointMetadata

attribute [local irreducible] ComponentPoint.Point ComponentPoint.Roots ComponentPoint.Inputs
  ComponentPoint.Matching ComponentPoint.Readings ComponentPoint.Compared ComponentPoint.Observation
  ComponentPoint.Realization

set_option genInjectivity false in
/-- An actual point's saved parameter roots, signed observations and original frame realization.

The same eight retained values include the actual point and its original
parameter parents, inputs, ordinary matching, signed Samples, SignedComparison,
normalized observation and frame realization. Dependent field types keep
their original owners and indices; each projection reads its saved value.
-/
structure ComponentPoint
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint) : Type _ where
  /-- The same actual boundary point with its scalar equality and radius bound. -/
  point : ComponentPoint.Point saved payment source endpoint
  /-- The actual reciprocal degree or original higher-root parent at that saved point. -/
  roots : ComponentPoint.Roots (requested := requested) point
  /-- The same complete retained input preparations. -/
  inputs : ComponentPoint.Inputs (point := point) roots
  /-- The same original matching against its ordinary fibre. -/
  matched : ComponentPoint.Matching (point := point) roots inputs
  /-- The actual signed sample program for this occurrence and sheet. -/
  readings : ComponentPoint.Readings (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) (endpoint := endpoint)
  /-- The original signed comparison on those same actual values. -/
  compared : ComponentPoint.Compared (point := point) roots inputs matched readings
  /-- The saved normalization of that same signed comparison. -/
  observation : ComponentPoint.Observation (point := point) roots inputs matched readings compared
  /-- The original higher realization or complete supplied linear q fibre and occurrence-name entries. -/
  realization : ComponentPoint.Realization (point := point) roots inputs

constructive_injectivity ComponentPoint

end ComponentPointMetadata

namespace ComponentPoint

set_option genInjectivity false in
/-- The original point, parameter parents, inputs, matching and complete realization as one exact view.

Each dependent field retains its actual preceding owner. The reciprocal
realization contains the same supplied degree, budget, whole q fibre and
FrameEntries; the higher branch contains its actual saved realization.
-/
structure CacheHeader
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length) (requested : Nat) (endpoint : Subdivision.Endpoint) : Type 3 where
  /-- The same actual boundary point with its scalar equality and radius bound. -/
  point : Point saved payment source endpoint
  /-- The actual reciprocal degree or original higher-root parent at that saved point. -/
  roots : Roots (requested := requested) point
  /-- The same complete retained input preparations. -/
  inputs : Inputs (point := point) roots
  /-- The same original matching against its ordinary fibre. -/
  matched : Matching (point := point) roots inputs
  /-- The original higher realization or complete supplied linear q fibre and occurrence-name entries. -/
  realization : Realization (point := point) roots inputs

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Read the same five cache fields without changing any retained signed observation.

The original Point remains the supplied value. Its Samples, comparison
and normalization stay in that Point; the returned exact view projects
only the original dependent parameter and realization header.
-/
@[expose] def cacheHeader
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    CacheHeader saved payment source requested endpoint :=
  ⟨entry.point, entry.roots, entry.inputs, entry.matched, entry.realization⟩

end ComponentPoint

namespace ComponentPoint

variable {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Read the original complete frame already retained by this actual Point's branch. -/
@[expose] def original (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) :
    Frame.Realization entry.point.val⁻¹ entry.roots.degree.val :=
  Realization.actual (point := entry.point) (roots := entry.roots) (inputs := entry.inputs) entry.realization

/-- Retain the same actual frame under its scalar point and common-degree readbacks.

Only the radicand and RootDegree indices are transported. The complete
original frame, its owner order and stored occurrence names are unchanged.
-/
@[expose] def frame (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree) :
    Frame.Realization ((saved.occurrences.get source).point endpoint.parameter)⁻¹ degree := by
  let actual := entry.original
  have radicand := congrArg (fun point : Canonical => point⁻¹) entry.point.property.1
  exact Eq.mp (congrArg (fun parameter : Canonical => Frame.Realization parameter degree)
    radicand)
    (Eq.mp (congrArg (fun value : Nat.Positive.RootDegree =>
      Frame.Realization entry.point.val⁻¹ value) same) actual)

/-- Retain the same original frame at an explicitly supplied actual radicand value.

The point readback transports only the frame index. Its original owners,
root programs and finite labels remain the same retained values.
-/
@[expose] def frameAt (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (degree : Nat.Positive.RootDegree) (same : entry.roots.degree.val = degree)
    (parameter : Canonical)
    (parameter_eq : parameter = ((saved.occurrences.get source).point endpoint.parameter)⁻¹) :
    Frame.Realization parameter degree :=
  Eq.mpr (congrArg (fun point : Canonical => Frame.Realization point degree) parameter_eq)
    (entry.frame degree same)

end ComponentPoint

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
