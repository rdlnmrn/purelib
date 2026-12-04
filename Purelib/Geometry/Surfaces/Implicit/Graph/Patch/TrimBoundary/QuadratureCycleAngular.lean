module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureAngularPath
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.QuadratureCycle

/-! # Angular paths of retained closed-boundary chart observations -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.Observation

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {arc : ChartArc equation trim}
variable {request : ReadingRequest arc.patch trim}
variable (original : Observation arc request)

/-- The final point of the original central clock span lies in the original arc chart. -/
public theorem upperClock_inside :
    (arc.box.axis (clockAxis arc.normal arc.readingClock)).Contains arc.readingSpan.upper :=
  ⟨arc.readingSpan_refines.1.trans arc.readingSpan.valid, arc.readingSpan_refines.2⟩

/-- Read the closing tag of the exact original central span, using the original solve request. -/
public def upperClockTag :
    let solve := arc.box.axis (solvingAxis arc.normal arc.readingClock)
    Except (Unresolved arc.readingDirection request solve arc.readingSpan.upper upperClock_inside)
      (Sample arc.readingDirection request solve arc.readingSpan.upper upperClock_inside) :=
  inspectTag arc.readingDirection request (arc.box.axis (solvingAxis arc.normal arc.readingClock))
    ⟨le_rfl, le_rfl⟩ arc.readingSpan.upper upperClock_inside

set_option genInjectivity false in
/-- An original boundary-chart observation extended by its exact closing tag and chord attempts. -/
public structure AngularObservation (chordGrid : Quadrature) where
  /-- Only the original central span's final tag is newly sampled. -/
  finalNode : Reading.AngularNode arc.readingDirection request (arc.box.axis (solvingAxis arc.normal arc.readingClock))
    arc.readingSpan.upper
  /-- The final tag is the original request's exact successful final clock. -/
  final_eq : upperClockTag = .ok finalNode.sample
  /-- The exact first angular path node in the stored original clock interval list. -/
  firstNode : Reading.AngularNode arc.readingDirection request (arc.box.axis (solvingAxis arc.normal arc.readingClock))
    (Reading.firstClockOf arc.readingSpan.upper (ClockCell.dyadic arc.readingSpan request.clockDepth))
  /-- Every original interval keeps its original left sample and the next shared node. -/
  path : Reading.AngularPath finalNode chordGrid original.reading firstNode

set_option genInjectivity false in
/-- Extend the exact original boundary read or retain its original obstruction. -/
public inductive AngularOutcome (chordGrid : Quadrature) where
  /-- The original chart's stored central reading has an unresolved tag. -/
  | originalUnresolved (failed : ¬ original.terms.isSome = true)
  /-- The exact new closing tag is unresolved with its original sign or solve evidence. -/
  | finalUnresolved (failure : Unresolved arc.readingDirection request
      (arc.box.axis (solvingAxis arc.normal arc.readingClock)) arc.readingSpan.upper upperClock_inside)
      (read : upperClockTag = .error failure)
  /-- The original completed reading and its final tag form a chord-attempt path. -/
  | observed (saved : AngularObservation original chordGrid)

/-- Build the angular chord path on the original cached central samples and one new final sample. -/
public def inspectAngular (chordGrid : Quadrature) : AngularOutcome original chordGrid :=
  if complete : original.terms.isSome = true then
    match read : upperClockTag with
    | .error failure => .finalUnresolved failure read
    | .ok finish =>
      let finalNode := Reading.AngularNode.ofSample finish
      have all : original.reading.totals.isSome = true := (congrArg Option.isSome original.terms_eq).symm.trans complete
      let result := original.reading.inspectAngularPath finalNode chordGrid
        (ClockCell.dyadic_chain arc.readingSpan request.clockDepth) all
      have closing := read.trans (congrArg Except.ok (Reading.AngularNode.ofSample_sample finish).symm)
      .observed ⟨finalNode, closing, result.1, result.2⟩
  else .originalUnresolved complete

/-- The chord total pays the same original chart's stored angular term. -/
public theorem AngularObservation.gap_le {chordGrid : Quadrature}
    (saved : AngularObservation original chordGrid) {terms : TurningTerms}
    (completed : original.terms = some terms) {chord allowance : Rational}
    (read : saved.path.chordValues = some (chord, allowance)) :
    Fraction.abs (chord - terms.angular) ≤ allowance :=
  saved.path.gap_le (original.terms_eq.symm.trans completed) read

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.ChartArc.Observation
