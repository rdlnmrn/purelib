module

public import Purelib.Geometry.Rational.Polygon.Vertical.Period

/-! # Preparing the original polygon period sources independently of the accuracy request -/

namespace Purelib.Geometry.Rational.Polygon.Vertical.Region

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)

set_option genInjectivity false in
/-- Original geometry and metric checks on a directed rational loop description.

The ready case keeps the exact bounded metric and geometry checks through
the source bank. Every unresolved or obstructed case keeps the original
attempt and its owner.
-/
public inductive LoopsPeriodPreparation (loops : List (List (Point Rational))) (metric : Field) (depth : Nat) where
  /-- Retain an unresolved or invalid geometric attempt. -/
  | geometry (attempt : Preparation loops) (unaccepted : match attempt with | .ready _ => False | _ => True)
  /-- Retain the original accepted geometry and its failed metric or winding check. -/
  | sources (region : Region loops) (attempt : PeriodPreparation region metric depth)
      (unaccepted : match attempt with | .ready _ => False | _ => True)
  /-- Retain the original accepted geometry and original period sources. -/
  | ready (region : Region loops) (sources : PeriodSources region metric depth)

/-- Apply the supplied original period preparation only after the loop sweep certifies its geometry. -/
@[noinline] public def prepareLoopsPeriodUsing (loops : List (List (Point Rational))) (metric : Field) (depth : Nat)
    (finish : (region : Region loops) → PeriodPreparation region metric depth) :
    LoopsPeriodPreparation loops metric depth :=
  match Region.prepare loops with
  | .ready region =>
    match finish region with
    | .ready sources => .ready region sources
    | .invalid inspection index point inside violation =>
      .sources region (.invalid inspection index point inside violation) True.intro
    | .metric inspection outcome unresolved => .sources region (.metric inspection outcome unresolved) True.intro
    | .winding inspection paid attempt vertex failed =>
      .sources region (.winding inspection paid attempt vertex failed) True.intro
  | .sweep attempt unaccepted => .geometry (.sweep attempt unaccepted) True.intro
  | .triangles sweep triangles attempt unaccepted =>
    .geometry (.triangles sweep triangles attempt unaccepted) True.intro
  | .separation sweep triangles surface pair violation =>
    .geometry (.separation sweep triangles surface pair violation) True.intro
  | .exterior sweep triangles surface attempt unaccepted =>
    .geometry (.exterior sweep triangles surface attempt unaccepted) True.intro

/-- Prepare the actual period sources once through the default bounded metric and winding tests. -/
@[noinline] public def prepareLoopsPeriod (loops : List (List (Point Rational))) (metric : Field) (depth : Nat) :
    LoopsPeriodPreparation loops metric depth :=
  prepareLoopsPeriodUsing loops metric depth (fun region => region.preparePeriod metric depth)

end Purelib.Geometry.Rational.Polygon.Vertical.Region
