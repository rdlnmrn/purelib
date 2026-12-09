module

public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.Deformation
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # A native face path from interior clocks to its actual retained endpoint -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt

open Purelib.Data
open Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box (coordinate_between)
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge (UnitClocks)

/-- Read the two original chart clocks on the affine path from the face interior to the retained endpoint. -/
public def interiorClocks (finish : UnitClocks) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    UnitClocks :=
  ⟨(1 / 2 + time * (finish.val.1 - 1 / 2), 1 / 2 + time * (finish.val.2 - 1 / 2)),
    coordinate_between (by decide) finish.property.1 unit, coordinate_between (by decide) finish.property.2 unit⟩

/-- The first clocks have the same fixed interior values for every endpoint choice. -/
public theorem interiorClocks_zero (finish : UnitClocks) :
    (interiorClocks finish 0 (by decide)).val = ((1 / 2 : Rational), 1 / 2) := by
  apply Prod.ext
  · change 1 / 2 + (0 : Rational) * (finish.val.1 - 1 / 2) = 1 / 2
    ring1
  · change 1 / 2 + (0 : Rational) * (finish.val.2 - 1 / 2) = 1 / 2
    ring1

/-- The last clocks are exactly the two original clocks of the retained endpoint. -/
public theorem interiorClocks_one (finish : UnitClocks) : interiorClocks finish 1 (by decide) = finish := by
  apply Subtype.ext
  apply Prod.ext
  · change 1 / 2 + (1 : Rational) * (finish.val.1 - 1 / 2) = finish.val.1
    ring1
  · change 1 / 2 + (1 : Rational) * (finish.val.2 - 1 / 2) = finish.val.2
    ring1

/-- An endpoint index proved to be one has the original retained clock pair. -/
private theorem interiorClocks_at_one (finish : UnitClocks) (time : Rational)
    (unit : 0 ≤ time ∧ time ≤ 1) (equal : time = 1) :
    interiorClocks finish time unit = finish := by
  cases equal
  exact interiorClocks_one finish

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {position : FaceIndex coordinates}

/-- The exact original face query at the given pair of bounded native clocks. -/
public abbrev AtClocks (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (position : FaceIndex coordinates) (clocks : UnitClocks) : Type 1 :=
  QueryAt budget mesh coordinates position clocks.val.1 clocks.val.2 clocks.property.1 clocks.property.2

/-- Transport only the two native clock indices of the same retained query. -/
private def castReading {before after : UnitClocks} (equal : before = after)
    (value : AtClocks budget mesh coordinates position before) :
    AtClocks budget mesh coordinates position after :=
  Eq.mp (congrArg (AtClocks budget mesh coordinates position) equal) value

/-- Clock transport preserves the actual input and geometric programs. -/
private theorem castReading_programs {before after : UnitClocks} (equal : before = after)
    (value : AtClocks budget mesh coordinates position before) :
    (castReading equal value).input = value.input ∧ (castReading equal value).geometric = value.geometric := by
  cases equal
  exact ⟨rfl, rfl⟩

/-- Read one point of the original face arc, using its saved query at the endpoint.

The leaf row, sheet and triangle half stay fixed for every unit time.
At the last clock the original input and inverse programs are reused
through transport of the two indices. Other clocks use the same saved
leaf inverse bank and its original face factory.
-/
public def prepareInteriorArc (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (coordinates : Coordinates mesh) (position : FaceIndex coordinates)
    {finish : UnitClocks} (endpoint : AtClocks budget mesh coordinates position finish)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    AtClocks budget mesh coordinates position (interiorClocks finish time unit) :=
  if atEnd : time = 1 then
    let same := interiorClocks_at_one finish time unit atEnd
    castReading same.symm endpoint
  else
    let clocks := interiorClocks finish time unit
    prepareAt budget mesh coordinates position clocks.val.1 clocks.val.2 clocks.property.1 clocks.property.2

/-- The arc endpoint retains both exact programs of the actual supplied native side query. -/
public theorem prepareInteriorArc_programs {finish : UnitClocks}
    (endpoint : AtClocks budget mesh coordinates position finish) :
    let last := prepareInteriorArc budget mesh coordinates position endpoint 1 (by decide)
    last.input = endpoint.input ∧ last.geometric = endpoint.geometric := by
  unfold prepareInteriorArc
  rewrite [dite_eq_left rfl]
  exact castReading_programs _ endpoint

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt
