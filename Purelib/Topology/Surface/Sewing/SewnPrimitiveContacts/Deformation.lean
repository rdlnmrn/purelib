module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Tactic.Ring

/-! # A two-piece native face path deformed to its original signed side -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.ConvexCombination
open Purelib.Geometry.Rational.Box (coordinate_between)

variable {faceCount : Nat}

/-- Two unit parameters in an original face's affine triangle query. -/
public abbrev UnitClocks := {clocks : Rational × Rational //
  (0 ≤ clocks.1 ∧ clocks.1 ≤ 1) ∧ (0 ≤ clocks.2 ∧ clocks.2 ≤ 1)}

/-- The affine parameter between two retained rational readings. -/
private def blend (first last amount : Rational) : Rational :=
  first + amount * (last - first)

/-- At zero the blend reads its original first value. -/
private theorem blend_zero (first last : Rational) : blend first last 0 = first := by
  unfold blend
  ring1

/-- At one the blend reads its original last value. -/
private theorem blend_one (first last : Rational) : blend first last 1 = last := by
  unfold blend
  ring1

/-- Equal original readings stay fixed under blending. -/
private theorem blend_self (value amount : Rational) : blend value value amount = value := by
  unfold blend
  ring1

/-- Interpolate both of the same original unit clocks. -/
private def interpolate (first last : UnitClocks) (amount : Rational) (unit : 0 ≤ amount ∧ amount ≤ 1) :
    UnitClocks :=
  ⟨(blend first.val.1 last.val.1 amount, blend first.val.2 last.val.2 amount),
    coordinate_between first.property.1 last.property.1 unit,
    coordinate_between first.property.2 last.property.2 unit⟩

/-- At zero interpolation keeps both original first clocks. -/
private theorem interpolate_zero (first last : UnitClocks) (unit : (0 : Rational) ≤ 0 ∧ (0 : Rational) ≤ 1) :
    interpolate first last 0 unit = first :=
  Subtype.ext (Prod.ext (blend_zero _ _) (blend_zero _ _))

/-- At one interpolation keeps both original last clocks. -/
private theorem interpolate_one (first last : UnitClocks) (unit : (0 : Rational) ≤ 1 ∧ (1 : Rational) ≤ 1) :
    interpolate first last 1 unit = last :=
  Subtype.ext (Prod.ext (blend_one _ _) (blend_one _ _))

/-- A fixed clock pair is preserved for every unit interpolation parameter. -/
private theorem interpolate_self (value : UnitClocks) (amount : Rational) (unit : 0 ≤ amount ∧ amount ≤ 1) :
    interpolate value value amount unit = value :=
  Subtype.ext (Prod.ext (blend_self _ _) (blend_self _ _))

/-- The original signed side's two clocks with their existing unit bounds. -/
@[expose] public def unitClocks (edge : SourceEdge faceCount) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    UnitClocks :=
  ⟨edge.clocks time, edge.clocks_unit unit⟩

/-- The local clock of either piece reads the corresponding half of the original directed side. -/
public def halfTime (last : Bool) (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    {value : Rational // 0 ≤ value ∧ value ≤ 1} :=
  if last then ⟨blend (1 / 2) 1 time, coordinate_between (by decide) (by decide) unit⟩
  else ⟨blend 0 (1 / 2) time, coordinate_between (by decide) (by decide) unit⟩

/-- The first restriction starts at the original directed zero clock. -/
public theorem halfTime_start : (halfTime false 0 (by decide)).val = 0 :=
  blend_zero _ _

/-- The last restriction ends at the original directed one clock. -/
public theorem halfTime_finish : (halfTime true 1 (by decide)).val = 1 :=
  blend_one _ _

/-- The two restrictions meet at the same clock of the actual signed side. -/
public theorem halfTime_join : (halfTime false 1 (by decide)).val = (halfTime true 0 (by decide)).val :=
  (blend_one _ _).trans (blend_zero _ _).symm

/-- Locate each original signed clock in the exact two-half subdivision.

The executable choice retains the original time. At the common midpoint
it selects the final clock of the first half.
-/
public def locateHalfTime (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    {piece : Bool × {value : Rational // 0 ≤ value ∧ value ≤ 1} //
      (halfTime piece.1 piece.2.val piece.2.property).val = time} := by
  by_cases first : time ≤ 1 / 2
  · have inside := (between_endpoints_iff 0 (1 / 2) time).mpr (.inl ⟨unit.1, first⟩)
    let parameter := segmentParameter 0 (1 / 2) time
    exact ⟨(false, ⟨parameter, segmentParameter_bounds 0 (1 / 2) time inside⟩),
      segmentParameter_interpolates 0 (1 / 2) time inside⟩
  · have half := (Purelib.Data.Rat.Fraction.Order.Arithmetic.lt_of_not_ge_direct first).le
    have inside := (between_endpoints_iff (1 / 2) 1 time).mpr (.inl ⟨half, unit.2⟩)
    let parameter := segmentParameter (1 / 2) 1 time
    exact ⟨(true, ⟨parameter, segmentParameter_bounds (1 / 2) 1 time inside⟩),
      segmentParameter_interpolates (1 / 2) 1 time inside⟩

/-- The original two affine clock pieces run through the supplied interior or boundary clock pair.

The Boolean distinguishes the two successive pieces. Both endpoint
clocks come from the same original ordered pair of corners.
-/
public def bentClocks (edge : SourceEdge faceCount) (middle : UnitClocks) (last : Bool)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) : UnitClocks :=
  if last then interpolate middle (edge.unitClocks 1 (by decide)) time unit
  else interpolate (edge.unitClocks 0 (by decide)) middle time unit

/-- Deform the original two-piece clock path within the same face.

At every local time the interpolation stays in the original unit
clock square. The target uses the original signed side at its two
successive half clocks.
-/
public def deformClocks (edge : SourceEdge faceCount) (middle : UnitClocks) (last : Bool)
    (amount time : Rational) (amountUnit : 0 ≤ amount ∧ amount ≤ 1) (unit : 0 ≤ time ∧ time ≤ 1) : UnitClocks :=
  let target := halfTime last time unit
  interpolate (edge.bentClocks middle last time unit) (edge.unitClocks target.val target.property) amount amountUnit

/-- At zero the deformation reads the actual supplied polygon in the original clocks. -/
public theorem deformClocks_zero (edge : SourceEdge faceCount) (middle : UnitClocks) (last : Bool)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    edge.deformClocks middle last 0 time (by decide) unit = edge.bentClocks middle last time unit :=
  interpolate_zero _ _ (by decide)

/-- At one each piece reads its same original signed edge restricted to its own half clock. -/
public theorem deformClocks_one (edge : SourceEdge faceCount) (middle : UnitClocks) (last : Bool)
    (time : Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    let target := halfTime last time unit
    edge.deformClocks middle last 1 time (by decide) unit = edge.unitClocks target.val target.property :=
  interpolate_one _ _ (by decide)

/-- The initial original corner clocks stay fixed throughout the deformation. -/
public theorem deformClocks_start (edge : SourceEdge faceCount) (middle : UnitClocks)
    (amount : Rational) (unit : 0 ≤ amount ∧ amount ≤ 1) :
    edge.deformClocks middle false amount 0 unit (by decide) = edge.unitClocks 0 (by decide) := by
  have target : edge.unitClocks (halfTime false 0 (by decide)).val (halfTime false 0 (by decide)).property =
      edge.unitClocks 0 (by decide) := Subtype.ext (congrArg edge.clocks halfTime_start)
  have bent : edge.bentClocks middle false 0 (by decide) = edge.unitClocks 0 (by decide) :=
    interpolate_zero _ _ (by decide)
  exact (congrArg₂ (fun start finish => interpolate start finish amount unit) bent target).trans
    (interpolate_self _ amount unit)

/-- The final original corner clocks stay fixed throughout the deformation. -/
public theorem deformClocks_finish (edge : SourceEdge faceCount) (middle : UnitClocks)
    (amount : Rational) (unit : 0 ≤ amount ∧ amount ≤ 1) :
    edge.deformClocks middle true amount 1 unit (by decide) = edge.unitClocks 1 (by decide) := by
  have target : edge.unitClocks (halfTime true 1 (by decide)).val (halfTime true 1 (by decide)).property =
      edge.unitClocks 1 (by decide) := Subtype.ext (congrArg edge.clocks halfTime_finish)
  have bent : edge.bentClocks middle true 1 (by decide) = edge.unitClocks 1 (by decide) :=
    interpolate_one _ _ (by decide)
  exact (congrArg₂ (fun start finish => interpolate start finish amount unit) bent target).trans
    (interpolate_self _ amount unit)

/-- The two successive pieces share both original clocks at every deformation amount. -/
public theorem deformClocks_join (edge : SourceEdge faceCount) (middle : UnitClocks)
    (amount : Rational) (unit : 0 ≤ amount ∧ amount ≤ 1) :
    edge.deformClocks middle false amount 1 unit (by decide) =
      edge.deformClocks middle true amount 0 unit (by decide) := by
  have target : edge.unitClocks (halfTime false 1 (by decide)).val (halfTime false 1 (by decide)).property =
      edge.unitClocks (halfTime true 0 (by decide)).val (halfTime true 0 (by decide)).property :=
    Subtype.ext (congrArg edge.clocks halfTime_join)
  have before : edge.bentClocks middle false 1 (by decide) = middle := interpolate_one _ _ (by decide)
  have after : edge.bentClocks middle true 0 (by decide) = middle := interpolate_zero _ _ (by decide)
  exact congrArg₂ (fun start finish => interpolate start finish amount unit) (before.trans after.symm) target

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge
