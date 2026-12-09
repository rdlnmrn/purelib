module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Coordinate.Secant
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve.PacketRows
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Tactic.Ring

/-! # The full short-length scale of the original annular outer word -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Framed (ChartDomains)
open Purelib.Algebra.FiniteSum.Fin

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square}

namespace Preparation.StripCoordinate

/-- The short-length coefficient of an original signed boundary packet. -/
@[expose] public def outerPacketScale (cycle : lifted.Cycle baseSheet) (packet : Fin cycle.edges.length) :
    Fraction.Rational :=
  let occurrence := boundary.occurrence (cycle.source packet).position
  max 1 (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin)

/-- Read the joined row's short scale at its original packet and dyadic half-step. -/
public theorem outerSecantScale_eq_packet (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (index : Fin G.polygon.joinedReadings.length) :
    outerSecantScale G index =
      outerPacketScale cycle (BoundaryCurve.row G.polygon index) *
        (1 / 2 : Fraction.Rational) ^ G.retainedPath.sampling.depth :=
  rfl

/-- The full number of dyadic children pays precisely one unit of their common half-step. -/
private theorem dyadic_count_mul_step (depth : Nat) :
    ((2 ^ depth : Nat) : Fraction.Rational) * (1 / 2 : Fraction.Rational) ^ depth = 1 := by
  induction depth with
  | zero => decide
  | succ depth ih =>
    rewrite [Nat.pow_succ, Fraction.Cast.natCast_mul_direct, pow_succ]
    calc
      _ = (((2 ^ depth : Nat) : Fraction.Rational) * (1 / 2 : Fraction.Rational) ^ depth) *
          ((2 : Fraction.Rational) * (1 / 2 : Fraction.Rational)) := by
        change (((2 ^ depth : Nat) : Fraction.Rational) * 2) *
          ((1 / 2 : Fraction.Rational) ^ depth * (1 / 2 : Fraction.Rational)) = _
        ring1
      _ = 1 := (congrArg₂ (· * ·) ih (by decide : (2 : Fraction.Rational) * (1 / 2) = 1)).trans (by decide)

set_option cleanup.letToHave false in
/-- The total of the actual annular outer row scales equals the original signed packet total.

Each original packet contributes its complete ordered dyadic chord
block. Its number of chords cancels its common half-step exactly.
-/
public theorem sum_outerSecantScale (G : Collar.SeparatedBalancedPreparation cycle overlaps requested) :
    sumFin (fun index => outerSecantScale G index) =
      sumFin (fun packet => outerPacketScale cycle packet) := by
  let path := G.retainedPath
  let polygon := G.polygon
  let step := (1 / 2 : Fraction.Rational) ^ path.sampling.depth
  let weight (packet : Fin cycle.edges.length) := outerPacketScale cycle packet * step
  have count : (path.chords.length : Fraction.Rational) * step = 1 :=
    (congrArg (fun size : Nat => (size : Fraction.Rational) * step) path.length).trans
      (dyadic_count_mul_step path.sampling.depth)
  have block (packet : Fin cycle.edges.length) :
      sumFin (fun _ : Fin path.chords.length => weight packet) = outerPacketScale cycle packet := by
    rw [Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant]
    calc
      _ = outerPacketScale cycle packet * ((path.chords.length : Fraction.Rational) * step) := by
        dsimp only [weight]
        ring1
      _ = _ := (congrArg (fun scale => outerPacketScale cycle packet * scale) count).trans
        (Fraction.Field.mul_one_direct _)
  exact (sumFin_congr (outerSecantScale_eq_packet G)).trans
    ((BoundaryCurve.sumFin_row polygon weight).trans (sumFin_congr block))

/-- An identical short scale on every joined row is paid once per original packet.

The same dependent row partition retains the original packet order.
-/
public theorem sum_joinedHalfStep_mul (G : Collar.SeparatedBalancedPreparation cycle overlaps requested)
    (coefficient : Fraction.Rational) :
    sumFin (fun _ : Fin G.polygon.joinedReadings.length =>
      coefficient * (1 / 2 : Fraction.Rational) ^ G.retainedPath.sampling.depth) =
      (cycle.edges.length : Fraction.Rational) * coefficient := by
  let path := G.retainedPath
  let polygon := G.polygon
  let step := (1 / 2 : Fraction.Rational) ^ path.sampling.depth
  have count : (path.chords.length : Fraction.Rational) * step = 1 :=
    (congrArg (fun size : Nat => (size : Fraction.Rational) * step) path.length).trans
      (dyadic_count_mul_step path.sampling.depth)
  have block :
      sumFin (fun _ : Fin path.chords.length => coefficient * step) = coefficient := by
    rw [Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant]
    calc
      _ = coefficient * ((path.chords.length : Fraction.Rational) * step) := by ring1
      _ = coefficient := (congrArg (fun scale => coefficient * scale) count).trans
        (Fraction.Field.mul_one_direct _)
  exact (BoundaryCurve.sumFin_row polygon (fun _ => coefficient * step)).trans
    ((sumFin_congr (fun _ => block)).trans (Purelib.Algebra.FiniteSum.Fin.Rational.sum_constant _ coefficient))

end Preparation.StripCoordinate
end ParameterPath.Polygon.BoundaryCurve
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
