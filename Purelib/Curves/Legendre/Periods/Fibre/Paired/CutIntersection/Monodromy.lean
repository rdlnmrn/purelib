module

public import Purelib.Curves.Legendre.Periods.Fibre.Paired.CutIntersection
public import Purelib.Curves.Legendre.Monodromy
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BasedBranchIntersectionRelations
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.SpanningRows
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.IntersectionResolution
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.StandardIntersections
import Purelib.Data.Fin.Two
import Purelib.Data.Vector.Basic
import Purelib.Topology.Knot.Braid.ThreeStrand.Integral.Homology
import Purelib.Topology.Surface.CellularHomology.GenusOne.Action
import Purelib.Topology.Surface.CellularHomology.GenusOne.Basic
import Purelib.Tactic.Ring

/-! # Monodromy coordinates of the retained Legendre cut rows -/

public section

namespace Purelib.Curves.Legendre.Periods.Fibre.BranchLabels

open Purelib
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open BasedBranchCutCoordinates.Pair (CutCoordinates)
open BasedBranchIntersectionRelations.Pair.CutCoordinates (asClosed)
open BasedBranchTours.LiftedPuncturedGrid (BasedBranchBank)
open BasedBranchTours.LiftedPuncturedGrid.BasedBranchBank (Ordered Pair)
open OrderedBranchPairs.Ordered (Paired)
open Paired.PeriodCoordinates (ClosedCoordinates CutBank)
open Paired.PeriodPrograms (Prepared)
open Paired.ReferenceIntersections.CutBank (ReferenceReduction)
open Paired.SpanningRows (BasisCoordinates)
open Purelib.Curves.Legendre.Degeneration (fixedLabel)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Curves.Hyperelliptic.Meshes (FramedPuncturedGrid LiftedPuncturedGrid)
open Purelib.Topology.Knot.Braid.ThreeStrand.Integral
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface
open Purelib.Topology.Surface.CellularHomology
open Purelib.Topology.Surface.Sewing.CutIntersection.CutBoundaryWord.IntegralPairing

variable {parameter : Canonical} {frame : Paths.Frame parameter}
    {branches : BranchIsolation.Data (frameCurve frame)} {higher : 1 < (frameCurve frame).polynomial.natDegree}
    {base : FramedPuncturedGrid (frameCurve frame) branches higher} {lifted : LiftedPuncturedGrid base}
    {bank : BasedBranchBank lifted} {sheet : Fin 2} {ordered : Ordered bank sheet} {paired : Paired ordered}
    {prepared : Prepared paired} {cut : CutBank prepared}
    {word : List (OrientedEdge lifted.vertices.count)} {row : ClosedCoordinates word cut.integral}

/-- Read the original closed row in the ordered collision basis.

The original A and corrected B coefficients `a, b` give `(b, -a - b)`
in the oriented basis `(B - A, -A)`. This reads the existing coefficient
cache of the same cut row, which still retains its full physical remainder.
-/
def monodromyCoordinates (coordinates : BasisCoordinates cut row) : GenusOne.Basic.Homology :=
  vectorOfFn fun index : Fin 2 => if index = 0 then coordinates.b 0 else -coordinates.a 0 - coordinates.b 0

/-- Read the first collision coefficient of the retained row. -/
theorem monodromyCoordinates_zero (coordinates : BasisCoordinates cut row) :
    monodromyCoordinates coordinates 0 = coordinates.b 0 :=
  (vectorOfFn_apply _ 0).trans (ite_eq_left rfl)

/-- Read the second collision coefficient of the retained row. -/
theorem monodromyCoordinates_one (coordinates : BasisCoordinates cut row) :
    monodromyCoordinates coordinates 1 = -coordinates.a 0 - coordinates.b 0 :=
  (vectorOfFn_apply _ 1).trans (ite_eq_right (by decide +kernel))

/-- The collision coordinates preserve the exact intersection of two original cut rows.

The source uses the original integral pairing on the same cut bank.
The target uses the displayed genus-one intersection form.
-/
theorem monodromyCoordinates_intersection {lastWord : List (OrientedEdge lifted.vertices.count)}
    {last : ClosedCoordinates lastWord cut.integral} (firstCoordinates : BasisCoordinates cut row)
    (lastCoordinates : BasisCoordinates cut last) :
    CellularHomology.intersection (monodromyCoordinates firstCoordinates) (monodromyCoordinates lastCoordinates) =
      SpanningCoordinates.intersection row.span last.span := by
  have paired := cut.intersection_reconstruction row last
  rw [Algebra.FiniteSum.Fin.sumFin_succ, Algebra.FiniteSum.Fin.sumFin_empty, Int.add_zero] at paired
  rw [paired, GenusOne.Basic.intersection_genus_one, GenusOne.Basic.aCoefficient_eq_zero,
    GenusOne.Basic.aCoefficient_eq_zero, GenusOne.Basic.bCoefficient_eq_one, GenusOne.Basic.bCoefficient_eq_one,
    monodromyCoordinates_zero, monodromyCoordinates_zero, monodromyCoordinates_one, monodromyCoordinates_one,
    firstCoordinates.b_eq, lastCoordinates.b_eq, firstCoordinates.a_eq, lastCoordinates.a_eq]
  ring1

/-- The original moving-to-fixed cut row is the corresponding coordinate cycle in the collision basis.

The row reuses the retained pair's route, integer coordinates and span.
The label audit at the real regular parameter identifies the corresponding
zero or one collision on the original prepared A and corrected B words.
-/
theorem collision_monodromyCoordinates (labels : BranchLabels frame base.bank.toBranchCellBank)
    (real : parameter.im = 0) (positive : 0 < parameter.re) (unit : parameter.re < 1)
    (reference : ReferenceReduction cut) (site : Fin 2)
    (pair : Pair bank (labels.val.backward 1) (labels.val.backward (fixedLabel site)) sheet)
    (coordinates : CutCoordinates pair cut.integral) (basis : BasisCoordinates cut (asClosed coordinates)) :
    monodromyCoordinates basis = Homology.vanishingCycle site := by
  let canonical := cut.rows.get (0 : Fin 1)
  have toA := collision_intersection labels real positive unit reference canonical.a site pair coordinates
  have toB := collision_intersection labels real positive unit reference canonical.b site pair coordinates
  have toA' : basis.b 0 = -SpanningCoordinates.intersection coordinates.span canonical.a.span :=
    (basis.b_eq 0).trans (SpanningCoordinates.intersection_skew canonical.a.span coordinates.span)
  have toB' : basis.a 0 = - -SpanningCoordinates.intersection coordinates.span canonical.b.span :=
    (basis.a_eq 0).trans (congrArg Int.neg (SpanningCoordinates.intersection_skew canonical.b.span coordinates.span))
  have aa := (cut.intersections.aa_eq 0 0).symm.trans (cut.aa_standard 0 0)
  have bb := (cut.intersections.bb_eq 0 0).symm.trans (cut.bb_standard 0 0)
  have ab := (cut.intersections.ab_eq 0 0).symm.trans (cut.ab_standard 0 0)
  have ba := (SpanningCoordinates.intersection_skew canonical.b.span canonical.a.span).trans (congrArg Int.neg ab)
  have neq : (1 : Fin 2) ≠ 0 := by decide +kernel
  apply vector_ext
  intro index
  rcases Data.Fin.Two.finTwo_cases site with zero | one <;> subst site
  · rw [ite_eq_left rfl, ba, aa] at toA
    rw [ite_eq_left rfl, bb, ab] at toB
    have a : basis.a 0 = -1 := (toB'.trans (congrArg (fun value : Int => - -value) toB)).trans (by decide +kernel)
    have b : basis.b 0 = 1 := (toA'.trans (congrArg Int.neg toA)).trans (by decide +kernel)
    rw [Homology.vanishingCycle, ite_eq_left rfl, GenusOne.Basic.aCycle_coordinates]
    rcases Data.Fin.Two.finTwo_cases index with zero | one <;> subst index
    · rw [monodromyCoordinates_zero, b, vectorOfFn_apply, ite_eq_left rfl]
    · rw [monodromyCoordinates_one, a, b, vectorOfFn_apply, ite_eq_right neq]
      decide +kernel
  · rw [ite_eq_right neq, aa] at toA
    rw [ite_eq_right neq, ab] at toB
    have a : basis.a 0 = -1 := (toB'.trans (congrArg (fun value : Int => - -value) toB)).trans (by decide +kernel)
    have b : basis.b 0 = 0 := (toA'.trans (congrArg Int.neg toA)).trans (by decide +kernel)
    rw [Homology.vanishingCycle, ite_eq_right neq, GenusOne.Basic.bCycle_coordinates]
    rcases Data.Fin.Two.finTwo_cases index with zero | one <;> subst index
    · rw [monodromyCoordinates_zero, b, vectorOfFn_apply, ite_eq_left rfl]
    · rw [monodromyCoordinates_one, a, b, vectorOfFn_apply, ite_eq_right neq]
      decide +kernel

/-- The signed double correction along a retained collision row has the standard meridian matrix.

The correction uses the intersection of the two original retained spans
and the coordinate reading of the selected collision row. Its direction
is certified in the same ordered coordinates as the original source row.
-/
theorem monodromyCoordinates_doubleCorrection {waistWord : List (OrientedEdge lifted.vertices.count)}
    {waist : ClosedCoordinates waistWord cut.integral} (site : Fin 2) (source : BasisCoordinates cut row)
    (basis : BasisCoordinates cut waist) (direction : monodromyCoordinates basis = Homology.vanishingCycle site) :
    let initial := monodromyCoordinates source
    GenusOne.Action.actMatrix (if site = 0 then Monodromy.zeroMatrix else Monodromy.oneMatrix) initial =
      vectorOfFn (fun index =>
        initial index + 2 * SpanningCoordinates.intersection row.span waist.span *
          monodromyCoordinates basis index) := by
  let initial := monodromyCoordinates source
  have amount := monodromyCoordinates_intersection source basis
  change CellularHomology.intersection initial (monodromyCoordinates basis) =
    SpanningCoordinates.intersection row.span waist.span at amount
  change GenusOne.Action.actMatrix _ initial = vectorOfFn (fun index =>
    initial index + 2 * SpanningCoordinates.intersection row.span waist.span *
      monodromyCoordinates basis index)
  rw [← amount, direction]
  have neq : (1 : Fin 2) ≠ 0 := by decide +kernel
  rcases Data.Fin.Two.finTwo_cases site with zero | one <;> subst site
  · rw [ite_eq_left rfl, Monodromy.zeroMatrix, GenusOne.Action.act_matrix₂, Homology.vanishingCycle, ite_eq_left rfl,
      GenusOne.Basic.aCycle_coordinates, GenusOne.Basic.intersection_genus_one,
      GenusOne.Basic.aCoefficient_eq_zero initial, GenusOne.Basic.bCoefficient_eq_one initial,
      GenusOne.Basic.aCoefficient_vectorOfFn, GenusOne.Basic.bCoefficient_vectorOfFn]
    apply vector_ext
    intro index
    rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    rcases Data.Fin.Two.finTwo_cases index with zero | one <;> subst index
    · change 1 * initial 0 + (-2) * initial 1 = initial 0 + 2 * (initial 0 * 0 - initial 1 * 1) * 1
      ring1
    · change 0 * initial 0 + 1 * initial 1 = initial 1 + 2 * (initial 0 * 0 - initial 1 * 1) * 0
      ring1
  · rw [ite_eq_right neq, Monodromy.oneMatrix, GenusOne.Action.act_matrix₂, Homology.vanishingCycle, ite_eq_right neq,
      GenusOne.Basic.bCycle_coordinates, GenusOne.Basic.intersection_genus_one,
      GenusOne.Basic.aCoefficient_eq_zero initial, GenusOne.Basic.bCoefficient_eq_one initial,
      GenusOne.Basic.aCoefficient_vectorOfFn, GenusOne.Basic.bCoefficient_vectorOfFn]
    apply vector_ext
    intro index
    rewrite [vectorOfFn_apply, vectorOfFn_apply, vectorOfFn_apply]
    rcases Data.Fin.Two.finTwo_cases index with zero | one <;> subst index
    · change 1 * initial 0 + 0 * initial 1 = initial 0 + 2 * (initial 0 * 1 - initial 1 * 0) * 0
      ring1
    · change 2 * initial 0 + 1 * initial 1 = initial 1 + 2 * (initial 0 * 1 - initial 1 * 0) * 1
      ring1

/-- The original labelled moving-to-fixed pair gives the corresponding signed meridian matrix correction.

The computed direction comes from the literal pair's retained cellular
route and the original prepared A and corrected B basis on the same fibre.
-/
theorem collision_doubleCorrection (labels : BranchLabels frame base.bank.toBranchCellBank)
    (real : parameter.im = 0) (positive : 0 < parameter.re) (unit : parameter.re < 1)
    (reference : ReferenceReduction cut) (site : Fin 2)
    (pair : Pair bank (labels.val.backward 1) (labels.val.backward (fixedLabel site)) sheet)
    (coordinates : CutCoordinates pair cut.integral) (basis : BasisCoordinates cut (asClosed coordinates))
    (source : BasisCoordinates cut row) :
    let initial := monodromyCoordinates source
    GenusOne.Action.actMatrix (if site = 0 then Monodromy.zeroMatrix else Monodromy.oneMatrix) initial =
      vectorOfFn (fun index =>
        initial index + 2 * SpanningCoordinates.intersection row.span coordinates.span *
          monodromyCoordinates basis index) :=
  monodromyCoordinates_doubleCorrection site source basis
    (collision_monodromyCoordinates labels real positive unit reference site pair coordinates basis)

end Purelib.Curves.Legendre.Periods.Fibre.BranchLabels

end
