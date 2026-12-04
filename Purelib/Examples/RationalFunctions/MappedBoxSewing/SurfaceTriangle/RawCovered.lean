module

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

public import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
public import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
public import Purelib.Integration.Program.Gaussian.Admission
public import Purelib.Integration.Program.Comparison
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.Polynomial.Bounds.Horner
import Purelib.Polynomial.Dense.Rational.Bounds.Lipschitz
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
public import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.RationalFunctions.Curve.Turning.Expression
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Polynomial.Dense.Basic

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

namespace Jacobian.Boundary.SurfaceReference.Triangle
namespace Raw.Covered

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning renaming Prepared → CurvePrepared

/-- Cache the original three scans' ordered strict leaves once, without scanning their edges again. -/
@[expose] public def leaves : DependentVector fun root : Fin 3 =>
    List (Path.Cover.Leaf (Corners.preparations.get root).edge) :=
  .ofFn fun root => (Normalized.scans.get root).traversal.cover.leaves

/-- Every cached leaf word is the exact original cover traversal's ordered leaf materialization. -/
public theorem leaves_original (root : Fin 3) : leaves.get root =
    (Normalized.scans.get root).traversal.cover.leaves := DependentVector.ofFn_get _ root

/-- The physical interval bank retains the same strict-leaf occurrence count. -/
@[expose] public def IntervalRow (root : Fin 3) := VectorData Partition.Interval (leaves.get root).length

/-- Materialize each missing physical interval row once from the same original strict leaves. -/
public def intervals : DependentVector IntervalRow :=
  .ofFn fun root => vectorOfFn fun index => ((leaves.get root)[index.val]'index.isLt).interval

/-- Read one original physical leaf interval from its cached row. -/
@[expose] public def physical (root : Fin 3) (index : Fin (leaves.get root).length) : Partition.Interval :=
  (intervals.get root).get index

/-- Each interval reads exactly the original strict leaf at the same retained occurrence index. -/
public theorem physical_original (root : Fin 3) (index : Fin (leaves.get root).length) :
    physical root index = ((leaves.get root)[index.val]'index.isLt).interval := by
  let row (selected : Fin 3) : IntervalRow selected :=
    vectorOfFn fun occurrence => ((leaves.get selected)[occurrence.val]'occurrence.isLt).interval
  have built : intervals.get root = row root := DependentVector.ofFn_get row root
  exact (congrArg (fun cached : IntervalRow root => cached.get index) built).trans
    (vectorOfFn_apply _ index)

/-- Both original strict-leaf endpoints lie in the same original unit source interval. -/
public theorem endpoints (root : Fin 3) (index : Fin (leaves.get root).length) :
    (⟨0, 1, by decide⟩ : Interval.Bounds).Contains (physical root index).start ∧
      (⟨0, 1, by decide⟩ : Interval.Bounds).Contains (physical root index).finish := by
  let scan := Normalized.scans.get root
  have member : (leaves.get root)[index.val]'index.isLt ∈ scan.traversal.cover.leaves :=
    Eq.mp (congrArg (fun word => (leaves.get root)[index.val]'index.isLt ∈ word) (leaves_original root))
      (List.getElem_mem index.isLt)
  have bounds := scan.traversal.cover.leaves_bounds _ member
  have first : scan.interval.lower = 0 := scan.start_eq.trans (Corners.preparations.get root).edge_start
  have last : scan.interval.upper = 1 := scan.stop_eq.trans (Corners.preparations.get root).edge_stop
  rewrite [first, last] at bounds
  rewrite [physical_original]
  exact ⟨⟨bounds.1, ((leaves.get root)[index.val]'index.isLt).1.valid.trans bounds.2⟩,
    ⟨bounds.1.trans ((leaves.get root)[index.val]'index.isLt).1.valid, bounds.2⟩⟩

/-- Restricted preparation rows retain each original curve and its two actual physical endpoints. -/
private def PreparationRow (root : Fin 3) := DependentVector fun index : Fin (leaves.get root).length =>
  CurvePrepared (Corners.curves.get root) (physical root index).start (physical root index).finish

/-- Construct only the missing endpoint restrictions of the same original prepared curve. -/
private def preparations : DependentVector PreparationRow :=
  .ofFn fun root => .ofFn fun index =>
    (Corners.preparations.get root).restrict (physical root index).start (physical root index).finish

/-- Every cached restriction retains the same original prepared curve and endpoint factory. -/
private theorem preparation_original (root : Fin 3) (index : Fin (leaves.get root).length) :
    (preparations.get root).get index =
      (Corners.preparations.get root).restrict (physical root index).start (physical root index).finish := by
  let row (selected : Fin 3) : PreparationRow selected := .ofFn fun occurrence =>
    (Corners.preparations.get selected).restrict (physical selected occurrence).start
      (physical selected occurrence).finish
  have built : preparations.get root = row root := DependentVector.ofFn_get row root
  exact (congrArg (fun cached : PreparationRow root => cached.get index) built).trans
    (DependentVector.ofFn_get _ index)

/-- Retain the shared coordinate norm ceiling from the original two Horner caches. -/
public def upper (root : Fin 3) : Rational :=
  ((Corners.bounds.get root).get 0).value + ((Corners.bounds.get root).get 1).value

/-- Retain the original determinant numerator budget from all four saved Horner caches. -/
public def numerator (root : Fin 3) : Rational := upper root *
  (((Corners.bounds.get root).get 2).value + ((Corners.bounds.get root).get 3).value)

/-- Cache only the missing shared reciprocal scalars before any leaf source callback. -/
private def reciprocals : VectorData Rational 3 := vectorOfFn fun root => (upper root)⁻¹

/-- Cache only the missing shared contraction schedules before any leaf source callback. -/
private def blocks : VectorData Nat 3 :=
  vectorOfFn fun root => Contraction.block (Corners.floors.get root) (upper root)

/-- Each leaf source keeps its original expression, physical interval, grid floor and actual signed-width budget. -/
@[expose] public def SourceRow (root : Fin 3) := DependentVector fun index : Fin (leaves.get root).length =>
  RefinementProgram.AffineSource (Corners.expressions.get root) (physical root index) (Corners.floors.get root)
    (upper root) (((physical root index).finish - (physical root index).start) ^ 2 * numerator root)

/-- Construct missing leaf sources from the original preparations, partials and twelve saved Horner caches. -/
public def sourceRow (root : Fin 3) : SourceRow root :=
  (Corners.preparations.get root).interval_horner_sources ⟨0, 1, by decide⟩ (Corners.partials.get root)
    ((Corners.bounds.get root).get 0) ((Corners.bounds.get root).get 1)
    ((Corners.bounds.get root).get 2) ((Corners.bounds.get root).get 3)
    (by rewrite [Corners.bounds_original]; rfl) (by rewrite [Corners.bounds_original]; rfl)
    (by rewrite [Corners.bounds_original]; rfl) (by rewrite [Corners.bounds_original]; rfl)
    (physical root) (fun index => (endpoints root index).1) (fun index => (endpoints root index).2)
    (Corners.floors.get root) (Corners.floor_positive root) (Corners.norm_lower root)
    (Corners.expressions.get root) (Corners.expression_original root)
    (reciprocals.get root) (vectorOfFn_apply _ root) (blocks.get root) (vectorOfFn_apply _ root)

/-- Retain all missing strict-leaf source rows before output observations or canonical comparisons. -/
@[expose] public def sources : DependentVector SourceRow := .ofFn sourceRow

/-- Every original leaf source is the exact same retained shared-cache construction. -/
private theorem source_original (root : Fin 3) : sources.get root = sourceRow root :=
  DependentVector.ofFn_get _ root

/-- Completed leaf observations retain exactly the programmes of their original missing source rows. -/
@[expose] public def ObservationRow (root : Fin 3) := DependentVector fun index : Fin (leaves.get root).length =>
  ((sources.get root).get index).program.Observation

/-- Complete only the absent leaf output, geometric and comparison caches once. -/
@[expose] public def observations : DependentVector ObservationRow :=
  .ofFn fun root => .ofFn fun index => RefinementProgram.Observation.prepare ((sources.get root).get index).program

/-- Every new leaf observation has its complete same-programme cache constructor. -/
private theorem observation_original (root : Fin 3) (index : Fin (leaves.get root).length) :
    (observations.get root).get index =
      RefinementProgram.Observation.prepare ((sources.get root).get index).program := by
  let row (selected : Fin 3) : ObservationRow selected := .ofFn fun occurrence =>
    RefinementProgram.Observation.prepare ((sources.get selected).get occurrence).program
  have built : observations.get root = row root := DependentVector.ofFn_get row root
  exact (congrArg (fun cached : ObservationRow root => cached.get index) built).trans
    (DependentVector.ofFn_get _ index)

/-- Head rows retain each original strict-cover occurrence count. -/
private def HeadRow (root : Fin 3) := VectorData CoherentNamed (leaves.get root).length

/-- Cache the original completed leaf heads without replaying any source or observation factory. -/
private def heads : DependentVector HeadRow :=
  .ofFn fun root => vectorOfFn fun index => ((observations.get root).get index).output

/-- Every leaf head is the exact output already stored in the same complete observation. -/
private theorem head_original (root : Fin 3) (index : Fin (leaves.get root).length) :
    (heads.get root).get index = ((observations.get root).get index).output := by
  let row (selected : Fin 3) : HeadRow selected :=
    vectorOfFn fun occurrence => ((observations.get selected).get occurrence).output
  have built : heads.get root = row root := DependentVector.ofFn_get row root
  exact (congrArg (fun cached : HeadRow root => cached.get index) built).trans
    (vectorOfFn_apply _ index)

/-- The cached head has the original programme's exact output provenance. -/
private theorem head_output (root : Fin 3) (index : Fin (leaves.get root).length) :
    (heads.get root).get index = ((sources.get root).get index).program.output :=
  (head_original root index).trans ((observations.get root).get index).output_original

/-- The existing cover-source tuple keeps every original parent and the same genuine grid-floor indices. -/
@[expose] public def Bank (root : Fin 3) := CurvePrepared.CoverSources (Corners.preparations.get root)
  (Normalized.scans.get root).interval (Normalized.scans.get root).traversal.cover (leaves.get root)
  (physical root) (Corners.expressions.get root) (Corners.floors.get root) (upper root) (numerator root)

/-- Adopt the original whole source and completed observation beside only the newly missing leaf caches. -/
public def bankAt (root : Fin 3) : Bank root :=
  CurvePrepared.CoverSources.ofCaches (Corners.preparations.get root) (Normalized.scans.get root).interval
    (Normalized.scans.get root).traversal.cover (leaves.get root) (physical root) (Corners.expressions.get root)
    (Corners.floors.get root) (upper root) (numerator root) (preparations.get root)
    (leaves_original root) (physical_original root) (preparation_original root)
    (Corners.sources.get root) (sources.get root) (heads.get root) (head_output root)
    (Corners.observations.get root).output (Corners.observations.get root).output_original

/-- Retain each complete cover-source adoption once outside subsequent source/chord comparison callbacks. -/
@[expose] public def banks : DependentVector Bank := .ofFn bankAt

/-- Each stored cover-source tuple is the complete same-original-parent cache adopter. -/
private theorem bank_original (root : Fin 3) : banks.get root = bankAt root :=
  DependentVector.ofFn_get _ root

/-- Every adopted whole source is the identical saved original raw-corner source tuple. -/
private theorem whole_original (root : Fin 3) : (banks.get root).whole = Corners.sources.get root := by
  rewrite [bank_original]
  exact CurvePrepared.CoverSources.ofCaches_whole ..

/-- Every adopted whole output is the original raw-corner observation's already completed output. -/
private theorem output_original (root : Fin 3) :
    (banks.get root).output = (Corners.observations.get root).output := by
  rewrite [bank_original]
  exact CurvePrepared.CoverSources.ofCaches_output ..

/-- The adopted source row is the exact supplied original physical-leaf source cache. -/
public theorem sources_original (root : Fin 3) : (banks.get root).sources = sources.get root := by
  rewrite [bank_original]
  exact CurvePrepared.CoverSources.ofCaches_sources ..

/-- Original polynomial curve domains admit every retained physical-leaf source coefficient. -/
public theorem admitted (root : Fin 3) (index : Fin (leaves.get root).length) :
    ((banks.get root).sources.get index).program.Admits
      (((banks.get root).pieces.get index).turningCoefficient 1) :=
  (banks.get root).admitted (Corners.partials.get root) (Corners.partials_original root)
    (Corners.expression_original root) (fun index time _ _ =>
      Corners.defined root ((physical root index).start +
        ((physical root index).finish - (physical root index).start) * time)) index (positive := by decide)

end Raw.Covered

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
