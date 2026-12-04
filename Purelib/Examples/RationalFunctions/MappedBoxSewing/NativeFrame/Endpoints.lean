module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Side
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
public import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Geometric
public import Purelib.Data.Vector.Dependent
public import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
public import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic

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
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor Differential)
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Endpoints

open Traces.Sources.Chords
open Purelib.Algebra.Quadratic (Pair)
open PhysicalSources.Normalized
open Jacobian.Boundary.PhysicalSources
open Purelib.Data.Rat (Interval)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source

/-- Every side keeps the face of its original checked boundary occurrence. -/
public theorem face_value (side : Fin 4) : Source.face side =
    (VectorData.cons (1 : Fin 2) (.cons 1 (.cons 0 (.cons 0 .nil)))).get side := by
  rcases side_cases side with rfl | rfl | rfl | rfl <;> decide

/-- The canonical phase reads both actual scalar coordinates of the retained original face reference. -/
public theorem factor_value (face : Fin 2) : Source.factors.get face =
    (VectorData.cons (⟨1, -2⟩ : Canonical) (.cons ⟨1, 0⟩ .nil)).get face := by
  have actual := (Source.factor_original face).trans (phase_value face)
  have closed : (if face.val = 0 then (⟨1, -2⟩ : Pair Rational 1) else ⟨1, 0⟩) =
      (let value := (VectorData.cons (⟨1, -2⟩ : Canonical) (.cons ⟨1, 0⟩ .nil)).get face
       (⟨value.re, value.im⟩ : Pair Rational 1)) := by
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.elim0 index) index) face
    all_goals decide
  exact Canonical.ext (congrArg Pair.re (actual.trans closed)) (congrArg Pair.im (actual.trans closed))

/-- The same phase-scaled curves retain their full moving coordinates at every actual original parameter. -/
public theorem point_value (side : Fin 4) (time : Rational) :
    (Source.curves.get side).point time =
      (VectorData.cons (⟨1, 0⟩ : Canonical) (.cons ⟨-4 * time, 4⟩
        (.cons ⟨-4, -2⟩ (.cons ⟨-2 - 2 * time, -6 + 4 * time⟩ .nil)))).get side := by
  have actual := (congrArg (fun curve : RationalCurve => curve.point time) (Source.curve_original side)).trans
    ((Side.curves.get side).scale_point _ time)
  rewrite [factor_value, face_value, Scans.original_point] at actual
  rcases side_cases side with rfl | rfl | rfl | rfl
  all_goals
    apply actual.trans
    apply Canonical.ext
    all_goals
      dsimp only [VectorData.get]
      simp only [-eq_self, -iff_self, Canonical.mul_re, Canonical.mul_im]
      ring1

/-- The original native initial sample reads the normalization of that same whole-curve coordinate. -/
public theorem initial_value (side : Fin 4) :
    (Scans.scans.get side).traversal.initial.direction.value = Direction.normalizedPair
      (⟨((Source.curves.get side).point 0).re, ((Source.curves.get side).point 0).im⟩ : Pair Rational 1) :=
  Scans.initial_value side

/-- The independently retained source-frame first sample keeps its own normalized original line point. -/
private theorem relative_initial_value (side : Fin 4) :
    (Relative.Scans.lineScans.get side).traversal.initial.direction.value =
      Direction.normalizedPair (Relative.Scans.linePoint side 0) := by
  have defined (time : Rational) : (Relative.Scans.lineCurves.get side).denominatorAt time ≠ 0 := by
    intro zero
    exact (by decide : (1 : Canonical) ≠ 0) ((Relative.Scans.line_denominator side time).symm.trans zero)
  let sample := (Relative.Scans.lineScans.get side).traversal.initial
  have actual := (congrArg Direction.value sample.direction_eq).symm.trans
    ((Relative.Scans.linePreparations.get side).normalized_sample 1 _ sample (defined _))
  have time := congrArg Interval.Bounds.lower (Relative.Scans.line_scan_interval side)
  exact actual.trans ((congrArg (fun time : Rational => Direction.normalizedPair
    ((Relative.Scans.linePreparations.get side).position 1 time)) time).trans
      (congrArg Direction.normalizedPair (Relative.Scans.line_position side 0)))

/-- The first native side shares the retained physical initial phase through its genuine sample point. -/
public theorem initial_zero :
    (Scans.scans.get 0).traversal.initial.direction = Period.initial (false, 0) := by
  apply (show (Scans.scans.get 0).traversal.initial.direction =
      (Relative.Scans.lineScans.get 0).traversal.initial.direction from ?_).trans ComponentSources.initial_phase.symm
  apply Direction.ext
  apply (initial_value 0).trans
  rewrite [point_value]
  exact (by decide : Direction.normalizedPair (⟨1, 0⟩ : Pair Rational 1) =
    Direction.normalizedPair (Relative.Scans.linePoint 0 0)).trans (relative_initial_value 0).symm

/-- The new second native side shares the actual retained source-frame north phase through positive normalization. -/
public theorem initial_one : (Scans.scans.get 1).traversal.initial.direction =
    (Relative.Scans.lineScans.get 1).traversal.initial.direction := by
  apply Direction.ext
  apply (initial_value 1).trans
  rewrite [point_value]
  exact (by decide : Direction.normalizedPair (⟨0, 4⟩ : Pair Rational 1) =
    Direction.normalizedPair (Relative.Scans.linePoint 1 0)).trans (relative_initial_value 1).symm

/-- The final native side meets the opposite stationary side at the same actual point in the same face. -/
public theorem terminal_three : (Scans.scans.get 3).traversal.terminal.direction =
    (Scans.scans.get 2).traversal.initial.direction := by
  apply (Source.preparations.get 3).sample_direction_eq_of_point_eq (Source.preparations.get 2) 1 _ _
    (Scans.scans.get 3).traversal.terminal (Scans.scans.get 2).traversal.initial
    (Scans.defined 3 _) (Scans.defined 2 _)
  rewrite [congrArg Interval.Bounds.upper (Scans.scan_interval 3),
    congrArg Interval.Bounds.lower (Scans.scan_interval 2), point_value, point_value]
  decide

/-- The exact native initial-anchor family keeps the actual independent sample and original shared period. -/
@[expose] public def Initial (side : Fin 4) : Type 1 := Endpoint.Observation Anchors.canonical
  Anchors.canonicalFolds (Scans.scans.get side).traversal.initial.direction

/-- The exact native terminal-anchor family keeps its own final sample on that same shared period. -/
@[expose] public def Terminal (side : Fin 4) : Type 1 := Endpoint.Observation Anchors.canonical
  Anchors.canonicalFolds (Scans.scans.get side).traversal.terminal.direction

/-- Only the two shifted native initial phases lack an existing complete endpoint observation. -/
@[expose] public def shifted : VectorData (Fin 4) 2 := .cons 2 (.cons 3 .nil)

/-- Compute the two missing shifted initial endpoint tuples once on the same retained canonical head bank. -/
public def shiftedInitials : DependentVector fun entry : Fin 2 => Initial (shifted.get entry) := .ofFn fun entry =>
  Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
    Anchors.canonicalHead_original (Scans.scans.get (shifted.get entry)).traversal.initial.direction

/-- Every shifted tuple is the complete original endpoint constructor on its own genuine scanner sample. -/
private theorem shifted_original (entry : Fin 2) : shiftedInitials.get entry =
    Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
      Anchors.canonicalHead_original (Scans.scans.get (shifted.get entry)).traversal.initial.direction :=
  DependentVector.ofFn_get _ entry

/-- Retain the original physical and source-frame endpoints before the two genuinely new shifted observations. -/
@[expose] public def initials : DependentVector Initial :=
  .cons (Period.anchor.cast initial_zero.symm)
    (.cons ((Relative.Scans.firstAnchors.get 1).cast initial_one.symm)
      (.cons (shiftedInitials.get 0) (.cons (shiftedInitials.get 1) .nil)))

/-- The first native initial fold is the same complete previously retained physical endpoint fold. -/
public theorem initial_zero_fold : (initials.get 0).fold = Period.anchor.fold :=
  Endpoint.Observation.cast_fold initial_zero.symm Period.anchor

/-- The next native initial fold retains the same complete source-frame north endpoint tuple. -/
private theorem initial_one_fold : (initials.get 1).fold = (Relative.Scans.firstAnchors.get 1).fold :=
  Endpoint.Observation.cast_fold initial_one.symm (Relative.Scans.firstAnchors.get 1)

/-- Only the moving second native side needs a new terminal endpoint tuple. -/
public def movingTerminal : Terminal 1 :=
  Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
    Anchors.canonicalHead_original (Scans.scans.get 1).traversal.terminal.direction

/-- The new terminal tuple is the complete original endpoint procedure on its own actual final sample. -/
private theorem moving_original : movingTerminal =
    Endpoint.Observation.prepare Anchors.canonical Anchors.canonicalFolds Anchors.canonicalHeads
      Anchors.canonicalHead_original (Scans.scans.get 1).traversal.terminal.direction := rfl

/-- A true stationary native curve identifies its actual endpoint samples without inferring any winding.

Both samples remain supplied by their same independent scan. Whole-curve
constant source-point data and the retained face factor prove this endpoint
identity, used only to adopt the complete already computed endpoint tuple.
-/
public theorem stationary (side : Fin 4) (which : side = 0 ∨ side = 2) :
    (Scans.scans.get side).traversal.initial.direction = (Scans.scans.get side).traversal.terminal.direction := by
  have first := congrArg Interval.Bounds.lower (Scans.scan_interval side)
  have last := congrArg Interval.Bounds.upper (Scans.scan_interval side)
  apply (Source.preparations.get side).sample_direction_eq_of_point_eq (Source.preparations.get side) 1 _ _
    (Scans.scans.get side).traversal.initial (Scans.scans.get side).traversal.terminal
    (Scans.defined side _) (Scans.defined side _)
  rewrite [first, last]
  have actual (time : Rational) :=
    (congrArg (fun curve : RationalCurve => curve.point time) (Source.curve_original side)).trans
      ((Side.curves.get side).scale_point _ time)
  have constant : (Side.curves.get side).point 0 =
      (Side.curves.get side).point 1 := by
    rewrite [Scans.original_point, Scans.original_point]
    rcases which with rfl | rfl
    all_goals dsimp only [VectorData.get]
  exact (actual 0).trans ((congrArg (fun point : Canonical =>
    Source.factors.get (Source.face side) * point) constant).trans (actual 1).symm)

/-- Every final endpoint adopts its matching retained complete tuple or the single genuinely new terminal tuple. -/
@[expose] public def terminals : DependentVector Terminal :=
  .cons ((initials.get 0).cast (stationary 0 (.inl rfl)))
    (.cons movingTerminal (.cons ((initials.get 2).cast (stationary 2 (.inr rfl)))
      (.cons ((initials.get 2).cast terminal_three.symm) .nil)))

/-- The stationary first native curve retains the same complete initial fold. -/
private theorem terminal_zero_fold : (terminals.get 0).fold = (initials.get 0).fold :=
  Endpoint.Observation.cast_fold (stationary 0 (.inl rfl)) (initials.get 0)

/-- The opposite stationary native curve retains its own complete initial fold. -/
private theorem terminal_two_fold : (terminals.get 2).fold = (initials.get 2).fold :=
  Endpoint.Observation.cast_fold (stationary 2 (.inr rfl)) (initials.get 2)

/-- The last native curve keeps the complete opposite initial tuple under its true point-derived phase identity. -/
private theorem terminal_three_fold : (terminals.get 3).fold = (initials.get 2).fold :=
  Endpoint.Observation.cast_fold terminal_three.symm (initials.get 2)

end Jacobian.Boundary.SurfaceReference.NativeFrame.Endpoints

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
