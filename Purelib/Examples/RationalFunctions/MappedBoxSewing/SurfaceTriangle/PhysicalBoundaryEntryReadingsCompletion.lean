module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredReadings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalBoundaryEntryReadings
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCovered
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingCoveredEndpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalBoundaryReadings
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.PhysicalMissingFinalCorner

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.CoframeTriangle.AngularPhysical

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.CurvesBoundaryWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredCanonicalAnchors

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Physical
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.Triangle

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.RadialFaceOne

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Endpoints

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedPeriod
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeScans

import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Approximation.Gaussian.Arithmetic.Mul
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
import Purelib.RationalFunctions.Curve.Basic
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Integration.Program.Comparison
public import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Map
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
public import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Sparse
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
public import Purelib.Approximation.Gaussian.Equivalence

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

section

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain


namespace Jacobian.Boundary.SurfaceReference.Triangle.Physical.Perimeter

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Integration
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic
open Purelib.Data.Rat (Interval)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Surfaces.Triangulation.Turning.CommonParameter
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Jacobian.Boundary.PhysicalSources
open Traces.Sources.Chords
open Coframe.Triangle
open Jacobian.Boundary.SurfaceReference.Triangle.Physical.Missing
open Jacobian.Boundary.SurfaceReference.NativeFrame

namespace EntryReadings

/-- All six initial observations retain the original physical sample indices and canonical period owner. -/
@[expose] public def firsts : DependentVector fun index : Fin 6 =>
    Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
      ((compared.get index).get 1).traversal.initial.direction :=
  .cons (earlyFirst.get 0) (.cons (earlyFirst.get 1) (.cons (earlyFirst.get 2)
    (.cons ((Covered.Endpoints.initial.get 0).1.cast (Covered.scan_phases 0).1)
      (.cons ((Covered.Endpoints.initial.get 1).1.cast (Covered.scan_phases 1).1)
        (.cons Missing.FinalCorner.initial .nil)))))

/-- All six terminal observations retain the same complete old banks through their genuine physical phases. -/
@[expose] public def lasts : DependentVector fun index : Fin 6 =>
    Endpoint.Observation Anchors.canonical Anchors.canonicalFolds
      ((compared.get index).get 1).traversal.terminal.direction :=
  .cons (earlyLast.get 0) (.cons (earlyLast.get 1) (.cons (earlyLast.get 2)
    (.cons ((Covered.Endpoints.terminal.get 0).cast (Covered.scan_phases 0).2)
      (.cons ((Covered.Endpoints.terminal.get 1).cast (Covered.scan_phases 1).2)
        (.cons Missing.FinalCorner.terminal .nil)))))

/-- Both later source entries retain their entire supplied endpoint fold pairs. -/
private theorem missing_folds (root : Fin 2) :
    (firsts.get (Missing.codes.get (Covered.sourceIndex root))).fold =
      (Covered.Endpoints.initial.get root).1.fold ∧
    (lasts.get (Missing.codes.get (Covered.sourceIndex root))).fold =
      (Covered.Endpoints.terminal.get root).fold := by
  refine Fin.cases ?_ (fun last => Fin.cases ?_ (fun empty => Fin.elim0 empty) last) root
  all_goals exact ⟨Endpoint.Observation.cast_fold _ _, Endpoint.Observation.cast_fold _ _⟩

/-- Every physical occurrence reading keeps its same saved head, actual endpoint banks, period and computed count. -/
@[expose] public def Reading (index : Fin 6) := Endpoint.Reading (observations.get index).output
  (firsts.get index).fold.1 (lasts.get index).fold.1 Anchors.canonicalFolds.1
    ((compared.get index).get 1).traversal.crossings

/-- Missing-source adoption transports only the two retained endpoint fields, preserving its original source/count. -/
private def missingReading (root : Fin 2) : Reading (Missing.codes.get (Covered.sourceIndex root)) :=
  Eq.mpr (congrArg₂ (fun first last => Endpoint.Reading
      (observations.get (Missing.codes.get (Covered.sourceIndex root))).output first last
      Anchors.canonicalFolds.1
      ((compared.get (Missing.codes.get (Covered.sourceIndex root))).get 1).traversal.crossings)
    (congrArg Prod.fst (missing_folds root).1) (congrArg Prod.fst (missing_folds root).2))
      (Covered.Readings.physicalReadings.get root)

/-- Retain all six genuine physical per-occurrence source readings without any programme or observer replay. -/
public def readings : DependentVector Reading :=
  .cons (earlyReading 0) (.cons (earlyReading 1) (.cons (earlyReading 2)
    (.cons (missingReading 0) (.cons (missingReading 1) (.cons Missing.FinalCorner.reading .nil)))))

/-- Original geometric incidence identifies each chronological terminal phase with the next original initial phase. -/
private theorem phases_meet (index : Fin 5) :
    ((compared.get index.castSucc).get 1).traversal.terminal.direction =
      ((compared.get index.succ).get 1).traversal.initial.direction :=
  (Curves.Perimeter.Word.directions_meet index.castSucc).trans
    (congrArg (fun next : Fin 6 => ((compared.get next).get 1).traversal.initial.direction)
      ((by decide : ∀ selected : Fin 5, JacobianTriangle.successor selected.castSucc = selected.succ) index))

/-- The first two chronological seams retain the same entire original endpoint folds. -/
private theorem early_meetings : (lasts.get 0).fold = (firsts.get 1).fold ∧
    (lasts.get 1).fold = (firsts.get 2).fold := by
  have zeroLast : (Radial.FaceOne.lasts.get 0).fold = (Endpoints.terminals.get 0).fold :=
    Endpoint.Observation.cast_fold _ _
  have oneFirst : (Radial.FaceOne.firsts.get 1).fold = (Endpoints.terminals.get 0).fold :=
    Endpoint.Observation.cast_fold _ _
  have oneLast : (Radial.FaceOne.lasts.get 1).fold = (Endpoints.initials.get 1).fold :=
    Endpoint.Observation.cast_fold _ _
  have twoFirst : (Radial.FaceOne.firsts.get 2).fold = (Endpoints.initials.get 1).fold :=
    Endpoint.Observation.cast_fold _ _
  exact ⟨(early_folds 0).2.trans (zeroLast.trans (oneFirst.symm.trans (early_folds 1).1.symm)),
    (early_folds 1).2.trans (oneLast.trans (twoFirst.symm.trans (early_folds 2).1.symm))⟩

/-- The two later chronological seams adopt the same complete shared and saved-diagonal folds. -/
private theorem later_meetings : (lasts.get 3).fold = (firsts.get 4).fold ∧
    (lasts.get 4).fold = (firsts.get 5).fold :=
  ⟨(missing_folds 0).2.trans (Covered.Endpoints.terminal_folds.1.trans (missing_folds 1).1.symm),
    (missing_folds 1).2.trans
      (Covered.Endpoints.terminal_folds.2.trans Missing.FinalCorner.initial_fold.symm)⟩

/-- The old physical northwest observation remains the actual last fold of the second side. -/
private theorem northwest_old_fold : (lasts.get 2).fold = (Endpoints.terminals.get 1).fold :=
  (early_folds 2).2.trans (Endpoint.Observation.cast_fold _ _)

/-- The physical northwest seam keeps the complete original endpoint fold through both genuine phase transports. -/
private theorem northwest_middle_folds : (lasts.get 2).fold = (firsts.get 3).fold :=
  northwest_old_fold.trans
    (Covered.Endpoints.initial_northwest_fold.symm.trans (missing_folds 0).1.symm)

/-- The northwest meeting comparison adopts the same complete original fold rather than a second prefix. -/
private def middleMeeting : NamedEquivalent (lasts.get 2).fold.1.name (firsts.get 3).fold.1.name :=
  Eq.mp (congrArg (fun value : CoherentNamed => NamedEquivalent (lasts.get 2).fold.1.name value.name)
    (congrArg Prod.fst northwest_middle_folds)) (.refl _)

/-- Read each original physical endpoint output from its complete saved observation. -/
@[expose] public def initialHead (index : Fin 6) := (firsts.get index).fold.1

/-- Read each original physical terminal output from its complete saved observation. -/
@[expose] public def terminalHead (index : Fin 6) := (lasts.get index).fold.1

/-- Each chronological seam has its genuine same-cache or analytic endpoint comparison. -/
private def meetingAt (index : Fin 5) : NamedEquivalent
    (terminalHead index.castSucc).name (initialHead index.succ).name := by
  refine Fin.cases ?_ (fun one => Fin.cases ?_ (fun two => Fin.cases ?_ (fun three =>
    Fin.cases ?_ (fun four => Fin.cases ?_ (fun empty => Fin.elim0 empty) four) three) two) one) index
  · exact Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent (terminalHead 0).name value.name)
      (congrArg Prod.fst early_meetings.1)) (.refl _)
  · exact Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent (terminalHead 1).name value.name)
      (congrArg Prod.fst early_meetings.2)) (.refl _)
  · exact middleMeeting
  · exact Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent (terminalHead 3).name value.name)
      (congrArg Prod.fst later_meetings.1)) (.refl _)
  · exact Eq.mp (congrArg (fun value : CoherentNamed =>
      NamedEquivalent (terminalHead 4).name value.name)
      (congrArg Prod.fst later_meetings.2)) (.refl _)

/-- Retain all five chronological meeting factors once. -/
private def meetings : DependentVector fun index : Fin 5 =>
    NamedEquivalent
      (terminalHead index.castSucc).name (initialHead index.succ).name := .ofFn meetingAt

/-- Genuine adjacent occurrence equations select the corresponding original saved meeting comparison. -/
public def adjacent (left right : Fin 6) (next : left.val + 1 = right.val) :
    NamedEquivalent (terminalHead left).name (initialHead right).name := by
  have upper : left.val + 1 < 6 := Eq.mpr (congrArg (fun value => value < 6) next) right.isLt
  let index : Fin 5 := ⟨left.val, Nat.lt_of_succ_lt_succ upper⟩
  have first : index.castSucc = left := Fin.ext rfl
  have last : index.succ = right := Fin.ext next
  exact Eq.mp (congrArg₂ (fun first last : CoherentNamed =>
      NamedEquivalent first.name last.name)
    (congrArg terminalHead first) (congrArg initialHead last)) (meetings.get index)

/-- Read each physical source's same completed observation output in original chronological order. -/
@[expose] public def head (index : Fin 6) := (observations.get index).output

/-- Read each independently computed crossing count from its original physical comparison. -/
@[expose] public def count (index : Fin 6) : Int := ((compared.get index).get 1).traversal.crossings

/-- The old physical productive fold retains its exact original six completed observation heads. -/
public theorem output_original : Angular.Physical.output =
    Sum.sumList (List.ofFn head) := by
  have heads : ∀ index : Fin 6, Angular.Physical.head index = head index := by
    intro index
    refine Fin.cases ?_ (fun one => Fin.cases ?_ (fun two => Fin.cases ?_ (fun three =>
      Fin.cases ?_ (fun four => Fin.cases ?_ (fun five =>
        Fin.cases ?_ (fun empty => Fin.elim0 empty) five) four) three) two) one) index
    all_goals rfl
  have same := Map.map_congr_left
    (function := Angular.Physical.head) (other := head) (values := JacobianTriangle.word)
    (fun index _ => heads index)
  have order : JacobianTriangle.word = List.ofFn (fun index : Fin 6 => index) := by decide
  exact congrArg Sum.sumList (same.trans
    ((congrArg (fun word => word.map head) order).trans map_ofFn))

/-- Both finite count folds retain the same original chronological six crossing operands. -/
public theorem count_original : (List.ofFn count).foldr Int.add 0 = Readings.count := by
  change count 0 + (count 1 + (count 2 + (count 3 + (count 4 + (count 5 + 0))))) =
    ((((((0 + count 0) + count 1) + count 2) + count 3) + count 4) + count 5)
  ring1

/-- The six-entry fold retains both original outer heads and the independently computed whole count. -/
@[expose] public def whole : Endpoint.Reading Angular.Physical.output
    (initialHead 0) (terminalHead 5) Anchors.canonicalFolds.1 Readings.count :=
  Eq.mp (congrArg (fun total => Endpoint.Reading Angular.Physical.output
      (initialHead 0) (terminalHead 5) Anchors.canonicalFolds.1 total) count_original)
    (Endpoint.Reading.ofFn head initialHead terminalHead Anchors.canonicalFolds.1 count 0 5
      rfl rfl (fun index => readings.get index) adjacent Angular.Physical.output output_original)

/-- The full word controller adopts the original output and every supplied per-occurrence and meeting factor. -/
private theorem whole_original : whole =
    Eq.mp (congrArg (fun total => Endpoint.Reading Angular.Physical.output
      (initialHead 0) (terminalHead 5) Anchors.canonicalFolds.1 total) count_original)
    (Endpoint.Reading.ofFn head initialHead terminalHead Anchors.canonicalFolds.1 count 0 5
      rfl rfl (fun index => readings.get index) adjacent
      Angular.Physical.output output_original) := by rfl

/-- The first endpoint retains the complete original physical east anchor fold. -/
public theorem outer_first : (firsts.get 0).fold = Normalized.Period.anchor.fold :=
  (early_folds 0).1.trans ((Endpoint.Observation.cast_fold _ _).trans Endpoints.initial_zero_fold)

/-- The last endpoint retains the complete original independent source-frame east anchor fold. -/
public theorem outer_last : (lasts.get 5).fold = (Relative.Scans.firstAnchors.get 0).fold :=
  Missing.FinalCorner.terminal_fold.trans ((Raw.Covered.CanonicalAnchors.terminal_fold 2).trans
    Raw.Covered.CanonicalAnchors.east_fold)

/-- The actual independent outer anchors compare through their original saved primitive/controllers. -/
@[expose] public def outer_compared : NamedEquivalent (initialHead 0).name (terminalHead 5).name :=
  Eq.mpr (congrArg₂ (fun first last : CoherentNamed × GeometricApproximation =>
    NamedEquivalent first.1.name last.1.name) outer_first outer_last) ComponentSources.independentAnchors

/-- Genuine physical phase closure removes the endpoint difference while retaining both original outer operands. -/
private def closed : Endpoint.Reading Angular.Physical.output
    (initialHead 0) (initialHead 0) Anchors.canonicalFolds.1 Readings.count :=
  Endpoint.Reading.reanchor Angular.Physical.output
    (initialHead 0) (terminalHead 5) (initialHead 0) (initialHead 0) Anchors.canonicalFolds.1
    Readings.count whole (.refl _) outer_compared.symm

/-- Per-entry readings derive the same observed physical word as its computed signed multiple of the original period. -/
private def period_multiple : NamedEquivalent Angular.Physical.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Readings.count : Canonical)) Anchors.canonicalFolds.1).name := by
  let multiple := CoherentNamed.mul (CoherentNamed.Coherence.exact
    (Readings.count : Canonical)) Anchors.canonicalFolds.1
  exact closed.trans
    ((Congruence.coherentAdd_respects (subtractName (initialHead 0) (initialHead 0))
      (CoherentNamed.Coherence.exact 0) multiple multiple (Neg.coherentAdd_neg_right (initialHead 0))
      (NamedEquivalent.refl multiple.name)).trans (Add.coherentAdd_zero_left multiple))

/-- Independent Jacobian-image tangent geometry turns the derived physical source reading into one retained period. -/
private def period : NamedEquivalent Angular.Physical.output.name Anchors.canonicalFolds.1.name := by
  have scalar : (Readings.count : Canonical) = 1 :=
    (congrArg (fun total : Int => (total : Canonical)) Readings.count_one).trans (by decide)
  have multiple := Eq.mpr (congrArg (fun value : Canonical => NamedEquivalent
      (CoherentNamed.mul (CoherentNamed.Coherence.exact value) Anchors.canonicalFolds.1).name
      Anchors.canonicalFolds.1.name) scalar) (Mul.coherentMul_one_left Anchors.canonicalFolds.1)
  exact period_multiple.trans multiple

end EntryReadings

end Jacobian.Boundary.SurfaceReference.Triangle.Physical.Perimeter


end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain

end
