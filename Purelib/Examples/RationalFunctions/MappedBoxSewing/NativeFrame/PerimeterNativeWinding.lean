module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundarySources

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.InterpolationStrips

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Perimeter

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersSeams
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.CornersRadialCore

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Source
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Scans
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference

import Purelib.Data.Int.Arithmetic
import Purelib.Geometry.Rational.Polygon.Turning.Realization
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.RationalFunctions.Curve.Turning
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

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

namespace Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Data.List
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Traces.Sources.Chords

/-- Read the original native side or corner cut count at its same signed boundary occurrence. -/
private def nativeCrossing (item : Bool × Fin 4) : Int :=
  Bool.casesOn item.1 (Scans.scans.get item.2).traversal.crossings
    (Corners.Radial.scans.get item.2).traversal.crossings

/-- Retain the ordered count of the eight original native side and corner scanners. -/
private def nativeCount : Int := (Connectors.word.map nativeCrossing).foldr Int.add 0

/-- The actual ten-word coordinate path reads the native eight counts and both separately oriented seam counts. -/
private theorem native_seam_counts : whole.2.crossings = nativeCount +
    Interpolation.Strips.eastCount - Interpolation.Strips.westCount := by
  have actual := whole_crossings
  change whole.2.crossings =
    (Scans.scans.get 0).traversal.crossings +
      ((Corners.Radial.scans.get 0).traversal.crossings +
      ((Scans.scans.get 1).traversal.crossings +
      ((Corners.Radial.scans.get 1).traversal.crossings +
      (Corners.Seams.reversePath.crossings +
      ((Scans.scans.get 2).traversal.crossings +
      ((Corners.Radial.scans.get 2).traversal.crossings +
      ((Scans.scans.get 3).traversal.crossings +
      ((Corners.Radial.scans.get 3).traversal.crossings +
      (BoundaryWord.forward.chain.crossings + 0))))))))) at actual
  have native : nativeCount =
    (Scans.scans.get 0).traversal.crossings +
      ((Corners.Radial.scans.get 0).traversal.crossings +
      ((Scans.scans.get 1).traversal.crossings +
      ((Corners.Radial.scans.get 1).traversal.crossings +
      ((Scans.scans.get 2).traversal.crossings +
      ((Corners.Radial.scans.get 2).traversal.crossings +
      ((Scans.scans.get 3).traversal.crossings +
      ((Corners.Radial.scans.get 3).traversal.crossings + 0))))))) := rfl
  have west := Interpolation.Strips.west_reverse_count
  have east := Interpolation.Strips.east_count
  omega0

/-- Genuine shifted-seam geometry retains the two endpoint carries in the native-eight versus closed-ten count.

The original west path is reversed and the east path is forward. Their
full displacements cancel, while their independently computed absolute
cut counts retain the difference of the two original initial-phase carries.
-/
private theorem native_seam_carry : whole.2.crossings = nativeCount +
    Interpolation.Strips.phaseCarries.1 - Interpolation.Strips.phaseCarries.2 := by
  have ordered := native_seam_counts
  have geometry := Interpolation.Strips.west_carry
  omega0

/-- Read the raw doubled winding of the same retained native polynomial side or corner edge. -/
private def nativeRaw (item : Bool × Fin 4) : Int :=
  Bool.casesOn item.1 (Source.preparations.get item.2).edge.doubledWinding
    (Corners.Radial.prepared item.2).edge.doubledWinding

/-- Retain both original quarter-phase endpoints of each native side or corner path. -/
private def nativeQuarter (item : Bool × Fin 4) : Int :=
  Bool.casesOn item.1
    (Path.Winding.quarterPhase (Source.preparations.get item.2).edge
        (Source.preparations.get item.2).edge.stop -
      Path.Winding.quarterPhase (Source.preparations.get item.2).edge
        (Source.preparations.get item.2).edge.start)
    (Path.Winding.quarterPhase (Corners.Radial.prepared item.2).edge
        (Corners.Radial.prepared item.2).edge.stop -
      Path.Winding.quarterPhase (Corners.Radial.prepared item.2).edge
        (Corners.Radial.prepared item.2).edge.start)

/-- The original eight-path raw normalization retains every quarter endpoint and the actual signed scanner count. -/
private theorem native_raw_four : (Connectors.word.map nativeRaw).foldr Int.add 0 =
    (Connectors.word.map nativeQuarter).foldr Int.add 0 + 4 * nativeCount := by
  have each (item : Bool × Fin 4) : nativeRaw item = nativeQuarter item + 4 * nativeCrossing item := by
    rcases item with ⟨kind, side⟩
    cases kind
    · exact (Scans.scans.get side).raw_eq
    · exact (Corners.Radial.scans.get side).raw_eq
  have folded (word : List (Bool × Fin 4)) : (word.map nativeRaw).foldr Int.add 0 =
      (word.map nativeQuarter).foldr Int.add 0 + 4 * (word.map nativeCrossing).foldr Int.add 0 := by
    induction word with
    | nil => rfl
    | cons head tail induction =>
        change nativeRaw head + (tail.map nativeRaw).foldr Int.add 0 =
          nativeQuarter head + (tail.map nativeQuarter).foldr Int.add 0 +
            4 * (nativeCrossing head + (tail.map nativeCrossing).foldr Int.add 0)
        rewrite [each head, induction]
        omega0
  exact folded Connectors.word

/-- The same raw eight-path inventory reads the closed ten-word scan with its genuine seam endpoint correction. -/
private theorem native_raw_seams : (Connectors.word.map nativeRaw).foldr Int.add 0 =
    (Connectors.word.map nativeQuarter).foldr Int.add 0 +
      4 * (whole.2.crossings - Interpolation.Strips.phaseCarries.1 +
        Interpolation.Strips.phaseCarries.2) := by
  have raw := native_raw_four
  have count := native_seam_carry
  omega0

/-- The saved ten-head source reader keeps the native eight counts and both actual seam endpoint carries.

Only the derived integer equality transports the original completed
controller. Its whole source output, all heads, both seam observations,
the closed anchor and the original canonical period are retained unchanged.
-/
private def source_native_seams : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      ((nativeCount + Interpolation.Strips.phaseCarries.1 -
        Interpolation.Strips.phaseCarries.2 : Int) : Canonical)) Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
      source_period native_seam_carry

/-- Integer-index transport preserves the complete original saved source comparison controller. -/
private theorem source_native_seams_original : HEq source_native_seams source_period := by
  have retained {first last : Int} (same : first = last)
      (reading : NamedEquivalent output.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (first : Canonical)) Anchors.canonicalFolds.1).name) :
      HEq (Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
        (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) Anchors.canonicalFolds.1).name)
          reading same) reading := by
    cases same
    rfl
  exact retained native_seam_carry source_period

/-- The independent Euler scan reads the same native/seam count without identifying an atlas frame inventory. -/
private theorem native_seam_euler : nativeCount + Interpolation.Strips.phaseCarries.1 -
    Interpolation.Strips.phaseCarries.2 = eulerPath.original.crossings :=
  native_seam_carry.symm.trans independent_euler_crossings

end Jacobian.Boundary.SurfaceReference.NativeFrame.Perimeter

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
