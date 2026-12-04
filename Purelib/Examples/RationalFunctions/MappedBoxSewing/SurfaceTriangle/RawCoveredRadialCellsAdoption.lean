module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawNormalized
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCovered
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredChordPaths
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.RawCoveredRadialCells

import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceTriangle.Raw

import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Rat.Interval.Basic
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Data.Rat.Geometric.Contraction
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Chords
import Purelib.Data.Vector.Dependent.Rows
import Purelib.Data.Vector.Basic
import Purelib.RationalFunctions.Ascending.Rational.Basic
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Gaussian.Basic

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

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.DependentVector (ofFn_vectorOfFn_get)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms)

namespace Raw.Covered.RadialCells

/-- The original chord schedule keeps its actual positive-parameter endpoint floor and ceiling. -/
private theorem quadratic_schedule (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    (ChordPaths.blocks.get root).get index = Purelib.Data.Rat.Geometric.Contraction.block
      (min 1 (1 : Rational) * (ChordPaths.geometry.get root).minima index)
      ((ChordPaths.ceilings.get root).get index) := by
  dsimp only [ChordPaths.blocks]
  exact ofFn_vectorOfFn_get
    (lengthAt := fun row => (Covered.leaves.get row).length) _ root index

/-- Adopt the complete original strict-leaf radial bank through the positive-parameter supplier.

The original chord, source cell, weighted endpoint bounds, scalar caches
and partition are retained. The supplied complete bank keeps every original
physical preparation, projection, programme and already completed head.
-/
private def retained (root : Fin 3) (index : Fin (Covered.leaves.get root).length) : Cells root index :=
  ((ChordPaths.geometry.get root).source index).quadratic_halfPlane_segment_cellPrograms
    ((ChordPaths.geometry.get root).cell index)
    ((ChordPaths.geometry.get root).first index) ((ChordPaths.geometry.get root).last index)
    ((ChordPaths.geometry.get root).first_point index) ((ChordPaths.geometry.get root).last_point index)
    (ChordPaths.domain root index) ((ChordPaths.geometry.get root).curves index)
    ((ChordPaths.geometry.get root).curves_original index) ((ChordPaths.geometry.get root).preparations.get index)
    ((ChordPaths.geometry.get root).pivots index) ((ChordPaths.geometry.get root).pivots_source index)
    ((ChordPaths.geometry.get root).minima index) ((ChordPaths.geometry.get root).minima_source index)
    1 (by decide) ((ChordPaths.ceilings.get root).get index) (ChordPaths.ceiling_original root index)
    ((ChordPaths.reciprocals.get root).get index) ((ChordPaths.blocks.get root).get index)
    (reciprocal_original root index) (quadratic_schedule root index) ((partitions.get root).get index)
    ⟨(ChordPaths.geometry.get root).curves index, rfl⟩ (some ((banks.get root).get index))

/-- The complete retained radial bank is the same original saved value at every actual strict-leaf occurrence. -/
private theorem retained_original (root : Fin 3) (index : Fin (Covered.leaves.get root).length) :
    retained root index = (banks.get root).get index :=
  quadratic_halfPlane_segment_cellPrograms_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The adopted row returns the same original physical preparation rather than a reconstructed restriction. -/
private theorem retained_physical (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    CellPrograms.physical (retained root index) cell =
      CellPrograms.physical ((banks.get root).get index) cell :=
  congrArg (fun bank : Cells root index => CellPrograms.physical bank cell) (retained_original root index)

/-- The positive-parameter adoption preserves the actual old programme and its completed head together. -/
private theorem retained_source (root : Fin 3) (index : Fin (Covered.leaves.get root).length)
    (cell : Fin ((partitions.get root).get index).count) :
    (CellPrograms.program (retained root index) cell, CellPrograms.head (retained root index) cell) =
      (CellPrograms.program ((banks.get root).get index) cell,
        CellPrograms.head ((banks.get root).get index) cell) :=
  congrArg (fun bank : Cells root index => (CellPrograms.program bank cell, CellPrograms.head bank cell))
    (retained_original root index)

end Raw.Covered.RadialCells

end Jacobian.Boundary.SurfaceReference.Triangle

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
