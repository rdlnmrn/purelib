module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordLiftRows
import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve.Clock

/-! # Direct affine clock bounds for the original contact word rows -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactChordRow

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Differential
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison (RaySquare)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {level height : Sparse Rational 2} {grid : Quadrature} (row : ContactChordRow level height grid)

/-- Read the actual original affine chord at the supplied independent tagged clock. -/
@[expose] public def readChord (clock : Quadrature) : Rational :=
  chordReading (contactFrameJet level height grid row.1.1).1 (contactFrameJet level height grid row.1.2).1 clock

/-- Compare any two original chord clocks by the exact rational affine modulus.

The constant numerator and direct norm variation preserve short chord
scales. A positive endpoint dot product gives a useful norm floor even
when a coordinate pivot of the original geometric scan is small.
-/
public def clockSlope : {slope : Rational // 0 ≤ slope ∧ ∀ first last : Quadrature,
    Fraction.abs (readChord row first - readChord row last) ≤
      slope * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth)} :=
  let first := (contactFrameJet level height grid row.1.1).1
  let last := (contactFrameJet level height grid row.1.2).1
  let modulus := affineClockModulus first last (RaySquare.framed row.2)
  ⟨modulus.val, modulus.property.1, modulus.property.2.1⟩

/-- The actual affine readback is the same original prepared coefficient on every clock. -/
public theorem readChord_eq (clock : Quadrature) :
    readChord row clock = Purelib.Integration.Partition.Interval.taggedReading clock.cells
      (fun time => ((prepared row).turningCoefficient 1 time).re) :=
  taggedReading_eq row clock

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactChordRow
