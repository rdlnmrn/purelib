module

import Purelib.Topology.Surface.Triangulation.Preparation

import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.LinearAlgebra.Coordinates2.Matrix

import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source.Observation
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence

import Purelib.Examples.Geometry.Sphere.Reference
import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Rows
import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched

/-!
# Reference Seams Links on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched.Fold

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- Read the existing positive-period reference whole head at its original actual star occurrence. -/
public def firstHead (vertex : Fin 6) : CoherentNamed := (weightedBanks.get vertex).1.2.2.1.val

/-- Read the existing forward-corner reference whole head with its original closed-link order. -/
@[expose] public def lastHead (vertex : Fin 6) : CoherentNamed := (weightedBanks.get vertex).2.2.2.1.val

/-- The positive-period head is the exact old cached weighted whole output. -/
public theorem firstHead_original (vertex : Fin 6) :
    firstHead vertex = (weightedBanks.get vertex).1.2.2.1.val := by
  dsimp only [firstHead]

/-- The forward-corner head is the exact old cached weighted whole output. -/
public theorem lastHead_original (vertex : Fin 6) :
    lastHead vertex = (weightedBanks.get vertex).2.2.2.1.val := by
  dsimp only [lastHead]

/-- Read the original filled source head from the same saved link/source observation bank. -/
public def filledHead (vertex : Fin 6) : CoherentNamed :=
  (Links.cached.get vertex).filledOutput (Links.observed.get vertex)

/-- The source telescope reads the same exact old filled head through its original retained projection. -/
public theorem output_original (vertex : Fin 6) : (builderSources vertex).right.output = filledHead vertex :=
  (Boundary.Values.output_original vertex).trans
    (Filling.LinkCache.filledOutput_interior (Links.cached.get vertex) (closed vertex)
      (Links.observed.get vertex)).symm

/-- The retained per-star comparison has its exact original filled source and signed reference heads. -/
public def single (vertex : Fin 6) :=
  let retained := references.get vertex
  let before := Eq.ndrec (motive := fun output : CoherentNamed =>
    NamedEquivalent output.name retained.1.name) retained.2.val (output_original vertex)
  have targetOriginal : retained.1 = CoherentNamed.add (firstHead vertex) (CoherentNamed.neg (lastHead vertex)) :=
    retained.2.property.trans
      (congrArg₂ CoherentNamed.add (firstHead_original vertex).symm
        (congrArg CoherentNamed.neg (lastHead_original vertex).symm))
  Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent (filledHead vertex).name output.name)
    before targetOriginal

/-- Exact scalar head equations transport the same controller without eliminating a closed cache value. -/
public def atHeads (originalFirst originalLast originalDifference first last difference : CoherentNamed)
    (firstOriginal : first = originalFirst) (lastOriginal : last = originalLast)
    (differenceOriginal : difference = originalDifference)
    (compared : NamedEquivalent originalDifference.name
      (CoherentNamed.add originalFirst (CoherentNamed.neg originalLast)).name) :
    NamedEquivalent difference.name (CoherentNamed.add first (CoherentNamed.neg last)).name :=
  let before := Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent output.name
    (CoherentNamed.add originalFirst (CoherentNamed.neg originalLast)).name) compared differenceOriginal.symm
  Eq.ndrec (motive := fun output : CoherentNamed => NamedEquivalent difference.name output.name)
    before (congrArg₂ CoherentNamed.add firstOriginal.symm (congrArg CoherentNamed.neg lastOriginal.symm))

/-- Adopt the original saved star controller at the exact three heads supplied by the whole-word fold. -/
public def onHeads (vertex : Fin 6) (first last difference : CoherentNamed)
    (firstOriginal : first = firstHead vertex) (lastOriginal : last = lastHead vertex)
    (differenceOriginal : difference = filledHead vertex) :=
  atHeads (firstHead vertex) (lastHead vertex) (filledHead vertex) first last difference
    firstOriginal lastOriginal differenceOriginal (single vertex)

/-- Materialize the genuinely missing canonical and filled whole folds from the same retained six-link source bank. -/
@[expose] public def interiorFolds := Filling.interiorSourceFolds Links.cached Links.observed

/-- The actual positive-period reference fold keeps the original interior-vertex occurrence order. -/
@[expose] public def firstWhole := Sum.sumList (Octahedron.surface.interiorVertices.map firstHead)

/-- The actual forward-corner reference fold keeps the same original occurrence order and multiplicities. -/
@[expose] public def lastWhole := Sum.sumList (Octahedron.surface.interiorVertices.map lastHead)

/-- The original filled whole output is its genuine ordered period-reference minus forward-corner-reference fold.

All per-occurrence comparisons reuse the same saved weighted FTC and whole
star observations. Both supplied reference folds and the independently
observed filled whole remain distinct owners in the original signed order.
-/
public def filled_meaning := Sum.difference_ofObservations firstHead lastHead filledHead onHeads
  Octahedron.surface.interiorVertices firstWhole lastWhole interiorFolds.2.val rfl rfl interiorFolds.2.property.2

/-- The old canonical-minus-filled source fold retains its full original independent paired-source interpretation. -/
public def interior_meaning := Filling.sourceFolds_interior_difference Links.cached Links.observed
  Links.components Links.componentObserved Links.balance.1 interiorFolds.1 interiorFolds.2.val
  interiorFolds.2.property.1 interiorFolds.2.property.2

/-- Retain the full geometric filled-source interpretation inside the same original interior correction. -/
public def correction_meaning :=
  interior_meaning.trans
    (Congruence.coherentAdd_respects interiorFolds.1 interiorFolds.1
      (CoherentNamed.neg interiorFolds.2.val)
      (CoherentNamed.neg (CoherentNamed.add firstWhole (CoherentNamed.neg lastWhole)))
      (NamedEquivalent.refl _) (coherentNeg_respects _ _ filled_meaning))

/-- Retain the complete canonical-minus-filled expression with the derived ordered filled-source interpretation. -/
@[expose] public def correctedInterior := CoherentNamed.add interiorFolds.1
  (CoherentNamed.neg (CoherentNamed.add firstWhole (CoherentNamed.neg lastWhole)))

/-- The retained corrected interior head has its exact original arithmetic constructor equation. -/
public theorem correctedInterior_original : correctedInterior = CoherentNamed.add interiorFolds.1
    (CoherentNamed.neg (CoherentNamed.add firstWhole (CoherentNamed.neg lastWhole))) := by
  dsimp only [correctedInterior]

/-- The full original frame/interior residual retains both signed reference wholes and the canonical whole. -/
@[expose] public def residual := Sum.sumList
  [Links.balance.1.1, quotientOutput, CoherentNamed.neg correctedInterior]

/-- The residual retains its exact supplied three-head fold without altering either original source bank. -/
public theorem residual_original : residual = Sum.sumList
    [Links.balance.1.1, quotientOutput, CoherentNamed.neg correctedInterior] := by
  dsimp only [residual]

/-- The old complete frame source keeps its exact original three-head fold. -/
public theorem frame_original : Frame.output = Sum.sumList
    [Links.balance.1.1, quotientOutput, CoherentNamed.neg Links.balance.1.2.1] := by
  dsimp only [Frame.output]

/-- Replace one supplied correction head in two actual three-head residual folds using its retained controller. -/
@[expose] public def atResidualHeads (boundary frame oldCorrection newCorrection before after : CoherentNamed)
    (beforeOriginal : before = Sum.sumList [boundary, frame, CoherentNamed.neg oldCorrection])
    (afterOriginal : after = Sum.sumList [boundary, frame, CoherentNamed.neg newCorrection])
    (compared : NamedEquivalent oldCorrection.name newCorrection.name) :
    NamedEquivalent before.name after.name :=
  let zero := CoherentNamed.Coherence.exact 0
  let negative := coherentNeg_respects oldCorrection newCorrection compared
  let tail := Congruence.coherentAdd_respects (CoherentNamed.neg oldCorrection)
    (CoherentNamed.neg newCorrection) zero zero negative (NamedEquivalent.refl _)
  let middle := Congruence.coherentAdd_respects frame frame
    (CoherentNamed.add (CoherentNamed.neg oldCorrection) zero)
    (CoherentNamed.add (CoherentNamed.neg newCorrection) zero) (NamedEquivalent.refl _) tail
  let relation := Congruence.coherentAdd_respects boundary boundary
    (CoherentNamed.add frame (CoherentNamed.add (CoherentNamed.neg oldCorrection) zero))
    (CoherentNamed.add frame (CoherentNamed.add (CoherentNamed.neg newCorrection) zero))
    (NamedEquivalent.refl _) middle
  let onBefore := Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
    (Sum.sumList [boundary, frame, CoherentNamed.neg newCorrection]).name) relation beforeOriginal.symm
  Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent before.name head.name)
    onBefore afterOriginal.symm

/-- Retain one supplied source controller through an exact target-head equation. -/
public def atTarget (source before after : CoherentNamed) (compared : NamedEquivalent source.name before.name)
    (original : before = after) : NamedEquivalent source.name after.name :=
  Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent source.name head.name) compared original

/-- The original correction controller adopts its exact retained full interior target head. -/
public def correctedInterior_meaning := atTarget Links.balance.1.2.1
  (CoherentNamed.add interiorFolds.1
    (CoherentNamed.neg (CoherentNamed.add firstWhole (CoherentNamed.neg lastWhole))))
  correctedInterior correction_meaning correctedInterior_original.symm

/-- The actual original SourceBalance has its complete ordered frame, canonical and filled-reference interpretation.

The nonempty twelve-programme frame output, original independent Euler
source, canonical whole and both signed reference wholes stay retained.
The genuine six-star source/FTC controllers derive the filled term; no
zero, desired count, Euler balance or curvature premise is supplied.
-/
public def source_balance :=
  Frame.balance_reading.trans
    (atResidualHeads Links.balance.1.1 quotientOutput Links.balance.1.2.1 correctedInterior Frame.output residual
      frame_original residual_original correctedInterior_meaning)

/-- The full retained geometric source residual reads its same independently computed signed coefficient and period.

This is the original source/frame interpretation with its full retained
residual. Curvature identification remains a separate theorem.
-/
@[expose] public def residual_reading := source_balance.symm.trans Links.reading

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched.Fold

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched.Fold

open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- A genuinely empty component list contributes its exact zero scanner sum without inspecting any observation. -/
private theorem emptyCount {count : Nat} (empty : count = 0) (values : Fin count → Int) :
    ((List.ofFn (fun index : Fin count => index)).map values).foldl Int.add 0 = 0 := by
  cases empty
  rfl

/-- The same six corrections, empty boundary and genuine Euler integer give the actual zero residual.

The actual signed scanner fold is minus two, the geometric corner
characteristic is two, and the mesh boundary is empty. The source residual
is read through its original scalar law, with no source-output inference.
-/
public theorem residual_integer :
    Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved = 0 := by
  have boundaryCount := emptyCount Links.boundary_count
    (fun index => (Links.componentObserved.get index).2.2.crossings)
  have counts := congrArg₂ (fun first last : Int => first - Octahedron.owner.eulerCharacteristic - last)
    boundaryCount Integers.correction_fold
  have value : (0 : Int) - Octahedron.owner.eulerCharacteristic - (-2) = 0 := by decide
  exact (Filling.physicalSourceResidual_eq Links.cached Links.observed Links.components Links.componentObserved).trans
    (counts.trans value)

/-- Transport one saved period reader through a proved scalar integer equality without reducing either whole head. -/
public def atZeroCount (output period : CoherentNamed) (count : Int) (zero : count = 0)
    (reading : NamedEquivalent output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical)) period).name) :
    NamedEquivalent output.name
      (CoherentNamed.mul (CoherentNamed.Coherence.exact ((0 : Int) : Canonical)) period).name :=
  Eq.ndrec (motive := fun value : Int => NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (value : Canonical)) period).name) reading zero

/-- The same full signed residual has zero source reading because its original geometric integer is proved zero. -/
private def geometric_zero : NamedEquivalent residual.name (CoherentNamed.Coherence.exact 0).name :=
  (atZeroCount residual Realized.Canonical.canonicalFolds.1
    (Filling.physicalSourceResidual Links.cached Links.observed Links.components Links.componentObserved)
    residual_integer residual_reading).trans
      (Mul.coherentMul_zero_left Realized.Canonical.canonicalFolds.1)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Based.Star.Whole.Actual.Matched.Fold
