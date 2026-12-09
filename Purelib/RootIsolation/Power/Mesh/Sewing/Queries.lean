module

public import Purelib.RootIsolation.Power.MeshCoords.Sides
public import Purelib.RootIsolation.Power.Mesh.Sewing.Coordinates
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Equivalence.Sampling
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Geometry.Rational.Affine.Segment

/-! Actual whole-face side queries compare through the same retained seam,
with each cell's own inverse bank and both supplied signed output caches. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Seam

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent Equivalent)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}

/-- Two supplied whole-face side queries agree through the original saved regular seam.

Both independent budgets, leaf-coordinate banks, signed edge inverse banks
and output tuples remain actual inputs. The three y comparisons and exact
x comparison are constructed once as values before tolerance requests.
-/
public def queries_equivalent
    (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (otherBudget : Budget otherCell otherClearance degree) (otherMesh : Mesh otherBudget)
    (other : EdgeBank otherMesh) (edge : PreparedBoxBoundary.Edge) (seam : Seam bank other edge)
    (firstCoordinates : Mesh.Coordinates mesh) (lastCoordinates : Mesh.Coordinates otherMesh)
    (firstLocation : EntryLocation firstCoordinates seam.first.1)
    (lastLocation : EntryLocation lastCoordinates seam.last.1)
    (firstInverse : Entry.Coordinates mesh seam.first.1)
    (lastInverse : Entry.Coordinates otherMesh seam.last.1)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (firstQuery : SideQuery budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
      seam.first.1 seam.first.2.val sheet time unit)
    (lastQuery : SideQuery otherBudget otherMesh other lastCoordinates lastLocation.1 lastLocation.2.val
      seam.last.1 seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit))
    (firstSamples : Entry.SignedSamples budget mesh bank seam.first.1 seam.first.2.property.1
      firstInverse seam.first.2.val sheet time unit)
    (lastSamples : Entry.SignedSamples otherBudget otherMesh other seam.last.1 seam.last.2.property.1
      lastInverse seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit)) :
    NamedEquivalent (CoherentNamed.ofApproximation firstQuery.input.toApproximation).name
      (CoherentNamed.ofApproximation lastQuery.input.toApproximation).name ×
    NamedEquivalent (CoherentNamed.ofApproximation firstQuery.geometric.toApproximation).name
      (CoherentNamed.ofApproximation lastQuery.geometric.toApproximation).name := by
  have opposite : signedKey seam.last.1 seam.last.2.val = (signedKey seam.first.1 seam.first.2.val).swap :=
    seam.last.2.property.2.trans (congrArg Prod.swap seam.first.2.property.2).symm
  have pointSame : seam.last.1.signedPoint seam.last.2.val (1 - time) =
      seam.first.1.signedPoint seam.first.2.val time :=
    (seam.last.1.signedPoint_eq seam.last.2.val (1 - time)).trans
      ((congrArg (fun endpoints : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical =>
        Affine.line endpoints.1 (endpoints.2 - endpoints.1) (1 - time)) opposite).trans
          ((Affine.Segment.line_reverse (signedKey seam.first.1 seam.first.2.val).1
            (signedKey seam.first.1 seam.first.2.val).2 time).trans
              (seam.first.1.signedPoint_eq seam.first.2.val time).symm))
  have firstPoint := QueryAt.side_point budget mesh bank firstCoordinates firstLocation.1
    firstLocation.2.val seam.first.1 firstLocation.2.property.symm seam.first.2.val sheet time unit firstQuery
  have lastPoint := QueryAt.side_point otherBudget otherMesh other lastCoordinates lastLocation.1
    lastLocation.2.val seam.last.1 lastLocation.2.property.symm seam.last.2.val (seam.lastSheet sheet)
    (1 - time) (Entry.orientedTime_inside true unit) lastQuery
  let x := (Equivalent.of_constant_samples firstQuery.input.toApproximation lastQuery.input.toApproximation
    (seam.first.1.signedPoint seam.first.2.val time) firstPoint
    (fun stage => (lastPoint stage).trans pointSame)).toNamed
  let firstToEdge := QueryAt.side_edge_equivalent budget mesh bank firstCoordinates firstLocation.1
    firstLocation.2.val seam.first.1 firstLocation.2.property.symm seam.first.2.property.1 firstInverse
    seam.first.2.val sheet time unit firstQuery firstSamples
  let across := samples_equivalent budget mesh bank otherBudget otherMesh other edge seam
    firstInverse lastInverse sheet time unit firstSamples lastSamples
  let lastToEdge := QueryAt.side_edge_equivalent otherBudget otherMesh other lastCoordinates lastLocation.1
    lastLocation.2.val seam.last.1 lastLocation.2.property.symm seam.last.2.property.1 lastInverse
    seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit) lastQuery lastSamples
  let y := firstToEdge.trans (across.trans lastToEdge.symm)
  exact ⟨x, y⟩

set_option genInjectivity false in
/-- The two actual original query tuples and their retained paired whole-side comparisons.

Both queries keep their exact leaf/sheet/half and signed clocks alongside
their retained input and output named equivalences.
-/
public structure QueriesAt
    (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (otherBudget : Budget otherCell otherClearance degree) (otherMesh : Mesh otherBudget)
    (other : EdgeBank otherMesh) (edge : PreparedBoxBoundary.Edge) (seam : Seam bank other edge)
    (firstCoordinates : Mesh.Coordinates mesh) (lastCoordinates : Mesh.Coordinates otherMesh)
    (firstLocation : EntryLocation firstCoordinates seam.first.1)
    (lastLocation : EntryLocation lastCoordinates seam.last.1)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 where
  /-- The first side's original face query at the supplied sheet and clock. -/
  firstQuery : SideQuery budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
    seam.first.1 seam.first.2.val sheet time unit
  /-- The opposite side's original face query at the matched sheet and reversed clock. -/
  lastQuery : SideQuery otherBudget otherMesh other lastCoordinates lastLocation.1 lastLocation.2.val
    seam.last.1 seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit)
  /-- The retained named equivalence of both exact base-input programs. -/
  inputEquivalent : NamedEquivalent (CoherentNamed.ofApproximation firstQuery.input.toApproximation).name
    (CoherentNamed.ofApproximation lastQuery.input.toApproximation).name
  /-- The retained named equivalence of both geometric root-output programs. -/
  outputEquivalent : NamedEquivalent (CoherentNamed.ofApproximation firstQuery.geometric.toApproximation).name
    (CoherentNamed.ofApproximation lastQuery.geometric.toApproximation).name

/-- Prepare each original face query once and retain the actual paired seam comparison.

The signed edge samples and both original inverse-coordinate banks are
supplied retained values. Original side preparation is invoked once per
query, and the returned comparisons are stored before later requests.
-/
public def prepareQueries
    (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (otherBudget : Budget otherCell otherClearance degree) (otherMesh : Mesh otherBudget)
    (other : EdgeBank otherMesh) (edge : PreparedBoxBoundary.Edge) (seam : Seam bank other edge)
    (firstCoordinates : Mesh.Coordinates mesh) (lastCoordinates : Mesh.Coordinates otherMesh)
    (firstLocation : EntryLocation firstCoordinates seam.first.1)
    (lastLocation : EntryLocation lastCoordinates seam.last.1)
    (firstInverse : Entry.Coordinates mesh seam.first.1)
    (lastInverse : Entry.Coordinates otherMesh seam.last.1)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (firstSamples : Entry.SignedSamples budget mesh bank seam.first.1 seam.first.2.property.1
      firstInverse seam.first.2.val sheet time unit)
    (lastSamples : Entry.SignedSamples otherBudget otherMesh other seam.last.1 seam.last.2.property.1
      lastInverse seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit)) :
    QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit :=
  let firstQuery := prepareSide budget mesh bank firstCoordinates firstLocation.1 firstLocation.2.val
    seam.first.1 seam.first.2.val sheet time unit
  let lastQuery := prepareSide otherBudget otherMesh other lastCoordinates lastLocation.1 lastLocation.2.val
    seam.last.1 seam.last.2.val (seam.lastSheet sheet) (1 - time) (Entry.orientedTime_inside true unit)
  let compared := queries_equivalent budget mesh bank otherBudget otherMesh other edge seam
    firstCoordinates lastCoordinates firstLocation lastLocation firstInverse lastInverse sheet time unit
    firstQuery lastQuery firstSamples lastSamples
  ⟨firstQuery, lastQuery, compared.1, compared.2⟩

namespace QueriesAt

variable {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}
  {seam : Seam bank other edge} {firstCoordinates : Mesh.Coordinates mesh}
  {lastCoordinates : Mesh.Coordinates otherMesh}
  {firstLocation : EntryLocation firstCoordinates seam.first.1}
  {lastLocation : EntryLocation lastCoordinates seam.last.1}
  {sheet : Fin degree.value} {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}

/-- Read the stored input comparison on the two identical original geometric streams.

The original canonical-sampling round trips preserve both actual input
owners. The stored x comparison is consumed as a value; no face query,
Coordinate, seam classification or replacement input is prepared.
-/
@[expose] public def inputs_equivalent
    (queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit) :
    Equivalent queries.firstQuery.input.toApproximation queries.lastQuery.input.toApproximation :=
  Equivalent.trans (Equivalent.toNamed_sampling queries.firstQuery.input.toApproximation).symm
    (Equivalent.trans queries.inputEquivalent (Equivalent.toNamed_sampling queries.lastQuery.input.toApproximation))

/-- Read the stored Y comparison on the two same retained original geometric outputs.

The two output programs and independent source/sheet owners remain
unchanged. A later finite request chooses indices in those original
streams, above its two supplied starts, using the stored y comparison.
-/
@[expose] public def outputs_equivalent
    (queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit) :
    Equivalent queries.firstQuery.geometric.toApproximation queries.lastQuery.geometric.toApproximation :=
  Equivalent.trans (Equivalent.toNamed_sampling queries.firstQuery.geometric.toApproximation).symm
    (Equivalent.trans queries.outputEquivalent
      (Equivalent.toNamed_sampling queries.lastQuery.geometric.toApproximation))

/-- The two actual retained constant-input queries read exactly the same Gaussian point.

The stored x channel supplies the finite constant-sample comparison. No
numerical sheet labels, endpoint identifiers or independent root owners
are identified to obtain this scalar point equality.
-/
public theorem input_point_eq
    (queries : QueriesAt budget mesh bank otherBudget otherMesh other edge seam firstCoordinates lastCoordinates
      firstLocation lastLocation sheet time unit) :
    queries.firstQuery.input.sample 0 = queries.lastQuery.input.sample 0 :=
  Equivalent.constant_samples_eq queries.inputs_equivalent _ _
    (fun stage => (queries.firstQuery.input_sample stage).trans (queries.firstQuery.input_sample 0).symm)
    (fun stage => (queries.lastQuery.input_sample stage).trans (queries.lastQuery.input_sample 0).symm)

end QueriesAt

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Seam
