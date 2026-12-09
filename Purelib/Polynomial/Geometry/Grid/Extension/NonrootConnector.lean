module

public import Purelib.Geometry.Rational.Box.Hull
public import Purelib.Polynomial.Geometry.Grid.ClearGrid
public import Purelib.Polynomial.Elimination.Axis.Gap
public import Purelib.Polynomial.Clearance.Box.Line.Elimination.Provider
public import Purelib.Polynomial.Clearance.Box.Region.Point
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
meta import Purelib.Elab.ConstructiveInjectivity

/-! Polynomial-clear connectors between two Gaussian-rational nonroots via a pair of eliminant-safe lines. -/

public section

namespace Purelib.Polynomial.Geometry.Grid.Extension

open Purelib.Data
open ClearGrid (VerticalLine HorizontalLine)
open Purelib.Polynomial.Elimination.Axis
open Purelib.Data.Gaussian.Basic (Canonical point)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Geometry (ClearPath)
open Purelib.Polynomial.Clearance.Box
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Elimination.Axis.Certificate.AxisSafeCuts (AxisEliminationCertificate)
open Purelib.Polynomial.Clearance.Box.Line.Elimination.Provider (AxisClearances)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- Select an eliminant-safe point strictly inside the supplied proper rational box.

The two original central scans depend only on the retained eliminant and
the numerical box endpoints. Local ambient and clearance proofs do not
change the selected point, including at repeated source occurrences.
-/
@[expose] def gapPoint {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound)
    (inner : Box) (proper : inner.Proper) : Gaussian.Basic.Canonical :=
  Gaussian.Basic.point (Gap.verticalGapCoordinate elimination proper.1)
    (Gap.horizontalGapCoordinate elimination proper.2)

/-- The selected point retains both original nonzero eliminant readings and strict box bounds. -/
theorem gapPoint_spec {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound)
    (inner : Box) (proper : inner.Proper) :
    elimination.vertical.eval (gapPoint elimination inner proper).re ≠ 0 ∧
      elimination.horizontal.eval (gapPoint elimination inner proper).im ≠ 0 ∧
      inner.StrictContains (gapPoint elimination inner proper) := by
  have vertical := Gap.verticalGapCoordinate_spec elimination proper.1
  have horizontal := Gap.horizontalGapCoordinate_spec elimination proper.2
  exact ⟨vertical.1, horizontal.1, vertical.2.1, vertical.2.2, horizontal.2.1, horizontal.2.2⟩

/-- Select two original certified clear-line payloads meeting strictly inside the supplied proper subbox.

Each eliminant-safe coordinate is computed once. The supplied original axis
provider consumes that literal coordinate and its exact nonzero certificate;
neither old source coordinate is asserted to be globally clear.
-/
@[expose] def gapLines {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (inner : Box) (proper : inner.Proper)
    (refines : inner.Refines ambient) : VerticalLine polynomial ambient × HorizontalLine polynomial ambient :=
  let point := gapPoint elimination inner proper
  have retained := gapPoint_spec elimination inner proper
  (⟨point.re, ⟨refines.1.trans retained.2.2.1.le, retained.2.2.2.1.le.trans refines.2.1⟩,
      clearances.vertical ambient point.re retained.1⟩,
    ⟨point.im, ⟨refines.2.2.1.trans retained.2.2.2.2.1.le, retained.2.2.2.2.2.le.trans refines.2.2.2⟩,
      clearances.horizontal ambient point.im retained.2.1⟩)

/-- The actual two cached line payloads intersect at the same original selected point. -/
theorem gapLines_point {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (inner : Box) (proper : inner.Proper)
    (refines : inner.Refines ambient) :
    Gaussian.Basic.point (gapLines elimination clearances inner proper refines).1.coordinate
      (gapLines elimination clearances inner proper refines).2.coordinate =
      gapPoint elimination inner proper := (rfl)

/-- The intersection of the actual two selected line payloads lies strictly inside the original supplied subbox.

Both coordinate inequalities are the retained central-search specifications
for those same two line payloads, including their original eliminants.
-/
theorem gapLines_strictContains {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (inner : Box) (proper : inner.Proper)
    (refines : inner.Refines ambient) :
    inner.StrictContains (Gaussian.Basic.point
      (gapLines elimination clearances inner proper refines).1.coordinate
      (gapLines elimination clearances inner proper refines).2.coordinate) := by
  have vertical := Gap.verticalGapCoordinate_spec elimination proper.1
  have horizontal := Gap.horizontalGapCoordinate_spec elimination proper.2
  exact ⟨vertical.2.1, vertical.2.2, horizontal.2.1, horizontal.2.2⟩

/-- Connect the intersections of two pairs of original clear lines.

The horizontal segment uses the first horizontal clearance; the vertical
segment uses the second vertical clearance. Both line pairs retain their
original ambient coordinate bounds and the common indexed polynomial.
-/
def linePairPath (first last : ClearGrid.VerticalLine polynomial ambient ×
    ClearGrid.HorizontalLine polynomial ambient) :
    ClearPath polynomial ambient (point first.1.coordinate first.2.coordinate)
      (point last.1.coordinate last.2.coordinate) :=
  .cons (.horizontal first.1.coordinate last.1.coordinate first.2.coordinate
    first.1.inside.1 first.1.inside.2 last.1.inside.1 last.1.inside.2 first.2.clearance)
    (.cons (.vertical last.1.coordinate first.2.coordinate last.2.coordinate
      first.2.inside.1 first.2.inside.2 last.2.inside.1 last.2.inside.2 last.1.clearance)
      (.nil _))

/-- The two retained segments of a clear-line connector stay in their original ambient box. -/
theorem linePairPath_within (first last : ClearGrid.VerticalLine polynomial ambient ×
    ClearGrid.HorizontalLine polynomial ambient) : (linePairPath first last).WithinAmbient := by
  exact .cons first.2.inside (.cons last.1.inside (.nil _))

/-- A clear-line connector retains exactly its horizontal and vertical segments. -/
theorem linePairPath_segmentCount (first last : ClearGrid.VerticalLine polynomial ambient ×
    ClearGrid.HorizontalLine polynomial ambient) : (linePairPath first last).segmentCount = 2 := (rfl)

/-- An original nonroot's computed local clearance square is proper. -/
theorem nonrootBox_proper (value : Canonical) (nonroot : polynomial.eval value ≠ 0) :
    (Region.Point.box polynomial value nonroot).Proper :=
  Centered.centeredSquare_proper value
    (Region.Point.radius_positive polynomial value nonroot)

set_option genInjectivity false in
/-- Three connected clear pieces between two original parameter values.

The local first and last segments retain their own region clearances. The
middle path uses axis clearances in the common ambient box; its certificate
retains ambient containment. The exact shared endpoints index all three pieces.
-/
structure NonrootConnector (polynomial : ClearPath.GaussianPolynomial) (ambient : Box)
    (start finish : Canonical) where
  /-- The original endpoint of the first locally clear piece. -/
  firstJoint : Canonical
  /-- The original start of the last locally clear piece. -/
  lastJoint : Canonical
  /-- The original locally clear piece starting at the requested point. -/
  first : ClearPath.ClearSegment polynomial ambient start firstJoint .region
  /-- The retained axis-clear path between the two shared joints. -/
  middle : ClearPath polynomial ambient firstJoint lastJoint
  /-- Every segment of the middle path stays inside the original ambient box. -/
  middleWithin : middle.WithinAmbient
  /-- The original locally clear piece ending at the requested point. -/
  last : ClearPath.ClearSegment polynomial ambient lastJoint finish .region

constructive_injectivity NonrootConnector

/-- Construct a clear connection between two original nonroots of one polynomial.

The two nonzero evaluations construct their actual local clearance squares.
Finite eliminant scans select a joint in each square. The first and last pieces
consume those original local clearances, and the middle path consumes the same
selected joints and supplied axis clearances. Both local squares must refine
the supplied common ambient box.
-/
def connectNonroots {degreeBound : Nat} (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (start finish : Canonical)
    (startNonroot : polynomial.eval start ≠ 0) (finishNonroot : polynomial.eval finish ≠ 0)
    (startRefines : (Region.Point.box polynomial start startNonroot).Refines ambient)
    (finishRefines : (Region.Point.box polynomial finish finishNonroot).Refines ambient) :
    NonrootConnector polynomial ambient start finish :=
  let first := Region.Point.box polynomial start startNonroot
  let last := Region.Point.box polynomial finish finishNonroot
  let firstProper := nonrootBox_proper start startNonroot
  let lastProper := nonrootBox_proper finish finishNonroot
  let firstLines := gapLines elimination clearances first firstProper startRefines
  let lastLines := gapLines elimination clearances last lastProper finishRefines
  let firstJoint := point firstLines.1.coordinate firstLines.2.coordinate
  let lastJoint := point lastLines.1.coordinate lastLines.2.coordinate
  let firstInside := (gapLines_strictContains elimination clearances first firstProper startRefines).contains
  let lastInside := (gapLines_strictContains elimination clearances last lastProper finishRefines).contains
  let startInside := Region.Point.center_inside polynomial start startNonroot
  let finishInside := Region.Point.center_inside polynomial finish finishNonroot
  let bounds := Box.denseHornerNormBounds polynomial ambient
  { firstJoint := firstJoint
    lastJoint := lastJoint
    first := .affine start firstJoint first ⟨startRefines.contains startInside, startRefines.contains firstInside⟩
      (Region.Point.clearance polynomial start startNonroot) startInside firstInside bounds rfl
    middle := linePairPath firstLines lastLines
    middleWithin := linePairPath_within firstLines lastLines
    last := .affine lastJoint finish last ⟨finishRefines.contains lastInside, finishRefines.contains finishInside⟩
      (Region.Point.clearance polynomial finish finishNonroot) lastInside finishInside bounds rfl }

/-- The first connector joint is the original gap selected inside the first nonroot's clear square. -/
theorem connectNonroots_firstJoint {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound) (clearances : AxisClearances elimination)
    (start finish : Canonical) (startNonroot : polynomial.eval start ≠ 0) (finishNonroot : polynomial.eval finish ≠ 0)
    (startRefines : (Region.Point.box polynomial start startNonroot).Refines ambient)
    (finishRefines : (Region.Point.box polynomial finish finishNonroot).Refines ambient) :
    (connectNonroots elimination clearances start finish startNonroot finishNonroot
      startRefines finishRefines).firstJoint =
      gapPoint elimination (Region.Point.box polynomial start startNonroot) (nonrootBox_proper start startNonroot) :=
  gapLines_point elimination clearances _ _ startRefines

/-- The last connector joint is the original gap selected inside the last nonroot's clear square. -/
theorem connectNonroots_lastJoint {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound) (clearances : AxisClearances elimination)
    (start finish : Canonical) (startNonroot : polynomial.eval start ≠ 0) (finishNonroot : polynomial.eval finish ≠ 0)
    (startRefines : (Region.Point.box polynomial start startNonroot).Refines ambient)
    (finishRefines : (Region.Point.box polynomial finish finishNonroot).Refines ambient) :
    (connectNonroots elimination clearances start finish startNonroot finishNonroot
      startRefines finishRefines).lastJoint =
      gapPoint elimination (Region.Point.box polynomial finish finishNonroot)
        (nonrootBox_proper finish finishNonroot) :=
  gapLines_point elimination clearances _ _ finishRefines

/-- Connect any two displayed nonroots inside the hull of their computed clear squares.

The finite hull supplies the common ambient box and both refinement proofs;
the original two nonzero evaluations and the axis-elimination certificate
are the only geometric premises. The retained connector consists of two local
region-clear segments and an axis-clear middle path.
-/
def connectNonrootsInHull {degreeBound : Nat} (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (start finish : Canonical)
    (startNonroot : polynomial.eval start ≠ 0) (finishNonroot : polynomial.eval finish ≠ 0) :
    NonrootConnector polynomial
      (Box.Hull.hull (Region.Point.box polynomial start startNonroot)
        (Region.Point.box polynomial finish finishNonroot)) start finish :=
  connectNonroots elimination clearances start finish startNonroot finishNonroot
    (Box.Hull.left_refines _ _) (Box.Hull.right_refines _ _)

end Purelib.Polynomial.Geometry.Grid.Extension
