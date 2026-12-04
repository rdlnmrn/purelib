module

public import Purelib.Polynomial.Geometry.Grid.Extension
public import Purelib.Polynomial.Clearance.Box.Region.Point
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Clear connectors between eliminant-safe neighborhoods

The retained safe lines in two proper subboxes supply a two-segment route
inside one ambient box. Its original line clearances certify nonvanishing of
the indexed polynomial throughout the route.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.Extension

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

/-- The original intersection of two retained clear lines is not a polynomial root. -/
theorem linePairPoint_eval_ne_zero (lines : ClearGrid.VerticalLine polynomial ambient ×
    ClearGrid.HorizontalLine polynomial ambient) :
    polynomial.eval (point lines.1.coordinate lines.2.coordinate) ≠ 0 :=
  ClearPath.ClearSegment.horizontal_eval_ne_zero lines.2.clearance lines.1.coordinate
    lines.1.inside.1 lines.1.inside.2

/-- Select and connect regular points inside two given proper subboxes.

The finite eliminant scans select the original gap points, and the same
selected line payloads provide both segments. The certificate concerns the
single supplied polynomial; identifying it with a formula's complete exceptional
locus and preserving root monodromy across a deformation remain separate.
-/
def gapPath {degreeBound : Nat} (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (first last : Box) (firstProper : first.Proper)
    (lastProper : last.Proper) (firstRefines : first.Refines ambient) (lastRefines : last.Refines ambient) :
    ClearPath polynomial ambient (gapPoint elimination first firstProper) (gapPoint elimination last lastProper) :=
  let firstLines := gapLines elimination clearances first firstProper firstRefines
  let lastLines := gapLines elimination clearances last lastProper lastRefines
  ClearPath.castFinish (gapLines_point elimination clearances last lastProper lastRefines)
    (ClearPath.castStart (gapLines_point elimination clearances first firstProper firstRefines)
      (linePairPath firstLines lastLines))

/-- The selected two-segment connector stays inside its original ambient box. -/
theorem gapPath_within {degreeBound : Nat} (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (first last : Box) (firstProper : first.Proper)
    (lastProper : last.Proper) (firstRefines : first.Refines ambient) (lastRefines : last.Refines ambient) :
    (gapPath elimination clearances first last firstProper lastProper firstRefines lastRefines).WithinAmbient := by
  let firstLines := gapLines elimination clearances first firstProper firstRefines
  let lastLines := gapLines elimination clearances last lastProper lastRefines
  have startTransport : ∀ {left right finish} (path : ClearPath polynomial ambient left finish),
      path.WithinAmbient → (equal : left = right) → (path.castStart equal).WithinAmbient := by
    intro left right finish path within equal
    cases equal
    exact within
  have finishTransport : ∀ {start left right} (path : ClearPath polynomial ambient start left),
      path.WithinAmbient → (equal : left = right) → (path.castFinish equal).WithinAmbient := by
    intro start left right path within equal
    cases equal
    exact within
  change (ClearPath.castFinish (gapLines_point elimination clearances last lastProper lastRefines)
    (ClearPath.castStart (gapLines_point elimination clearances first firstProper firstRefines)
      (linePairPath firstLines lastLines))).WithinAmbient
  exact finishTransport _ (startTransport _ (linePairPath_within firstLines lastLines) _) _

/-- The selected connector retains exactly the two original clear-line segments. -/
theorem gapPath_segmentCount {degreeBound : Nat} (elimination : AxisEliminationCertificate polynomial degreeBound)
    (clearances : AxisClearances elimination) (first last : Box) (firstProper : first.Proper)
    (lastProper : last.Proper) (firstRefines : first.Refines ambient) (lastRefines : last.Refines ambient) :
    (gapPath elimination clearances first last firstProper lastProper firstRefines lastRefines).segmentCount = 2 := by
  unfold gapPath
  rewrite [ClearPath.segmentCount_castFinish, ClearPath.segmentCount_castStart]
  exact linePairPath_segmentCount _ _

/-- Each point selected for the two-neighborhood connector is strictly inside its original box. -/
theorem gapPath_endpoints {degreeBound : Nat} (elimination : AxisEliminationCertificate polynomial degreeBound)
    (first last : Box) (firstProper : first.Proper) (lastProper : last.Proper) :
    first.StrictContains (gapPoint elimination first firstProper) ∧
      last.StrictContains (gapPoint elimination last lastProper) :=
  ⟨(gapPoint_spec elimination first firstProper).2.2, (gapPoint_spec elimination last lastProper).2.2⟩

/-- Each point selected for the two-neighborhood connector avoids the same exceptional polynomial. -/
theorem gapPath_endpoints_ne_zero {degreeBound : Nat}
    (elimination : AxisEliminationCertificate polynomial degreeBound)
    (first last : Box) (firstProper : first.Proper) (lastProper : last.Proper) :
    polynomial.eval (gapPoint elimination first firstProper) ≠ 0 ∧
      polynomial.eval (gapPoint elimination last lastProper) ≠ 0 := by
  constructor
  · intro zero
    exact (gapPoint_spec elimination first firstProper).1
      (elimination.vertical_eval_eq_zero_of_root _ zero)
  · intro zero
    exact (gapPoint_spec elimination last lastProper).1
      (elimination.vertical_eval_eq_zero_of_root _ zero)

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

end
