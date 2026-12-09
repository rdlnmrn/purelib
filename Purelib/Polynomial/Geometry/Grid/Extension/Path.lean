module

public import Purelib.Polynomial.Geometry.Grid.Extension.NonrootConnector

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

end Purelib.Polynomial.Geometry.Grid.Extension

end
