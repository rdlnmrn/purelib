module

public import Purelib.Geometry.Space.Sphere.Equator
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Turning
public import Purelib.Geometry.Space.Sphere.Stereographic.Atlas
import Purelib.Geometry.Space.Face.Chart
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Tactic.Ring

/-!
# Original equatorial parallel fields and the filled hemisphere period

The latitude field has the original circle itself as its genuine chart
coordinate curve. Its actual retained preparations and independent scans
therefore compute its lifted return. The same original hemisphere programs
give the curvature source period; their cancellation uses that computed
signed return correction and the original retained circle output.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Equator

open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed)

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field Connection)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Curves.Hyperelliptic.Periods

/-- The actual latitude vector has constant coefficients zero and one in every original equatorial frame. -/
theorem latitude_coordinates (point : Point Rational) : coordinates point latitude = ⟨0, 1⟩ := by
  apply Point.ext
  · change -point.y * 0 + point.x * 0 = 0
    ring1
  · rfl

/-- The latitude coefficient pair reads the original chart coordinate itself. -/
theorem chartValue_latitude (point : Point Rational) : chartValue point ⟨0, 1⟩ = point := by
  apply Point.ext <;> dsimp only [chartValue] <;> ring1

/-- Actual equatorial transport returns the same original ambient latitude vector at every target. -/
theorem transport_latitude (source target : Point Rational) : transport source target latitude = latitude := by
  dsimp only [transport]
  rewrite [latitude_coordinates]
  apply Vector3.ext <;>
    dsimp only [value, Face.Chart.coordinates, longitude, latitude, Vector3.scale, Vector3.add] <;> ring1

/-- The constructed latitude transport curve reads the same original coordinate curve at every parameter. -/
theorem transportCurve_latitude_point (curve : RationalCurve) (start time : Rational) :
    chartPoint (transportCurve curve start latitude) time = chartPoint curve time := by
  dsimp only [transportCurve]
  rewrite [latitude_coordinates, chartCurve_point]
  exact chartValue_latitude _

/-- The original circle and its same genuine quotient derivative satisfy the latitude parallel equation.

Both field value and field derivative use the original source curve and its
supplied derivative cache. The actual intrinsic connection annihilates them
on the same original sphere point; no return-map premise is used.
-/
theorem latitude_connection_parallel (base : Canonical) (unit : base.normSq = 1)
    (curve : RationalCurve) (same : curve = Circle.circle base) (source : Differential curve) (time : Rational)
    {admitted : Stereographic.metric.Admitted (chartPoint curve time)}
    {data : Field.Differential Stereographic.metric (chartPoint curve time) admitted}
    (connection : Connection data) :
    connection.covariantDerivative ⟨(source.tangent time).re, (source.tangent time).im⟩
      (chartPoint curve time) ⟨(source.tangent time).re, (source.tangent time).im⟩ = ⟨0, 0⟩ := by
  have actual := chartValue_parallel (chartPoint curve time) ⟨0, 1⟩
    ⟨(source.tangent time).re, (source.tangent time).im⟩
    (chartPoint_unit_of_curve base unit curve same time) connection
  change connection.covariantDerivative _ (chartValue (chartPoint curve time) ⟨0, 1⟩)
    (chartValue ⟨(source.tangent time).re, (source.tangent time).im⟩ ⟨0, 1⟩) = _ at actual
  rewrite [chartValue_latitude, chartValue_latitude] at actual
  exact actual

namespace Winding

/-- Scan the same original four arc preparations already retained by the hemisphere density programs. -/
def comparisons := Sector.Boundaries.Comparisons.ofPreparations Cells.Integral.preparations

/-- Adopt those actual independent scans with the original circle-kernel pullbacks. -/
def reductions := Sector.Boundaries.Reductions.ofComparisons comparisons

/-- Retain the actual composed lift of that original coordinate-field path. -/
def turn := reductions.wholeTurn

/-- Read the signed winding from the original retained lift. -/
def winding := turn.winding

/-- Retain the signed return correction to the original zero branch, computed from that same lift. -/
def correction := reductions.returnCorrection turn rfl

/-- The actual retained parallel coordinate-field lift has winding one. -/
theorem winding_eq : winding = 1 := reductions.winding_eq

/-- The original raw scanner retains its factor four for that same parallel coordinate-field path. -/
theorem raw_eq_four_mul : reductions.raw = 4 * winding := reductions.raw_eq_four_mul

/-- The actual original half-open cut counts agree with the retained coordinate-field lift. -/
theorem crossings_eq_winding : reductions.crossings = winding := reductions.crossings_eq_winding

/-- The return correction is the independently derived signed integer minus one. -/
theorem correction_value : correction.value = -1 := reductions.returnCorrection_value turn rfl

/-- The genuine original quotient derivative of each retained coordinate curve is parallel in the sphere metric. -/
theorem parallel (index : Quadrant) (time : Rational)
    {admitted : Stereographic.metric.Admitted (chartPoint (Cells.Integral.boundaries.curve index 1) time)}
    {data : Field.Differential Stereographic.metric
      (chartPoint (Cells.Integral.boundaries.curve index 1) time) admitted}
    (connection : Connection data) :
    connection.covariantDerivative
      ⟨((Cells.Integral.preparations.get index).differential.tangent time).re,
        ((Cells.Integral.preparations.get index).differential.tangent time).im⟩
      (chartPoint (Cells.Integral.boundaries.curve index 1) time)
      ⟨((Cells.Integral.preparations.get index).differential.tangent time).re,
        ((Cells.Integral.preparations.get index).differential.tangent time).im⟩ = ⟨0, 0⟩ :=
  latitude_connection_parallel (Sector.base index) (Quadrant.axis_radius index)
    (Cells.Integral.boundaries.curve index 1) (Cells.Integral.boundaries.arc_curve index)
    (Cells.Integral.preparations.get index).differential time connection

/-- Retain the actual eight original triangle/cap outputs on the filled hemisphere. -/
def hemisphereOutput := sumNamed fun index : Quadrant => CoherentNamed.add
  (Cells.Integral.trianglePrograms.get index).output (Cells.Integral.capPrograms.get index).output

/-- Genuine original density integration and source sewing give the same already-retained circle output. -/
def curvature_period : Equivalence.NamedEquivalent hemisphereOutput.name Atlas.circleOutput.name :=
  Eq.mpr (congrArg (fun output : CoherentNamed => Equivalence.NamedEquivalent hemisphereOutput.name output.name)
    Atlas.circleOutput_eq) Cells.Integral.hemisphere_period

/-- The computed original return correction cancels the actual filled-hemisphere curvature source.

The curvature comparison comes from the original density programs and
their source sewing. The signed integer comes independently from the
original coordinate-field scan. Both constructions retain the same
original hemisphere boundary preparations and cached circle output.
-/
def filled_balance : Equivalence.NamedEquivalent
    (CoherentNamed.add hemisphereOutput (intMultiple correction.value Atlas.circleOutput)).name
    (CoherentNamed.Coherence.exact 0).name := by
  have negative : Equivalence.NamedEquivalent (intMultiple correction.value Atlas.circleOutput).name
      (CoherentNamed.neg Atlas.circleOutput).name := by
    rewrite [correction_value]
    exact intMultiple_neg_one Atlas.circleOutput
  exact (Congruence.coherentAdd_respects hemisphereOutput Atlas.circleOutput
    (intMultiple correction.value Atlas.circleOutput) (CoherentNamed.neg Atlas.circleOutput)
    curvature_period negative).trans (Arithmetic.Neg.coherentAdd_neg_right Atlas.circleOutput)

end Winding

end Purelib.Geometry.Space.Sphere.Equator
