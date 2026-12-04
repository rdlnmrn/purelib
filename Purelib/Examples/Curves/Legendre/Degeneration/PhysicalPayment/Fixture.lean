module

public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterCircuit.InputsMesh
public import Purelib.Curves.Legendre.Degeneration.Radial.QuarterPayment.Physical
public import Purelib.Curves.Legendre.Paths.Frame
import Purelib.Curves.Legendre.Paths.Owners
import Purelib.RootIsolation.Track.Accelerated
import Purelib.Data.Fin.Cases
public import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Polynomial.Clearance.Box.Line.Translated
import Purelib.Polynomial.Clearance.Box.Line.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Data.Fin.Two
public import Purelib.Geometry.Path.Gaussian.Lifted.Basic


/-! # Regular site fixture and selected branch isolation for PhysicalPayment -/

namespace Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment

open Purelib
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Legendre
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus
open Purelib.Curves.Legendre.Periods.Jets
open Purelib.Curves.Legendre.Degeneration.Conic.Annulus.Radial.Transport.Spatial.Parallel
open Steps.Acquisition.Quarter.Circuit
open Steps.Acquisition.Quarter
open Radial.Clearance.Envelope
open Purelib.Riemann.Meshes


/-- A regular parameter one eighth beyond the selected collision. -/
public def parameter (site : Fin 2) : Canonical := Degeneration.criticalValue site + (1 / 8 : Canonical)

/-- The parameter differs from the selected critical value. -/
public theorem regular (site : Fin 2) : parameter site ≠ Degeneration.criticalValue site := by
  rcases Data.Fin.Two.finTwo_cases site with equal | equal
  · subst site
    decide +kernel
  · subst site
    decide +kernel

/-- The parameter obeys the original radial squared-distance limit. -/
public theorem radius (site : Fin 2) : Data.Gaussian.Norm.Basic.normSq
    (parameter site - Degeneration.criticalValue site) ≤ (1 / 64 : Rational) := by
  rcases Data.Fin.Two.finTwo_cases site with equal | equal
  · subst site
    decide +kernel
  · subst site
    decide +kernel

/-- Construct the original six differential-bound tables. -/
public def data (site : Fin 2) (index : Fin 6) :=
  Waist.Differential.Bounds.Data.build site (parameter site) (Specification.Table.forms (parameter site) index)

open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic
open Purelib.Curves.Legendre.Periods
open Purelib.Curves.Legendre.Periods.Jets.Source.Cell
open Purelib.Geometry.Path.Gaussian.Lifted.Basic
open Purelib.Integration.Path.Primitive.PrimitiveEdge

/-- Each selected parameter avoids zero. -/
private theorem nonzero (site : Fin 2) : parameter site ≠ 0 := by
  rcases Data.Fin.Two.finTwo_cases site with equal | equal
  · subst site
    decide +kernel
  · subst site
    decide +kernel

/-- Each selected parameter avoids one. -/
private theorem notOne (site : Fin 2) : parameter site ≠ 1 := by
  rcases Data.Fin.Two.finTwo_cases site with equal | equal
  · subst site
    decide +kernel
  · subst site
    decide +kernel

/-- Construct the actual frame at the selected regular parameter. -/
public def frame (site : Fin 2) : Paths.Frame (parameter site) :=
  Paths.Frame.ofParameter (parameter site) (nonzero site) (notOne site)

/-- The frame fibre has degree greater than one. -/
public theorem higher (site : Fin 2) : 1 < (Fibre.frameCurve (frame site)).polynomial.natDegree := by
  rw [Fibre.frameCurve_polynomial, Paths.polynomial_natDegree]
  decide +kernel

namespace SiteZero

open Purelib.Geometry.Rational

/-- The site-zero parameter on the original circuit. -/
private def siteParameter : Canonical := parameter 0
/-- The common branch-box radius is positive. -/
private theorem positive : (0 : Rational) < 1 / 32 := by decide +kernel

/-- The small square centred on a displayed branch root. -/
private def box (i : Fin 3) : Box :=
  Box.Square.Centered.Affine.centeredSquare (Paths.branchPoint siteParameter i) (1 / 32) positive.le

/-- Each displayed branch square has positive side lengths. -/
private theorem proper (i : Fin 3) : (box i).Proper :=
  Box.Square.Centered.centeredSquare_proper _ positive

/-- Each displayed branch root lies strictly inside its own square. -/
private theorem inside (i : Fin 3) : (box i).StrictContains (Paths.branchPoint siteParameter i) :=
  Box.Square.Centered.centeredSquare_strictContains_center _ positive

/-- A different displayed branch root lies outside the square. -/
private theorem otherOutside (i j : Fin 3) (different : j ≠ i) :
    ¬(box i).Contains (Paths.branchPoint siteParameter j) := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;>
    rcases Data.Fin.Cases.three j with b | b | b <;> subst j <;>
    first | exact (different rfl).elim | decide +kernel

/-- The winding-one owner on the original Legendre polynomial and displayed square. -/
private def owner (i : Fin 3) :
    RootIsolation.Owner.Local.Basic.LocalOwner (Paths.polynomial siteParameter) :=
  Paths.branchOwner siteParameter (box i) i (proper i)
    (Paths.branchFactors siteParameter (box i) i (inside i)
      (fun j different => Box.outsideSide (otherOutside i j different)))

/-- The owner retains the original displayed square. -/
private theorem owner_box (i : Fin 3) : (owner i).box = box i :=
  Paths.branchOwner_box _ _ _ _ _

open Purelib.Polynomial
open Purelib.Polynomial.Clearance.Box.Line.Basic
open Purelib.Polynomial.Clearance.Box.Line.Translated
open Purelib.Polynomial.Dense.Gaussian.Linear
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius

/-- The original site-zero Legendre polynomial. -/
private def polynomial := Paths.polynomial siteParameter
/-- The original polynomial’s large square. -/
private def ambient := Box.largeSquareBox polynomial

/-- Each branch square lies within the original large square. -/
private theorem refines (i : Fin 3) : (box i).Refines ambient := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel

/-- The polynomial is clear on a vertical line avoiding all three real roots. -/
private def vertical (x : Rational) (zero : x ≠ 0) (moving : x ≠ siteParameter.re) (one : x ≠ 1) :
    VerticalLineClearance polynomial ambient x := by
  unfold polynomial
  rw [Purelib.Curves.Legendre.Polynomial.polynomial_eq_factorsAt]
  exact VerticalLineClearance.mul
    (VerticalLineClearance.mul
      (translatedCoordinate_verticalLineClearance 0 _ x zero)
      (translatedCoordinate_verticalLineClearance siteParameter _ x moving))
    (translatedCoordinate_verticalLineClearance 1 _ x one)

/-- The polynomial is clear on a horizontal line with nonzero imaginary part. -/
private def horizontal (y : Rational) (zero : y ≠ 0) :
    HorizontalLineClearance polynomial ambient y := by
  unfold polynomial
  rw [Purelib.Curves.Legendre.Polynomial.polynomial_eq_factorsAt]
  exact HorizontalLineClearance.mul
    (HorizontalLineClearance.mul
      (translatedCoordinate_horizontalLineClearance 0 _ y zero)
      (translatedCoordinate_horizontalLineClearance siteParameter _ y (by
        have imaginary : siteParameter.im = 0 := by decide +kernel
        simpa [imaginary] using zero)))
    (translatedCoordinate_horizontalLineClearance 1 _ y zero)

/-- Every left edge avoids the zero root. -/
private theorem left0 (i : Fin 3) : (box i).xLower ≠ 0 := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every left edge avoids the parameter root. -/
private theorem leftP (i : Fin 3) : (box i).xLower ≠ siteParameter.re := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every left edge avoids the unit root. -/
private theorem left1 (i : Fin 3) : (box i).xLower ≠ 1 := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every right edge avoids the zero root. -/
private theorem right0 (i : Fin 3) : (box i).xUpper ≠ 0 := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every right edge avoids the parameter root. -/
private theorem rightP (i : Fin 3) : (box i).xUpper ≠ siteParameter.re := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every right edge avoids the unit root. -/
private theorem right1 (i : Fin 3) : (box i).xUpper ≠ 1 := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every lower edge has nonzero imaginary coordinate. -/
private theorem bottom0 (i : Fin 3) : (box i).yLower ≠ 0 := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel
/-- Every upper edge has nonzero imaginary coordinate. -/
private theorem top0 (i : Fin 3) : (box i).yUpper ≠ 0 := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;> decide +kernel

/-- The winding-one state with all four original ambient-line clearances. -/
private def state (i : Fin 3) : RootIsolation.State.WindingOne.Basic.WindingOneState polynomial ambient where
  box := box i
  refinesAmbient := refines i
  proper := proper i
  clearance := by simpa [polynomial, owner_box] using (owner i).clearance
  rawWindingFour := by simpa [polynomial, owner_box] using (owner i).rawWindingFour
  ambientLeftClearance := vertical _ (left0 i) (leftP i) (left1 i)
  ambientRightClearance := vertical _ (right0 i) (rightP i) (right1 i)
  ambientBottomClearance := horizontal _ (bottom0 i)
  ambientTopClearance := horizontal _ (top0 i)

/-- Distinct displayed branch states have separated squares. -/
private theorem pairwise (i j : Fin 3) (different : i ≠ j) :
    (state i).box.Separated (state j).box := by
  rcases Data.Fin.Cases.three i with a | a | a <;> subst i <;>
    rcases Data.Fin.Cases.three j with b | b | b <;> subst j <;>
    first | exact (different rfl).elim | decide +kernel

/-- The original site-zero frame curve. -/
private def curve := Fibre.frameCurve (frame 0)
/-- The original frame curve has degree three. -/
private theorem degree : curve.polynomial.natDegree = 3 := rfl
/-- The original frame curve has degree greater than one. -/
private theorem higher : 1 < curve.polynomial.natDegree := by rw [degree]; decide +kernel

/-- Reindex the displayed states by the original curve degree. -/
private def curveState (i : Fin curve.polynomial.natDegree) :
    RootIsolation.State.WindingOne.Basic.WindingOneState curve.polynomial
      (Box.largeSquareBox curve.polynomial) :=
  state (Fin.cast degree i)

/-- Distinct degree-indexed states retain separated squares. -/
private theorem curvePairwise (i j : Fin curve.polynomial.natDegree) (different : i ≠ j) :
    (curveState i).box.Separated (curveState j).box := by
  apply pairwise
  intro equal
  apply different
  exact Fin.ext (congrArg Fin.val equal)

/-- Refine each original state through checked dyadic proposals with a total fallback. -/
private def curveTrack (i : Fin curve.polynomial.natDegree) :=
  RootIsolation.Track.Accelerated.fromDyadic
    (Polynomial.Elimination.Axis.Separated.separatedAxisEliminationCertificate
      curve.polynomial curve.nonzero (BranchIsolation.degreePositive curve))
    (BranchIsolation.trackOfState curve higher (curveState i))

/-- Assemble the degree-complete separated branch data on the original frame curve.

The three winding-one states retain pairwise separation and all four
ambient-line clearances on the same frame-selected polynomial. Checked dyadic
proposals retain the original total refinement as a fallback. -/
private def branchData : BranchIsolation.Data curve :=
  BranchIsolation.Data.ofTracks curve higher curveTrack curvePairwise

end SiteZero

/-- Select branch data on the original frame curve for the chosen site.

At site zero the explicit winding states retain their ambient line clearances;
the other site keeps the original general isolator. -/
public def selectedBranches (site : Fin 2) : BranchIsolation.Data (Fibre.frameCurve (frame site)) :=
  if same : site = 0 then by
    subst site
    exact SiteZero.branchData
  else BranchIsolation.data (Fibre.frameCurve (frame site))


end Purelib.Examples.Curves.Legendre.Degeneration.PhysicalPayment
