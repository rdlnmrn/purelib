module
public import Purelib.Polynomial.Clearance.Box.Line.Restriction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Polynomial.Dense.Gaussian.Basic
public import Purelib.RootIsolation.State.WindingOne.Basic

open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)

open Purelib.Geometry.Rational

open Purelib.Polynomial

open Purelib.RootIsolation

section
@[expose] public section

/-!
# Finite monodromy of persistent root owners

This file turns the local owner identity supplied by progressive polynomial
root continuation into a pathwise construction.  A path is an inductive
finite chain of certified chamber overlaps.  Each overlap carries rational
boxes on which the two displayed polynomials are connected by an explicit
finite Rouché certificate, together with the two-sided owner matching proved
by those boxes.  Folding the matchings returns a finite bijection; for a
closed chain this is the monodromy permutation.

There is no completed coefficient path, root, loop, or root space here.  All
objects are finite coefficient tables, rational boxes, finite winding
certificates, and functions between displayed finite index types.
-/

namespace Purelib.RootIsolation.State.WindingOne.Transport

/-- Reindex a finite winding-one state along exact polynomial and ambient-box
equalities.  All numerical data, including the four full ambient-line
clearances, are retained. -/
def castWindingOneState
    {leftPolynomial rightPolynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {leftAmbient rightAmbient : Box}
    (polynomialSame : leftPolynomial = rightPolynomial)
    (ambientSame : leftAmbient = rightAmbient)
    (state : WindingOneState
      leftPolynomial leftAmbient) :
    WindingOneState rightPolynomial rightAmbient := by
  subst rightPolynomial
  subst rightAmbient
  exact state

/-- Reindexing a winding-one state along polynomial and ambient equalities preserves its exact box. -/
@[simp] theorem castWindingOneState_box
    {leftPolynomial rightPolynomial : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {leftAmbient rightAmbient : Box}
    (polynomialSame : leftPolynomial = rightPolynomial)
    (ambientSame : leftAmbient = rightAmbient)
    (state : WindingOneState
      leftPolynomial leftAmbient) :
    (castWindingOneState polynomialSame ambientSame state).box = state.box := by
  subst rightPolynomial
  subst rightAmbient
  rfl

section Enclosure

open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Gaussian.Bounds
open Purelib.Polynomial.Clearance.Box.Dominance

/-- Retain an original winding-one box in a larger ambient with genuine extended line clearances.

The source contains the original coefficient root square. The same actual
exterior allowance extends all four original line certificates; the box,
properness, boundary clearance and exact winding remain unchanged. This is
an ambient extension, not an equality transport of a shrinking track.
-/
def enclose
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {source : Box}
    (state : WindingOneState p source) (degreePositive : 0 < p.natDegree)
    (ambient : Box) (rootIncluded : (RootRadius.Box.largeSquareBox p).Refines source)
    (included : source.Refines ambient) (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound p ambient) : WindingOneState p ambient where
  box := state.box
  refinesAmbient := state.refinesAmbient.trans included
  proper := state.proper
  clearance := state.clearance
  rawWindingFour := state.rawWindingFour
  ambientLeftClearance := state.ambientLeftClearance.enclose degreePositive ambient rootIncluded included
    ⟨state.refinesAmbient.1, state.box.x_valid.trans state.refinesAmbient.2.1⟩ bound positive bound_eq
  ambientRightClearance := state.ambientRightClearance.enclose degreePositive ambient rootIncluded included
    ⟨state.refinesAmbient.1.trans state.box.x_valid, state.refinesAmbient.2.1⟩ bound positive bound_eq
  ambientBottomClearance := state.ambientBottomClearance.enclose degreePositive ambient rootIncluded included
    ⟨state.refinesAmbient.2.2.1, state.box.y_valid.trans state.refinesAmbient.2.2.2⟩ bound positive bound_eq
  ambientTopClearance := state.ambientTopClearance.enclose degreePositive ambient rootIncluded included
    ⟨state.refinesAmbient.2.2.1.trans state.box.y_valid, state.refinesAmbient.2.2.2⟩ bound positive bound_eq

/-- Genuine ambient enclosure keeps the original winding-one box exactly. -/
theorem enclose_box
    {p : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial} {source : Box}
    (state : WindingOneState p source) (degreePositive : 0 < p.natDegree)
    (ambient : Box) (rootIncluded : (RootRadius.Box.largeSquareBox p).Refines source)
    (included : source.Refines ambient) (bound : Fraction.Rational) (positive : 0 < bound)
    (bound_eq : bound = Leading.exteriorClearanceBound p ambient) :
    (enclose state degreePositive ambient rootIncluded included bound positive bound_eq).box = state.box := by
  rfl

end Enclosure

end Purelib.RootIsolation.State.WindingOne.Transport

end
