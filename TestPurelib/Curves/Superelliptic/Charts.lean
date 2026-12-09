module

public import TestPurelib.Curves.Superelliptic.Inputs
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Apart
import Purelib.Approximation.Gaussian.Name.Apart.Exact
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Process.Apart
import Purelib.Approximation.Gaussian.Process.Basic
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.Basic
import Purelib.Calculus.Jet.Progressive.Quadratic.Trace.CCL.Request
import Purelib.Calculus.Jet.Quadratic.Basic
public import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches
public import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Charts.Branch.Cap
import Purelib.Curves.Superelliptic.Charts.Branch.Jet
import Purelib.Curves.Superelliptic.Charts.Branch.Map
import Purelib.Curves.Superelliptic.Charts.Branch.Progressive
import Purelib.Curves.Superelliptic.Charts.Infinity
import Purelib.Curves.Superelliptic.Charts.Infinity.Deck
import Purelib.Curves.Superelliptic.Charts.Infinity.Jet
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
public import Purelib.Curves.Superelliptic.Charts.Infinity.Neighborhoods
import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Curves.Superelliptic.Differentials.Charts
import Purelib.Curves.Superelliptic.Differentials.Value
import Purelib.Curves.Superelliptic.Ramification
import Purelib.Curves.Superelliptic.Sheets.Basic
import Purelib.Curves.Superelliptic.Sheets.Construction
import Purelib.Curves.Superelliptic.Sheets.Neighborhoods
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Boundary
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner
import Purelib.Polynomial.Dense.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.RootIsolation.Power.Track.Neighborhood
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Jet
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Map
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Value
import Purelib.RootIsolation.Power.Track.Value
import Purelib.RootIsolation.Power.Unit.Nonidentity
import Purelib.RootIsolation.State.WindingOne.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Derivative
import Purelib.RootIsolation.Track.Inverse
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.SewingTree

open Purelib.RootIsolation.Power.Track.Neighborhood

open Purelib.Approximation
open Purelib.Calculus.Jet.Progressive
open Purelib.Curves.Superelliptic.Branches
open Purelib.Data.Gaussian
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Power.Track

/-! # Superelliptic charts constructions and regression laws -/

namespace TestPurelib.Curves.Superelliptic.Inputs

open Purelib.Curves
open Purelib.Curves.Superelliptic
open Purelib.Curves.Superelliptic.Branches.Neighborhoods (Cap)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing

open Purelib.Geometry
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

/-- All four squarefree examples construct sheet families retaining every original label. -/
private theorem automatic_sheet_indices (sheet : Fin 3) :
    (linearCurve.toCurve.sheetValues 0 (by decide) sheet).sheet = sheet ∧
      (quadraticCurve.toCurve.sheetValues 0 (by decide) sheet).sheet = sheet ∧
      (quarticCurve.toCurve.sheetValues 0 (by decide) sheet).sheet = sheet ∧
      (quinticCurve.toCurve.sheetValues 0 (by decide) sheet).sheet = sheet :=
  ⟨linearCurve.toCurve.sheetValues_sheet 0 (by decide) sheet,
    quadraticCurve.toCurve.sheetValues_sheet 0 (by decide) sheet,
    quarticCurve.toCurve.sheetValues_sheet 0 (by decide) sheet,
    quinticCurve.toCurve.sheetValues_sheet 0 (by decide) sheet⟩

/-- Every automatic quintic sheet has its cubic equation on the same original named coordinate. -/
private def quintic_automatic_sheet_equation (sheet : Fin 3) :
    let retained := quinticCurve.toCurve.sheetValues 0 (by decide) sheet
    NamedEquivalent
      (Power.positivePower retained.value 2).name
      (Horner.polynomialEval quinticCurve.polynomial
        (CoherentNamed.Coherence.exact 0)).name := by
  intro retained
  exact retained.curveEquation

/-- The automatic quintic sheet supplies apartness directly to its quadratic-denominator coefficient. -/
private theorem quintic_automatic_coefficient_reading (sheet : Fin 3) :
    let retained := quinticCurve.toCurve.sheetValues 0 (by decide) sheet
    let value := quinticQuadratic.coefficient (CoherentNamed.Coherence.exact 0) retained.value retained.apart
    ∃ candidate : Basic.Canonical, value.name.process.Possible value.name.state candidate := by
  intro retained value
  exact ⟨(value.name.process.witness value.name.state).val,
    (value.name.process.witness value.name.state).property⟩

/-- Automatic quintic sheets retain the explicit quarter-radicand floor after whole-ball preparation. -/
private theorem quintic_automatic_sheet_floor (sheet : Fin 3) :
    (quinticCurve.toCurve.sheetValues 0 (by decide) sheet).apart.certificate.lowerSq = 1 / 32 := by
  change min 1 (Gaussian.Norm.Basic.normSq (quinticCurve.polynomial.eval 0) / 4) / 8 = 1 / 32
  decide +kernel

/-- Different automatic quintic indices produce distinct operational sheet coordinates. -/
private theorem quintic_automatic_distinct (first second : Fin 3) (different : first ≠ second) :
    NamedEquivalent (quinticCurve.toCurve.sheetValues 0 (by decide) first).value.name
      (quinticCurve.toCurve.sheetValues 0 (by decide) second).value.name → False :=
  quinticCurve.toCurve.sheetValues_distinct 0 (by decide) first second different

/-- Nested original quintic fibre tracks give the same cubic sheet coordinate.

The finite containment witness retains both original boxes and tracks at
the same curve point. Agreement concerns the prepared operational names,
without identifying the two retained track records.
-/
private def quintic_sheet_overlap (point : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval point ≠ 0) (sheet : Fin 3)
    {outerAmbient innerAmbient : Purelib.Geometry.Rational.Box}
    (outer : Purelib.RootIsolation.Power.Track (quinticCurve.polynomial.eval point)
      quinticCurve.toCurve.rootDegree outerAmbient)
    (inner : Purelib.RootIsolation.Power.Track (quinticCurve.polynomial.eval point)
      quinticCurve.toCurve.rootDegree innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box) :
    NamedEquivalent (SheetValue.ofTrack quinticCurve.toCurve point nonzero sheet outer).value.name
      (SheetValue.ofTrack quinticCurve.toCurve point nonzero sheet inner).value.name :=
  SheetValue.ofTrack_equivalent_of_initial_strict quinticCurve.toCurve point nonzero sheet outer inner strict

/-- The quadratic-denominator quintic coefficient agrees across the same retained sheet overlap.

Both original whole-ball apartness certificates are used in their actual
coefficient processes. The overlap comparison transports both denominator
occurrences through the shared division construction.
-/
private def quintic_coefficient_overlap (point : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval point ≠ 0) (sheet : Fin 3)
    {outerAmbient innerAmbient : Purelib.Geometry.Rational.Box}
    (outer : Purelib.RootIsolation.Power.Track (quinticCurve.polynomial.eval point)
      quinticCurve.toCurve.rootDegree outerAmbient)
    (inner : Purelib.RootIsolation.Power.Track (quinticCurve.polynomial.eval point)
      quinticCurve.toCurve.rootDegree innerAmbient)
    (strict : inner.initial.box.StrictInterior outer.initial.box) :
    let outerSheet := SheetValue.ofTrack quinticCurve.toCurve point nonzero sheet outer
    let innerSheet := SheetValue.ofTrack quinticCurve.toCurve point nonzero sheet inner
    NamedEquivalent
      (quinticQuadratic.coefficient (CoherentNamed.Coherence.exact point) outerSheet.value outerSheet.apart).name
      (quinticQuadratic.coefficient (CoherentNamed.Coherence.exact point) innerSheet.value innerSheet.apart).name := by
  intro outerSheet innerSheet
  exact quinticQuadratic.coefficient_respects_sheet (CoherentNamed.Coherence.exact point)
    outerSheet.value innerSheet.value
    outerSheet.apart innerSheet.apart (quintic_sheet_overlap point nonzero sheet outer inner strict)

/-- Every original sheet in the four examples has a computed positive continuation radius. -/
private theorem automatic_sheet_neighborhoods (sheet : Fin 3) :
    0 < (linearCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius ∧
      0 < (quadraticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius ∧
      0 < (quarticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius ∧
      0 < (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius :=
  ⟨(linearCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius_positive,
    (quadraticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius_positive,
    (quarticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius_positive,
    (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).2.2.radius_positive⟩

/-- Local quintic continuation retains the exact original automatically constructed source sheet. -/
private theorem quintic_neighborhood_source (sheet : Fin 3) :
    (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).sourceValue sheet =
      quinticCurve.toCurve.sheetValues 0 (by decide) sheet :=
  quinticCurve.toCurve.sheetNeighborhoods_sourceValue 0 (by decide) sheet

/-- Every actual coordinate in a quintic sheet neighborhood has its cubic equation. -/
private def quintic_neighborhood_equation (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).box.Contains point) :
    let retained := (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) sheet).value sheet point inside
    NamedEquivalent (Power.positivePower retained.value 2).name
      (Horner.polynomialEval quinticCurve.polynomial (CoherentNamed.Coherence.exact point)).name := by
  intro retained
  exact retained.curveEquation

/-- Local quintic sheet labels remain distinct wherever their two actual coordinate boxes overlap. -/
private theorem quintic_neighborhood_distinct (first second : Fin 3) (different : first ≠ second)
    (point : Basic.Canonical)
    (firstInside : (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) first).box.Contains point)
    (secondInside : (quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) second).box.Contains point) :
    NamedEquivalent
      ((quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) first).value first point firstInside).value.name
      ((quinticCurve.toCurve.sheetNeighborhoods 0 (by decide) second).value second point secondInside).value.name →
        False :=
  quinticCurve.toCurve.sheetNeighborhoods_distinct 0 (by decide) first second different point firstInside secondInside

/-- Both coprime degree residue classes construct positive infinity unit-root neighborhoods. -/
private theorem infinity_unit_neighborhoods (sheet : Fin 3) :
    0 < (linearCurve.toCurve.infinityNeighborhoods sheet).2.2.radius ∧
      0 < (quadraticCurve.toCurve.infinityNeighborhoods sheet).2.2.radius ∧
      0 < (quarticCurve.toCurve.infinityNeighborhoods sheet).2.2.radius ∧
      0 < (quinticCurve.toCurve.infinityNeighborhoods sheet).2.2.radius :=
  ⟨(linearCurve.toCurve.infinityNeighborhoods sheet).2.2.radius_positive,
    (quadraticCurve.toCurve.infinityNeighborhoods sheet).2.2.radius_positive,
    (quarticCurve.toCurve.infinityNeighborhoods sheet).2.2.radius_positive,
    (quinticCurve.toCurve.infinityNeighborhoods sheet).2.2.radius_positive⟩

/-- Actual quintic infinity-neighborhood values satisfy the original reversed power-substituted equation. -/
private def quintic_infinity_neighborhood_equation (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticCurve.toCurve.infinityNeighborhoods sheet).2.2.box.Contains point) :
    let retained := (quinticCurve.toCurve.infinityNeighborhoods sheet).2.2
    NamedEquivalent (Power.positivePower (retained.value point inside) 2).name
      (Horner.polynomialEval (quinticCurve.toCurve.infinityPolynomial quinticCurve.toCurve.infinityBasePower)
        (CoherentNamed.Coherence.exact point)).name :=
  quinticCurve.toCurve.infinityNeighborhoods_equation sheet point inside

/-- The genus-zero curve constructs its branch neighborhoods from the original exact linear terminal. -/
private def linearBranchNeighborhoods := linearCurve.toCurve.branchNeighborhoods

/-- The quadratic curve constructs neighborhoods for both original branch occurrences. -/
@[expose]
public def quadraticBranchNeighborhoods := quadraticCurve.toCurve.branchNeighborhoods

/-- The quartic curve constructs neighborhoods for all original degree indices. -/
@[expose]
public def quarticBranchNeighborhoods := quarticCurve.toCurve.branchNeighborhoods

/-- The quintic curve constructs neighborhoods for its complete original five-branch family. -/
@[expose]
public def quinticBranchNeighborhoods := quinticCurve.toCurve.branchNeighborhoods

/-- Every branch-coordinate box in the four examples is proper and contains its ramification center. -/
private theorem branch_neighborhood_boxes
    (linearIndex : Fin linearCurve.polynomial.natDegree) (quadraticIndex : Fin quadraticCurve.polynomial.natDegree)
    (quarticIndex : Fin quarticCurve.polynomial.natDegree) (quinticIndex : Fin quinticCurve.polynomial.natDegree) :
    (linearBranchNeighborhoods.box linearIndex).Proper ∧
      (linearBranchNeighborhoods.box linearIndex).Contains 0 ∧
      (quadraticBranchNeighborhoods.box quadraticIndex).Proper ∧
      (quadraticBranchNeighborhoods.box quadraticIndex).Contains 0 ∧
      (quarticBranchNeighborhoods.box quarticIndex).Proper ∧
      (quarticBranchNeighborhoods.box quarticIndex).Contains 0 ∧
      (quinticBranchNeighborhoods.box quinticIndex).Proper ∧
      (quinticBranchNeighborhoods.box quinticIndex).Contains 0 :=
  ⟨linearBranchNeighborhoods.box_proper linearIndex, linearBranchNeighborhoods.zero_inside linearIndex,
    quadraticBranchNeighborhoods.box_proper quadraticIndex, quadraticBranchNeighborhoods.zero_inside quadraticIndex,
    quarticBranchNeighborhoods.box_proper quarticIndex, quarticBranchNeighborhoods.zero_inside quarticIndex,
    quinticBranchNeighborhoods.box_proper quinticIndex, quinticBranchNeighborhoods.zero_inside quinticIndex⟩

/-- Every actual coordinate of the automatically constructed linear branch has the original cubic curve equation. -/
private def linear_branch_equation (index : Fin linearCurve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (linearBranchNeighborhoods.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval linearCurve.polynomial
      (linearBranchNeighborhoods.value index point inside)).name (Named.exact (point ^ 3)) :=
  linearBranchNeighborhoods.value_equation index point inside

/-- Every actual coordinate of either automatic quadratic branch has the original cubic curve equation. -/
private def quadratic_branch_equation (index : Fin quadraticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quadraticBranchNeighborhoods.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval quadraticCurve.polynomial
      (quadraticBranchNeighborhoods.value index point inside)).name (Named.exact (point ^ 3)) :=
  quadraticBranchNeighborhoods.value_equation index point inside

/-- Every actual coordinate of each automatic quartic branch has the original cubic curve equation. -/
private def quartic_branch_equation (index : Fin quarticCurve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (quarticBranchNeighborhoods.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval quarticCurve.polynomial
      (quarticBranchNeighborhoods.value index point inside)).name (Named.exact (point ^ 3)) :=
  quarticBranchNeighborhoods.value_equation index point inside

/-- Every actual coordinate of each automatic quintic branch has the original cubic curve equation. -/
private def quintic_branch_equation (index : Fin quinticCurve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (quinticBranchNeighborhoods.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval quinticCurve.polynomial
      (quinticBranchNeighborhoods.value index point inside)).name (Named.exact (point ^ 3)) :=
  quinticBranchNeighborhoods.value_equation index point inside

/-- The automatic quintic neighborhood family retains the exact original complete branch-root result. -/
private theorem quintic_branch_roots_retained :
    quinticBranchNeighborhoods.roots = quinticCurve.toCurve.branchRoots quinticCurve.toCurve.degreePositive :=
  quinticCurve.toCurve.branchNeighborhoods_roots

/-- The original automatic quintic branch equation answers requests from both independently supplied starts. -/
private def quintic_branch_equation_request (index : Fin quinticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quinticBranchNeighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (quintic_branch_equation index point inside).compare leftStart rightStart epsilon positive

/-- The original genus-zero double cover uses the same branch-neighborhood construction with its original degree shape.
-/
private def linearDoubleBranches : Branches.Neighborhoods linearDoubleCurve :=
  Branches.Neighborhoods.ofCurve linearDoubleCurve (by decide) (by decide)

/-- The original genus-one double cover uses the same branch-neighborhood construction without changing its owner. -/
@[expose]
public def quarticDoubleBranches : Branches.Neighborhoods quarticDoubleCurve :=
  Branches.Neighborhoods.ofCurve quarticDoubleCurve (by decide) (by decide)

/-- The shared original linear-branch inverse satisfies the original double-cover equation. -/
private def linear_double_branch_equation (index : Fin linearDoubleCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (linearDoubleBranches.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval linearDoubleCurve.polynomial
      (linearDoubleBranches.value index point inside)).name (Named.exact (point ^ 2)) :=
  linearDoubleBranches.value_equation index point inside

/-- The shared original quartic-branch inverse satisfies the original double-cover equation. -/
private def quartic_double_branch_equation (index : Fin quarticDoubleCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quarticDoubleBranches.box index).Contains point) :
    NamedEquivalent (Horner.polynomialEval quarticDoubleCurve.polynomial
      (quarticDoubleBranches.value index point inside)).name (Named.exact (point ^ 2)) :=
  quarticDoubleBranches.value_equation index point inside

/-- The exact affine branch accepts every coherent parameter stream in its original cubic chart. -/
private def linear_progressive_branch (index : Fin linearCurve.polynomial.natDegree) (input : GeometricApproximation)
    (inside : ∀ stage, (linearBranchNeighborhoods.box index).Contains (input.sample stage)) :=
  Neighborhoods.Progressive.ofInput linearBranchNeighborhoods index input inside

/-- Both original quadratic branches accept coherent streams without a supplied inverse certificate. -/
private def quadratic_progressive_branch (index : Fin quadraticCurve.polynomial.natDegree)
    (input : GeometricApproximation)
    (inside : ∀ stage, (quadraticBranchNeighborhoods.box index).Contains (input.sample stage)) :=
  Neighborhoods.Progressive.ofInput quadraticBranchNeighborhoods index input inside

/-- The original quartic cubic-cover charts retain coherent input streams and their computed power caches. -/
private def quartic_progressive_branch (index : Fin quarticCurve.polynomial.natDegree) (input : GeometricApproximation)
    (inside : ∀ stage, (quarticBranchNeighborhoods.box index).Contains (input.sample stage)) :=
  Neighborhoods.Progressive.ofInput quarticBranchNeighborhoods index input inside

/-- Every original quintic branch constructs the stream inverse in its own retained occurrence. -/
private def quintic_progressive_branch (index : Fin quinticCurve.polynomial.natDegree) (input : GeometricApproximation)
    (inside : ∀ stage, (quinticBranchNeighborhoods.box index).Contains (input.sample stage)) :=
  Neighborhoods.Progressive.ofInput quinticBranchNeighborhoods index input inside

/-- The genus-indexed quartic double cover retains its original parent when constructing a stream branch inverse. -/
private def quartic_double_progressive_branch (index : Fin quarticDoubleCurve.polynomial.natDegree)
    (input : GeometricApproximation)
    (inside : ∀ stage, (quarticDoubleBranches.box index).Contains (input.sample stage)) :=
  Neighborhoods.Progressive.ofInput quarticDoubleBranches index input inside

/-- The affine terminal's actual coherent image answers requests for the original cubic curve equation. -/
private def linear_progressive_branch_equation (index : Fin linearCurve.polynomial.natDegree)
    {input : GeometricApproximation}
    {inside : ∀ stage, (linearBranchNeighborhoods.box index).Contains (input.sample stage)}
    (samples : Neighborhoods.Progressive linearBranchNeighborhoods index input inside)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  samples.image_equation.compare leftStart rightStart epsilon positive

/-- A retained quintic stream cache answers the curve equation without reconstructing its branch or power cache. -/
private def quintic_progressive_branch_equation (index : Fin quinticCurve.polynomial.natDegree)
    {input : GeometricApproximation}
    {inside : ∀ stage, (quinticBranchNeighborhoods.box index).Contains (input.sample stage)}
    (samples : Neighborhoods.Progressive quinticBranchNeighborhoods index input inside)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  samples.image_equation.compare leftStart rightStart epsilon positive

/-- The double cover's original coherent image has its original square equation at every retained parameter stream. -/
private def quartic_double_progressive_branch_equation (index : Fin quarticDoubleCurve.polynomial.natDegree)
    {input : GeometricApproximation}
    {inside : ∀ stage, (quarticDoubleBranches.box index).Contains (input.sample stage)}
    (samples : Neighborhoods.Progressive quarticDoubleBranches index input inside)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  samples.image_equation.compare leftStart rightStart epsilon positive

/-- Equivalent coherent inputs preserve the affine terminal's same original branch inverse reading. -/
private def linear_progressive_branch_refinement (index : Fin linearCurve.polynomial.natDegree)
    {input otherInput : GeometricApproximation}
    {inside : ∀ stage, (linearBranchNeighborhoods.box index).Contains (input.sample stage)}
    {otherInside : ∀ stage, (linearBranchNeighborhoods.box index).Contains (otherInput.sample stage)}
    (first : Neighborhoods.Progressive linearBranchNeighborhoods index input inside)
    (second : Neighborhoods.Progressive linearBranchNeighborhoods index otherInput otherInside)
    (equivalent : Equivalent input.toApproximation otherInput.toApproximation) :=
  first.equivalent_of_inputs second equivalent

/-- Equivalent coherent quintic parameters retain the same original inverse source and branch occurrence. -/
private def quintic_progressive_branch_refinement (index : Fin quinticCurve.polynomial.natDegree)
    {input otherInput : GeometricApproximation}
    {inside : ∀ stage, (quinticBranchNeighborhoods.box index).Contains (input.sample stage)}
    {otherInside : ∀ stage, (quinticBranchNeighborhoods.box index).Contains (otherInput.sample stage)}
    (first : Neighborhoods.Progressive quinticBranchNeighborhoods index input inside)
    (second : Neighborhoods.Progressive quinticBranchNeighborhoods index otherInput otherInside)
    (equivalent : Equivalent input.toApproximation otherInput.toApproximation) :=
  first.equivalent_of_inputs second equivalent

/-- Embedding a retained quintic exact coordinate compares directly to that same original inverse value. -/
private def quintic_branch_stream_embedding (index : Fin quinticCurve.polynomial.natDegree)
    {point : Basic.Canonical} {inside : (quinticBranchNeighborhoods.box index).Contains point}
    (coordinate : Branches.Neighborhoods.Coordinate quinticBranchNeighborhoods index point inside) :=
  Neighborhoods.Progressive.ofCoordinate_equivalent coordinate

/-- The exact linear branch derivative inverse answers every positive cancellation request. -/
private def linear_branch_derivative_request (index : Fin linearCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (linearBranchNeighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (linearBranchNeighborhoods.coordinate index point inside).inverseDerivative_mul_eval.compare
    leftStart rightStart epsilon positive

/-- The quadratic three-sheet branch derivative inverse answers every positive cancellation request. -/
private def quadratic_branch_derivative_request (index : Fin quadraticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quadraticBranchNeighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (quadraticBranchNeighborhoods.coordinate index point inside).inverseDerivative_mul_eval.compare
    leftStart rightStart epsilon positive

/-- The quartic three-sheet branch derivative inverse answers every positive cancellation request. -/
private def quartic_branch_derivative_request (index : Fin quarticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quarticBranchNeighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (quarticBranchNeighborhoods.coordinate index point inside).inverseDerivative_mul_eval.compare
    leftStart rightStart epsilon positive

/-- The quintic three-sheet branch derivative inverse answers every positive cancellation request. -/
private def quintic_branch_derivative_request (index : Fin quinticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quinticBranchNeighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (quinticBranchNeighborhoods.coordinate index point inside).inverseDerivative_mul_eval.compare
    leftStart rightStart epsilon positive

/-- Preparing the quintic derivative retains the original branch inverse name and its curve equation. -/
private theorem quintic_branch_preparation_retains_value (index : Fin quinticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quinticBranchNeighborhoods.box index).Contains point) :
    (quinticBranchNeighborhoods.coordinate index point inside).value =
      quinticBranchNeighborhoods.value index point inside :=
  (quinticBranchNeighborhoods.coordinate index point inside).value_eq

/-- The same derivative interface retains the original linear double-cover parent. -/
private def linear_double_branch_derivative_request (index : Fin linearDoubleCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (linearDoubleBranches.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (linearDoubleBranches.coordinate index point inside).inverseDerivative_mul_eval.compare
    leftStart rightStart epsilon positive

/-- Prepared quintic coordinates answer curve-equation requests from their same stored sampling cache. -/
private def quintic_branch_prepared_equation_request (index : Fin quinticCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quinticBranchNeighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (quinticBranchNeighborhoods.coordinate index point inside).value_equation.compare
    leftStart rightStart epsilon positive

/-- The same derivative interface retains the original quartic double-cover parent. -/
private def quartic_double_branch_derivative_request (index : Fin quarticDoubleCurve.polynomial.natDegree)
    (point : Basic.Canonical) (inside : (quarticDoubleBranches.box index).Contains point)
    (leftStart rightStart : Nat) (epsilon : Fraction.Rational) (positive : 0 < epsilon) :=
  (quarticDoubleBranches.coordinate index point inside).inverseDerivative_mul_eval.compare
    leftStart rightStart epsilon positive

/-- The same complete original branch family constructs progressive jets from its two retained coordinate programs. -/
private def branchJet {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint) :=
  let first := neighborhoods.coordinate index firstPoint firstInside
  let second := neighborhoods.coordinate index secondPoint secondInside
  Branches.Neighborhoods.Jet.ofCoordinates first second

/-- Every original branch jet answers the complete finite channel-radius, quadratic-law and word-extension contract. -/
private theorem branchJet_request_contract {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).trace
      current target positive count :=
  (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).trace.bitstream_and_quadratic_law
    current target positive count

/-- Exact affine three-sheet branch jets use the complete original-family request interface. -/
private theorem linear_branch_jet_request (index : Fin linearCurve.polynomial.natDegree)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (linearBranchNeighborhoods.box index).Contains firstPoint)
    (secondInside : (linearBranchNeighborhoods.box index).Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (branchJet linearBranchNeighborhoods index firstPoint secondPoint firstInside secondInside).trace
      current target positive count :=
  branchJet_request_contract linearBranchNeighborhoods index firstPoint secondPoint firstInside secondInside
    current target positive count

/-- Persistent quintic three-sheet branch jets use the same original-family request interface. -/
private theorem quintic_branch_jet_request (index : Fin quinticCurve.polynomial.natDegree)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticBranchNeighborhoods.box index).Contains firstPoint)
    (secondInside : (quinticBranchNeighborhoods.box index).Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (branchJet quinticBranchNeighborhoods index firstPoint secondPoint firstInside secondInside).trace
      current target positive count :=
  branchJet_request_contract quinticBranchNeighborhoods index firstPoint secondPoint firstInside secondInside
    current target positive count

/-- The original genus-indexed quartic double cover uses the same complete branch-jet construction. -/
private theorem quartic_double_branch_jet_request (index : Fin quarticDoubleCurve.polynomial.natDegree)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quarticDoubleBranches.box index).Contains firstPoint)
    (secondInside : (quarticDoubleBranches.box index).Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (branchJet quarticDoubleBranches index firstPoint secondPoint firstInside secondInside).trace
      current target positive count :=
  branchJet_request_contract quarticDoubleBranches index firstPoint secondPoint firstInside secondInside
    current target positive count

/-- Branch-jet output requests compare to their exact same original retained coordinate program. -/
private def branchJet_output_request {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).trace_output_equivalent.compare
    leftStart rightStart target positive

/-- Branch-jet slope requests compare to the actual original power derivative and prepared reciprocal product. -/
private def branchJet_slope_request {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).trace_slope_equivalent.compare
    leftStart rightStart target positive

/-- All original branch-trace certificates use the same box factor independently of their points and sample indices. -/
private theorem branchJet_uniform_factor {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint) (stage : Nat) :
    ((branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).trace.certificate stage).factor =
      neighborhoods.quadraticFactor index :=
  ((branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).trace_factor stage).trans
    (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).uniformFactor_eq

/-- The actual paired branch-map derivative is uniformly nonzero at every original retained sample. -/
private theorem branchMap_regular {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint) (stage : Nat) :
    let jet := branchJet neighborhoods index firstPoint secondPoint firstInside secondInside
    1 ≤ Basic.Canonical.normSq (jet.trace.certificate stage).slope +
      Basic.Canonical.normSq (jet.sheetTrace.certificate stage).slope :=
  (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).image_regular stage

/-- The original branch image answers finite requests for its actual two-coordinate curve equation. -/
private def branchMap_curve_request {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (neighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (neighborhoods.coordinate index point inside).image_equation.compare leftStart rightStart target positive

/-- The actual branch derivative answers finite requests for the original curve's denominator-cleared tangent law. -/
private def branchMap_tangent_request {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (neighborhoods.box index).Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (neighborhoods.coordinate index point inside).image_tangent.compare leftStart rightStart target positive

/-- Actual original branch images retain injective exact parameter readback through their y projections. -/
private theorem branchMap_parameter_eq {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint)
    (equivalent : NamedEquivalent
      (neighborhoods.coordinate index firstPoint firstInside).image.2.name
      (neighborhoods.coordinate index secondPoint secondInside).image.2.name) : firstPoint = secondPoint :=
  Branches.Neighborhoods.Coordinate.image_parameter_eq
    (neighborhoods.coordinate index firstPoint firstInside) (neighborhoods.coordinate index secondPoint secondInside)
    equivalent

/-- The exact affine genus-zero branch map remains regular at its ramification center. -/
private theorem linear_branch_center_regular (index : Fin linearCurve.polynomial.natDegree) (stage : Nat) :
    let jet := branchJet linearBranchNeighborhoods index 0 0
      (linearBranchNeighborhoods.zero_inside index) (linearBranchNeighborhoods.zero_inside index)
    1 ≤ Basic.Canonical.normSq (jet.trace.certificate stage).slope +
      Basic.Canonical.normSq (jet.sheetTrace.certificate stage).slope :=
  branchMap_regular linearBranchNeighborhoods index 0 0
    (linearBranchNeighborhoods.zero_inside index) (linearBranchNeighborhoods.zero_inside index) stage

/-- The two original branch-image traces answer every finite channel and word-extension request. -/
private theorem branchMap_request_contracts {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    let jet := branchJet neighborhoods index firstPoint secondPoint firstInside secondInside
    Quadratic.Trace.RequestContract jet.trace current target positive count ∧
      Quadratic.Trace.RequestContract jet.sheetTrace
        current target positive count := by
  let jet := branchJet neighborhoods index firstPoint secondPoint firstInside secondInside
  exact ⟨jet.trace.bitstream_and_quadratic_law current target positive count,
    jet.sheetTrace.bitstream_and_quadratic_law current target positive count⟩

/-- The original branch-map displacement uses one point-independent retained box bound at every sample. -/
private theorem branchMap_displacement_bound {sheets : Nat}
    {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (neighborhoods : Branches.Neighborhoods curve)
    (index : Fin curve.polynomial.natDegree) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (neighborhoods.box index).Contains firstPoint)
    (secondInside : (neighborhoods.box index).Contains secondPoint) (stage : Nat) :
    let jet := branchJet neighborhoods index firstPoint secondPoint firstInside secondInside
    Basic.Canonical.normSq
        ((jet.trace.certificate stage).output - (jet.trace.certificate stage).base) +
      Basic.Canonical.normSq
        ((jet.sheetTrace.certificate stage).output - (jet.sheetTrace.certificate stage).base) ≤
      (2 * (neighborhoods.slopeBound index + neighborhoods.quadraticFactor index) + 1) *
        Basic.Canonical.normSq (firstPoint - secondPoint) :=
  (branchJet neighborhoods index firstPoint secondPoint firstInside secondInside).image_displacement_bound stage

section BranchCaps

variable {sheets : Nat}
  {DegreeShape : Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Branches.Neighborhoods curve}
  {index : Fin curve.polynomial.natDegree}

/-- A constructed branch cap retains its original family, strict source margin and two positive sewn faces. -/
private theorem branchCap_geometry (cap : Cap neighborhoods index) :
    cap.neighborhoods = neighborhoods ∧ cap.box.StrictInterior (cap.neighborhoods.box index) ∧
      (∀ face, 0 < cap.faceArea face) ∧
      cap.patch.boundary = Rational.Box.Square.quadrilateral.boundary ∧
      cap.patch.seams = [Rational.Box.Square.quadrilateral.diagonal] ∧
      cap.patch.faceIndices = [(0 : Fin 2), (1 : Fin 2)] :=
  ⟨cap.neighborhoods_eq, cap.strict_neighborhood, cap.faceArea_positive,
    cap.patch_boundary, cap.patch_seams, cap.patch_faces⟩

/-- An already retained original branch-cap point answers its actual two-channel curve equation request. -/
private def branchCap_point_request {parameter : Basic.Canonical}
    {inside : (neighborhoods.box index).Contains parameter}
    (point : Cap.Point neighborhoods index parameter inside)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  point.equation.compare leftStart rightStart target positive

/-- All four cached branch-cap corners answer curve requests without preparing another coordinate. -/
private def branchCap_corner_request (cap : Cap neighborhoods index) (corner : Fin 4)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  branchCap_point_request (cap.vertexPoint corner) leftStart rightStart target positive

/-- The original cached ramification center answers the same actual curve-equation request. -/
private def branchCap_center_request (cap : Cap neighborhoods index)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  branchCap_point_request cap.center leftStart rightStart target positive

/-- Every directed cap side constructs one retained point program from the original cap without analytic evidence. -/
private def branchCap_boundary_point (cap : Cap neighborhoods index) (side : Fin 4)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) := cap.edgePoint side time inside

/-- Both endpoints of each actual cap side retain the original same stored corner programs. -/
private theorem branchCap_boundary_endpoints (cap : Cap neighborhoods index) (side : Fin 4) :
    (cap.edgePoint side 0 (by constructor <;> decide)).image =
        (cap.vertexPoint (Rational.Box.Square.edge side).start).image ∧
      (cap.edgePoint side 1 (by constructor <;> decide)).image =
        (cap.vertexPoint (Rational.Box.Square.edge side).finish).image :=
  ⟨cap.edgePoint_zero_image side, cap.edgePoint_one_image side⟩

/-- All unit parameters of an actual directed cap side remain on its original square boundary. -/
private theorem branchCap_boundary_geometry (cap : Cap neighborhoods index) (side : Fin 4)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Rational.Box.Boundary.OnBoxBoundary cap.box (Rational.Box.Square.edgePoint cap.radius side time) :=
  Rational.Box.Square.edgePoint_onBoundary cap.radius_positive.le side inside

/-- The cached center and an actual cached corner construct a branch jet with the same retained power coefficient. -/
private def branchCap_center_jet (cap : Cap neighborhoods index) (corner : Fin 4) :=
  cap.jet cap.center (cap.vertexPoint corner)

/-- The paired branch derivative stays regular at the cached ramification center. -/
private theorem branchCap_center_regular (cap : Cap neighborhoods index) (stage : Nat) :
    let jet := cap.jet cap.center cap.center
    1 ≤ Basic.Canonical.normSq (jet.trace.certificate stage).slope +
      Basic.Canonical.normSq (jet.sheetTrace.certificate stage).slope :=
  cap.chart_regular (cap.jet cap.center cap.center) stage

/-- A retained center-to-corner jet answers output requests against the same original center coordinate. -/
private def branchCap_jet_output_request (cap : Cap neighborhoods index) (corner : Fin 4)
    (jet : Branches.Neighborhoods.Jet cap.center.coordinate (cap.vertexPoint corner).coordinate)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  jet.trace_output_equivalent.compare leftStart rightStart target positive

end BranchCaps

/-- The affine cubic-cover branch constructs its positive geometric cap from its original retained chart. -/
private def linearBranchCap (index : Fin linearCurve.polynomial.natDegree) :=
  Cap.ofNeighborhoods linearBranchNeighborhoods index

/-- Each quadratic cubic-cover branch constructs its positive geometric cap without supplied radius evidence. -/
private def quadraticBranchCap (index : Fin quadraticCurve.polynomial.natDegree) :=
  Cap.ofNeighborhoods quadraticBranchNeighborhoods index

/-- Each quartic cubic-cover branch constructs the same cap with its original higher-degree inverse family. -/
private def quarticBranchCap (index : Fin quarticCurve.polynomial.natDegree) :=
  Cap.ofNeighborhoods quarticBranchNeighborhoods index

/-- Each quintic cubic-cover branch constructs the same geometric cap and original point caches. -/
private def quinticBranchCap (index : Fin quinticCurve.polynomial.natDegree) :=
  Cap.ofNeighborhoods quinticBranchNeighborhoods index

/-- The original genus-zero double cover retains its nominal branch family throughout cap construction. -/
private def linearDoubleBranchCap (index : Fin linearDoubleCurve.polynomial.natDegree) :=
  Cap.ofNeighborhoods linearDoubleBranches index

/-- The original quartic double cover constructs the same cap for its non-coprime sheet and polynomial degrees. -/
private def quarticDoubleBranchCap (index : Fin quarticDoubleCurve.polynomial.natDegree) :=
  Cap.ofNeighborhoods quarticDoubleBranches index

/-- Retain paid inverse-coordinate data from each original quintic curve-fibre owner. -/
private def quinticSheetInverseCoordinates (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) :=
  quinticCurve.toCurve.sheetInverseCoordinates center nonzero sheet

/-- The paid sheet parameter box contains its original observation and retains the original root source. -/
private theorem quintic_sheet_inverse_geometry (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) :
    let coordinates := quinticSheetInverseCoordinates center nonzero sheet
    coordinates.box.Proper ∧ coordinates.box.Contains center ∧
      coordinates.box.Refines (quinticCurve.toCurve.sheetNeighborhoods center nonzero sheet).box ∧
      coordinates.inverse.state.box.Refines
        (quinticCurve.toCurve.sheetNeighborhoods center nonzero sheet).2.1.initial.box :=
  ⟨(quinticSheetInverseCoordinates center nonzero sheet).box_proper,
    quinticCurve.toCurve.sheetInverseCoordinates_center_inside center nonzero sheet,
    (quinticSheetInverseCoordinates center nonzero sheet).refines_original,
    quinticCurve.toCurve.sheetInverseCoordinates_retains_source center nonzero sheet⟩

/-- The actual inverse-sheet power equation answers requests using the same retained coordinate samples. -/
private def quintic_sheet_inverse_power_request (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticSheetInverseCoordinates center nonzero sheet
  let coordinate := coordinates.coordinate point inside
  (coordinates.power_equation point inside coordinate).compare leftStart rightStart target positive

/-- The complete power-polynomial view retains the same original inverse coordinate's source occurrence. -/
private theorem quintic_sheet_inverse_track_view (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) (point : Basic.Canonical)
    (coordinates : Neighborhood.Coordinates
      (quinticCurve.toCurve.sheetNeighborhoods center nonzero sheet).2.2 :=
        quinticSheetInverseCoordinates center nonzero sheet)
    (inside : coordinates.box.Contains point) :
    let coordinate := coordinates.coordinate point inside
    (coordinates.powerTrack point inside coordinate).initial.box = coordinate.source.initial.box :=
  coordinates.powerTrack_initial_box point inside (coordinates.coordinate point inside)

/-- Retain paid infinity unit-root coordinates in the degree-four residue class. -/
@[expose]
public def quarticInfinityInverseCoordinates (sheet : Fin 3) := quarticCurve.toCurve.infinityInverseCoordinates sheet

/-- Retain paid infinity unit-root coordinates in the degree-five residue class. -/
@[expose]
public def quinticInfinityInverseCoordinates (sheet : Fin 3) := quinticCurve.toCurve.infinityInverseCoordinates sheet

/-- Both coprime degree residue classes retain proper infinity parameter boxes containing the original origin. -/
private theorem infinity_inverse_geometry (first second : Fin 3) :
    (quarticInfinityInverseCoordinates first).box.Proper ∧
      (quarticInfinityInverseCoordinates first).box.Contains 0 ∧
      (quinticInfinityInverseCoordinates second).box.Proper ∧
      (quinticInfinityInverseCoordinates second).box.Contains 0 :=
  ⟨(quarticInfinityInverseCoordinates first).box_proper,
    quarticCurve.toCurve.infinityInverseCoordinates_origin_inside first,
    (quinticInfinityInverseCoordinates second).box_proper,
    quinticCurve.toCurve.infinityInverseCoordinates_origin_inside second⟩

/-- The actual infinity unit equation answers requests on the same retained inverse samples and original polynomial. -/
private def quintic_infinity_inverse_power_request (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  (coordinates.power_equation point inside coordinate).compare leftStart rightStart target positive

/-- At the original curve observation, the cached inverse agrees with the same original labelled sheet value. -/
private def quintic_sheet_inverse_center_equivalent (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) :
    let coordinates := quinticSheetInverseCoordinates center nonzero sheet
    let coordinate := coordinates.coordinate center coordinates.center_inside
    NamedEquivalent (quinticCurve.toCurve.sheetValues center nonzero sheet).value.name coordinate.value.name := by
  let coordinates := quinticSheetInverseCoordinates center nonzero sheet
  let coordinate := coordinates.coordinate center coordinates.center_inside
  exact coordinates.center_equivalent coordinate

/-- At the original infinity origin, the cached inverse agrees with the same original continued unit-root value. -/
private def quintic_infinity_inverse_center_equivalent (sheet : Fin 3) :
    let coordinates := quinticInfinityInverseCoordinates sheet
    let coordinate := coordinates.coordinate 0 coordinates.center_inside
    NamedEquivalent
      ((quinticCurve.toCurve.infinityNeighborhoods sheet).2.2.value 0
        (quinticCurve.toCurve.infinityNeighborhoods_origin_inside sheet)).name coordinate.value.name := by
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate 0 coordinates.center_inside
  exact coordinates.original_center_equivalent coordinate

/-- Compose the actual quintic observation polynomial with two original cached inverse-sheet coordinates. -/
private def quinticSheetInverseJet (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains firstPoint)
    (secondInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains secondPoint) :=
  let coordinates := quinticSheetInverseCoordinates center nonzero sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  Coordinates.Jet.ofCoordinates
    coordinates firstPoint secondPoint firstInside secondInside first second

/-- Original polynomial-sheet jets answer every finite channel-radius, quadratic-law and word-extension request. -/
private theorem quintic_sheet_inverse_jet_contract (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains firstPoint)
    (secondInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (Coordinates.Jet.uniformTrace
        (quinticSheetInverseJet center nonzero sheet firstPoint secondPoint firstInside secondInside))
      current target positive count := by
  let jet := quinticSheetInverseJet center nonzero sheet firstPoint secondPoint firstInside secondInside
  let trace := Coordinates.Jet.uniformTrace jet
  exact trace.bitstream_and_quadratic_law current target positive count

/-- Polynomial-sheet jet slope requests compare with the original polynomial derivative and retained reciprocal. -/
private def quintic_sheet_inverse_jet_slope_request (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains firstPoint)
    (secondInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains secondPoint)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  (Coordinates.Jet.trace_slope_equivalent
    (quinticSheetInverseJet center nonzero sheet firstPoint secondPoint firstInside secondInside)).compare
      leftStart rightStart target positive

/-- Compose the actual balanced infinity polynomial with the same two retained inverse unit-root coordinates. -/
private def quinticInfinityInverseJet (sheet : Fin 3) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quinticInfinityInverseCoordinates sheet).box.Contains secondPoint) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  Coordinates.Jet.ofCoordinates
    coordinates firstPoint secondPoint firstInside secondInside first second

/-- Original infinity-unit jets answer all finite requests through the same bounded polynomial composition. -/
private theorem quintic_infinity_inverse_jet_contract (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quinticInfinityInverseCoordinates sheet).box.Contains secondPoint)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    Quadratic.Trace.RequestContract
      (Coordinates.Jet.uniformTrace
        (quinticInfinityInverseJet sheet firstPoint secondPoint firstInside secondInside))
      current target positive count :=
  (Coordinates.Jet.uniformTrace
    (quinticInfinityInverseJet sheet firstPoint secondPoint firstInside secondInside)).bitstream_and_quadratic_law
      current target positive count

/-- Throughout its retained parameter box, the inverse agrees with the same original labelled quintic sheet. -/
private def quintic_sheet_inverse_original_equivalent (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains point) :
    let coordinates := quinticSheetInverseCoordinates center nonzero sheet
    let coordinate := coordinates.coordinate point inside
    NamedEquivalent
      ((quinticCurve.toCurve.sheetNeighborhoods center nonzero sheet).value sheet point
        (coordinates.refines_original.contains inside)).value.name coordinate.value.name := by
  let coordinates := quinticSheetInverseCoordinates center nonzero sheet
  let coordinate := coordinates.coordinate point inside
  exact coordinates.original_equivalent point inside coordinate

/-- The actual balanced infinity inverse retains agreement with its original continued unit-root owner. -/
private def quintic_infinity_inverse_original_equivalent (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point) :
    let coordinates := quinticInfinityInverseCoordinates sheet
    let coordinate := coordinates.coordinate point inside
    NamedEquivalent
      ((quinticCurve.toCurve.infinityNeighborhoods sheet).2.2.value point
        (coordinates.refines_original.contains inside)).name coordinate.value.name := by
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  exact coordinates.original_equivalent point inside coordinate

/-- Every uniform polynomial-sheet jet consumes its original point-independent parameter-box factor. -/
private theorem quintic_sheet_inverse_uniform_factor (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains firstPoint)
    (secondInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains secondPoint) (index : Nat) :
    let jet := quinticSheetInverseJet center nonzero sheet firstPoint secondPoint firstInside secondInside
    ((Coordinates.Jet.uniformTrace jet).certificate index).factor =
      (quinticSheetInverseCoordinates center nonzero sheet).quadraticFactor :=
  Coordinates.Jet.uniformTrace_factor _ index

/-- The actual paired ordinary-sheet derivative is uniformly nonzero throughout its original parameter box. -/
private theorem quintic_sheet_inverse_regular (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains firstPoint)
    (secondInside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains secondPoint) (index : Nat) :
    let jet := quinticSheetInverseJet center nonzero sheet firstPoint secondPoint firstInside secondInside
    1 ≤ Basic.Canonical.normSq
        ((Coordinates.Jet.parameterTrace jet).certificate index).slope +
      Basic.Canonical.normSq
        ((Coordinates.Jet.uniformTrace jet).certificate index).slope :=
  Coordinates.Jet.image_regular _ index

/-- The original balanced infinity unit-coordinate map remains regular at its original origin. -/
private theorem quintic_infinity_inverse_origin_regular (sheet : Fin 3) (index : Nat) :
    let coordinates := quinticInfinityInverseCoordinates sheet
    let jet := quinticInfinityInverseJet sheet 0 0 coordinates.center_inside coordinates.center_inside
    1 ≤ Basic.Canonical.normSq
        ((Coordinates.Jet.parameterTrace jet).certificate index).slope +
      Basic.Canonical.normSq
        ((Coordinates.Jet.uniformTrace jet).certificate index).slope :=
  Coordinates.Jet.image_regular _ index

/-- The other coprime degree residue retains a regular infinity unit map at its original origin. -/
private theorem quartic_infinity_inverse_origin_regular (sheet : Fin 3) (index : Nat) :
    let coordinates := quarticInfinityInverseCoordinates sheet
    let coordinate := coordinates.coordinate 0 coordinates.center_inside
    let jet := Coordinates.Jet.ofCoordinates
      coordinates 0 0 coordinates.center_inside coordinates.center_inside coordinate coordinate
    1 ≤ Basic.Canonical.normSq
        ((Coordinates.Jet.parameterTrace jet).certificate index).slope +
      Basic.Canonical.normSq
        ((Coordinates.Jet.uniformTrace jet).certificate index).slope :=
  Coordinates.Jet.image_regular _ index

/-- Genus zero uses the same regular infinity unit map without a positive-genus assumption. -/
private theorem linear_infinity_inverse_origin_regular (sheet : Fin 3) (index : Nat) :
    let coordinates := linearCurve.toCurve.infinityInverseCoordinates sheet
    let coordinate := coordinates.coordinate 0 coordinates.center_inside
    let jet := Coordinates.Jet.ofCoordinates
      coordinates 0 0 coordinates.center_inside coordinates.center_inside coordinate coordinate
    1 ≤ Basic.Canonical.normSq
        ((Coordinates.Jet.parameterTrace jet).certificate index).slope +
      Basic.Canonical.normSq
        ((Coordinates.Jet.uniformTrace jet).certificate index).slope :=
  Coordinates.Jet.image_regular _ index

/-- The original ordinary-sheet image answers finite requests for its actual polynomial-coordinate curve equation. -/
private def quintic_sheet_inverse_image_equation_request (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticSheetInverseCoordinates center nonzero sheet
  let coordinate := coordinates.coordinate point inside
  (coordinates.image_equation point inside coordinate).compare leftStart rightStart target positive

/-- The same retained sheet-map derivative answers requests for its original denominator-cleared tangent equation. -/
private def quintic_sheet_inverse_image_tangent_request (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticSheetInverseCoordinates center nonzero sheet).box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticSheetInverseCoordinates center nonzero sheet
  let coordinate := coordinates.coordinate point inside
  (coordinates.image_tangent point inside coordinate).compare leftStart rightStart target positive

/-- Actual quintic infinity unit coordinates answer requests for the original affine curve after inverse scaling. -/
private def quintic_infinity_affine_equation_request (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  (Charts.Infinity.equation quinticCurve.toCurve sheet point inside coordinate nonzero).compare
    leftStart rightStart target positive

/-- The other degree residue class uses the same actual infinity-to-affine coordinate transport. -/
private def quartic_infinity_affine_equation_request (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quarticInfinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quarticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  (Charts.Infinity.equation quarticCurve.toCurve sheet point inside coordinate nonzero).compare
    leftStart rightStart target positive

/-- Division preparation of an infinity unit consumes the same cached inverse-coordinate samples. -/
private theorem quintic_infinity_prepared_sample (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point) (index : Nat) :
    let coordinates := quinticInfinityInverseCoordinates sheet
    let coordinate := coordinates.coordinate point inside
    let preparation := Coordinates.ValuePreparation.ofCoordinate
      coordinates point inside coordinate
    preparation.input.sample index = coordinate.input.sample (max preparation.val index) := rfl

/-- The same cached infinity unit value answers actual power-equation requests after whole-ball division preparation. -/
private def quintic_infinity_prepared_equation_request (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates point inside coordinate
  preparation.equation.compare leftStart rightStart target positive

/-- Both quartic denominator families have their actual nonnegative infinity orders. -/
private theorem quartic_infinity_orders :
    (Differential.ofBound quarticCurve.toCurve ⟨0, by decide⟩ 0 (by decide)).infinityOrder = 0 ∧
      (Differential.ofBound quarticCurve.toCurve ⟨1, by decide⟩ 0 (by decide)).infinityOrder = 4 ∧
      (Differential.ofBound quarticCurve.toCurve ⟨1, by decide⟩ 1 (by decide)).infinityOrder = 1 := by decide

/-- The quadratic differential retains its original denominator-cleared primitive infinity-power balance. -/
private theorem quadratic_infinity_order (differential : Differential quadraticCurve.toCurve) :
    differential.infinityOrder + (3 * (differential.exponent + 1) + 1) =
      2 * differential.denominatorPower := by
  have balance := differential.infinityOrder_balance quadraticCurve.toCurve.degreePositive
  rw [quadraticCurve.infinityBasePower_eq, quadraticCurve.infinityRootPower_eq] at balance
  exact balance

/-- Both quartic denominator families answer actual unit-clearing requests at the retained infinity coordinates. -/
private def quartic_infinity_differential_request (differential : Differential quarticCurve.toCurve)
    (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quarticInfinityInverseCoordinates sheet).box.Contains point)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quarticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates point inside coordinate
  (differential.infinityCoefficient_mul_unit preparation).compare leftStart rightStart target positive

/-- Infinity-origin differential requests use the actual quadratic unit cache and need no nonzero parameter. -/
private def quadratic_infinity_differential_origin_request (differential : Differential quadraticCurve.toCurve)
    (sheet : Fin 3) (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quadraticCurve.toCurve.infinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate 0 coordinates.center_inside
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates 0 coordinates.center_inside coordinate
  (differential.infinityCoefficient_mul_unit preparation).compare leftStart rightStart target positive

/-- Every quintic mixed-denominator index has a branch-origin coefficient using the original prepared derivative. -/
private def quintic_branch_differential_origin_request (differential : Differential quinticCurve.toCurve)
    (index : Fin quinticCurve.polynomial.natDegree)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinate := quinticBranchNeighborhoods.coordinate index 0 (quinticBranchNeighborhoods.zero_inside index)
  (differential.branchCoefficient_mul_derivative coordinate).compare leftStart rightStart target positive

/-- The original genus-indexed double-cover parent uses the same branch-origin differential coefficient laws. -/
private def quartic_double_branch_differential_origin_request (differential : Differential quarticDoubleCurve)
    (index : Fin quarticDoubleCurve.polynomial.natDegree)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinate := quarticDoubleBranches.coordinate index 0 (quarticDoubleBranches.zero_inside index)
  (differential.branchCoefficient_mul_derivative coordinate).compare leftStart rightStart target positive

/-- Every quintic branch coefficient agrees with the affine coefficient times its actual x derivative. -/
private def quintic_branch_differential_pullback_request (differential : Differential quinticCurve.toCurve)
    (index : Fin quinticCurve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (quinticBranchNeighborhoods.box index).Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinate := quinticBranchNeighborhoods.coordinate index point inside
  let apart := Apart.Exact.exactApart point nonzero
  (differential.branchCoefficient_affine coordinate apart).compare leftStart rightStart target positive

/-- The original genus-indexed double cover uses the same actual branch-to-affine differential comparison. -/
private def quartic_double_branch_differential_pullback_request (differential : Differential quarticDoubleCurve)
    (index : Fin quarticDoubleCurve.polynomial.natDegree) (point : Basic.Canonical)
    (inside : (quarticDoubleBranches.box index).Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinate := quarticDoubleBranches.coordinate index point inside
  let apart := Apart.Exact.exactApart point nonzero
  (differential.branchCoefficient_affine coordinate apart).compare leftStart rightStart target positive

/-- The actual prepared affine infinity sheet retains the original curve equation and the same unit cache. -/
private def quintic_infinity_prepared_affine_equation_request (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates point inside coordinate
  (Charts.Infinity.preparedEquation quinticCurve.toCurve sheet point inside coordinate preparation nonzero).compare
    leftStart rightStart target positive

/-- Both quintic denominator families compare their actual infinity and affine coefficient programs. -/
private def quintic_infinity_differential_pullback_request (differential : Differential quinticCurve.toCurve)
    (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quinticInfinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates point inside coordinate
  (differential.infinityCoefficient_affine preparation nonzero).compare leftStart rightStart target positive

/-- The other coprime residue class uses the same retained infinity-to-affine monomial coefficient comparison. -/
private def quartic_infinity_differential_pullback_request (differential : Differential quarticCurve.toCurve)
    (sheet : Fin 3) (point : Basic.Canonical)
    (inside : (quarticInfinityInverseCoordinates sheet).box.Contains point) (nonzero : point ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quarticInfinityInverseCoordinates sheet
  let coordinate := coordinates.coordinate point inside
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates point inside coordinate
  (differential.infinityCoefficient_affine preparation nonzero).compare leftStart rightStart target positive

/-- Both actual affine-map traces answer complete finite requests from the same quintic infinity caches. -/
private theorem quintic_infinity_affine_trace_contracts (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quinticInfinityInverseCoordinates sheet).box.Contains secondPoint)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    let coordinates := quinticInfinityInverseCoordinates sheet
    let first := coordinates.coordinate firstPoint firstInside
    let second := coordinates.coordinate secondPoint secondInside
    let jet := Charts.Infinity.Jet.ofCoordinates quinticCurve.toCurve sheet
      firstPoint secondPoint firstInside secondInside first second
    Quadratic.Trace.RequestContract
        (jet.baseTrace firstNonzero secondNonzero) current target positive count ∧
      Quadratic.Trace.RequestContract
        (jet.valueTrace firstNonzero secondNonzero) current target positive count := by
  let coordinates := quinticInfinityInverseCoordinates sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  let jet := Charts.Infinity.Jet.ofCoordinates quinticCurve.toCurve sheet
    firstPoint secondPoint firstInside secondInside first second
  exact ⟨(jet.baseTrace firstNonzero secondNonzero).bitstream_and_quadratic_law current target positive count,
    (jet.valueTrace firstNonzero secondNonzero).bitstream_and_quadratic_law current target positive count⟩

/-- The quintic affine y trace compares its actual output with the same original first infinity inverse coordinate. -/
private def quintic_infinity_affine_output_request (sheet : Fin 3) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quinticInfinityInverseCoordinates sheet).box.Contains secondPoint)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  let jet := Charts.Infinity.Jet.ofCoordinates quinticCurve.toCurve sheet
    firstPoint secondPoint firstInside secondInside first second
  (jet.valueTrace_output_equivalent firstNonzero secondNonzero).compare leftStart rightStart target positive

/-- Mixed-denominator quintic coefficients compare to their actual certified affine x slope channel. -/
private def quintic_infinity_differential_trace_request (differential : Differential quinticCurve.toCurve)
    (sheet : Fin 3) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quinticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quinticInfinityInverseCoordinates sheet).box.Contains secondPoint)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quinticInfinityInverseCoordinates sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  let jet := Charts.Infinity.Jet.ofCoordinates quinticCurve.toCurve sheet
    firstPoint secondPoint firstInside secondInside first second
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates secondPoint secondInside second
  (differential.infinityCoefficient_affine_trace jet preparation firstNonzero secondNonzero).compare
    leftStart rightStart target positive

/-- The other degree residue uses the same cached primitive-power slope in actual infinity coefficient requests. -/
private def quartic_infinity_differential_trace_request (differential : Differential quarticCurve.toCurve)
    (sheet : Fin 3) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quarticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quarticInfinityInverseCoordinates sheet).box.Contains secondPoint)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let coordinates := quarticInfinityInverseCoordinates sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  let jet := Charts.Infinity.Jet.ofCoordinates quarticCurve.toCurve sheet
    firstPoint secondPoint firstInside secondInside first second
  let preparation := Coordinates.ValuePreparation.ofCoordinate
    coordinates secondPoint secondInside second
  (differential.infinityCoefficient_affine_trace jet preparation firstNonzero secondNonzero).compare
    leftStart rightStart target positive

/-- The actual affine infinity map in the other degree residue has a nonvanishing paired derivative. -/
private theorem quartic_infinity_affine_regular (sheet : Fin 3) (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (quarticInfinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (quarticInfinityInverseCoordinates sheet).box.Contains secondPoint)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0) (index : Nat) :
    let coordinates := quarticInfinityInverseCoordinates sheet
    let first := coordinates.coordinate firstPoint firstInside
    let second := coordinates.coordinate secondPoint secondInside
    let jet := Charts.Infinity.Jet.ofCoordinates quarticCurve.toCurve sheet
      firstPoint secondPoint firstInside secondInside first second
    0 < Basic.Canonical.normSq ((jet.baseTrace firstNonzero secondNonzero).certificate index).slope +
      Basic.Canonical.normSq ((jet.valueTrace firstNonzero secondNonzero).certificate index).slope :=
  Charts.Infinity.Jet.paired_regular _ firstNonzero secondNonzero index

/-- Genus-zero infinity coordinates use the same complete actual affine-map request interface. -/
private theorem linear_infinity_affine_trace_contracts (sheet : Fin 3)
    (firstPoint secondPoint : Basic.Canonical)
    (firstInside : (linearCurve.toCurve.infinityInverseCoordinates sheet).box.Contains firstPoint)
    (secondInside : (linearCurve.toCurve.infinityInverseCoordinates sheet).box.Contains secondPoint)
    (firstNonzero : firstPoint ≠ 0) (secondNonzero : secondPoint ≠ 0)
    (current : Nat) (target : Fraction.Rational) (positive : 0 < target) (count : Nat) :
    let coordinates := linearCurve.toCurve.infinityInverseCoordinates sheet
    let first := coordinates.coordinate firstPoint firstInside
    let second := coordinates.coordinate secondPoint secondInside
    let jet := Charts.Infinity.Jet.ofCoordinates linearCurve.toCurve sheet
      firstPoint secondPoint firstInside secondInside first second
    Quadratic.Trace.RequestContract
        (jet.baseTrace firstNonzero secondNonzero) current target positive count ∧
      Quadratic.Trace.RequestContract
        (jet.valueTrace firstNonzero secondNonzero) current target positive count := by
  let coordinates := linearCurve.toCurve.infinityInverseCoordinates sheet
  let first := coordinates.coordinate firstPoint firstInside
  let second := coordinates.coordinate secondPoint secondInside
  let jet := Charts.Infinity.Jet.ofCoordinates linearCurve.toCurve sheet
    firstPoint secondPoint firstInside secondInside first second
  exact ⟨(jet.baseTrace firstNonzero secondNonzero).bitstream_and_quadratic_law current target positive count,
    (jet.valueTrace firstNonzero secondNonzero).bitstream_and_quadratic_law current target positive count⟩

/-- Original quintic sheet owners construct their actual curve equation over a retained varying parameter stream. -/
private def quintic_progressive_sheet_request (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (quinticSheetInverseCoordinates center nonzero sheet).box.Contains (input.sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let samples := quinticCurve.toCurve.sheetProgressiveCoordinates center nonzero sheet input inside
  (quinticCurve.toCurve.sheetProgressiveCoordinates_equation center nonzero sheet input inside samples).compare
    leftStart rightStart target positive

/-- Both degree residues support actual infinity unit equations over their retained varying parameter streams. -/
private def quartic_progressive_infinity_request (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (quarticInfinityInverseCoordinates sheet).box.Contains (input.sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let samples := quarticCurve.toCurve.infinityProgressiveCoordinates sheet input inside
  (quarticCurve.toCurve.infinityProgressiveCoordinates_equation sheet input inside samples).compare
    leftStart rightStart target positive

/-- The quintic infinity unit stream retains the same original leading-coefficient owner throughout its requests. -/
private theorem quintic_progressive_infinity_source (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (quinticInfinityInverseCoordinates sheet).box.Contains (input.sample index)) (stage : Nat) :
    let samples := quinticCurve.toCurve.infinityProgressiveCoordinates sheet input inside
    (quinticCurve.toCurve.infinityNeighborhoods sheet).2.1.initial.box.Contains
      ((Neighborhood.Coordinates.Progressive.geometric samples).sample stage) :=
  Neighborhood.Coordinates.Progressive.sample_inside_original _ stage

/-- Genus-zero infinity coordinates use the same actual variable-parameter power-equation constructor. -/
private def linear_progressive_infinity_request (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (linearCurve.toCurve.infinityInverseCoordinates sheet).box.Contains (input.sample index))
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :=
  let samples := linearCurve.toCurve.infinityProgressiveCoordinates sheet input inside
  (linearCurve.toCurve.infinityProgressiveCoordinates_equation sheet input inside samples).compare
    leftStart rightStart target positive

/-- The actual progressive sheet names preserve their distinct original quintic fibre labels. -/
private theorem quintic_progressive_sheets_distinct (center : Basic.Canonical)
    (nonzero : quinticCurve.polynomial.eval center ≠ 0) (first second : Fin 3) (different : first ≠ second)
    (input : Gaussian.Geometric.GeometricApproximation)
    (firstInside : ∀ index, (quinticSheetInverseCoordinates center nonzero first).box.Contains (input.sample index))
    (secondInside : ∀ index, (quinticSheetInverseCoordinates center nonzero second).box.Contains (input.sample index)) :
    let firstSamples := quinticCurve.toCurve.sheetProgressiveCoordinates center nonzero first input firstInside
    let secondSamples := quinticCurve.toCurve.sheetProgressiveCoordinates center nonzero second input secondInside
    NamedEquivalent (Neighborhood.Coordinates.Progressive.value firstSamples).name
      (Neighborhood.Coordinates.Progressive.value secondSamples).name → False :=
  quinticCurve.toCurve.sheetProgressiveCoordinates_distinct center nonzero first second different input
    firstInside secondInside _ _

/-- The quartic degree residue constructs both inverse caches from its computed common-domain certificate. -/
private def quartic_infinity_deck_coordinates (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Contains
      (input.sample index)) :
    Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quarticCurve) sheet input inside :=
  Charts.Infinity.Deck.Coordinates.ofInput _ _ _ _

/-- The quintic degree residue requests a comparison of its same retained original and rotated infinity caches. -/
private def quintic_infinity_deck_request (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase quinticCurve) sheet input inside)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    Charts.Infinity.Deck.Coordinates.Comparison coordinates leftStart rightStart target :=
  coordinates.compare leftStart rightStart target positive

/-- Genus zero constructs its original and rotated unit caches on the same internally computed positive domain. -/
private def linear_infinity_deck_coordinates (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample index)) :
    Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside :=
  Charts.Infinity.Deck.Coordinates.ofInput _ _ _ _

/-- A retained genus-zero pair answers finite comparisons without constructing a second pair of inverse caches. -/
private def linear_infinity_deck_request (sheet : Fin 3)
    (input : Gaussian.Geometric.GeometricApproximation)
    (inside : ∀ index, (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase linearCurve) sheet).Contains
      (input.sample index))
    (coordinates : Charts.Infinity.Deck.Coordinates (Charts.Infinity.Deck.phase linearCurve) sheet input inside)
    (leftStart rightStart : Nat) (target : Fraction.Rational) (positive : 0 < target) :
    Charts.Infinity.Deck.Coordinates.Comparison coordinates leftStart rightStart target :=
  coordinates.compare leftStart rightStart target positive

/-- The computed common domain is positive and contains the original origin in both degree residues and genus zero. -/
private theorem infinity_deck_domains (sheet : Fin 3) :
    (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quarticCurve) sheet).Proper ∧
      (Charts.Infinity.Deck.box (Charts.Infinity.Deck.phase quinticCurve) sheet).Contains 0 ∧
      0 < Charts.Infinity.Deck.radius (Charts.Infinity.Deck.phase linearCurve) sheet :=
  ⟨Charts.Infinity.Deck.box_proper _ _, Charts.Infinity.Deck.origin_inside _ _,
    Charts.Infinity.Deck.radius_positive _ _⟩

/-- The internally selected cubic phase has its original root, square and unit operationally distinct. -/
private theorem cubic_phase_distinct :
    (NamedEquivalent (Charts.Infinity.Deck.phase quarticCurve).value.name
      (CoherentNamed.Coherence.exact 1).name → False) ∧
      (NamedEquivalent (Purelib.Approximation.Gaussian.Name.Coherent.Power.namedPower
        (Charts.Infinity.Deck.phase quarticCurve).value 2).name
        (CoherentNamed.Coherence.exact 1).name → False) ∧
      (NamedEquivalent (Purelib.Approximation.Gaussian.Name.Coherent.Power.namedPower
        (Charts.Infinity.Deck.phase quarticCurve).value 2).name
        (Charts.Infinity.Deck.phase quarticCurve).value.name → False) :=
  ⟨(Charts.Infinity.Deck.phase quarticCurve).not_equivalent_one,
    (Charts.Infinity.Deck.phase quarticCurve).square_not_equivalent_one rfl,
    (Charts.Infinity.Deck.phase quarticCurve).square_not_equivalent_self rfl⟩

end TestPurelib.Curves.Superelliptic.Inputs
