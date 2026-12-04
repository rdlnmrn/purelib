module

public import Purelib.RootIsolation.Newton.Band.Prepare
public import Purelib.RootIsolation.Newton.Band.Build
public import Purelib.RootIsolation.Newton.Extraction.Source
public import Purelib.RootIsolation.State.WindingOne.Basic
public import Purelib.RootIsolation.State.WindingOne.Raw
import Purelib.Geometry.Rational.Box.Refinement
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# The same Newton band in another ambient box

The original selected band has eliminant-safe sides. Their line clearances
can be computed for another ambient without changing the retained band or
assuming that its old ambient clearances extend there.
-/

public section

namespace Purelib.RootIsolation.Newton.Band.Reambient

open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Squarefree.Basic (SquarefreeCertificate)
open Elimination.Axis.Certificate.AxisSafeCuts (AxisEliminationCertificate)
open Clearance.Box.Line.Elimination.Band

/-- Build a state on a second ambient from the original selected band.

The same retained geometry supplies the band and its winding-four and
boundary certificates. Its selected eliminant-safe sides independently
produce full-line clearances in the requested ambient, provided that the
same band fits there.
-/
@[expose] def state
    {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degree : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    (elimination : AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) {epsilon : Rat.Fraction.Rational}
    (geometry : Extraction.Geometry squarefree current epsilon)
    (original : Basic.Output squarefree current epsilon)
    (same : original = Prepare.fromGeometry degree squarefree elimination current geometry)
    (target : Box) (fits : original.box.Refines target) :
    State.WindingOne.Basic.WindingOneState p target := by
  refine
    { box := original.box
      refinesAmbient := fits
      proper := original.proper
      clearance := original.clearance
      rawWindingFour := original.rawWindingFour
      ambientLeftClearance := ?_
      ambientRightClearance := ?_
      ambientBottomClearance := ?_
      ambientTopClearance := ?_ }
  · rw [same]
    exact selectedBandLeftClearance elimination target geometry.newton.point geometry.radiusPositive
  · rw [same]
    exact selectedBandRightClearance elimination target geometry.newton.point geometry.radiusPositive
  · rw [same]
    exact selectedBandBottomClearance elimination target geometry.newton.point geometry.radiusPositive
  · rw [same]
    exact selectedBandTopClearance elimination target geometry.newton.point geometry.radiusPositive

set_option genInjectivity false in
/-- The result of checking the same original band against a second ambient.

Successful output retains the actual reambient state and its exact box
readback. Failure retains a proof that the original band does not fit.
-/
inductive Attempt {p : CoefficientPolynomial} {ambient : Box} {squarefree : SquarefreeCertificate p}
    {current : State.Raw.RawWindingState p ambient} {epsilon : Rat.Fraction.Rational}
    (original : Basic.Output squarefree current epsilon) (target : Box) where
  /-- The same original band is a winding-one state in the new ambient. -/
  | fitted (value : State.WindingOne.Basic.WindingOneState p target) (sameBox : value.box = original.box)
  /-- The original band fails at least one of the new ambient's endpoint bounds. -/
  | notFitted (notFits : ¬ original.box.Refines target)

constructive_injectivity Attempt

/-- Check whether an already retained original band fits a second ambient.

The actual band and its exact geometry are reused. The successful branch
constructs fresh line clearances for the second ambient, and the unsuccessful
branch records the failed finite box test without claiming root exclusion.
-/
@[expose] def attempt
    {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degree : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    (elimination : AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) {epsilon : Rat.Fraction.Rational}
    (geometry : Extraction.Geometry squarefree current epsilon)
    (original : Basic.Output squarefree current epsilon)
    (same : original = Prepare.fromGeometry degree squarefree elimination current geometry)
    (target : Box) : Attempt original target := by
  letI := Box.refinesDecidable original.box target
  if fits : original.box.Refines target then
    exact .fitted (state degree squarefree elimination current geometry original same target fits) rfl
  else
    exact .notFitted fits

/-- A successful same-band transport retains the exact original box. -/
theorem state_box
    {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degree : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    (elimination : AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) {epsilon : Rat.Fraction.Rational}
    (geometry : Extraction.Geometry squarefree current epsilon)
    (original : Basic.Output squarefree current epsilon)
    (same : original = Prepare.fromGeometry degree squarefree elimination current geometry)
    (target : Box) (fits : original.box.Refines target) :
    (state degree squarefree elimination current geometry original same target fits).box = original.box := rfl

set_option genInjectivity false in
/-- The original extraction geometry, band and checked second-ambient outcome.

All retained data use the same original state and positive request. The
geometry is the one computed from the original source-selection procedure,
and the attempt consumes that exact band and geometry.
-/
structure Preparation {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degree : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    (elimination : AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) (epsilon : Rat.Fraction.Rational)
    (positive : 0 < epsilon) (target : Box) where
  /-- The original source and its Newton geometry. -/
  geometry : Extraction.Geometry squarefree current epsilon
  /-- The geometry comes from this exact original source request. -/
  geometry_eq : geometry = Extraction.Geometry.fromSource degree squarefree current positive
    (Extraction.Source.selectSource squarefree elimination current positive)
  /-- The retained original band on the original ambient. -/
  original : Basic.Output squarefree current epsilon
  /-- The original band comes from the same retained geometry. -/
  original_eq : original = Prepare.fromGeometry degree squarefree elimination current geometry
  /-- The actual finite fit check and any resulting second-ambient state. -/
  outcome : Attempt original target

constructive_injectivity Preparation

/-- Extract one original band and check its fit in a requested ambient.

The source, geometry and original band are each computed once. A fit builds
the second-ambient state from that same band; a failed fit retains the band
and its failed endpoint comparison for future refinement.
-/
@[expose] def prepare {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degree : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    (elimination : AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) {epsilon : Rat.Fraction.Rational}
    (positive : 0 < epsilon) (target : Box) :
    Preparation degree squarefree elimination current epsilon positive target :=
  let source := Extraction.Source.selectSource squarefree elimination current positive
  let geometry := Extraction.Geometry.fromSource degree squarefree current positive source
  let original := Prepare.fromGeometry degree squarefree elimination current geometry
  { geometry := geometry
    geometry_eq := rfl
    original := original
    original_eq := rfl
    outcome := attempt degree squarefree elimination current geometry original rfl target }

/-- Preparation retains the original Newton extraction on the same input and request. -/
theorem prepare_original_eq {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    (degree : 2 ≤ p.natDegree) (squarefree : SquarefreeCertificate p)
    (elimination : AxisEliminationCertificate p degreeBound)
    (current : State.Raw.RawWindingState p ambient) {epsilon : Rat.Fraction.Rational}
    (positive : 0 < epsilon) (target : Box) :
    (prepare degree squarefree elimination current positive target).original =
      Build.extract degree squarefree elimination current positive := rfl

/-- A target containing the original current box also contains the prepared band.

This uses the extraction's strict nesting and works for any second ambient;
no containment relation between the two ambient boxes is required.
-/
theorem Preparation.fits_of_current_refines {p : CoefficientPolynomial} {ambient : Box} {degreeBound : Nat}
    {degree : 2 ≤ p.natDegree} {squarefree : SquarefreeCertificate p}
    {elimination : AxisEliminationCertificate p degreeBound}
    {current : State.Raw.RawWindingState p ambient} {epsilon : Rat.Fraction.Rational}
    {positive : 0 < epsilon} {target : Box}
    (prepared : Preparation degree squarefree elimination current epsilon positive target)
    (fits : current.box.Refines target) : prepared.original.box.Refines target :=
  (Box.Refinement.StrictInterior.refines prepared.original.strictCurrent).trans fits

end Purelib.RootIsolation.Newton.Band.Reambient
