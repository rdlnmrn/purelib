module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Ray
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Superelliptic.Charts.Linear
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic

/-!
# Locate an actual two-piece reciprocal path through the original apex

The geometric input is an incoming rational affine segment to reciprocal
zero followed by an outgoing segment. Membership of the two supplied
endpoints in the admitted square is decided. Each successful endpoint
selection locates its entire original segment in the same fan face.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexPath

open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical}

/-- The complete original reciprocal input on either affine segment of the path. -/
@[expose] def point (first last : Canonical) (outgoing : Bool) (time : UnitParameter) : Canonical :=
  if outgoing then Affine.line 0 (last - 0) time.val else Affine.line first (0 - first) time.val

/-- The original incoming segment ends at the true reciprocal zero. -/
theorem incoming_apex (first last : Canonical) :
    point first last false ⟨1, by decide, by decide⟩ = 0 := Affine.line_one first 0

/-- The original outgoing segment starts at the true reciprocal zero. -/
theorem outgoing_apex (first last : Canonical) :
    point first last true ⟨0, by decide, by decide⟩ = 0 := Affine.line_zero 0 (last - 0)

/-- Retain the two original endpoint locations before serving any local path query. -/
abbrev Prepared (saved : LinearCharts curve degree) (first last : Canonical) :=
  saved.FanLocation first × saved.FanLocation last

/-- Prepare both original fan pieces from the supplied true reciprocal endpoints.

The same closed-domain membership checks run on the supplied points. If
one falls outside the admitted square, the result proves that violated
containment. Otherwise each actual retained endpoint is located once.
-/
def prepare (saved : LinearCharts curve degree) (first last : Canonical) :
    let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le
    PSum (Prepared saved first last) (¬ domain.Contains first ∨ ¬ domain.Contains last) := by
  let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
    (reciprocalDomainRadius_positive saved.radius_positive).le
  by_cases firstInside : domain.Contains first
  · by_cases lastInside : domain.Contains last
    · exact .inl ⟨saved.locateSmallReciprocalPoint first firstInside, saved.locateSmallReciprocalPoint last lastInside⟩
    · exact .inr (.inr lastInside)
  · exact .inr (.inl firstInside)

namespace Prepared

/-- Transport only the displayed point of the same retained fan location. -/
def transport {source target : Canonical} (same : source = target) (location : saved.FanLocation source) :
    saved.FanLocation target := Eq.mp (congrArg saved.FanLocation same) location

/-- Transporting a scalar point keeps the selected original side. -/
theorem transport_side {source target : Canonical} (same : source = target)
    (location : saved.FanLocation source) : (transport same location).1 = location.1 := by
  cases same
  rfl

/-- Transporting the displayed scalar point preserves both original native clocks. -/
theorem transport_clocks {source target : Canonical} (same : source = target)
    (location : saved.FanLocation source) : (transport same location).2.val = location.2.val := by
  cases same
  rfl

/-- Locate every original supplied path point in its same selected original fan face.

The incoming segment reverses its local ray time exactly. The outgoing
segment retains the supplied clock. The endpoint selectors run only in
the preparation, and queries consume those exact retained outputs.
-/
def locate (prepared : Prepared saved first last) (outgoing : Bool) (time : UnitParameter) :
    saved.FanLocation (point first last outgoing time) :=
  match outgoing with
  | false => transport (Affine.line_reverse 0 first time.val).symm (prepared.1.radial (reverseTime time))
  | true => prepared.2.radial time

/-- Each complete segment uses the same original fan face selected for its endpoint. -/
theorem locate_side (prepared : Prepared saved first last) (outgoing : Bool) (time : UnitParameter) :
    (prepared.locate outgoing time).1 = if outgoing then prepared.2.1 else prepared.1.1 := by
  cases outgoing
  · exact (transport_side (Affine.line_reverse 0 first time.val).symm
      (prepared.1.radial (reverseTime time))).trans (prepared.1.radial_side _)
  · exact prepared.2.radial_side _

/-- Each original path time gives a verified actual reciprocal face query. -/
def reading (prepared : Prepared saved first last) (outgoing : Bool) (time : UnitParameter) :
    let selected := prepared.locate outgoing time
    saved.FanQuery selected.1 selected.2.val.1 selected.2.val.2 :=
  (prepared.locate outgoing time).prepare

/-- The actual query reconstructs the supplied original input along both complete segments. -/
theorem reading_point (prepared : Prepared saved first last) (outgoing : Bool) (time : UnitParameter) :
    (prepared.reading outgoing time).point = point first last outgoing time :=
  (prepared.locate outgoing time).prepare_point

/-- Prepare and compare the two actual reciprocal readings at the true apex.

The incoming query and outgoing query retain their own originally
selected fan sides and inner clocks. Both original inverse channels agree
through the same saved component origin at zero.
-/
def prepareJoin (prepared : Prepared saved first last) :
    let left := prepared.locate false ⟨1, by decide, by decide⟩
    let right := prepared.locate true ⟨0, by decide, by decide⟩
    (incoming : saved.FanQuery left.1 left.2.val.1 left.2.val.2) ×
    (outgoing : saved.FanQuery right.1 right.2.val.1 right.2.val.2) ×
      (NamedEquivalent incoming.inverse.source.unit.toApproximation.toNamed
        outgoing.inverse.source.unit.toApproximation.toNamed ×
       NamedEquivalent (CoherentNamed.ofApproximation incoming.inverse.unit.toApproximation).name
        (CoherentNamed.ofApproximation outgoing.inverse.unit.toApproximation).name) :=
  let incoming := prepared.reading false ⟨1, by decide, by decide⟩
  let outgoing := prepared.reading true ⟨0, by decide, by decide⟩
  have leftZero := (prepared.reading_point false ⟨1, by decide, by decide⟩).trans (incoming_apex first last)
  have rightZero := (prepared.reading_point true ⟨0, by decide, by decide⟩).trans (outgoing_apex first last)
  let leftSource := incoming.inverse.source_origin_equivalent degree
    (fun stage => (incoming.input_sample stage).trans leftZero)
  let rightSource := outgoing.inverse.source_origin_equivalent degree
    (fun stage => (outgoing.input_sample stage).trans rightZero)
  let leftReturn := incoming.origin_equivalent leftZero
  let rightReturn := outgoing.origin_equivalent rightZero
  ⟨incoming, outgoing, leftSource.trans rightSource.symm, leftReturn.trans rightReturn.symm⟩

end Prepared

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexPath
