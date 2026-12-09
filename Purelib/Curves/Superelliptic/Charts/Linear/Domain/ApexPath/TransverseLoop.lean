module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath.Loop
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.Contact
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Triangulation.Link.Path

/-!
# A full original two-ray loop with distinct original fan sides

Two actual locations of the same nonzero reciprocal point supply a
transverse signed contact. The incoming ray, the existing apex link and
the outgoing ray form one native cycle. Both whole ray programs, original
step order and all local clock signs are retained.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexPath

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List (Path)
open Purelib.Geometry.Projective.Line (GaussianLine)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)
open Purelib.Topology.Surface.Triangulation (Incidence)
open ReciprocalSector (ClockProgram arriveAtApex departFromApex rayClockPath rayClockPath_endpoint)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {endpoint : Canonical}

/-- The two signed occurrences and actual reading at one time of a retained piece. -/
def signedReading (time : UnitParameter) {first last : ChartPath.Contact} (piece : ChartPath.Piece saved first last) :
    Bool × Bool × GaussianLine :=
  (piece.entering, piece.leaving, (piece.reading time).ordinate)

/-- Read back the actual signed endpoint and ordinate fields. -/
theorem signedReading_eq (time : UnitParameter) {first last : ChartPath.Contact}
    (piece : ChartPath.Piece saved first last) :
    signedReading time piece = (piece.entering, piece.leaving, (piece.reading time).ordinate) :=
  (rfl)

/-- A stationary tail reads its full ordered constant apex word. -/
private theorem stationary_readings {first : ChartPath.Contact} {contacts : List ChartPath.Contact}
    (path : ChartPath.NativePath saved first contacts)
    (stationary : ∀ proof ∈ path.readSteps ApexLink.Stationary, proof)
    (time : UnitParameter) :
    path.readSteps (signedReading time) = List.replicate contacts.length (true, false, (⟨1, 0⟩ : GaussianLine)) := by
  induction path with
  | nil => rfl
  | cons piece tail retained =>
    have original : ApexLink.Stationary piece := stationary _ (.head _)
    have rest : ∀ proof ∈ tail.readSteps ApexLink.Stationary, proof :=
      fun proof h => stationary proof (.tail _ h)
    have read : signedReading time piece = (true, false, (⟨1, 0⟩ : GaussianLine)) :=
      Prod.ext original.1 (Prod.ext original.2.1 (original.2.2 time))
    exact congrArg₂ List.cons read (retained rest)

/-- Changing only the native start index keeps the same actual ordered reading word. -/
private theorem readSteps_cast {first other : ChartPath.Contact} {contacts : List ChartPath.Contact}
    (same : first = other) (path : ChartPath.NativePath saved first contacts) (time : UnitParameter) :
    ((congrArg (fun start => ChartPath.NativePath saved start contacts) same).mp path).readSteps
      (signedReading time) = path.readSteps (signedReading time) := by
  cases same
  rfl

set_option genInjectivity false in
/-- The full loop keeps the original cut-side contact, apex link and actual ordered signed chart paths. -/
structure TransverseLoop (saved : LinearCharts curve degree)
    (incoming outgoing : saved.FanLocation endpoint) where
  /-- The shared signed cut-side contact between the incoming and outgoing fan locations. -/
  shared : FanLocation.SignedContact incoming outgoing
  /-- The original apex link incidence route between the incoming and outgoing corners. -/
  route : Incidence.Path saved.prepareTopology.2.property.incidence (ApexLink.corner saved incoming.1)
    (ApexLink.corner saved outgoing.1)
  /-- The realized stationary apex span for the retained incidence route. -/
  apex : ApexLink.Span saved incoming.1 outgoing.1 route
  /-- The closed native chart path running from the shared contact through the apex and back. -/
  path : ChartPath.NativePath saved shared.1 (ApexLink.radialContact incoming.1 :: (apex.contacts ++ [shared.1]))
  /-- The native chart path closes at the retained shared contact. -/
  terminal_eq : path.terminal = shared.1
  /-- The ordered signed readings along the loop match the incoming ray, stationary apex span and outgoing ray. -/
  readSteps_eq : ∀ time : UnitParameter,
    path.readSteps (signedReading time) =
      (shared.2.val, false, ⟨1, ClockProgram.concatenateSource (point endpoint endpoint false)
        (fun _ => 0) time⟩) ::
      (List.replicate apex.contacts.length (true, false, (⟨1, 0⟩ : GaussianLine)) ++
        [(apex.reversed, !shared.2.val, ⟨1, ClockProgram.concatenateSource (fun _ => 0)
          (point endpoint endpoint true) time⟩)])

/-- Realize the full original input loop through its two supplied fan sectors and actual apex incidence.

The nonzero shared endpoint determines the same original signed radial
contact in both ray programs. The existing apex link determines the
stationary joining pieces and the actual departure orientation. The
returned native path closes at that same nonzero contact.
-/
def transverseLoop (saved : LinearCharts curve degree) (incoming outgoing : saved.FanLocation endpoint)
    (nonzero : endpoint ≠ 0) (distinct : incoming.1 ≠ outgoing.1) :
    TransverseLoop saved incoming outgoing := by
  let shared := FanLocation.contact saved incoming outgoing nonzero distinct
  let routed := ApexLink.nativeBetween saved incoming.1 outgoing.1
  let apex := routed.2
  let stationary := apex.native
  let arrivingContact := ApexLink.radialContact incoming.1
  let departingContact := ApexLink.radialContact apex.ending
  let rootSign := shared.2.val
  let apexSign := apex.reversed
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  let inward : ClockProgram saved incoming.1 (point endpoint endpoint false) := rayClockPath saved incoming true
  let outward : ClockProgram saved outgoing.1 (point endpoint endpoint true) := rayClockPath saved outgoing false
  let arriving := arriveAtApex saved incoming.1 inward (incoming_apex endpoint endpoint) zero
  let inner := if apexSign then one else zero
  let departing := departFromApex saved outgoing.1 outward (outgoing_apex endpoint endpoint) inner
  have oldStarts : arriving.val.1 zero = pairClocks shared.1.1 rootSign shared.1.2 :=
    arriving.property.1.trans ((rayClockPath_endpoint saved incoming true).trans shared.2.property.2.2.1.symm)
  have oldFinishes : arriving.val.1 one = pairClocks arrivingContact.1 false arrivingContact.2 :=
    arriving.property.2
  have apexClocks (sign : Bool) :
      pairClocks departingContact.1 sign departingContact.2 = (zero, if sign then one else zero) := by
    cases sign <;> rfl
  have newStarts : departing.val.1 zero = pairClocks departingContact.1 apexSign departingContact.2 :=
    departing.property.1.trans (apexClocks apexSign).symm
  have newFinishes : departing.val.1 one = pairClocks shared.1.1 (!rootSign) shared.1.2 :=
    departing.property.2.trans ((rayClockPath_endpoint saved outgoing false).trans shared.2.property.2.2.2.symm)
  let firstPiece := prepareFanPiece saved incoming.1 arriving.val shared.1 arrivingContact rootSign false
    shared.2.property.1 rfl oldStarts oldFinishes
  let lastPiece := prepareFanPiece saved outgoing.1 departing.val departingContact shared.1 apexSign (!rootSign)
    apex.last_face shared.2.property.2.1 newStarts newFinishes
  let lastPath : ChartPath.NativePath saved departingContact [shared.1] := .cons lastPiece.val (.nil _ True.intro)
  have atDeparture : departingContact = stationary.terminal := apex.terminal_eq.symm
  let suffix := (congrArg (fun start => ChartPath.NativePath saved start [shared.1]) atDeparture).mp lastPath
  let joined := stationary.append suffix
  let native := Path.cons firstPiece.val joined
  have closed : native.terminal = shared.1 :=
    (Path.append_terminal stationary suffix).trans ((Path.terminal_eq_getLastD suffix).trans rfl)
  refine
    { shared := shared
      route := routed.1
      apex := apex
      path := native
      terminal_eq := closed
      readSteps_eq := fun time => ?_ }
  have oldRead : signedReading time firstPiece.val =
      (rootSign, false, ⟨1, ClockProgram.concatenateSource (point endpoint endpoint false) (fun _ => 0) time⟩) :=
    Prod.ext firstPiece.property.1 (Prod.ext firstPiece.property.2.1 (firstPiece.property.2.2 time))
  have newRead : signedReading time lastPiece.val =
      (apexSign, !rootSign, ⟨1, ClockProgram.concatenateSource (fun _ => 0) (point endpoint endpoint true) time⟩) :=
    Prod.ext lastPiece.property.1 (Prod.ext lastPiece.property.2.1 (lastPiece.property.2.2 time))
  have middleRead := stationary_readings stationary apex.stationary time
  have suffixRead := (readSteps_cast atDeparture lastPath time).trans (congrArg (fun entry => [entry]) newRead)
  exact congrArg₂ List.cons oldRead
    ((Path.append_readSteps (signedReading time) stationary suffix).trans
      (congrArg₂ List.append middleRead suffixRead))

/-- Check a requested two-sided realization of the raw reciprocal ray in the original domain.

Both actual sector locations retain their paid native clocks. The
negative result identifies the first failed check for the requested
transverse realization of that same raw point.
-/
def prepareTransverseLoop (saved : LinearCharts curve degree) (endpoint : Canonical) (first last : Fin 4) :
    let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le
    PSum
      ((incoming : {location : saved.FanLocation endpoint // location.1 = first}) ×
        (outgoing : {location : saved.FanLocation endpoint // location.1 = last}) ×
          TransverseLoop saved incoming.val outgoing.val)
      (¬ domain.Contains endpoint ∨ endpoint = 0 ∨ first = last ∨
        ¬ ReciprocalSector first endpoint ∨ ¬ ReciprocalSector last endpoint) := by
  let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
    (reciprocalDomainRadius_positive saved.radius_positive).le
  let decideSector (side : Fin 4) : Decidable (ReciprocalSector side endpoint) := by
    unfold ReciprocalSector Box.Square.Bounds
    infer_instance
  letI := decideSector first
  letI := decideSector last
  by_cases inside : domain.Contains endpoint
  · by_cases zero : endpoint = 0
    · exact .inr (.inr (.inl zero))
    · by_cases same : first = last
      · exact .inr (.inr (.inr (.inl same)))
      · by_cases firstSector : ReciprocalSector first endpoint
        · by_cases lastSector : ReciprocalSector last endpoint
          · let incoming := saved.locateSmallReciprocalPointOnSide first endpoint inside firstSector
            let outgoing := saved.locateSmallReciprocalPointOnSide last endpoint inside lastSector
            have distinct : incoming.val.1 ≠ outgoing.val.1 := fun equal =>
              same (incoming.property.symm.trans (equal.trans outgoing.property))
            exact .inl ⟨incoming, outgoing, transverseLoop saved incoming.val outgoing.val zero distinct⟩
          · exact .inr (.inr (.inr (.inr (.inr lastSector))))
        · exact .inr (.inr (.inr (.inr (.inl firstSector))))
  · exact .inr (.inl inside)

/-- Fill the actual original full transverse reciprocal cycle. -/
def fillTransverseLoop (saved : LinearCharts curve degree) {incoming outgoing : saved.FanLocation endpoint}
    (loop : TransverseLoop saved incoming outgoing) :
    WordRoute saved.face [] (ChartPath.word saved loop.path) :=
  ChartPath.fillClosed saved loop.path loop.terminal_eq

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexPath
