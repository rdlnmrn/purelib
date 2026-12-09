module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexLink.NativeRoute
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexPath
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Sewing.SewingRetraction

/-!
# The original closed reciprocal ray path, based at the apex

The supplied ray is traversed out and back at its exact original
reciprocal points. Both ends are stationary at the original apex contact,
with the same retained radial owner and native clock program throughout.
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
open ReciprocalSector (ClockProgram arriveAtApex departFromApex rayClockPath rayClockPath_endpoint)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The cyclic original ray starts at the apex, passes the supplied endpoint and returns to the apex. -/
def rayLoopSource (endpoint : Canonical) : UnitParameter → Canonical :=
  ClockProgram.concatenateSource
    (ClockProgram.concatenateSource (fun _ => 0) (point endpoint endpoint true))
    (ClockProgram.concatenateSource (point endpoint endpoint false) (fun _ => 0))

/-- A native loop retains the same whole original reciprocal ray and both exact signed contact clocks. -/
abbrev RayLoop (saved : LinearCharts curve degree) (side : Fin 4) (endpoint : Canonical) :=
  let base := ApexLink.radialContact side
  {path : ChartPath.NativePath saved base [base] //
    ∀ time : UnitParameter, ((path.step 0).reading time).ordinate = (⟨1, rayLoopSource endpoint time⟩ : GaussianLine)}

/-- Prepare a native face piece directly on a supplied exact original fan source program. -/
def prepareFanPiece (saved : LinearCharts curve degree) (side : Fin 4) {source : UnitParameter → Canonical}
    (program : ClockProgram saved side source) (first last : ChartPath.Contact) (entering leaving : Bool)
    (enteringFace : (Sphere.pairOccurrence first.1 entering).1 = Sphere.infinityIndex side)
    (leavingFace : (Sphere.pairOccurrence last.1 leaving).1 = Sphere.infinityIndex side)
    (starts : program.1 ⟨0, by decide, by decide⟩ = pairClocks first.1 entering first.2)
    (finishes : program.1 ⟨1, by decide, by decide⟩ = pairClocks last.1 leaving last.2) :
    {piece : ChartPath.Piece saved first last //
      piece.entering = entering ∧ piece.leaving = leaving ∧
        ∀ time : UnitParameter, (piece.reading time).ordinate = (⟨1, source time⟩ : GaussianLine)} := by
  let face := Sphere.infinityIndex side
  let piece := ChartPath.Piece.prepare saved first last face entering leaving enteringFace leavingFace
    program.1 program.2.val starts finishes
  have retained := ChartPath.Piece.prepare_face_clocks saved first last face entering leaving enteringFace leavingFace
    program.1 program.2.val starts finishes
  have signs := ChartPath.Piece.prepare_signs saved first last entering leaving face enteringFace leavingFace
    program.1 program.2.val starts finishes
  exact ⟨piece, congrArg Prod.fst signs, congrArg Prod.snd signs, fun time =>
    (piece.reading time).ordinate_eq.trans
      ((congrArg₂ saved.faceOrdinate retained.1 (congrFun retained.2 time)).trans
        ((saved.faceOrdinate_fan side (program.1 time)).trans
          (congrArg (fun point => (⟨1, point⟩ : GaussianLine)) (program.2.property time))))⟩

/-- Realize both original directions of a retained reciprocal ray as a closed native path.

The apex is the base. The outward and inward restrictions preserve the
full-radius clock supplied by the same original location. Both stationary
ends use the actual zero radial contact of that selected fan face.
-/
def rayLoop (saved : LinearCharts curve degree) {endpoint : Canonical} (location : saved.FanLocation endpoint) :
    RayLoop saved location.1 endpoint := by
  let side := location.1
  let base := ApexLink.radialContact side
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let outward : ClockProgram saved side (point endpoint endpoint true) := rayClockPath saved location false
  let inward : ClockProgram saved side (point endpoint endpoint false) := rayClockPath saved location true
  let departing := departFromApex saved side outward (outgoing_apex endpoint endpoint) zero
  let approaching := arriveAtApex saved side inward (incoming_apex endpoint endpoint) zero
  have fullRadius : departing.val.1 ⟨1, by decide, by decide⟩ = approaching.val.1 zero :=
    departing.property.2.trans ((rayClockPath_endpoint saved location false).trans
      ((rayClockPath_endpoint saved location true).symm.trans approaching.property.1.symm))
  let whole := departing.val.concatenate approaching.val fullRadius
  have starts : whole.1 zero = pairClocks base.1 false base.2 :=
    (departing.val.concatenate_zero approaching.val fullRadius).trans departing.property.1
  have finishes : whole.1 ⟨1, by decide, by decide⟩ = pairClocks base.1 false base.2 :=
    (departing.val.concatenate_one approaching.val fullRadius).trans approaching.property.2
  let piece := prepareFanPiece saved side whole base base false false rfl rfl starts finishes
  exact ⟨Path.cons piece.val (.nil base True.intro), piece.property.2.2⟩

/-- Select and retain the original chart for a raw closed reciprocal ray in its admitted square. -/
def prepareRayLoop (saved : LinearCharts curve degree) (endpoint : Canonical) :
    let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le
    PSum ((side : Fin 4) × RayLoop saved side endpoint) (¬ domain.Contains endpoint) := by
  let domain := Box.symmetric (reciprocalDomainRadius saved.radius)
    (reciprocalDomainRadius_positive saved.radius_positive).le
  by_cases covered : domain.Contains endpoint
  · let location := saved.locateSmallReciprocalPoint endpoint covered
    exact .inl ⟨location.1, rayLoop saved location⟩
  · exact .inr covered

/-- Fill the cycle word of the same original reciprocal ray realization. -/
def fillRayLoop (saved : LinearCharts curve degree) {side : Fin 4} {endpoint : Canonical}
    (loop : RayLoop saved side endpoint) : WordRoute saved.face [] (ChartPath.word saved loop.val) :=
  ChartPath.fillClosed saved loop.val
    ((Path.terminal_eq_getLastD loop.val).trans rfl)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexPath
