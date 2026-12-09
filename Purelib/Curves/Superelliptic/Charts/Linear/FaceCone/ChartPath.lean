module

public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.ContactSlide
public import Purelib.Curves.Superelliptic.Charts.Linear.FaceCone.RadialRoute
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.List.Path
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Sewing.SewingRetraction

/-!
# Finite paths crossing the original linear atlas contacts

Each piece keeps its complete native two-clock program and actual face
queries. Consecutive pieces share an original contact and its paired
time. Choosing the same physical vertex on each contact gives an ordered
signed route in the exact retained atlas.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath

open Purelib.Data.List (Path)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- A junction remembers the original paired contact and its shared unit clock. -/
abbrev Contact := Sphere.SidePair × UnitParameter

/-- Both supplied clock programs obey the same nonnegative rational distance bound. -/
abbrev ClockBounds (clocks : UnitParameter → UnitParameter × UnitParameter) :=
  {slope : Rational // 0 ≤ slope ∧ ∀ first last : UnitParameter,
    Fraction.abs ((clocks first).1.val - (clocks last).1.val) ≤ slope * Fraction.abs (first.val - last.val) ∧
    Fraction.abs ((clocks first).2.val - (clocks last).2.val) ≤ slope * Fraction.abs (first.val - last.val)}

set_option genInjectivity false in
/-- A native face path between two of its original retained contact occurrences.

Each query belongs to the actual local clock pair for its parameter. A
rational distance bound controls the supplied local program. The ends
use the original contact clocks in that face, including reversed sides
and the collapsed apex.
-/
structure Piece (saved : LinearCharts curve degree) (first last : Contact) where
  /-- The actual original face containing the whole native path. -/ face : Fin 6
  /-- The sign of the first contact occurrence in this face. -/ entering : Bool
  /-- The sign of the last contact occurrence in this face. -/ leaving : Bool
  /-- Read the paired contact on the original face of the piece. -/
  entering_face : (Sphere.pairOccurrence first.1 entering).1 = face
  /-- Read the other paired contact on the same original face. -/
  leaving_face : (Sphere.pairOccurrence last.1 leaving).1 = face
  /-- The supplied two native bounded clock programs. -/ clocks : UnitParameter → UnitParameter × UnitParameter
  /-- The retained common distance bound of the actual supplied clocks. -/ clockBounds : ClockBounds clocks
  /-- The actual saved face readings for the supplied clocks. -/
  reading : (time : UnitParameter) → saved.FaceQuery face (clocks time).1 (clocks time).2
  /-- The first reading is the original contact in its retained local orientation. -/
  clocks_zero : clocks ⟨0, by decide, by decide⟩ = pairClocks first.1 entering first.2
  /-- The last reading is the original contact in its retained local orientation. -/
  clocks_one : clocks ⟨1, by decide, by decide⟩ = pairClocks last.1 leaving last.2

namespace Piece

variable {saved : LinearCharts curve degree} {first last : Contact}

/-- Prepare the original face readings on the supplied native clock programs. -/
def prepare (saved : LinearCharts curve degree) (first last : Contact) (face : Fin 6) (entering leaving : Bool)
    (enteringFace : (Sphere.pairOccurrence first.1 entering).1 = face)
    (leavingFace : (Sphere.pairOccurrence last.1 leaving).1 = face)
    (clocks : UnitParameter → UnitParameter × UnitParameter) (clockBounds : ClockBounds clocks)
    (starts : clocks ⟨0, by decide, by decide⟩ = pairClocks first.1 entering first.2)
    (finishes : clocks ⟨1, by decide, by decide⟩ = pairClocks last.1 leaving last.2) : Piece saved first last :=
  ⟨face, entering, leaving, enteringFace, leavingFace, clocks, clockBounds,
    fun time => saved.prepareFace face (clocks time).1 (clocks time).2, starts, finishes⟩

/-- Preparation preserves both supplied local signs of the actual two original contacts. -/
theorem prepare_signs (saved : LinearCharts curve degree) (first last : Contact) (entering leaving : Bool)
    (face : Fin 6) (enteringFace : (Sphere.pairOccurrence first.1 entering).1 = face)
    (leavingFace : (Sphere.pairOccurrence last.1 leaving).1 = face)
    (clocks : UnitParameter → UnitParameter × UnitParameter) (clockBounds : ClockBounds clocks)
    (starts : clocks ⟨0, by decide, by decide⟩ = pairClocks first.1 entering first.2)
    (finishes : clocks ⟨1, by decide, by decide⟩ = pairClocks last.1 leaving last.2) :
    let piece := prepare saved first last face entering leaving enteringFace leavingFace clocks clockBounds
      starts finishes
    (piece.entering, piece.leaving) = (entering, leaving) := (rfl)

/-- Preparation preserves the original face and the complete supplied native clock program. -/
theorem prepare_face_clocks (saved : LinearCharts curve degree) (first last : Contact) (face : Fin 6)
    (entering leaving : Bool) (enteringFace : (Sphere.pairOccurrence first.1 entering).1 = face)
    (leavingFace : (Sphere.pairOccurrence last.1 leaving).1 = face)
    (clocks : UnitParameter → UnitParameter × UnitParameter) (clockBounds : ClockBounds clocks)
    (starts : clocks ⟨0, by decide, by decide⟩ = pairClocks first.1 entering first.2)
    (finishes : clocks ⟨1, by decide, by decide⟩ = pairClocks last.1 leaving last.2) :
    let piece := prepare saved first last face entering leaving enteringFace leavingFace clocks clockBounds
      starts finishes
    piece.face = face ∧ piece.clocks = clocks :=
  ⟨rfl, rfl⟩

/-- Read the two actual signed radial paths between this piece's anchored contact vertices. -/
@[expose] def word (saved : LinearCharts curve degree) (piece : Piece saved first last) : List (OrientedEdge 5) :=
  RadialRoute.word saved piece.face (ContactSlide.anchorPosition first.1 piece.entering)
    (ContactSlide.anchorPosition last.1 piece.leaving)

/-- Both endpoint vertices are the shared actual anchors of the original contacts. -/
theorem word_endpoints (piece : Piece saved first last) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (word saved piece)
      (ContactSlide.anchor saved first.1) (ContactSlide.anchor saved last.1) := by
  let start := ContactSlide.anchorPosition first.1 piece.entering
  let finish := ContactSlide.anchorPosition last.1 piece.leaving
  have firstRead : (saved.chartCorner (piece.face, start)).vertex = ContactSlide.anchor saved first.1 :=
    (congrArg (fun face => (saved.chartCorner (face, start)).vertex) piece.entering_face).symm.trans
      (ContactSlide.anchor_vertex saved first.1 piece.entering)
  have lastRead : (saved.chartCorner (piece.face, finish)).vertex = ContactSlide.anchor saved last.1 :=
    (congrArg (fun face => (saved.chartCorner (face, finish)).vertex) piece.leaving_face).symm.trans
      (ContactSlide.anchor_vertex saved last.1 piece.leaving)
  exact ((RadialRoute.word_endpoints saved piece.face start finish).castStart firstRead).castFinish lastRead

/-- The same piece word uses only the original saved atlas edges. -/
theorem word_supported (piece : Piece saved first last) : CutPath.Supported Sphere.sourceEdges (word saved piece) :=
  RadialRoute.word_supported saved piece.face (ContactSlide.anchorPosition first.1 piece.entering)
    (ContactSlide.anchorPosition last.1 piece.leaving)

end Piece

/-- The existing dependent finite path spine over original native face pieces. -/
abbrev NativePath (saved : LinearCharts curve degree) := Path (Piece saved) (fun _ => True)

/-- The signed model word keeps every original piece in the retained path order. -/
@[expose] def word (saved : LinearCharts curve degree) {first : Contact} {contacts : List Contact}
    (path : NativePath saved first contacts) : List (OrientedEdge 5) :=
  (path.readSteps (Piece.word saved)).flatten

/-- The model word joins the actual anchors of the original path's endpoint contacts. -/
theorem word_endpoints (saved : LinearCharts curve degree) {first : Contact} {contacts : List Contact}
    (path : NativePath saved first contacts) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (word saved path)
      (ContactSlide.anchor saved first.1) (ContactSlide.anchor saved path.terminal.1) := by
  induction path with
  | nil => exact .nil _
  | cons piece _ retained => exact piece.word_endpoints.append retained

/-- The entire model word retains the same atlas edge support. -/
theorem word_supported (saved : LinearCharts curve degree) {first : Contact} {contacts : List Contact}
    (path : NativePath saved first contacts) : CutPath.Supported Sphere.sourceEdges (word saved path) := by
  induction path with
  | nil => exact fun _ impossible => (List.not_mem_nil impossible).elim
  | cons piece _ retained => exact CutPath.supported_append piece.word_supported retained

/-- Fill the original signed model word of a native path returning to its initial contact. -/
def fillClosed (saved : LinearCharts curve degree) {first : Contact} {contacts : List Contact}
    (path : NativePath saved first contacts) (closed : path.terminal = first) :
    WordRoute saved.face [] (word saved path) :=
  saved.fill (word saved path) (word_supported saved path)
    ((word_endpoints saved path).castFinish (congrArg (fun endpoint : Contact => ContactSlide.anchor saved endpoint.1)
      closed))

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ChartPath
