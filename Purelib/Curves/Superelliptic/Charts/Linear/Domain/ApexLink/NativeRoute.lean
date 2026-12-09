module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.ApexLink
public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.Side.ApexRestaging
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.Membership
import Purelib.Data.List.Path
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Surface.Triangulation.Link
import Purelib.Topology.Surface.Triangulation.Link.Path

/-!
# Stationary native chart path through the original apex incidence

The original link supplies the crossing order. Each intermediate corner
uses one stationary native face piece between its incoming and outgoing
radial contacts, with the original opposite clock signs.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexLink

open Purelib.Data.Fin.Cyclic.Successor (cyclicSuccessor)
open Purelib.Data.List (Path)
open Purelib.Data.List.Membership (mem_cons)
open Purelib.Geometry.Projective.Line (GaussianLine)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Triangulation (Corner Incidence)
open ReciprocalSector (slideApex slideApex_one slideApex_zero)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The original zero radial clock of this positively directed fan side. -/
@[expose] def radialContact (side : Fin 4) : ChartPath.Contact :=
  ⟨.inr (.inl side), ⟨0, by decide, by decide⟩⟩

local notation "fanNext" => cyclicSuccessor (by decide : 0 < 4)

/-- The original saved chart index of a corner in the chart triangulation. -/
def chartFace (saved : LinearCharts curve degree) (source : Corner saved.indexed.triangulation) : Fin 6 :=
  Fin.cast Sphere.triangles_length source.face

/-- The original apex corner keeps its exact original chart face. -/
theorem chartFace_corner (saved : LinearCharts curve degree) (side : Fin 4) :
    chartFace saved (corner saved side) = Sphere.infinityIndex side :=
  Fin.ext rfl

/-- The first apex corner distinguishes all four original fan sides. -/
theorem corner_injective (saved : LinearCharts curve degree) : Function.Injective (corner saved) := by
  intro first last same
  have faces := (chartFace_corner saved first).symm.trans
    ((congrArg (chartFace saved) same).trans (chartFace_corner saved last))
  have decoded := congrArg Sphere.decode faces
  rewrite [Sphere.decode_infinityIndex, Sphere.decode_infinityIndex] at decoded
  exact Sum.inr.inj decoded

/-- A stored crossing from an apex side agrees with its actual original radial mate. -/
private theorem crossing_next (saved : LinearCharts curve degree)
    {source target : Corner saved.indexed.triangulation} (side : Fin 4)
    (stored : Incidence.Crossing saved.prepareTopology.2.property.incidence source target)
    (atSide : source = corner saved side) : target = corner saved (fanNext side) := by
  let checked := saved.prepareTopology.2.property.incidence
  have matched := checked.mate_of_internal source stored.cell stored.reversed stored.slot_eq
  have step : checked.successor source = some target :=
    (congrArg (Option.map Corner.next) matched).trans (congrArg some stored.target_eq)
  have original := (congrArg checked.successor atSide).trans (successor_corner saved side)
  exact Option.some.inj (step.symm.trans original)

/-- A stationary native piece has the original incoming and outgoing radial signs and stays at the apex. -/
abbrev Stationary {saved : LinearCharts curve degree} {first last : ChartPath.Contact}
    (piece : ChartPath.Piece saved first last) : Prop :=
  piece.entering = true ∧ piece.leaving = false ∧
    ∀ time : UnitParameter, (piece.reading time).ordinate = (⟨1, 0⟩ : GaussianLine)

/-- Stay in the actual next face between its previous and current radial contacts. -/
def stationaryPiece (saved : LinearCharts curve degree) (previous : Fin 4) :
    {piece : ChartPath.Piece saved (radialContact previous) (radialContact (fanNext previous)) //
      piece.face = Sphere.infinityIndex (fanNext previous) ∧ Stationary piece} := by
  let side := fanNext previous
  let face := Sphere.infinityIndex side
  let first := radialContact previous
  let last := radialContact side
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  let program := slideApex saved side one zero
  have enteringFace : (Sphere.pairOccurrence first.1 true).1 = face := rfl
  have leavingFace : (Sphere.pairOccurrence last.1 false).1 = face := rfl
  have starts : program.1 zero = pairClocks first.1 true first.2 := slideApex_zero saved side one zero
  have finishes : program.1 one = pairClocks last.1 false last.2 := slideApex_one saved side one zero
  let piece := ChartPath.Piece.prepare saved first last face true false enteringFace leavingFace
    program.1 program.2.val starts finishes
  have retained := ChartPath.Piece.prepare_face_clocks saved first last face true false enteringFace leavingFace
    program.1 program.2.val starts finishes
  have signs := ChartPath.Piece.prepare_signs saved first last true false face enteringFace leavingFace
    program.1 program.2.val starts finishes
  refine ⟨piece, retained.1, congrArg Prod.fst signs, congrArg Prod.snd signs, fun time => ?_⟩
  exact (piece.reading time).ordinate_eq.trans
    ((congrArg₂ saved.faceOrdinate retained.1 (congrFun retained.2 time)).trans
      ((saved.faceOrdinate_fan side (program.1 time)).trans
        (congrArg (fun point => (⟨1, point⟩ : GaussianLine)) (program.2.property time))))

/-- The intermediate native pieces retain the source faces in the actual original crossing order. -/
abbrev Tail (saved : LinearCharts curve degree) (previous : Fin 4)
    {source target : Corner saved.indexed.triangulation}
    (link : Incidence.Path saved.prepareTopology.2.property.incidence source target) :=
  (ending : Fin 4) × (contacts : List ChartPath.Contact) ×
    {native : ChartPath.NativePath saved (radialContact previous) contacts //
      native.terminal = radialContact ending ∧ target = corner saved (fanNext ending) ∧
        native.readSteps (fun piece => piece.face) = link.sources.map (chartFace saved) ∧
        (∀ reading ∈ native.readSteps Stationary, reading)}

/-- Interpret each original tail crossing as a stationary piece in its same original source face. -/
def stationaryTail (saved : LinearCharts curve degree) :
    {source target : Corner saved.indexed.triangulation} →
    (link : Incidence.Path saved.prepareTopology.2.property.incidence source target) →
    (previous : Fin 4) → source = corner saved (fanNext previous) → Tail saved previous link
  | _, _, .nil _, previous, atSource =>
    ⟨previous, [], ⟨.nil _ True.intro, rfl, atSource, rfl, fun reading present =>
      (List.not_mem_nil present).elim⟩⟩
  | _, _, .cons first tail, previous, atSource => by
    let side := fanNext previous
    let program := stationaryPiece saved previous
    let retained := stationaryTail saved tail side (crossing_next saved side first atSource)
    refine ⟨retained.1, radialContact side :: retained.2.1,
      ⟨Path.cons program.val retained.2.2.val, retained.2.2.property.1, retained.2.2.property.2.1, ?_, ?_⟩⟩
    · have face := (program.property.1.trans (chartFace_corner saved side).symm).trans
        (congrArg (chartFace saved) atSource).symm
      exact congrArg₂ List.cons face retained.2.2.property.2.2.1
    · intro reading present
      rcases mem_cons.mp present with head | rest
      · exact head ▸ program.property.2
      · exact retained.2.2.property.2.2.2 _ rest
termination_by structural _ _ link _ _ => link

set_option genInjectivity false in
/-- The original apex crossing route with its realized intermediate stationary pieces.

The first radial contact is read positively in the arriving face. The
last radial contact is read in the departing face with the stored sign.
The stationary source-face word is exactly the remainder of the link
after its first crossing.
-/
structure Span (saved : LinearCharts curve degree) (first last : Fin 4)
    {source target : Corner saved.indexed.triangulation}
    (route : Incidence.Path saved.prepareTopology.2.property.incidence source target) where
  /-- The fan side whose zero radial contact terminates the stationary pieces. -/
  ending : Fin 4
  /-- Whether the route performs at least one crossing into the departing fan face. -/
  reversed : Bool
  /-- The ordered list of radial contacts visited by the stationary pieces. -/
  contacts : List ChartPath.Contact
  /-- The realized native stationary path from the first radial contact. -/
  native : ChartPath.NativePath saved (radialContact first) contacts
  /-- The native path terminates at the stored ending radial contact. -/
  terminal_eq : native.terminal = radialContact ending
  /-- The ending radial contact with the stored sign lies in the last fan face. -/
  last_face : (Sphere.pairOccurrence (radialContact ending).1 reversed).1 = Sphere.infinityIndex last
  /-- The link source faces equal the original first face followed by the stationary faces when reversed. -/
  sources_eq : route.sources.map (chartFace saved) =
    (if reversed then Sphere.infinityIndex first :: native.readSteps (fun piece => piece.face) else [])
  /-- Every intermediate native piece is stationary at the apex. -/
  stationary : ∀ reading ∈ native.readSteps Stationary, reading

/-- Realize the same original route as a native path across its intermediate fan faces. -/
def span (saved : LinearCharts curve degree) (first last : Fin 4)
    {source target : Corner saved.indexed.triangulation}
    (route : Incidence.Path saved.prepareTopology.2.property.incidence source target)
    (atFirst : source = corner saved first) (atLast : target = corner saved last) : Span saved first last route := by
  cases route with
  | nil source =>
    have same : first = last := corner_injective saved (atFirst.symm.trans atLast)
    exact
      { ending := first
        reversed := false
        contacts := []
        native := .nil _ True.intro
        terminal_eq := rfl
        last_face := congrArg Sphere.infinityIndex same
        sources_eq := rfl
        stationary := fun reading present => (List.not_mem_nil present).elim }
  | cons crossing tail =>
    let retained := stationaryTail saved tail first (crossing_next saved first crossing atFirst)
    have lastRead : fanNext retained.1 = last := corner_injective saved
      (retained.2.2.property.2.1.symm.trans atLast)
    have firstFace : chartFace saved source = Sphere.infinityIndex first :=
      (congrArg (chartFace saved) atFirst).trans (chartFace_corner saved first)
    exact
      { ending := retained.1
        reversed := true
        contacts := retained.2.1
        native := retained.2.2.val
        terminal_eq := retained.2.2.property.1
        last_face := congrArg Sphere.infinityIndex lastRead
        sources_eq := congrArg₂ List.cons firstFace retained.2.2.property.2.2.1.symm
        stationary := retained.2.2.property.2.2.2 }

/-- Use the existing retained forward apex route once and interpret its actual crossings. -/
def nativeBetween (saved : LinearCharts curve degree) (first last : Fin 4) :
    (route : Incidence.Path saved.prepareTopology.2.property.incidence (corner saved first) (corner saved last)) ×
      Span saved first last route :=
  let route := between saved first last
  ⟨route, span saved first last route rfl rfl⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.ApexLink
