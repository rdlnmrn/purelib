module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Comparison
import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Turning.TubeComparison
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic

/-! # The original tangent cut under insertion of retained root samples -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactArcSchedule

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)
open ContactLoop (portCut portCut_add)

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

/-- The original central tags followed by the original terminal tags in their retained clock order. -/
@[expose] public def interiorTags : List Canonical :=
  List.ofFn (fun index : Fin (2 ^ clockDepth) => (saved.central index).midpointTag) ++
    List.ofFn (fun index : Fin (2 ^ terminalDepth) => (saved.terminal.samples index).midpointTag)

/-- Each displayed tag retains the actual containing original contact leaf. -/
public theorem interiorTags_inside {tag : Canonical} (member : tag ∈ saved.interiorTags) :
    cell.sample.box.Contains tag := by
  rcases Membership.mem_append.mp member with central | terminal
  · obtain ⟨index, rfl⟩ := mem_ofFn.mp central
    have centralSpan : (clock.span piece).Refines (clock.fullSpan piece) := ⟨le_rfl, piece.exitClock.valid⟩
    exact contactDyadicTag_inside centralSpan saved.central index
  · obtain ⟨index, rfl⟩ := mem_ofFn.mp terminal
    have terminalSpan : saved.terminal.span.Refines (clock.fullSpan piece) :=
      ⟨clock.ordered.trans saved.terminal.within.1, saved.terminal.within.2⟩
    exact contactDyadicTag_inside terminalSpan saved.terminal.samples index

/-- Count the successive directed cut increments between the supplied original rays. -/
@[expose] public def cuts (axis : Axis) (last : Canonical) : Canonical → List Canonical → Int
  | first, [] => portCut axis first last
  | first, next :: tail => portCut axis first next + cuts axis last next tail

/-- The original contact endpoints retain the same cut after inserting the actual scheduled sample tangents. -/
public def refinedTangentCut : Int :=
  cuts (piece.port false).axis.other (clipTangent level (piece.port true).tag)
    (clipTangent level (piece.port false).tag) (saved.interiorTags.map (clipTangent level))

/-- Successive original increments telescope through the same strict half-plane. -/
public theorem cuts_eq (axis : Axis) (forward : Bool) (last : Canonical) :
    ∀ (middle : List Canonical) (first : Canonical),
      0 < orientedValue forward (axis.read first) →
      (∀ ray ∈ middle, 0 < orientedValue forward (axis.read ray)) →
      cuts axis last first middle = portCut axis first last
  | [], _, _, _ => rfl
  | next :: tail, first, initial, internal => by
    have moved := internal next List.mem_cons_self
    have rest := cuts_eq axis forward last tail next moved
      (fun ray member => internal ray (List.Mem.tail next member))
    change portCut axis first next + cuts axis last next tail = _
    rw [rest]
    exact portCut_add axis forward first next last initial moved

/-- Inserting all actual root-sample tangents preserves the original contact arc's signed cut. -/
public theorem refinedTangentCut_eq :
    saved.refinedTangentCut = (contactTangentCover piece).crossings := by
  let first := (piece.port false).tag
  have located : cell.sample.box.Contains first :=
    piece.port_point_inside false (piece.port false).midpoint_inside
  rw [contactTangentCover_cut]
  exact cuts_eq (piece.port false).axis.other piece.forwardClock _ _ _ (contactTangent_entry_pos piece first located)
    (fun ray member => by
      obtain ⟨tag, belongs, rfl⟩ := Map.mem_map.mp member
      exact contactTangent_entry_pos piece tag (saved.interiorTags_inside belongs))

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactArcSchedule


namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.OfFn.Basic (map_ofFn ofFn_congr ofFn_getElem)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} {cycle : Cycle seen} {clocks : Clocks cycle}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (schedules : ClockSchedules cycle clocks clockDepth rootDepth terminalDepth terminalRoot)

/-- Count the signed crossings in the original cyclic order with all original root-sample rays inserted. -/
public def scheduleTangentWinding : Int :=
  (List.ofFn (fun index => (schedules index).refinedTangentCut)).foldl Int.add 0

/-- The central and terminal refinements preserve the exact winding of the original closed contact word. -/
public theorem scheduleTangentWinding_eq : scheduleTangentWinding schedules = cycle.tangentWinding := by
  rw [cycle.tangentWinding_eq]
  unfold scheduleTangentWinding
  apply congrArg (List.foldl Int.add 0)
  let arc := fun index : Fin cycle.word.length => cycle.word.get index
  refine (ofFn_congr fun index => (schedules index).refinedTangentCut_eq).trans ?_
  exact (map_ofFn (function := arc)).symm.trans
    (congrArg (List.map fun item => (contactTangentCover item.2).crossings) (ofFn_getElem cycle.word))

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
