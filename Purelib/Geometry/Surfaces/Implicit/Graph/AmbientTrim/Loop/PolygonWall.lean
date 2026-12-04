module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Polygon
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactSweep.PivotCutKeptWallTracePreparationContact
import Purelib.Topology.BranchedCover.Double.Attachment
import Purelib.Topology.Surface.Word.Selection

/-! # Match a prepared wall's actual original exterior edges to a discovered contact cycle -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Cycle

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open ContactArc.PivotCut.KeptWall
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon.Stokes (Triangulation)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.BranchedCover.Double.Attachment (cyclicSucc)
open Purelib.Topology.Surface.Word.Selection (findFinite)

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {observation : Observation mesh source} {depth : Nat}
variable {clip : ClipObservation observation (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip depth} {seed : Fin bank.rows.length} {table : List bank.Endpoints}
variable {seen : bank.Discovery seed table} (cycle : Cycle seen)

variable {wallSource : Canonical → Rational}
variable {cell lowCell highCell : ClipCell (ambientTrimPolynomial height normal ambient) wallSource}
variable {axis : Axis} {parentDepth childDepth : Nat} {parent : ContactArc cell axis parentDepth}
variable {low : ContactTurn.AtDepth lowCell childDepth} {high : ContactTurn.AtDepth highCell childDepth}
variable {cut : parent.PivotCut low high} {wall : cut.KeptWall}
variable {vertices faces : Nat} {original : Triangulation vertices faces} {current : Fan.State original}
variable {entry exit : Fin current.owner.boundary.length}
variable {trace : wall.WallTrace current.checked current.points.get entry exit}
variable (saved : WallTrace.PreparedMotion current trace)

open WallTrace.PreparedMotion (ContactPieceFits decideContactPiece)

/-- The next original position in the actual closed contact word, including its original return. -/
public def nextArc (index : Fin cycle.word.length) : Fin cycle.word.length :=
  cyclicSucc (Nat.lt_of_le_of_lt (Nat.zero_le index.val) index.isLt) index

/-- A consecutive original cycle pair reads the two actual refined child rectangles and signed port keys. -/
public def WallArcFits (cut : parent.PivotCut low high) (index : Fin cycle.word.length) : Prop :=
  ContactPieceFits cut false (cycle.word.get index) ∧
    ContactPieceFits cut true (cycle.word.get (cycle.nextArc index))

private def decideWallArc (cut : parent.PivotCut low high) (index : Fin cycle.word.length) :
    Decidable (cycle.WallArcFits cut index) := by
  letI := decideContactPiece cut false (cycle.word.get index)
  letI := decideContactPiece cut true (cycle.word.get (cycle.nextArc index))
  unfold WallArcFits
  exact inferInstance

set_option genInjectivity false in
/-- One original moved-wall attachment retains both actual exterior slots and both matched original cycle positions.

The local mesh keeps its original indices. The distinguished arcs belong
to the already discovered ambient trimming and remain consecutive in its
own directed order. Their two source rectangles and signed endpoints
must match the actual refined children.
-/
public structure WallAttachment where
  /-- The actual two original exterior slots shown by the checked boundary motion. -/
  edges : saved.ContactEdges
  /-- The original first matched position in the discovered cycle. -/
  first : Fin cycle.word.length
  /-- Both actual cyclic arc positions read the exact original child data. -/
  fits : cycle.WallArcFits cut first

namespace WallAttachment

variable {cycle saved} (attachment : cycle.WallAttachment saved)

/-- Read either original matched position in the complete original cycle. -/
public def position (later : Bool) : Fin cycle.word.length :=
  if later then cycle.nextArc attachment.first else attachment.first

/-- Each actual moved exterior occurrence reads its matched original cycle arc's directed endpoints. -/
public theorem tags (later : Bool) :
    let arc := cycle.word.get (attachment.position later)
    saved.edgeTags (attachment.edges.slot later) = (ContactWord.tag false arc, ContactWord.tag true arc) := by
  cases later
  · exact attachment.edges.tags_of_piece attachment.fits.1
  · exact attachment.edges.tags_of_piece attachment.fits.2

end WallAttachment

set_option genInjectivity false in
/-- Failure identifies the actual unrepresented original edge or ordered pair of refined contact arcs. -/
public inductive WallCheck
  | incomingUnmatched (absent : ∀ slot, ¬saved.ContactEdgeFits false slot)
  | outgoingUnmatched (incoming : Fin saved.target.owner.boundary.length)
      (matched : saved.ContactEdgeFits false incoming) (absent : ∀ slot, ¬saved.ContactEdgeFits true slot)
  | cycleUnmatched (edges : saved.ContactEdges) (absent : ∀ position, ¬cycle.WallArcFits cut position)
  | ready (attachment : cycle.WallAttachment saved)

/-- Check the actual original forward wall join against a supplied already discovered cycle. -/
public def checkWall : cycle.WallCheck saved :=
  match saved.checkContactEdges with
  | .incomingUnmatched absent => .incomingUnmatched absent
  | .outgoingUnmatched incoming matched absent => .outgoingUnmatched incoming matched absent
  | .ready edges =>
    match @findFinite _ (cycle.WallArcFits cut) (cycle.decideWallArc cut) with
    | .absent absent => .cycleUnmatched edges absent
    | .found first matched => .ready ⟨edges, first, matched⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop.Cycle
