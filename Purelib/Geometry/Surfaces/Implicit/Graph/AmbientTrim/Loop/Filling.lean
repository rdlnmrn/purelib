module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.Area
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.ContactTube.FillBank
public import Purelib.Data.Fin.Check
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Clip.Filling

/-! # The retained interior boxes and contact-window fillings of one original clip -/

open Purelib.Data.Fin (Check)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Polynomial.Multivariate (Sparse)

namespace Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop

variable {root : Box} {mesh : Mesh root} {height : Sparse Rational 2} {normal : Fin 3} {ambient : Sparse Rational 3}
variable {source : Canonical → Rational} {original : Observation mesh source} {contactDepth : Nat}
variable {clip : ClipObservation original (ambientTrimPolynomial height normal ambient)}
variable {bank : PieceBank clip contactDepth} (cycle : OrderedContact bank)

set_option genInjectivity false in
/-- The original area leaves and contact-window outcomes in one checked original order.

Every original area occurrence keeps its original classification and index,
while contact charts keep their source arc order and their original dyadic
clock indexes. The separately checked contact support records when the
chosen closed cycle covers the original area contact bank.
-/
public structure Filling (clockDepth rootDepth : Nat) where
  /-- Each original area cell, including an original interior box or unresolved contact. -/
  leaves : DependentVector fun index : Fin clip.cells.length => (clip.cells.get index).Filling
  /-- Each original directed contact's checked window bank, indexed by its original loop occurrence. -/
  arcs : DependentVector fun index : Fin cycle.word.length =>
    ContactPiece.Clock.FillingCheck (cycle.word.get index).2 clockDepth rootDepth
  /-- The original covering check, including any original unused contact row. -/
  support : Check (fun index : Fin bank.rows.length => index ∈ cycle.order)
  /-- The source leaves retain their actual original checks. -/
  leaves_eq : ∀ index, leaves.get index = (clip.cells.get index).checkFilling
  /-- All directed contact windows come from their exact original ordered contact word. -/
  arcs_eq : ∀ index, arcs.get index = ContactPiece.Clock.checkFilling (cycle.word.get index).2 clockDepth rootDepth
  /-- The support is the exact result from the original area-contact bank. -/
  support_eq : support = cycle.checkContactSupport

/-- Materialize the original area and directed contact chart banks without any new geometry inputs. -/
public def prepareFillingOfContact (clockDepth rootDepth : Nat) : Filling cycle clockDepth rootDepth :=
  ⟨DependentVector.ofFn (fun index => (clip.cells.get index).checkFilling),
    DependentVector.ofFn (fun index => ContactPiece.Clock.checkFilling (cycle.word.get index).2 clockDepth rootDepth),
    cycle.checkContactSupport, DependentVector.ofFn_get _, DependentVector.ofFn_get _, rfl⟩

/-- Prepare the same original indexed charts from the discovered exact-key cycle. -/
public def prepareFilling {seed : Fin bank.rows.length} {table : List bank.Endpoints}
    {seen : bank.Discovery seed table} (exactCycle : Cycle seen) (clockDepth rootDepth : Nat) :
    Filling exactCycle.orderedContact clockDepth rootDepth :=
  prepareFillingOfContact exactCycle.orderedContact clockDepth rootDepth

end Purelib.Geometry.Surfaces.Implicit.Graph.ContactLoop
