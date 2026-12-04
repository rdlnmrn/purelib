module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Area
import Purelib.Data.Fin.Check
import Purelib.Geometry.Rational.Box.Basic

/-! # Bounded exact correction of the original inverse triangle vertices -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.TriangleRead

open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational renaming Box → RayBox
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open PolynomialSystem.Contraction (MapCertificate)

variable {equation : Sparse Rational 3} {ray next : Point Rational} {box : Box}

/-- A correction uses a measured point inside the same original spatial leaf. -/
public abbrev Inside (box : Box) := {point : Vector3 Rational // box.Contains (spatialCoordinate point)}

set_option genInjectivity false in
/-- The actual point and residual vector of one original finite correction. -/
public structure Correction (system : NormalEquations equation next) (sequence : Nat → Inside box) where
  /-- The original correction index. -/
  depth : Nat
  /-- The point at which all original polynomial residuals were measured. -/
  point : Inside box
  /-- The recorded point is the actual iterate of the original correction sequence. -/
  point_eq : point = sequence depth
  /-- The original three residuals, evaluated at the same retained point. -/
  residual : Vector3 Rational
  /-- The residual cache is computed by the exact original polynomial system. -/
  residual_eq : residual = PolynomialSystem.evaluate system.rows point.val

variable {system : NormalEquations equation next} {sequence : Nat → Inside box}

set_option genInjectivity false in
/-- The actual reason a checked original correction cannot supply this vertex. -/
public inductive CorrectionRejection (reading : Correction system sequence) (request : Rational)
    (accepts : Vector3 Rational → Prop) where
  /-- One original signed residual had too large an absolute value. -/
  | residual (axis : Fin 3) (failed : ¬ Fraction.abs (spatialCoordinate reading.residual axis) ≤ request)
  /-- The original projected-anchor requirement failed on this measured correction. -/
  | projected (failed : ¬ accepts reading.point.val)

set_option genInjectivity false in
/-- A bounded search found a paid correction or retained all rejected original iterates. -/
public inductive CorrectionSearch (system : NormalEquations equation next) (sequence : Nat → Inside box)
    (request : Rational) (accepts : Vector3 Rational → Prop) (start budget : Nat) where
  /-- The retained correction paid all original residuals and the requested anchor condition. -/
  | ready (offset : Fin budget) (reading : Correction system sequence)
      (fixed : reading.depth = start + offset.val + 1)
      (paid : system.ResidualWithin reading.point.val request) (inside : accepts reading.point.val)
  /-- Every actually attempted correction failed one of the original tests. -/
  | exhausted (tried : List (Σ reading : Correction system sequence, CorrectionRejection reading request accepts))
      (complete : tried.length = budget)
      (ordered : ∀ offset : Fin tried.length, (tried.get offset).1.depth = start + offset.val + 1)

/-- Translate a retained tail offset to the original correction sequence. -/
private theorem nextOffset (start offset : Nat) : (start + 1) + offset + 1 = start + (offset + 1) + 1 := by
  rw [Nat.add_assoc start, Nat.add_comm 1 offset]

/-- Check successive exact corrections once and retain the actual rejected suffix if it exhausts the budget. -/
private def search {rows : Vector3 (Sparse Rational 3)}
    {correction : Matrix3 Rational}
    (map : MapCertificate rows box correction) (seed : Inside box)
    (system : NormalEquations equation next) (request : Rational)
    (accepts : Vector3 Rational → Prop) [DecidablePred accepts]
    (depth : Nat) (point : Inside box) (same : point = map.iterate seed depth) : (budget : Nat) →
    CorrectionSearch system (map.iterate seed) request accepts depth budget
  | 0 => .exhausted [] rfl (fun offset => Fin.elim0 offset)
  | budget + 1 =>
    let next := map.iterate point 1
    have next_eq : next = map.iterate seed (depth + 1) :=
      (congrArg (fun previous => map.iterate previous 1) same).trans (map.iterate_add seed depth 1).symm
    let values := PolynomialSystem.evaluate system.rows next.val
    let reading : Correction system (map.iterate seed) := ⟨depth + 1, next, next_eq, values, rfl⟩
    let pays (axis : Fin 3) := Fraction.abs (spatialCoordinate values axis) ≤ request
    letI (axis : Fin 3) : Decidable (pays axis) := inferInstanceAs
      (Decidable (Fraction.abs (spatialCoordinate values axis) ≤ request))
    let retry (failure : CorrectionRejection reading request accepts) :
        CorrectionSearch system (map.iterate seed) request accepts depth (budget + 1) :=
      match search map seed system request accepts (depth + 1) next next_eq budget with
      | .ready offset accepted fixed paid inside =>
        .ready offset.succ accepted (fixed.trans (nextOffset depth offset.val)) paid inside
      | .exhausted tried complete ordered =>
        .exhausted (⟨reading, failure⟩ :: tried) (congrArg Nat.succ complete)
          (Fin.cases rfl (fun offset => (ordered offset).trans (nextOffset depth offset.val)))
    match FiniteCheck.check pays with
    | .valid paid =>
      if inside : accepts next.val then .ready 0 reading rfl paid inside
      else retry (.projected inside)
    | .invalid axis failed => retry (.residual axis failed)

/-- Inspect only the first bounded number of original corrections in one retained inverse sheet.

The sample uses the same original coefficient matrix, seed, and target
equations. Residuals are checked against the original equations, while
the additional predicate can check the geometric condition of an anchor.
-/
public def inspectCorrections {system : NormalEquations equation ray} {name : NamedPreimage system box}
    (sheet : name.Continuation) (member : sheet.target.Contains ⟨next.x, next.y⟩)
    (request : Rational) (accepts : Vector3 Rational → Prop) [DecidablePred accepts] (budget : Nat) :
    CorrectionSearch (NormalEquations.build equation next)
      ((sheet.certify member).iterate name.attempt.seed) request accepts 0 budget :=
  let map := sheet.certify member
  search map name.attempt.seed (NormalEquations.build equation next) request accepts
    0 (map.iterate name.attempt.seed 0) rfl budget

variable {system : NormalEquations equation ray} {partition : box.Partition} {census : Named system partition}
variable {continued : Continuation census} {index : Fin partition.leaves.length}
variable {name : NamedPreimage system (partition.leaves.get index)} {same : census.leaf index = .inr name}
variable {cell : RayBox} {upper : Bool} {request : Rational} {budget : Nat}

/-- The exact projected anchor of the original retained inverse triangle belongs to its named sheet. -/
@[expose] public def AnchorInside (reading : TriangleRead continued same cell upper request) : Prop :=
  let q := projectiveCoordinates reading.gradient
  (continued.sheet same).target.Contains ⟨q.x, q.y⟩

/-- The first vertex of a retained triangle must also pay the projected-anchor test. -/
public def AdmitsVertex (sheet : name.Continuation) (isAnchor : Bool) (point : Vector3 Rational) : Prop :=
  match isAnchor with
  | false => True
  | true =>
    let q := projectiveCoordinates (PolynomialJet.gradient sheet.derivatives 2 (spatialCoordinate point))
    sheet.target.Contains ⟨q.x, q.y⟩

/-- Check the anchor condition only at the first vertex of the original oriented triangle. -/
@[instance_reducible] private def admitsVertexDecidable (sheet : name.Continuation) : (anchor : Bool) →
    DecidablePred (AdmitsVertex sheet anchor)
  | false => fun _ => isTrue True.intro
  | true => fun _ => RayBox.containsDecidable _ _

/-- The correction result for a vertex, using its own exact ray and original named sheet. -/
public abbrev VertexCorrection (continued : Continuation census) (same : census.leaf index = .inr name)
    (member : continued.target.Contains ⟨next.x, next.y⟩) (request : Rational) (anchor : Bool) (budget : Nat) :=
  let sheet := continued.sheet same
  let admitted := continued.sheet_contains same member
  CorrectionSearch (NormalEquations.build equation next)
    ((sheet.certify admitted).iterate name.attempt.seed) request (AdmitsVertex sheet anchor) 0 budget

/-- Read the actual bounded correction outcome for one original triangle vertex. -/
private def inspectVertex (continued : Continuation census) (same : census.leaf index = .inr name)
    (member : continued.target.Contains ⟨next.x, next.y⟩) (request : Rational) (anchor : Bool) (budget : Nat) :
    VertexCorrection continued same member request anchor budget :=
  let sheet := continued.sheet same
  letI := admitsVertexDecidable sheet anchor
  inspectCorrections sheet (continued.sheet_contains same member) request (AdmitsVertex sheet anchor) budget

set_option genInjectivity false in
/-- All three actual original correction searches of the same oriented inverse triangle. -/
public structure Corrections (continued : Continuation census) (same : census.leaf index = .inr name)
    (cell : RayBox) (upper : Bool) (request : Rational) (budget : Nat) where
  /-- The unchanged target rectangle is in the original common continuation. -/
  fits : cell.Refines continued.target
  /-- The corrected original anchor, with its projected-sheet check. -/
  anchor : VertexCorrection continued same (fits.contains (cellTriangle_inside cell upper).1) request true budget
  /-- The corrected next target vertex, with the same original residual request. -/
  first : VertexCorrection continued same (fits.contains (cellTriangle_inside cell upper).2.1) request false budget
  /-- The corrected final target vertex, with the same original residual request. -/
  last : VertexCorrection continued same (fits.contains (cellTriangle_inside cell upper).2.2) request false budget

/-- Check the first bounded number of actual corrections separately at all three original target vertices. -/
public def inspect (continued : Continuation census) (same : census.leaf index = .inr name)
    (cell : RayBox) (fits : cell.Refines continued.target) (upper : Bool) (request : Rational) (budget : Nat) :
    Corrections continued same cell upper request budget :=
  let member := cellTriangle_inside cell upper
  ⟨fits, inspectVertex continued same (fits.contains member.1) request true budget,
    inspectVertex continued same (fits.contains member.2.1) request false budget,
    inspectVertex continued same (fits.contains member.2.2) request false budget⟩

/-- A successful offset from the seed gives the same actual positive-depth correction. -/
private theorem positiveIterate (reading : Correction (NormalEquations.build equation next) sequence)
    {offset : Nat} (fixed : reading.depth = 0 + offset + 1) :
    ∃ depth, reading.point = sequence (depth + 1) :=
  ⟨offset, reading.point_eq.trans (congrArg sequence
    (fixed.trans (congrArg Nat.succ (Nat.zero_add offset))))⟩

/-- Project the three paid readings and exact projected-anchor condition without repeating the correction. -/
public def Corrections.entry (saved : Corrections continued same cell upper request budget) :
    Option {reading : TriangleRead continued same cell upper request // reading.AnchorInside} :=
  match saved.anchor, saved.first, saved.last with
  | .ready _ anchor anchorDepth anchorPaid inside, .ready _ first firstDepth firstPaid _,
      .ready _ last lastDepth lastPaid _ =>
    let triangle : TriangleRead continued same cell upper request :=
      ⟨saved.fits, ⟨anchor.point, first.point, last.point⟩, Or.inr ⟨anchorPaid, firstPaid, lastPaid⟩,
        ⟨positiveIterate anchor anchorDepth, positiveIterate first firstDepth, positiveIterate last lastDepth⟩⟩
    have anchorInside : triangle.AnchorInside := by
      unfold AnchorInside
      rw [triangle.gradient_eq]
      exact inside
    some ⟨triangle, anchorInside⟩
  | _, _, _ => none

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named.TriangleRead
