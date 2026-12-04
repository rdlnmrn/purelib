module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Preparation
public import Purelib.Geometry.Space.Box.Partition.Segment.Unit
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment
import Purelib.Data.Fin
import Purelib.Tactic.Ring

/-! # Checked two-sided observations on rational ambient cut planes

Both requested original tetrahedra must own the same actual cut segment.
A near-zero sample of that segment is then located independently in each
owner. Their checked common face supplies the exact projection agreement.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentPiece)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (Index)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (FiberLocation)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}

/-- An actual original piece on the complete unit clock with its selected containing cell. -/
public abbrev CutPiece (input : SectionInput box) (start finish : Fin 3 → Rational) (cell : Index input.partition) :=
  { piece : SegmentPiece input.partition start finish SegmentPiece.unitClock // piece.cell = cell }

/-- The explicitly selected original cell's located crossing at the original physical point. -/
public abbrev CutLocation (prepared : Prepared input equation) (point : Fin 3 → Rational)
    (cell : Index input.partition) :=
  { location : FiberLocation prepared.sections point //
    location.leaf = divNat cell ∧ location.tetrahedron.index = modNat cell }

set_option genInjectivity false in
/-- A two-sided finite seam observation with its original segment position and exact projection agreement. -/
public structure CutSeam (prepared : Prepared input equation) (axis : Fin 3) (coordinate : Rational)
    (start finish : Fin 3 → Rational) (left right : Index input.partition) (time : Rational) where
  /-- The selected original sample lies on the specified ambient plane. -/
  onCut : Box.segmentPoint start finish time axis = coordinate
  /-- The original left cell's certified complete clock segment. -/
  firstPiece : CutPiece input start finish left
  /-- The original right cell's certified complete clock segment. -/
  lastPiece : CutPiece input start finish right
  /-- The actual original left crossing observed at that same physical point. -/
  first : CutLocation prepared (Box.segmentPoint start finish time) left
  /-- The actual original right crossing observed at that same physical point. -/
  last : CutLocation prepared (Box.segmentPoint start finish time) right
  /-- The exact original linear projections agree through both original cells' common face. -/
  agreement : ∀ coordinate, first.val.projectedCoordinate coordinate = last.val.projectedCoordinate coordinate

/-- Same original cut point read by two seam certificates has the same projected coordinates.

The segment parameterizations may differ. The original cell indices and
barycentric data stay unchanged when the actual three coordinates agree.
-/
public theorem CutSeam.sharedProjection {prepared : Prepared input equation} {axis : Fin 3}
    {coordinate : Rational} {start finish otherStart otherFinish : Fin 3 → Rational}
    {left right otherLeft otherRight : Index input.partition} {time otherTime : Rational}
    (first : CutSeam prepared axis coordinate start finish left right time)
    (last : CutSeam prepared axis coordinate otherStart otherFinish otherLeft otherRight otherTime)
    (same : ∀ i, Box.segmentPoint start finish time i = Box.segmentPoint otherStart otherFinish otherTime i)
    (i : Fin 3) : first.first.val.projectedCoordinate i = last.first.val.projectedCoordinate i := by
  let original := first.first.val
  let into := last.first.val
  let located : FiberLocation prepared.sections (Box.segmentPoint otherStart otherFinish otherTime) :=
    ⟨original.leaf,
      ⟨original.tetrahedron.index, original.tetrahedron.barycentric, original.tetrahedron.readback.trans (by
        rw [same 0, same 1, same 2])⟩, original.crossing⟩
  have unchanged : original.projectedCoordinate i = located.projectedCoordinate i := by
    unfold FiberLocation.projectedCoordinate
    rw [original.linearPoint_eq, located.linearPoint_eq]
  exact unchanged.trans (FiberLocation.sharedProjectedCoordinate prepared.checkedFaces prepared.proper located into i)

set_option genInjectivity false in
/-- A finite two-sided examination keeps its original failing ray endpoint or unpaid residual if unresolved. -/
public inductive CutSeamOutcome (prepared : Prepared input equation) (axis : Fin 3) (coordinate : Rational)
    (start finish : Fin 3 → Rational) (left right : Index input.partition) (time value : Rational) where
  /-- The original left cell excludes the displayed segment endpoint. -/
  | leftEndpoint (clip : SegmentPiece.unitDomain.Clip (input.partition.SegmentContains start finish left))
      (lastEndpoint : Bool)
      (failure : ¬ input.partition.SegmentContains start finish left (if lastEndpoint then 1 else 0))
  /-- The original right cell excludes its displayed endpoint after the left clip was accepted. -/
  | rightEndpoint (firstPiece : CutPiece input start finish left)
      (clip : SegmentPiece.unitDomain.Clip (input.partition.SegmentContains start finish right))
      (lastEndpoint : Bool)
      (failure : ¬ input.partition.SegmentContains start finish right (if lastEndpoint then 1 else 0))
  /-- Both original clips passed, but the retained original sample exceeded the permitted clearance. -/
  | residual (firstPiece : CutPiece input start finish left) (lastPiece : CutPiece input start finish right)
      (failure : ¬ ratAbs value < prepared.clearance.margin)
  /-- Both original crossings have exactly the same projected seam position. -/
  | located (saved : CutSeam prepared axis coordinate start finish left right time)

/-- Locate one same physical sample in two already enclosed original cut segments.

The original piece identities, cached section clearance, and common-face
agreement travel together without repeating either geometric clip.
-/
public def locateCutSeam (prepared : Prepared input equation) {axis : Fin 3} {coordinate : Rational}
    {start finish : Fin 3 → Rational} (startOn : start axis = coordinate) (finishOn : finish axis = coordinate)
    {left right : Index input.partition} (firstPiece : CutPiece input start finish left)
    (lastPiece : CutPiece input start finish right) (time : Rational) (within : 0 ≤ time ∧ time ≤ 1)
    (covered : ratAbs (equation.eval (Box.segmentPoint start finish time)) < prepared.clearance.margin) :
    CutSeam prepared axis coordinate start finish left right time :=
  let first := prepared.sections.locateOnPiece prepared.sectionsReady prepared.proper prepared.clearance
    firstPiece.val time within.1 within.2 covered
  let last := prepared.sections.locateOnPiece prepared.sectionsReady prepared.proper prepared.clearance
    lastPiece.val time within.1 within.2 covered
  { onCut := by
      rw [Box.segmentPoint, startOn, finishOn]
      ring1
    firstPiece
    lastPiece
    first := ⟨first.val, first.property.1.trans (congrArg divNat firstPiece.property),
      first.property.2.trans (congrArg modNat firstPiece.property)⟩
    last := ⟨last.val, last.property.1.trans (congrArg divNat lastPiece.property),
      last.property.2.trans (congrArg modNat lastPiece.property)⟩
    agreement := first.val.sharedProjectedCoordinate prepared.checkedFaces prepared.proper last.val }

/-- Validate and read one retained actual cut-plane sample from both original sides.

The original value may come from a retained bracket, with its exact
polynomial evaluation equation. Segment clipping and clearance checks keep
the actual original certificates, and the shared face proves agreement.
-/
public def checkCutSeam (prepared : Prepared input equation) (axis : Fin 3) (coordinate : Rational)
    (start finish : Fin 3 → Rational) (startOn : start axis = coordinate) (finishOn : finish axis = coordinate)
    (left right : Index input.partition) (time : Rational) (within : 0 ≤ time ∧ time ≤ 1)
    (value : Rational) (value_eq : value = equation.eval (Box.segmentPoint start finish time)) :
    CutSeamOutcome prepared axis coordinate start finish left right time value :=
  match SegmentPiece.checkUnit input.partition start finish left with
  | .excluded clip endpoint failure => .leftEndpoint clip endpoint failure
  | .full firstPiece firstOwner =>
    match SegmentPiece.checkUnit input.partition start finish right with
    | .excluded clip endpoint failure => .rightEndpoint ⟨firstPiece, firstOwner⟩ clip endpoint failure
    | .full lastPiece lastOwner =>
      if small : ratAbs value < prepared.clearance.margin then
        let covered := Eq.mp (congrArg (fun reading => ratAbs reading < prepared.clearance.margin) value_eq) small
        .located (prepared.locateCutSeam startOn finishOn ⟨firstPiece, firstOwner⟩
          ⟨lastPiece, lastOwner⟩ time within covered)
      else .residual ⟨firstPiece, firstOwner⟩ ⟨lastPiece, lastOwner⟩ small

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
