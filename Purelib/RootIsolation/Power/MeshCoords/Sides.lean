module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.RootIsolation.Power.Mesh.Exterior.Locations
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Mesh.IndexedQuadrilaterals.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Tactic.QuotientFreeOmega

/-! Whole-face queries on the four actual retained leaf sides read the
same original edge-bank matchings and supplied signed inverse samples. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- A bounded original four-side index has one of its four explicit values. -/
private theorem side_cases (side : Fin 4) : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 := by
  rcases side with ⟨value, bound⟩
  cases value with
  | zero => exact Or.inl (Fin.ext rfl)
  | succ value =>
      cases value with
      | zero => exact Or.inr (Or.inl (Fin.ext rfl))
      | succ value =>
          cases value with
          | zero => exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
          | succ value =>
              cases value with
              | zero => exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))
              | succ value => omega0

/-- The original bounded leaf/side lookup viewed at its complete retained Entry.

This is the same dependent pair returned by Exterior.entryLocation, with
its exact full-Entry readback. No new location data or nominal owner is added.
-/
@[expose] public def EntryLocation (coordinates : Coordinates mesh) (entry : Entry mesh.vertices) : Type :=
  (row : Fin coordinates.count) ×
    {side : Fin (coordinates.leaf mesh row).2.edgeEntries.length //
      (coordinates.leaf mesh row).2.edgeEntries[side.val]'side.isLt = entry}

/-- An actual retained leaf-side entry has distinct Gaussian endpoints.

The complete Entry equality identifies its original side occurrence.
Properness of the same retained dyadic leaf supplies the strict horizontal
or vertical coordinate separation; no numeric labels or matching maps are
used to infer geometric nondegeneracy.
-/
public theorem EntryLocation.endpoints_ne (coordinates : Coordinates mesh) (entry : Entry mesh.vertices)
    (location : EntryLocation coordinates entry) : entry.first ≠ entry.last := by
  let leaf := coordinates.leaf mesh location.1
  have proper := PreparedBoxPartitions.cells_proper budget.depth cell.box_proper leaf.1.property
  intro same
  have firstRead := congrArg (fun current : Entry mesh.vertices => current.first) location.2.property
  have lastRead := congrArg (fun current : Entry mesh.vertices => current.last) location.2.property
  have actual := firstRead.trans (same.trans lastRead.symm)
  rcases side_cases location.2.val with side | side | side | side
  · have coordinate := congrArg Gaussian.Basic.Canonical.re actual
    rw [side] at coordinate
    change leaf.1.val.xLower = leaf.1.val.xUpper at coordinate
    exact proper.1.ne coordinate
  · have coordinate := congrArg Gaussian.Basic.Canonical.im actual
    rw [side] at coordinate
    change leaf.1.val.yLower = leaf.1.val.yUpper at coordinate
    exact proper.2.ne coordinate
  · have coordinate := congrArg Gaussian.Basic.Canonical.re actual
    rw [side] at coordinate
    change leaf.1.val.xUpper = leaf.1.val.xLower at coordinate
    exact proper.1.ne coordinate.symm
  · have coordinate := congrArg Gaussian.Basic.Canonical.im actual
    rw [side] at coordinate
    change leaf.1.val.yUpper = leaf.1.val.yLower at coordinate
    exact proper.2.ne coordinate.symm

/-- Either original signed orientation of an actual leaf-side entry has a nonzero affine direction. -/
public theorem EntryLocation.signed_direction_ne (coordinates : Coordinates mesh) (entry : Entry mesh.vertices)
    (location : EntryLocation coordinates entry) (reversed : Bool) :
    (Mesh.EdgeBank.signedKey entry reversed).2 - (Mesh.EdgeBank.signedKey entry reversed).1 ≠ 0 := by
  have endpoints := EntryLocation.endpoints_ne coordinates entry location
  cases reversed with
  | false =>
      intro zero
      exact endpoints (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero).symm
  | true =>
      intro zero
      exact endpoints (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero)

/-- Recover a leaf's lower-left sheet from an actual signed side using its stored entry matchings.

Only the original bank's retained bottom, right and top entries are read.
The derived Faces entry wrappers are not evaluated to obtain inverse maps.
-/
@[expose] public def sideSheet (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (side : Fin 4) (entry : Entry mesh.vertices)
    (reversed : Bool) (incoming : Fin degree.value) : Fin degree.value :=
  let positive := entry.sourceSheet reversed incoming
  match side.val with
  | 0 => positive
  | 1 =>
      (bank.leafEntry coordinates.count coordinates.count_eq row 0).matching.backward positive
  | 2 =>
      let bottom := bank.leafEntry coordinates.count coordinates.count_eq row 0
      let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
      bottom.matching.backward (right.matching.backward positive)
  | _ =>
      let bottom := bank.leafEntry coordinates.count coordinates.count_eq row 0
      let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
      let top := bank.leafEntry coordinates.count coordinates.count_eq row 2
      bottom.matching.backward (right.matching.backward (top.matching.backward positive))

/-- The bottom and right sides belong to the first triangle half, and top and left to the second. -/
@[expose] public def sideHalf (side : Fin 4) : Fin 2 :=
  if side.val < 2 then 0 else 1

/-- The ordered corners of the original triangle half on a signed leaf side.

The bottom and right sides use the first triangle. The top and left
sides use the second. A reversed traversal swaps the same two corners.
-/
@[expose] public def sideCorners (side : Fin 4) (reversed : Bool) : Fin 3 × Fin 3 :=
  let positive : Fin 3 × Fin 3 :=
    match side.val with
    | 0 => (0, 1)
    | 1 => (1, 2)
    | 2 => (1, 2)
    | _ => (2, 0)
  if reversed then positive.swap else positive

/-- The original triangle's outer clock for the same signed side parameter. -/
@[expose] public def sideOuter (side : Fin 4) (reversed : Bool) (time : Fraction.Rational) : Fraction.Rational :=
  match side.val with
  | 0 => Entry.orientedTime reversed time
  | 3 => 1 - Entry.orientedTime reversed time
  | _ => 1

/-- The original triangle's inner clock for the same signed side parameter. -/
@[expose] public def sideInner (side : Fin 4) (reversed : Bool) (time : Fraction.Rational) : Fraction.Rational :=
  match side.val with
  | 0 => 0
  | 3 => 1
  | _ => Entry.orientedTime reversed time

/-- The actual outer clock stays in the original closed unit interval. -/
public theorem sideOuter_inside (side : Fin 4) (reversed : Bool) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ sideOuter side reversed time ∧ sideOuter side reversed time ≤ 1 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Entry.orientedTime_inside reversed unit
  · exact (by decide : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
  · exact (by decide : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)
  · exact Faces.left_clock_inside reversed unit

/-- The actual inner clock stays in the original closed unit interval. -/
public theorem sideInner_inside (side : Fin 4) (reversed : Bool) {time : Fraction.Rational}
    (unit : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ sideInner side reversed time ∧ sideInner side reversed time ≤ 1 := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact (by decide : 0 ≤ (0 : Fraction.Rational) ∧ (0 : Fraction.Rational) ≤ 1)
  · exact Entry.orientedTime_inside reversed unit
  · exact Entry.orientedTime_inside reversed unit
  · exact (by decide : 0 ≤ (1 : Fraction.Rational) ∧ (1 : Fraction.Rational) ≤ 1)

/-- The same bounded leaf, recovered original sheet and triangle half form the retained face position. -/
@[expose] public def sidePosition (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (side : Fin 4) (entry : Entry mesh.vertices)
    (reversed : Bool) (incoming : Fin degree.value) : FaceIndex coordinates :=
  ⟨row, sideSheet bank coordinates row side entry reversed incoming, sideHalf side⟩

/-- An exact view of the original whole-face point tuple at one actual signed leaf side.

This adds no fields or alternative query owner. Its face position and both
unit clocks are fixed by the retained side and cached edge-bank matchings.
-/
@[expose] public def SideQuery (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (side : Fin 4) (entry : Entry mesh.vertices) (reversed : Bool) (incoming : Fin degree.value)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  QueryAt budget mesh coordinates (sidePosition bank coordinates row side entry reversed incoming)
    (sideOuter side reversed time) (sideInner side reversed time)
    (sideOuter_inside side reversed unit) (sideInner_inside side reversed unit)

/-- Prepare one original whole-face query at its actual signed leaf side.

The face position and both clocks are calculated once before calling the
original prepareAt. The same retained leaf bank supplies its one Coordinate,
original inverse family and saved geometric output.
-/
public def prepareSide (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (side : Fin 4) (entry : Entry mesh.vertices) (reversed : Bool) (incoming : Fin degree.value)
    (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    SideQuery budget mesh bank coordinates row side entry reversed incoming time unit :=
  let position := sidePosition bank coordinates row side entry reversed incoming
  let outer := sideOuter side reversed time
  let inner := sideInner side reversed time
  prepareAt budget mesh coordinates position outer inner
    (sideOuter_inside side reversed unit) (sideInner_inside side reversed unit)

/-- The saved bottom entry's forward reading is the original retained corner move's selected label. -/
private theorem bottom_forward (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (bank.leafEntry coordinates.count coordinates.count_eq row 0).matching.forward sheet =
      (coordinates.leaf mesh row).2.corners.bottom.targetIndex sheet := by
  let faces := (coordinates.leaf mesh row).2
  have castRead (first last : Corners budget (coordinates.leaf mesh row).1.val
      (coordinates.leaf mesh row).1.property) (same : first = last) :
      (Eq.mp (congrArg (fun corners =>
        Move corners.lowerLeft.frame
          corners.lowerRight.frame) same) first.bottom).targetIndex sheet =
        first.bottom.targetIndex sheet := by
    cases same
    rfl
  have entrySame : bank.leafEntry coordinates.count coordinates.count_eq row 0 = faces.bottomEntry :=
    bank.leafEntry_eq coordinates.count coordinates.count_eq row 0
  have moved := (congrArg (fun current : Entry mesh.vertices => current.move.targetIndex sheet) entrySame)
  have original : faces.bottomEntry.move.targetIndex sheet = faces.corners.bottom.targetIndex sheet :=
    castRead faces.corners (mesh.vertices.corners faces.atLeastTwo (coordinates.leaf mesh row).1.property)
      faces.corners_eq
  exact ((bank.leafEntry coordinates.count coordinates.count_eq row 0).matching_forward sheet).trans
    (moved.trans original)

/-- The same saved bottom matching's inverse recovers the original corner-route source label. -/
private theorem bottom_recovered (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (coordinates.leaf mesh row).2.corners.bottom.targetIndex
      ((bank.leafEntry coordinates.count coordinates.count_eq row 0).matching.backward sheet) = sheet :=
  (bottom_forward bank coordinates row
    ((bank.leafEntry coordinates.count coordinates.count_eq row 0).matching.backward sheet)).symm.trans
      ((bank.leafEntry coordinates.count coordinates.count_eq row 0).matching.forward_backward sheet)

/-- The saved right entry's forward reading is the original retained corner move's selected label. -/
private theorem right_forward (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (bank.leafEntry coordinates.count coordinates.count_eq row 1).matching.forward sheet =
      (coordinates.leaf mesh row).2.corners.right.targetIndex sheet := by
  let faces := (coordinates.leaf mesh row).2
  have castRead (first last : Corners budget (coordinates.leaf mesh row).1.val
      (coordinates.leaf mesh row).1.property) (same : first = last) :
      (Eq.mp (congrArg (fun corners =>
        Move corners.lowerRight.frame
          corners.upperRight.frame) same) first.right).targetIndex sheet =
        first.right.targetIndex sheet := by
    cases same
    rfl
  have entrySame : bank.leafEntry coordinates.count coordinates.count_eq row 1 = faces.rightEntry :=
    bank.leafEntry_eq coordinates.count coordinates.count_eq row 1
  have moved := (congrArg (fun current : Entry mesh.vertices => current.move.targetIndex sheet) entrySame)
  have original : faces.rightEntry.move.targetIndex sheet = faces.corners.right.targetIndex sheet :=
    castRead faces.corners (mesh.vertices.corners faces.atLeastTwo (coordinates.leaf mesh row).1.property)
      faces.corners_eq
  exact ((bank.leafEntry coordinates.count coordinates.count_eq row 1).matching_forward sheet).trans
    (moved.trans original)

/-- The same saved right matching's inverse recovers the original corner-route source label. -/
private theorem right_recovered (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (coordinates.leaf mesh row).2.corners.right.targetIndex
      ((bank.leafEntry coordinates.count coordinates.count_eq row 1).matching.backward sheet) = sheet :=
  (right_forward bank coordinates row
    ((bank.leafEntry coordinates.count coordinates.count_eq row 1).matching.backward sheet)).symm.trans
      ((bank.leafEntry coordinates.count coordinates.count_eq row 1).matching.forward_backward sheet)

/-- The saved top entry's forward reading is the original retained corner move's selected label. -/
private theorem top_forward (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (bank.leafEntry coordinates.count coordinates.count_eq row 2).matching.forward sheet =
      (coordinates.leaf mesh row).2.corners.top.targetIndex sheet := by
  let faces := (coordinates.leaf mesh row).2
  have castRead (first last : Corners budget (coordinates.leaf mesh row).1.val
      (coordinates.leaf mesh row).1.property) (same : first = last) :
      (Eq.mp (congrArg (fun corners =>
        Move corners.upperRight.frame
          corners.upperLeft.frame) same) first.top).targetIndex sheet =
        first.top.targetIndex sheet := by
    cases same
    rfl
  have entrySame : bank.leafEntry coordinates.count coordinates.count_eq row 2 = faces.topEntry :=
    bank.leafEntry_eq coordinates.count coordinates.count_eq row 2
  have moved := (congrArg (fun current : Entry mesh.vertices => current.move.targetIndex sheet) entrySame)
  have original : faces.topEntry.move.targetIndex sheet = faces.corners.top.targetIndex sheet :=
    castRead faces.corners (mesh.vertices.corners faces.atLeastTwo (coordinates.leaf mesh row).1.property)
      faces.corners_eq
  exact ((bank.leafEntry coordinates.count coordinates.count_eq row 2).matching_forward sheet).trans
    (moved.trans original)

/-- The same saved top matching's inverse recovers the original corner-route source label. -/
private theorem top_recovered (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (coordinates.leaf mesh row).2.corners.top.targetIndex
      ((bank.leafEntry coordinates.count coordinates.count_eq row 2).matching.backward sheet) = sheet :=
  (top_forward bank coordinates row
    ((bank.leafEntry coordinates.count coordinates.count_eq row 2).matching.backward sheet)).symm.trans
      ((bank.leafEntry coordinates.count coordinates.count_eq row 2).matching.forward_backward sheet)

/-- The same actual entry's positive-source label determines its supplied signed incoming label. -/
private theorem signed_incoming (entry : Entry mesh.vertices) (reversed : Bool)
    (incoming positive : Fin degree.value) (same : positive = entry.sourceSheet reversed incoming) :
    (if reversed then entry.matching.forward positive else positive) = incoming := by
  cases reversed with
  | false => exact same
  | true => exact (congrArg entry.matching.forward same).trans (entry.matching.forward_backward incoming)

/-- Read the retained signed entry as the literal indexed side of its original triangle half.

The complete entry equality fixes the original leaf side. The retained
backward matchings recover the lower-left sheet, and the existing face
equations give the same bounded vertex labels in either traversal.
-/
public theorem side_indexedEdge {mesh : Mesh budget}
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (side : Fin 4) (entry : Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.edgeEntries[side.val]'side.isLt)
    (reversed : Bool) (incoming : Fin degree.value) :
    let position := sidePosition bank coordinates row side entry reversed incoming
    let quad := (coordinates.leaf mesh position.1).2.quadrilateralAt position.2.1
    let native := (quad.face position.2.2).edge (sideCorners side false).1
    entry.indexedEdge reversed incoming = if reversed then native.reverse else native := by
  let faces := (coordinates.leaf mesh row).2
  let target := entry.sourceSheet reversed incoming
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact Faces.bottom_edge_eq (mesh := mesh) faces entry entry_eq reversed incoming
  · let sheet := sideSheet bank coordinates row 1 entry reversed incoming
    let positive := faces.corners.bottom.targetIndex sheet
    have recovered : positive = target := bottom_recovered bank coordinates row target
    let signed := signed_incoming entry reversed incoming positive recovered
    exact (congrArg (entry.indexedEdge reversed) signed).symm.trans
      (Faces.right_edge_eq faces entry entry_eq reversed sheet)
  · let sheet := sideSheet bank coordinates row 2 entry reversed incoming
    let positive := faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)
    let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
    have recovered : positive = target :=
      (congrArg faces.corners.right.targetIndex
        (bottom_recovered bank coordinates row (right.matching.backward target))).trans
          (right_recovered bank coordinates row target)
    let signed := signed_incoming entry reversed incoming positive recovered
    exact (congrArg (entry.indexedEdge reversed) signed).symm.trans
      (Faces.top_edge_eq faces entry entry_eq reversed sheet)
  · let sheet := sideSheet bank coordinates row 3 entry reversed incoming
    let positive := faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))
    let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
    let top := bank.leafEntry coordinates.count coordinates.count_eq row 2
    have lower := bottom_recovered bank coordinates row (right.matching.backward (top.matching.backward target))
    have middle := right_recovered bank coordinates row (top.matching.backward target)
    have recovered : positive = target :=
      (congrArg (fun label => faces.corners.top.targetIndex (faces.corners.right.targetIndex label)) lower).trans
        ((congrArg faces.corners.top.targetIndex middle).trans (top_recovered bank coordinates row target))
    let signed := signed_incoming entry reversed incoming positive recovered
    exact (congrArg (entry.indexedEdge reversed) signed).symm.trans
      (Faces.left_edge_eq faces entry entry_eq reversed sheet)

/-- Transport the same supplied signed sample tuple through one exact incoming-sheet identity. -/
private def samplesAtIncoming {bank : Mesh.EdgeBank mesh} {entry : Entry mesh.vertices}
    {member : entry ∈ bank.entries} {coordinates : Entry.Coordinates mesh entry}
    {reversed : Bool} {first last : Fin degree.value} {time : Fraction.Rational}
    {unit : 0 ≤ time ∧ time ≤ 1} (same : first = last)
    (samples : Entry.SignedSamples budget mesh bank entry member coordinates reversed last time unit) :
    Entry.SignedSamples budget mesh bank entry member coordinates reversed first time unit :=
  Eq.mpr (congrArg (fun sheet =>
    Entry.SignedSamples budget mesh bank entry member coordinates reversed sheet time unit) same) samples

/-- The incoming-sheet transport retains the exact original coherent output name. -/
private theorem samplesAtIncoming_name {bank : Mesh.EdgeBank mesh} {entry : Entry mesh.vertices}
    {member : entry ∈ bank.entries} {coordinates : Entry.Coordinates mesh entry}
    {reversed : Bool} {first last : Fin degree.value} {time : Fraction.Rational}
    {unit : 0 ≤ time ∧ time ≤ 1} (same : first = last)
    (samples : Entry.SignedSamples budget mesh bank entry member coordinates reversed last time unit) :
    (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
      (inside := Entry.orientedTime_inside reversed unit) (samplesAtIncoming same samples)).name =
    (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
      (inside := Entry.orientedTime_inside reversed unit) samples).name := by
  cases same
  rfl

namespace QueryAt

/-- The saved whole-face bottom query agrees with the same supplied original signed edge output.

The actual entry identity and stored matchings recover the leaf sheet.
The original leaf and edge inverse banks, full samples and saved output
values are consumed directly; no signed samples are prepared again.
-/
public def bottom_edge_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (entry : Entry mesh.vertices) (entry_eq : entry = (coordinates.leaf mesh row).2.bottomEntry)
    (member : entry ∈ bank.entries) (edgeCoordinates : Entry.Coordinates mesh entry)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SideQuery budget mesh bank coordinates row 0 entry reversed incoming time unit)
    (samples : Entry.SignedSamples budget mesh bank entry member edgeCoordinates reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.geometric.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed unit) samples).name := by
  exact Faces.bottom_samples_equivalent budget mesh bank (coordinates.leaf mesh row).2 entry entry_eq member
    edgeCoordinates reversed incoming time unit (coordinates.get mesh row) query.input query.input_inside
    (leafPoint_bottom budget mesh coordinates row (entry.sourceSheet reversed incoming)
      entry entry_eq reversed time unit query)
    query.leafSamples ⟨query.geometric, query.geometric_eq_leafSamples⟩ samples

/-- The saved whole-face right query agrees with the same supplied original signed edge output.

The actual entry identity and stored matchings recover the leaf sheet.
The original leaf and edge inverse banks, full samples and saved output
values are consumed directly; no signed samples are prepared again.
-/
public def right_edge_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (entry : Entry mesh.vertices) (entry_eq : entry = (coordinates.leaf mesh row).2.rightEntry)
    (member : entry ∈ bank.entries) (edgeCoordinates : Entry.Coordinates mesh entry)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SideQuery budget mesh bank coordinates row 1 entry reversed incoming time unit)
    (samples : Entry.SignedSamples budget mesh bank entry member edgeCoordinates reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.geometric.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed unit) samples).name := by
  let faces := (coordinates.leaf mesh row).2
  let sheet := sideSheet bank coordinates row 1 entry reversed incoming
  let positive := faces.corners.bottom.targetIndex sheet
  have recovered : positive = entry.sourceSheet reversed incoming := by
    exact bottom_recovered bank coordinates row (entry.sourceSheet reversed incoming)
  have incomingSame : (if reversed then entry.matching.forward positive else positive) = incoming :=
    signed_incoming entry reversed incoming positive recovered
  let moved := samplesAtIncoming incomingSame samples
  let compared := Faces.right_samples_equivalent budget mesh bank faces entry entry_eq member edgeCoordinates
    sheet reversed time unit (coordinates.get mesh row) query.input query.input_inside
    (leafPoint_right budget mesh coordinates row sheet entry entry_eq reversed time unit query)
    query.leafSamples ⟨query.geometric, query.geometric_eq_leafSamples⟩ moved
  exact compared.transport rfl (samplesAtIncoming_name incomingSame samples)

/-- The saved whole-face top query agrees with the same supplied original signed edge output.

The actual entry identity and stored matchings recover the leaf sheet.
The original leaf and edge inverse banks, full samples and saved output
values are consumed directly; no signed samples are prepared again.
-/
public def top_edge_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (entry : Entry mesh.vertices) (entry_eq : entry = (coordinates.leaf mesh row).2.topEntry)
    (member : entry ∈ bank.entries) (edgeCoordinates : Entry.Coordinates mesh entry)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SideQuery budget mesh bank coordinates row 2 entry reversed incoming time unit)
    (samples : Entry.SignedSamples budget mesh bank entry member edgeCoordinates reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.geometric.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed unit) samples).name := by
  let faces := (coordinates.leaf mesh row).2
  let sheet := sideSheet bank coordinates row 2 entry reversed incoming
  let positive := faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet)
  have recovered : positive = entry.sourceSheet reversed incoming := by
    let target := entry.sourceSheet reversed incoming
    let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
    exact (congrArg faces.corners.right.targetIndex
      (bottom_recovered bank coordinates row (right.matching.backward target))).trans
        (right_recovered bank coordinates row target)
  have incomingSame : (if reversed then entry.matching.forward positive else positive) = incoming :=
    signed_incoming entry reversed incoming positive recovered
  let moved := samplesAtIncoming incomingSame samples
  let compared := Faces.top_samples_equivalent budget mesh bank faces entry entry_eq member edgeCoordinates
    sheet reversed time unit (coordinates.get mesh row) query.input query.input_inside
    (leafPoint_top budget mesh coordinates row sheet entry entry_eq reversed time unit query)
    query.leafSamples ⟨query.geometric, query.geometric_eq_leafSamples⟩ moved
  exact compared.transport rfl (samplesAtIncoming_name incomingSame samples)

/-- The saved whole-face left query agrees with the same supplied original signed edge output.

The actual entry identity and stored matchings recover the leaf sheet.
The original leaf and edge inverse banks, full samples and saved output
values are consumed directly; no signed samples are prepared again.
-/
public def left_edge_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (entry : Entry mesh.vertices) (entry_eq : entry = (coordinates.leaf mesh row).2.leftEntry)
    (member : entry ∈ bank.entries) (edgeCoordinates : Entry.Coordinates mesh entry)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SideQuery budget mesh bank coordinates row 3 entry reversed incoming time unit)
    (samples : Entry.SignedSamples budget mesh bank entry member edgeCoordinates reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.geometric.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed unit) samples).name := by
  let faces := (coordinates.leaf mesh row).2
  let sheet := sideSheet bank coordinates row 3 entry reversed incoming
  let positive := faces.corners.top.targetIndex
      (faces.corners.right.targetIndex (faces.corners.bottom.targetIndex sheet))
  have recovered : positive = entry.sourceSheet reversed incoming := by
    let target := entry.sourceSheet reversed incoming
    let right := bank.leafEntry coordinates.count coordinates.count_eq row 1
    let top := bank.leafEntry coordinates.count coordinates.count_eq row 2
    have lower := bottom_recovered bank coordinates row (right.matching.backward (top.matching.backward target))
    have middle := right_recovered bank coordinates row (top.matching.backward target)
    exact (congrArg (fun value => faces.corners.top.targetIndex (faces.corners.right.targetIndex value)) lower).trans
      ((congrArg faces.corners.top.targetIndex middle).trans (top_recovered bank coordinates row target))
  have incomingSame : (if reversed then entry.matching.forward positive else positive) = incoming :=
    signed_incoming entry reversed incoming positive recovered
  let moved := samplesAtIncoming incomingSame samples
  let compared := Faces.left_samples_equivalent budget mesh bank faces entry entry_eq member edgeCoordinates
    sheet reversed time unit (coordinates.get mesh row) query.input query.input_inside
    (leafPoint_left budget mesh coordinates row sheet entry entry_eq reversed time unit query)
    query.leafSamples ⟨query.geometric, query.geometric_eq_leafSamples⟩ moved
  exact compared.transport rfl (samplesAtIncoming_name incomingSame samples)

/-- Every actual four-side query displays its same retained signed base point at all stages. -/
public theorem side_point (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (side : Fin 4) (entry : Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.edgeEntries[side.val]'side.isLt)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SideQuery budget mesh bank coordinates row side entry reversed incoming time unit) :
    ∀ stage, query.input.sample stage = entry.signedPoint reversed time := by
  rcases side_cases side with rfl | rfl | rfl | rfl
  · exact leafPoint_bottom budget mesh coordinates row
      (sideSheet bank coordinates row 0 entry reversed incoming) entry entry_eq reversed time unit query
  · exact leafPoint_right budget mesh coordinates row
      (sideSheet bank coordinates row 1 entry reversed incoming) entry entry_eq reversed time unit query
  · exact leafPoint_top budget mesh coordinates row
      (sideSheet bank coordinates row 2 entry reversed incoming) entry entry_eq reversed time unit query
  · exact leafPoint_left budget mesh coordinates row
      (sideSheet bank coordinates row 3 entry reversed incoming) entry entry_eq reversed time unit query

/-- The actual bounded side selects its original whole-face/edge comparison without replacing either input.

The complete Entry equality comes from the retained exterior location.
All four cases consume the actual query, original leaf bank and supplied
signed edge sample tuple; unit clocks and sheet alignment are internal.
-/
public def side_edge_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (bank : Mesh.EdgeBank mesh) (coordinates : Coordinates mesh) (row : Fin coordinates.count)
    (side : Fin 4) (entry : Entry mesh.vertices)
    (entry_eq : entry = (coordinates.leaf mesh row).2.edgeEntries[side.val]'side.isLt)
    (member : entry ∈ bank.entries) (edgeCoordinates : Entry.Coordinates mesh entry)
    (reversed : Bool) (incoming : Fin degree.value) (time : Fraction.Rational)
    (unit : 0 ≤ time ∧ time ≤ 1)
    (query : SideQuery budget mesh bank coordinates row side entry reversed incoming time unit)
    (samples : Entry.SignedSamples budget mesh bank entry member edgeCoordinates reversed incoming time unit) :
    NamedEquivalent (CoherentNamed.ofApproximation query.geometric.toApproximation).name
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := member)
        (inside := Entry.orientedTime_inside reversed unit) samples).name := by
  rcases side with ⟨value, bound⟩
  cases value with
  | zero =>
      exact bottom_edge_equivalent budget mesh bank coordinates row entry entry_eq member
        edgeCoordinates reversed incoming time unit query samples
  | succ value =>
      cases value with
      | zero =>
          exact right_edge_equivalent budget mesh bank coordinates row entry entry_eq member
            edgeCoordinates reversed incoming time unit query samples
      | succ value =>
          cases value with
          | zero =>
              exact top_edge_equivalent budget mesh bank coordinates row entry entry_eq member
                edgeCoordinates reversed incoming time unit query samples
          | succ value =>
              cases value with
              | zero =>
                  exact left_edge_equivalent budget mesh bank coordinates row entry entry_eq member
                    edgeCoordinates reversed incoming time unit query samples
              | succ value =>
                  have impossible : False := by omega0
                  exact impossible.elim

end QueryAt

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
