module

public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Connection.AngularFrameChordSchedule
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment.HalfPlane
public import Purelib.Geometry.Rational.Plane.Turn.Differential.Chord.Curve
public import Purelib.Geometry.Surfaces.Implicit.Graph.AmbientTrim.Loop.TangentRefinement
-- The completed original raw word uses the same original half-plane fold and its endpoint law.
import Purelib.Data.List.Membership

/-! # Exact signed affine comparisons on original contact chord endpoints -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.List
open Purelib.Geometry.Rational.Box.Boundary.Curve (Axis)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- Read the actual native tangent in the same rational pair coordinates as the framed tangent. -/
@[expose] public def contactRawRay (level : Sparse Rational 2) (tag : Canonical) : Pair Rational 1 :=
  let raw := clipTangent level tag
  ⟨raw.re, raw.im⟩

/-- Read the original chosen real or imaginary coordinate of one of the actual endpoint rays. -/
@[expose] public def frameRayCoordinate (imaginary : Bool) (value : Pair Rational 1) : Rational :=
  if imaginary then value.im else value.re

/-- A genuine common coordinate half-plane for the original endpoint and calibrated rays. -/
public abbrev ContactChordPivot (level height : Sparse Rational 2) (grid : Quadrature)
    (first last : Canonical) (imaginary : Bool) : Prop :=
  let initial := frameRayCoordinate imaginary (contactRawRay level first)
  0 < initial * initial ∧
    0 < initial * frameRayCoordinate imaginary (contactRawRay level last) ∧
    0 < initial * frameRayCoordinate imaginary (contactFrameJet level height grid first).1 ∧
    0 < initial * frameRayCoordinate imaginary (contactFrameJet level height grid last).1

variable (level height : Sparse Rational 2) (grid : Quadrature) (first last : Canonical)

/-- The two exact native endpoint rays, calibrated endpoint rays, and their complete original affine scans. -/
public abbrev ContactChordSquare := Comparison.RaySquare (contactRawRay level first) (contactRawRay level last)
  (contactFrameJet level height grid first).1 (contactFrameJet level height grid last).1

namespace ContactChordSquare

/-- Build the four actual scans from one shared original strict coordinate. -/
private def ofPivot (imaginary : Bool) (paid : ContactChordPivot level height grid first last imaginary) :
    ContactChordSquare level height grid first last :=
  let a := contactRawRay level first
  let b := contactRawRay level last
  let c := (contactFrameJet level height grid first).1
  let d := (contactFrameJet level height grid last).1
  let pivot := frameRayCoordinate imaginary a
  let positive : (0 : Rational) < 1 := by decide +kernel
  Comparison.RaySquare.ofPivot positive a b c d imaginary pivot paid.1 paid.2.1 paid.2.2.1 paid.2.2.2

/-- A bounded comparison retains either four original scans or both failed coordinate conditions. -/
public abbrev Check := Sum (ContactChordSquare level height grid first last)
  (PLift (¬ ContactChordPivot level height grid first last false ∧
    ¬ ContactChordPivot level height grid first last true))

/-- Decide one strict shared coordinate for the four actual rays. -/
private def pivotDecidable (imaginary : Bool) :
    Decidable (ContactChordPivot level height grid first last imaginary) := by
  unfold ContactChordPivot
  infer_instance

/-- Try both original coordinate half-planes using the exact four original rays. -/
public def read : Check level height grid first last :=
  letI := pivotDecidable level height grid first last false
  letI := pivotDecidable level height grid first last true
  if realPaid : ContactChordPivot level height grid first last false then
    .inl (ofPivot level height grid first last false realPaid)
  else if imaginaryPaid : ContactChordPivot level height grid first last true then
    .inl (ofPivot level height grid first last true imaginaryPaid)
  else .inr ⟨realPaid, imaginaryPaid⟩

end ContactChordSquare

namespace ContactArcSchedule

variable {level : Sparse Rational 2} {source} {cell : ClipCell level source} {contactDepth : Nat}
variable {piece : ContactPiece cell contactDepth} {clock : piece.Clock}
variable {clockDepth rootDepth terminalDepth terminalRoot : Nat}
variable (saved : ContactArcSchedule piece clock clockDepth rootDepth terminalDepth terminalRoot)

/-- Include the original terminal finish explicitly in the same exact ordered sample word. -/
@[expose] public def chordInteriorTags : List Canonical := saved.interiorTags ++ [saved.terminal.finish.midpointTag]

/-- The terminal finish and every original left sample retain the actual original contact box. -/
public theorem chordInteriorTags_inside {tag : Canonical} (member : tag ∈ saved.chordInteriorTags) :
    cell.sample.box.Contains tag := by
  rcases Membership.mem_append.mp member with initial | terminal
  · exact saved.interiorTags_inside initial
  · have same := Membership.mem_singleton.mp terminal
    subst tag
    exact saved.terminal.finish.midpointTag_inside (clock := clock)
      ⟨clock.ordered.trans (saved.terminal.within.1.trans saved.terminal.span.valid), saved.terminal.within.2⟩

/-- Count the complete raw word used by the genuine affine segments, including both original port connectors. -/
public def chordTangentCut : Int :=
  cuts (piece.port false).axis.other (clipTangent level (piece.port true).tag)
    (clipTangent level (piece.port false).tag) (saved.chordInteriorTags.map (clipTangent level))

/-- Adding the genuine terminal finish preserves the exact cut of the original raw arc. -/
public theorem chordTangentCut_eq : saved.chordTangentCut = (contactTangentCover piece).crossings := by
  let first := (piece.port false).tag
  have inside := piece.port_point_inside false (piece.port false).midpoint_inside
  rw [contactTangentCover_cut]
  exact cuts_eq (piece.port false).axis.other piece.forwardClock _ _ _
    (contactTangent_entry_pos piece first inside) (fun ray member => by
      obtain ⟨tag, belongs, rfl⟩ := Map.mem_map.mp member
      exact contactTangent_entry_pos piece tag (saved.chordInteriorTags_inside belongs))

end ContactArcSchedule

end Purelib.Geometry.Surfaces.Implicit.Graph
