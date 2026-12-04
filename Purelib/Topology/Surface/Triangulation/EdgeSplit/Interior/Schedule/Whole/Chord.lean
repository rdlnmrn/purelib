module

public import Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search

/-! # Check a final paired chord against its original face descendants -/

namespace Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole

open Purelib.Data.List
open Purelib.Topology.Polygon

universe u

variable {Point : Type u} {vertices faces : Nat} {owner : Stokes.Triangulation vertices faces}
  {sourceGluing : Gluing owner} {checked : Incidence sourceGluing} {points : Fin vertices → Point}
  {request : Fin owner.internalEdges.length → Option Point} {face : Fin faces}

/-- The directed slot has the exact requested labels and both occurrences over the same original face. -/
@[expose] public def ChordFits (run : Whole checked points request) (face : Fin faces)
    (first last : Fin run.triangulation.1) (pair : Fin run.triangulation.2.2.internalEdges.length)
    (side : Bool) : Prop :=
  let slot : Slot run.triangulation.2.2 := .interior pair side
  let opposite : Slot run.triangulation.2.2 := .interior pair (!side)
  slot.edge.start = first ∧ slot.edge.finish = last ∧
    run.faceParent (run.incidence.corner slot).face = face ∧
    run.faceParent (run.incidence.corner opposite).face = face

/-- All target chord placement tests are exact finite index equalities. -/
instance (run : Whole checked points request) (face : Fin faces) (first last : Fin run.triangulation.1)
    (pair : Fin run.triangulation.2.2.internalEdges.length) (side : Bool) :
    Decidable (ChordFits run face first last pair side) := by
  unfold ChordFits
  infer_instance

set_option genInjectivity false in
/-- An exact final paired edge for the indicated original face chord. -/
public structure ChordEdge (run : Whole checked points request) (face : Fin faces)
    (first last : Fin run.triangulation.1) where
  /-- The bounded internal edge of the actual final triangulation. -/
  pair : Fin run.triangulation.2.2.internalEdges.length
  /-- Its direction from the first requested vertex to the last one. -/
  side : Bool
  /-- Both exact labels and both actual incidence parents agree. -/
  fits : ChordFits run face first last pair side

/-- The final paired edge reads the exact scheduled positions at both original chord endpoint labels. -/
public theorem ChordEdge.endpoint_points {run : Whole checked points request} {first last : Fin run.triangulation.1}
    (saved : ChordEdge run face first last) :
    let edge := (Slot.interior saved.pair saved.side : Slot run.triangulation.2.2).edge
    run.point edge.start = run.point first ∧ run.point edge.finish = run.point last :=
  ⟨congrArg run.point saved.fits.1, congrArg run.point saved.fits.2.1⟩

set_option genInjectivity false in
/-- A finite exact lookup for an original face's chord in the actual endpoint. -/
public inductive ChordLookup (run : Whole checked points request) (face : Fin faces)
    (first last : Fin run.triangulation.1) where
  /-- The actual final edge and its original face readbacks. -/
  | found (edge : ChordEdge run face first last)
  /-- Every actual final paired occurrence failed the indicated chord test. -/
  | missing (different : ∀ pair side, ¬ ChordFits run face first last pair side)

/-- Find and check a final directed chord edge using the actual ordered final paired index bank. -/
public def checkChord (run : Whole checked points request) (face : Fin faces)
    (first last : Fin run.triangulation.1) :
    ChordLookup run face first last := by
  let pairs := List.ofFn (fun pair : Fin run.triangulation.2.2.internalEdges.length => pair)
  let accepts (pair : Fin run.triangulation.2.2.internalEdges.length) : Bool :=
    decide (ChordFits run face first last pair false ∨ ChordFits run face first last pair true)
  match selected : pairs.find? accepts with
  | none =>
    refine .missing (fun pair side fits => ?_)
    have absent := Search.find?_eq_none.mp selected pair
      (OfFn.Basic.mem_ofFn.mpr ⟨pair, rfl⟩)
    have either : ChordFits run face first last pair false ∨ ChordFits run face first last pair true :=
      Bool.casesOn side (fun proof => Or.inl proof) (fun proof => Or.inr proof) fits
    have present : accepts pair = true := decide_eq_true either
    have contradiction := absent.symm.trans present
    cases contradiction
  | some pair =>
    have acceptsPair : accepts pair = true := Search.find?_eq_some_accepts_certificate selected
    have either : ChordFits run face first last pair false ∨ ChordFits run face first last pair true :=
      of_decide_eq_true acceptsPair
    if firstFits : ChordFits run face first last pair false then
      exact .found ⟨pair, false, firstFits⟩
    else
      exact .found ⟨pair, true, either.resolve_left firstFits⟩

end Purelib.Topology.Surface.Triangulation.EdgeSplit.Interior.Schedule.Whole
