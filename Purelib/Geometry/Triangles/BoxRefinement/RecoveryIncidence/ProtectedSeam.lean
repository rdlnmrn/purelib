module

public import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.SeamCoverage
-- Follow the original terminal readbacks in the retained iteration.
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIncidence.Iteration
import Purelib.Geometry.Triangles.BoxRefinement.RecoveryIteration

/-! # Protected indexed seams in recovery

The noncrossing hypothesis applies to the coordinates of the original indexed
occurrences, while the flip transport retains their actual slots.
-/

public section

namespace Purelib.Geometry.Triangles.BoxRefinement

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A side whose coordinates do not cross the target survives a crossing flip.

Both removed slots are excluded, including the reverse orientation of the
selected diagonal. The conclusion concerns the original indexed occurrence.
-/
theorem IndexedSeamPair.protected_sideSurvives {faces : List CoordinateTriangle}
    (pair : IndexedSeamPair faces) (side : IndexedSide faces)
    (first last a b : Canonical)
    (coordinates : sourceCoordinates faces side.val = (a, b))
    (clear : ¬ StrictEdgeCrossing first last a b)
    (crossing : StrictEdgeCrossing first last pair.first pair.last) :
    pair.SideSurvives side := by
  apply (pair.sideSurvives_iff side).mpr
  have reverseFace : faces[pair.reverseSide.val.source.val]'pair.reverseSide.val.source.isLt = pair.pair.left.face := by
    rw [pair.reverseSide_source]
    exact pair.originalLeft_face
  have forwardFace :
      faces[pair.forwardSide.val.source.val]'pair.forwardSide.val.source.isLt = pair.pair.right.face := by
    rw [pair.forwardSide_source]
    exact pair.originalRight_face
  have reverse : sourceCoordinates faces pair.reverseSide.val = (pair.last, pair.first) :=
    pair.reverseSide.coordinates.trans ((congrArg (fun face => coordinateSide face pair.reverseSide.val.first)
      reverseFace).trans pair.reverseSide_faceCoordinates)
  have forward : sourceCoordinates faces pair.forwardSide.val = (pair.first, pair.last) :=
    pair.forwardSide.coordinates.trans ((congrArg (fun face => coordinateSide face pair.forwardSide.val.first)
      forwardFace).trans pair.forwardSide_faceCoordinates)
  have reverseCrossing : StrictEdgeCrossing first last pair.last pair.first := by
    obtain ⟨value, strict⟩ := crossing
    exact ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
  constructor
  · intro same
    have reads := congrArg (fun s : IndexedSide faces => sourceCoordinates faces s.val) same
    rw [coordinates, reverse] at reads
    cases reads
    exact clear reverseCrossing
  · intro same
    have reads := congrArg (fun s : IndexedSide faces => sourceCoordinates faces s.val) same
    rw [coordinates, forward] at reads
    cases reads
    exact clear crossing

/-- Both slots of a protected seam survive an actual matched recovery flip.

The output is the transport of the supplied seam and belongs to the flip's
cached output bank. No partner is reconstructed from coordinate equality.
-/
theorem RecoverySelection.protected_seam_flip
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (bank : retained.CurrentBank faces) (selected : CyclicIndexedSeam faces)
    (direction : Bool) (matched : selection.SeamMatch selected direction)
    (seam : CyclicIndexedSeam faces) (member : seam ∈ bank.seams)
    (a b : Canonical) (coordinates : sourceCoordinates faces seam.first.val = (a, b))
    (clear : ¬ StrictEdgeCrossing first last a b) :
    let pair := RecoverySelection.SeamMatch.pair selection selected direction matched
    ∃ firstSide : pair.SideSurvives seam.first, ∃ secondSide : pair.SideSurvives seam.second,
      seam.flip pair firstSide secondSide ∈ (bank.flip pair).bank.seams := by
  let pair := RecoverySelection.SeamMatch.pair selection selected direction matched
  have crossed : StrictEdgeCrossing first last pair.first pair.last := by
    cases direction <;> exact selection.strictCrossing
  have reverseClear : ¬ StrictEdgeCrossing first last b a := by
    intro crossing
    obtain ⟨value, strict⟩ := crossing
    exact clear ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
  have reverseCoordinates : sourceCoordinates faces seam.second.val = (b, a) := by
    have opposite := seam.val.property.1
    change sourceCoordinates faces seam.second.val =
      (sourceCoordinates faces seam.first.val).swap at opposite
    rw [coordinates] at opposite
    exact opposite
  have firstSide := pair.protected_sideSurvives seam.first first last a b coordinates clear crossed
  have secondSide := pair.protected_sideSurvives seam.second first last b a
    reverseCoordinates reverseClear crossed
  exact ⟨firstSide, secondSide, bank.flip_seam_mem pair seam member firstSide secondSide⟩

/-- An indexed seam in a current bank with its first ordered coordinate reading. -/
abbrev CyclicIndexedSeam.Protected
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} (bank : retained.CurrentBank faces) (a b : Canonical) :=
  {seam : CyclicIndexedSeam faces // seam ∈ bank.seams ∧
    sourceCoordinates faces seam.first.val = (a, b)}

/-- Transport a protected entry along equality of banks on the same faces. -/
@[expose] def CyclicIndexedSeam.Protected.castBank
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {bank other : retained.CurrentBank faces}
    {a b : Canonical} (same : bank = other) (seed : CyclicIndexedSeam.Protected bank a b) :
    CyclicIndexedSeam.Protected other a b := same ▸ seed

/-- Transport a protected entry along equality of its face lists. -/
def CyclicIndexedSeam.Protected.castFaces
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces other : List CoordinateTriangle} (same : faces = other)
    {bank : retained.CurrentBank faces} {a b : Canonical} (seed : CyclicIndexedSeam.Protected bank a b) :
    CyclicIndexedSeam.Protected (same ▸ bank) a b := by
  cases same
  exact seed

/-- Transport a protected bank entry through a crossing flip.

The output is the actual flip image of both slots, with membership in the
cached output bank and the original ordered coordinate reading.
-/
@[expose] def CyclicIndexedSeam.Protected.flip
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {bank : retained.CurrentBank faces}
    {a b first last : Canonical} (seed : CyclicIndexedSeam.Protected bank a b)
    (pair : IndexedSeamPair faces) (clear : ¬ StrictEdgeCrossing first last a b)
    (crossed : StrictEdgeCrossing first last pair.first pair.last) :
    CyclicIndexedSeam.Protected (bank.flip pair).bank a b := by
  have reverseClear : ¬ StrictEdgeCrossing first last b a := by
    intro crossing
    obtain ⟨value, strict⟩ := crossing
    exact clear ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
  have reverseCoordinates : sourceCoordinates faces seed.val.second.val = (b, a) := by
    have opposite := seed.val.val.property.1
    change sourceCoordinates faces seed.val.second.val =
      (sourceCoordinates faces seed.val.first.val).swap at opposite
    rw [seed.property.2] at opposite
    exact opposite
  let firstSide := pair.protected_sideSurvives seed.val.first first last a b seed.property.2 clear crossed
  let secondSide := pair.protected_sideSurvives seed.val.second first last b a
    reverseCoordinates reverseClear crossed
  refine ⟨seed.val.flip pair firstSide secondSide,
    bank.flip_seam_mem pair seed.val seed.property.1 firstSide secondSide, ?_⟩
  rw [seed.val.flip_first pair firstSide secondSide]
  exact (pair.flipSide_coordinates seed.val.first firstSide).symm.trans seed.property.2

/-- Both output slots are the actual flip images of the original ordered slots. -/
theorem CyclicIndexedSeam.Protected.flip_slots
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} {retained : work.OriginalIncidenceWork}
    {faces : List CoordinateTriangle} {bank : retained.CurrentBank faces}
    {a b first last : Canonical} (seed : CyclicIndexedSeam.Protected bank a b)
    (pair : IndexedSeamPair faces) (clear : ¬ StrictEdgeCrossing first last a b)
    (crossed : StrictEdgeCrossing first last pair.first pair.last) :
    ∃ firstSide : pair.SideSurvives seed.val.first, ∃ secondSide : pair.SideSurvives seed.val.second,
      (seed.flip pair clear crossed).val.first = pair.flipSide seed.val.first firstSide ∧
      (seed.flip pair clear crossed).val.second = pair.flipSide seed.val.second secondSide := by
  have reverseClear : ¬ StrictEdgeCrossing first last b a := by
    intro crossing
    obtain ⟨value, strict⟩ := crossing
    exact clear ⟨value.reverseSecond, value.reverseSecond_strict strict⟩
  have reverseCoordinates : sourceCoordinates faces seed.val.second.val = (b, a) := by
    have opposite := seed.val.val.property.1
    change sourceCoordinates faces seed.val.second.val =
      (sourceCoordinates faces seed.val.first.val).swap at opposite
    rw [seed.property.2] at opposite
    exact opposite
  let firstSide := pair.protected_sideSurvives seed.val.first first last a b seed.property.2 clear crossed
  let secondSide := pair.protected_sideSurvives seed.val.second first last b a
    reverseCoordinates reverseClear crossed
  refine ⟨firstSide, secondSide, ?_, ?_⟩
  all_goals unfold CyclicIndexedSeam.Protected.flip
  · exact seed.val.flip_first pair _ _
  · exact seed.val.flip_second pair _ _

/-- The actual matched pair retains the selected crossing in its own coordinates. -/
theorem RecoverySelection.SeamMatch.pair_strictCrossing
    {faces : List CoordinateTriangle} {first last : Canonical}
    (selection : RecoverySelection (recoveryCandidates faces first last))
    (seam : CyclicIndexedSeam faces) (direction : Bool) (matched : selection.SeamMatch seam direction) :
    StrictEdgeCrossing first last (pair selection seam direction matched).first
      (pair selection seam direction matched).last := by
  cases direction <;> exact selection.strictCrossing

/-- Protected entries carried by each matched step of a retained iteration trace.

Each entry is identified with the actual transport of its predecessor through
the cached flip. An unmatched search stops here with its original trace intact.
-/
@[expose] def RecoveryIteration.BankTrace.Protected
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) :
    {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    (run : RecoveryIteration triangle first last faces previous) →
    (bank : retained.CurrentBank faces) → run.BankTrace retained bank →
    CyclicIndexedSeam.Protected bank a b → Type
  | _, _, .zero .., _, _, _ | _, _, .exhausted .., _, _, _ => Unit
  | _, _, .recovered _ selection .., bank, trace, seed =>
    match trace with
    | ⟨_, ⟨.inr _, _⟩, _⟩ => Unit
    | ⟨_, ⟨.inl found, _⟩, flipped⟩ =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      let bankSame := congrArg (fun data => data.bank) flipped.property
      let output := ((seed.flip pair clear
        (RecoverySelection.SeamMatch.pair_strictCrossing selection seam found.val.2 found.property)).castBank
          bankSame.symm).castFaces same
      {result : CyclicIndexedSeam.Protected (same ▸ flipped.val.bank) a b // result = output}
  | _, _, .clear _ selection _ _ _ next, bank, trace, seed =>
    match trace with
    | ⟨_, ⟨.inr _, _⟩, _⟩ => Unit
    | ⟨_, ⟨.inl found, _⟩, flipped, later⟩ =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      let bankSame := congrArg (fun data => data.bank) flipped.property
      let output := ((seed.flip pair clear
        (RecoverySelection.SeamMatch.pair_strictCrossing selection seam found.val.2 found.property)).castBank
          bankSame.symm).castFaces same
      Σ result : {result : CyclicIndexedSeam.Protected (same ▸ flipped.val.bank) a b // result = output},
        Protected retained clear next (same ▸ flipped.val.bank) later result.val

/-- Follow the actual iteration trace while carrying the supplied protected entry. -/
def RecoveryIteration.BankTrace.protect
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) :
    {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    (run : RecoveryIteration triangle first last faces previous) →
    (bank : retained.CurrentBank faces) → (trace : run.BankTrace retained bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
      RecoveryIteration.BankTrace.Protected retained clear run bank trace seed
  | _, _, .zero .., _, _, _ | _, _, .exhausted .., _, _, _ => ()
  | _, _, .recovered _ selection .., bank, trace, seed =>
    match trace with
    | ⟨_, ⟨.inr _, _⟩, _⟩ => ()
    | ⟨_, ⟨.inl found, _⟩, flipped⟩ =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      let bankSame := congrArg (fun data => data.bank) flipped.property
      ⟨((seed.flip pair clear
        (RecoverySelection.SeamMatch.pair_strictCrossing selection seam found.val.2 found.property)).castBank
          bankSame.symm).castFaces same, rfl⟩
  | _, _, .clear _ selection _ _ _ next, bank, trace, seed =>
    match trace with
    | ⟨_, ⟨.inr _, _⟩, _⟩ => ()
    | ⟨_, ⟨.inl found, _⟩, flipped, later⟩ =>
      let seam := bank.seams[found.val.1.val]'found.val.1.isLt
      let pair := RecoverySelection.SeamMatch.pair selection seam found.val.2 found.property
      let same := RecoverySelection.SeamMatch.pair_flippedFaces selection seam found.val.2 found.property
      let bankSame := congrArg (fun data => data.bank) flipped.property
      let output := ((seed.flip pair clear
        (RecoverySelection.SeamMatch.pair_strictCrossing selection seam found.val.2 found.property)).castBank
          bankSame.symm).castFaces same
      ⟨⟨output, rfl⟩, protect retained clear next (same ▸ flipped.val.bank) later output⟩

/-- A complete iteration bank trace has a protected terminal entry.

The entry comes from the supplied protected trace. A missing terminal bank is
left to the original trace's finite unmatched-search result.
-/
def RecoveryIteration.BankTrace.Protected.terminal
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {first last a b : Canonical} (clear : ¬ StrictEdgeCrossing first last a b) :
    {faces : List CoordinateTriangle} → {previous : Refinement triangle faces} →
    (run : RecoveryIteration triangle first last faces previous) →
    (bank : retained.CurrentBank faces) → (trace : run.BankTrace retained bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    RecoveryIteration.BankTrace.Protected retained clear run bank trace seed →
    ∀ output : retained.CurrentBank run.terminal.faces,
      RecoveryIteration.BankTrace.terminalBank retained run bank trace = some output →
      CyclicIndexedSeam.Protected output a b
  | _, _, .zero .., _, _, seed, _, _, same
  | _, _, .exhausted .., _, _, seed, _, _, same => by
    cases same
    exact seed
  | _, _, .recovered _ _ .., _, trace, _, certificate, output, same => by
    match trace, certificate with
    | ⟨_, ⟨.inr _, _⟩, _⟩, _ => cases same
    | ⟨_, ⟨.inl _, _⟩, _⟩, entry =>
      cases same
      exact entry.val
  | _, _, .clear _ _ _ _ _ next, _, trace, _, certificate, output, same => by
    match trace, certificate with
    | ⟨_, ⟨.inr _, _⟩, _⟩, _ => cases same
    | ⟨_, ⟨.inl _, _⟩, _, later⟩, ⟨entry, rest⟩ =>
      rw [RecoveryIteration.BankTrace.terminalBank] at same
      exact terminal retained clear next _ later entry.val rest output same

/-- Protected entries along the actual bank trace of an ordered recovery sequence.

Each visited iteration retains its protected path. A continued stage consumes
the exact terminal bank stored by the original sequence trace; an unmatched
stage stops without making a claim about later targets.
-/
@[expose] def RecoverySequence.BankTrace.Protected
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {a b : Canonical} :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) →
    (∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 a b) →
    (bank : retained.CurrentBank faces) → sequence.BankTrace retained bank →
    CyclicIndexedSeam.Protected bank a b → Type
  | _, _, _, .nil _, _, _, _, _ => Unit
  | _, _, _, @RecoverySequence.stopped _ first last _ _ _ run _ _ _, clear, bank, trace, seed =>
    RecoveryIteration.BankTrace.Protected retained (clear (first, last) List.mem_cons_self)
      run bank trace seed
  | _, _, _, @RecoverySequence.cons _ first last _ _ _ run _ same _ tail, clear, bank, trace, seed =>
    match trace with
    | ⟨iteration, ⟨none, _⟩, _⟩ =>
      RecoveryIteration.BankTrace.Protected retained (clear (first, last) List.mem_cons_self)
        run bank iteration seed
    | ⟨iteration, ⟨some output, bankSame⟩, later⟩ =>
      Σ path : RecoveryIteration.BankTrace.Protected retained (clear (first, last) List.mem_cons_self)
          run bank iteration seed,
        let entry := path.terminal retained (clear (first, last) List.mem_cons_self)
          run bank iteration seed output bankSame.symm
        let moved := entry.castFaces (congrArg RecoveryIteration.Terminal.faces same.symm)
        Protected retained tail (fun target member => clear target (List.mem_cons_of_mem _ member))
          _ later moved

/-- Follow every visited iteration of the supplied sequence bank trace. -/
def RecoverySequence.BankTrace.protect
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {a b : Canonical} :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) →
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 a b) →
    (bank : retained.CurrentBank faces) → (trace : sequence.BankTrace retained bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
      RecoverySequence.BankTrace.Protected retained sequence clear bank trace seed
  | _, _, _, .nil _, _, _, _, _ => ()
  | _, _, _, @RecoverySequence.stopped _ first last _ _ _ run _ _ _, clear, bank, trace, seed =>
    RecoveryIteration.BankTrace.protect retained (clear (first, last) List.mem_cons_self)
      run bank trace seed
  | _, _, _, @RecoverySequence.cons _ first last _ _ _ run _ same _ tail, clear, bank, trace, seed =>
    match trace with
    | ⟨iteration, ⟨none, _⟩, _⟩ =>
      RecoveryIteration.BankTrace.protect retained (clear (first, last) List.mem_cons_self)
        run bank iteration seed
    | ⟨iteration, ⟨some output, bankSame⟩, later⟩ =>
      let path := RecoveryIteration.BankTrace.protect retained (clear (first, last) List.mem_cons_self)
        run bank iteration seed
      let entry := path.terminal retained (clear (first, last) List.mem_cons_self)
        run bank iteration seed output bankSame.symm
      let moved := entry.castFaces (congrArg RecoveryIteration.Terminal.faces same.symm)
      ⟨path, protect retained tail (fun target member => clear target (List.mem_cons_of_mem _ member))
        _ later moved⟩

/-- Read the protected entry in the sequence's actual final bank.

The equality certifies that the retained bank trace reached its final bank;
an unmatched search keeps its original finite obstruction instead.
-/
def RecoverySequence.BankTrace.Protected.final
    {lines : List (Canonical × Canonical)} {triangle : CoordinateTriangle}
    {work : LineSequence lines [triangle]} (retained : work.OriginalIncidenceWork)
    {a b : Canonical} :
    {targets : List (Canonical × Canonical)} → {faces : List CoordinateTriangle} →
    {previous : Refinement triangle faces} →
    (sequence : RecoverySequence triangle targets faces previous) →
    (clear : ∀ target ∈ targets, ¬ StrictEdgeCrossing target.1 target.2 a b) →
    (bank : retained.CurrentBank faces) → (trace : sequence.BankTrace retained bank) →
    (seed : CyclicIndexedSeam.Protected bank a b) →
    RecoverySequence.BankTrace.Protected retained sequence clear bank trace seed →
    ∀ output : retained.CurrentBank sequence.faces,
      RecoverySequence.BankTrace.finalBank retained sequence bank trace = some output →
      CyclicIndexedSeam.Protected output a b
  | _, _, _, .nil _, _, _, _, seed, _, _, same => by
    cases same
    exact seed
  | _, _, _, @RecoverySequence.stopped _ first last _ _ _ run _ terminalSame _,
      clear, bank, trace, seed, path, output, finalSame => by
    match bankResult : RecoveryIteration.BankTrace.terminalBank retained run bank trace with
    | none =>
      rw [RecoverySequence.BankTrace.finalBank, bankResult] at finalSame
      cases finalSame
    | some terminalBank =>
      let entry := path.terminal retained (clear (first, last) List.mem_cons_self)
        run bank trace seed terminalBank bankResult
      let moved := entry.castFaces (congrArg RecoveryIteration.Terminal.faces terminalSame.symm)
      rw [RecoverySequence.BankTrace.finalBank, bankResult] at finalSame
      cases finalSame
      exact moved
  | _, _, _, @RecoverySequence.cons _ first last _ _ _ run _ terminalSame _ tail,
      clear, bank, trace, seed, certificate, output, finalSame => by
    match trace, certificate with
    | ⟨_, ⟨none, _⟩, _⟩, _ =>
      rw [RecoverySequence.BankTrace.finalBank] at finalSame
      cases finalSame
    | ⟨iteration, ⟨some intermediate, bankSame⟩, later⟩, ⟨path, rest⟩ =>
      let entry := path.terminal retained (clear (first, last) List.mem_cons_self)
        run bank iteration seed intermediate bankSame.symm
      let moved := entry.castFaces (congrArg RecoveryIteration.Terminal.faces terminalSame.symm)
      rw [RecoverySequence.BankTrace.finalBank] at finalSame
      exact final retained tail (fun target member => clear target (List.mem_cons_of_mem _ member))
        _ later moved rest output finalSame

end Purelib.Geometry.Triangles.BoxRefinement
