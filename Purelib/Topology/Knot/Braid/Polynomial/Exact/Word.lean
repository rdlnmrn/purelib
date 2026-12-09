module
import Purelib.Data.List.Flatten
import Purelib.Data.List.Append

import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Knot.Braid.Word.Basic
import Purelib.Topology.Knot.Braid.Basic
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.GaussianInt.Basic
import Purelib.Data.List.Map
import Purelib.Polynomial.Dense.Gaussian.Split.Lattice
public import Purelib.Topology.Knot.Braid.Polynomial.Exact.Elementary
import Purelib.Topology.Knot.Braid.Polynomial.Exact.Vertices
import Purelib.Polynomial.Dense.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.QuotientFreeOmega
meta import Purelib.Elab.ConstructiveInjectivity

open Purelib.Data

open Purelib.Data.Fin

open Purelib.Data.List

open Purelib.Polynomial.Dense.Gaussian.Basic

open Purelib.Polynomial.Dense.Gaussian.Split

open Purelib.Polynomial.Dense.Gaussian.Split.Lattice

open Purelib.Topology.Knot

open Purelib.Topology.Knot.Braid.Polynomial.Exact

section
public section

/-!
# Exact split polynomial loops and geometric Artin cells

This file supplies the elementary polynomial loops required by the finite
braid-group theorem.  The model is deliberately exact: every vertex is a
monic Gaussian-rational polynomial displayed as the finite product of its
linear factors.  Pairwise distinct integer lattice roots are an explicit
simple-root certificate, so no root approximation or completed
configuration space is used.

The elementary loop for `sigma_i` moves the roots at the two adjacent real
positions to a common rational projection coordinate, separates them at
heights `-1` and `1`, and returns them in exchanged owner order.  Reversing
the height order realizes the inverse generator.  Cancellation, disjoint
commutation, and the three-strand Artin relation carry concrete finite
coefficient-space cells: respectively a backtracking midpoint, a four-root
simultaneous midpoint, and a collision-free triple-projection vertex.
-/

namespace Purelib.Topology.Knot.Braid.Polynomial.Exact.Word

/-! ## Exact realization of arbitrary finite words -/

/-- The four noninitial vertices contributed by one generator excursion. -/
@[expose] def excursionVertices {strands : Nat}
    (generator : Braid.Generator strands) : List (Lattice.Vertex strands) :=
  [Vertices.approachVertex generator, Vertices.crossingVertex generator,
    Vertices.approachVertex generator.reverse, Vertices.baseVertex strands]

/-- Concatenate the exact coefficient excursions for a displayed word. -/
@[expose] def wordVertices {strands : Nat} (word : Braid.Word
  strands) :
    List (Lattice.Vertex strands) :=
  Vertices.baseVertex strands :: word.flatMap excursionVertices

/-- Concatenate the explicit persistent-owner tracks, omitting the repeated base point at each join. -/
@[expose] def wordOwnerTrack {strands : Nat} :
    Braid.Word strands → Fin strands → List GaussianInt.LatticePoint
  | [], startPosition => [Vertices.baseRoot startPosition]
  | generator :: remaining, startPosition =>
      (Elementary.ownerTrack generator startPosition).dropLast ++
        wordOwnerTrack remaining
          (generator.permutation.forward startPosition)

/-- The empty original braid word retains only the owner's initial base root. -/
@[simp] theorem wordOwnerTrack_nil {strands : Nat}
    (startPosition : Fin strands) :
    wordOwnerTrack [] startPosition = [Vertices.baseRoot
      startPosition] := rfl

/-- One original elementary track contributes four points after omitting its final join point. -/
@[simp] theorem ownerTrack_dropLast_length {strands : Nat}
    (generator : Braid.Generator strands) (startPosition : Fin strands) :
    (Elementary.ownerTrack generator startPosition).dropLast.length = 4 := rfl

/-- The original owner track has four points per generator plus its retained endpoint. -/
@[simp] theorem wordOwnerTrack_length {strands : Nat}
    (word : Braid.Word strands) (startPosition : Fin strands) :
    (wordOwnerTrack word startPosition).length = 4 * word.length + 1
      := by
  induction word generalizing startPosition with
  | nil => rfl
  | cons generator remaining inductionHypothesis =>
      rw [wordOwnerTrack, List.Append.length_append, ownerTrack_dropLast_length,
        inductionHypothesis]
      simp only [List.length_cons, -eq_self, -iff_self]
      omega

/-- Every original word owner track contains its initial point. -/
theorem wordOwnerTrack_nonempty {strands : Nat}
    (word : Braid.Word strands) (startPosition : Fin strands) :
    wordOwnerTrack word startPosition ≠ [] := by
  intro empty
  have lengthPositive : 0 < (wordOwnerTrack word startPosition).length := by
    rw [wordOwnerTrack_length]
    omega
  rw [empty] at lengthPositive
  exact (Nat.lt_irrefl 0 lengthPositive).elim

/-- The original word owner track starts at its supplied base root. -/
@[simp] theorem wordOwnerTrack_head {strands : Nat}
    (word : Braid.Word strands) (startPosition : Fin strands) :
    (wordOwnerTrack word startPosition).head? =
      some (Vertices.baseRoot startPosition) := by
  cases word with
  | nil => rfl
  | cons generator remaining => rfl

/-- The original word owner track finishes at the base root selected by the executable word permutation. -/
@[simp] theorem wordOwnerTrack_finish {strands : Nat}
    (word : Braid.Word strands) (startPosition : Fin strands) :
    (wordOwnerTrack word startPosition).getLast? =
      some (Vertices.baseRoot (word.permutation.forward startPosition)) := by
  induction word generalizing startPosition with
  | nil => rfl
  | cons generator remaining inductionHypothesis =>
      rw [wordOwnerTrack,
        List.Append.getLast_append_nonempty
          (Elementary.ownerTrack generator startPosition).dropLast
          (wordOwnerTrack_nonempty remaining
            (generator.permutation.forward startPosition)),
        inductionHypothesis]
      rfl

/-- Every polynomial of the canonical word vertex excursion is monic of degree equal to the strand count. -/
theorem wordVertices_monic {strands : Nat} (word : Braid.Word strands) :
    ∀ polynomial ∈ (wordVertices word).map Vertex.polynomial,
      polynomial.natDegree = strands ∧ polynomial.leadingCoeff = 1 := by
  intro polynomial membership
  have membership := Map.mem_map.mp membership
  obtain ⟨vertex, _, rfl⟩ := membership
  exact ⟨Vertex.polynomial_natDegree vertex, Vertex.polynomial_leadingCoeff vertex⟩

/-- The canonical word coefficient excursion begins and ends at the same base polynomial. -/
theorem wordVertices_closed {strands : Nat} (word : Braid.Word strands) :
    ((wordVertices word).map Vertex.polynomial).head? =
      ((wordVertices word).map Vertex.polynomial).getLast? := by
  have lastCoefficient : ∀ (retained : Braid.Word strands), retained ≠ [] →
      ((retained.flatMap excursionVertices).map Vertex.polynomial).getLast? =
        some (Vertices.baseVertex strands).polynomial := by
    intro retained nonempty
    induction retained with
    | nil => exact False.elim (nonempty rfl)
    | cons generator remaining ih =>
        change ((excursionVertices generator ++ remaining.flatMap excursionVertices).map
          Vertex.polynomial).getLast? = _
        rw [List.Map.map_append]
        cases remaining with
        | nil => rfl
        | cons next tail =>
            rw [List.Append.getLast_append_nonempty _ (by
              change (_ :: _) ≠ []
              intro impossible
              cases impossible)]
            exact ih (by intro impossible; cases impossible)
  cases word with
  | nil => rfl
  | cons generator remaining =>
      change some (Vertices.baseVertex strands).polynomial =
        ([(Vertices.baseVertex strands).polynomial] ++
          (((generator :: remaining).flatMap excursionVertices).map Vertex.polynomial)).getLast?
      rw [List.Append.getLast_append_nonempty _ (by
        change (_ :: _) ≠ []
        intro impossible
        cases impossible)]
      exact (lastCoefficient _ (by intro impossible; cases impossible)).symm

set_option genInjectivity false in
/-- Exact polynomial, monicity, closure, word-extraction and owner-track endpoint laws for `RealizedLoop`. -/
structure RealizedLoopLaws {strands : Nat} (word : Braid.Word strands)
    (vertices : List (Lattice.Vertex strands))
    (coefficientVertices : List ExactPolynomialLoops.GaussianPolynomial)
    (ownerTransport : Data.Fin.Bijection strands strands)
    (ownerTracks : Fin strands → List GaussianInt.LatticePoint)
    (extractedWord : Braid.Word strands) : Prop where
  /-- The coefficient vertices are the exact split polynomials of the retained lattice vertices. -/
  coefficients_eq : coefficientVertices = vertices.map Vertex.polynomial
  /-- Every coefficient vertex is monic of degree equal to the strand count. -/
  vertices_monic : ∀ polynomial ∈ coefficientVertices,
    polynomial.natDegree = strands ∧ polynomial.leadingCoeff = 1
  /-- The coefficient loop starts and ends at the same base polynomial. -/
  closed : coefficientVertices.head? = coefficientVertices.getLast?
  /-- The extracted word matches the requested word. -/
  extractedWord_eq : extractedWord = word
  /-- The owner transport matches the word's executable permutation. -/
  ownerTransport_eq : ownerTransport = word.permutation
  /-- Every persistent owner track starts at its original base root. -/
  ownerTrack_start : ∀ startPosition : Fin strands,
    (ownerTracks startPosition).head? = some (Vertices.baseRoot startPosition)
  /-- Every persistent owner track ends at its transported base root. -/
  ownerTrack_finish : ∀ startPosition : Fin strands,
    (ownerTracks startPosition).getLast? =
      some (Vertices.baseRoot (ownerTransport.forward startPosition))

set_option genInjectivity false in
/-- A completely explicit rational polynomial loop realizing a finite Artin word. Every coefficient row is computed from
a pairwise-distinct root table, and the persistent owner transport is executable.

The displayed word determines the original excursion order, coefficient list and endpoint permutation, together with
monicity, closure, and root-track endpoint certificates. -/
structure RealizedLoop {strands : Nat} (word : Braid.Word strands) where
  /-- Retained exact lattice vertices. -/
  vertices : List (Lattice.Vertex strands)
  /-- Retained coefficient list. -/
  coefficientVertices : List ExactPolynomialLoops.GaussianPolynomial
  /-- Retained executable owner transport. -/
  ownerTransport : Data.Fin.Bijection strands strands
  /-- Retained persistent-owner lattice tracks. -/
  ownerTracks : Fin strands → List GaussianInt.LatticePoint
  /-- Retained extracted signed word. -/
  extractedWord : Braid.Word strands
  /-- Exact polynomial, monicity, closure, word-extraction and owner-track endpoint laws. -/
  laws : RealizedLoopLaws word vertices coefficientVertices ownerTransport ownerTracks extractedWord

constructive_injectivity RealizedLoop

namespace RealizedLoop

/-- The coefficient vertices are the exact split polynomials of the retained lattice vertices. -/
theorem coefficients_eq {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    loop.coefficientVertices = loop.vertices.map Vertex.polynomial :=
  loop.laws.coefficients_eq

/-- Every coefficient vertex is monic of degree equal to the strand count. -/
theorem vertices_monic {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    ∀ polynomial ∈ loop.coefficientVertices,
      polynomial.natDegree = strands ∧ polynomial.leadingCoeff = 1 :=
  loop.laws.vertices_monic

/-- The coefficient loop starts and ends at the same base polynomial. -/
theorem closed {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    loop.coefficientVertices.head? = loop.coefficientVertices.getLast? :=
  loop.laws.closed

/-- The extracted word matches the requested word. -/
theorem extractedWord_eq {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    loop.extractedWord = word :=
  loop.laws.extractedWord_eq

/-- The owner transport matches the word's executable permutation. -/
theorem ownerTransport_eq {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    loop.ownerTransport = word.permutation :=
  loop.laws.ownerTransport_eq

/-- Every persistent owner track starts at its original base root. -/
theorem ownerTrack_start {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    ∀ startPosition : Fin strands,
      (loop.ownerTracks startPosition).head? = some (Vertices.baseRoot startPosition) :=
  loop.laws.ownerTrack_start

/-- Every persistent owner track ends at its transported base root. -/
theorem ownerTrack_finish {strands : Nat} {word : Braid.Word strands} (loop : RealizedLoop word) :
    ∀ startPosition : Fin strands,
      (loop.ownerTracks startPosition).getLast? =
        some (Vertices.baseRoot (loop.ownerTransport.forward startPosition)) :=
  loop.laws.ownerTrack_finish

end RealizedLoop

/-- Build the canonical exact coefficient loop and owner tracks for the supplied original finite word. -/
@[expose] def realizeWord {strands : Nat} (word : Braid.Word
  strands) : RealizedLoop word where
  vertices := wordVertices word
  coefficientVertices := (wordVertices word).map Vertex.polynomial
  ownerTransport := word.permutation
  ownerTracks := wordOwnerTrack word
  extractedWord := word
  laws := by
    exact
      { coefficients_eq := rfl
        vertices_monic := wordVertices_monic word
        closed := wordVertices_closed word
        extractedWord_eq := rfl
        ownerTransport_eq := rfl
        ownerTrack_start := wordOwnerTrack_head word
        ownerTrack_finish := wordOwnerTrack_finish word }

/-- The canonical realization retains the original computed vertex excursions. -/
@[simp] theorem realizeWord_vertices {strands : Nat} (word :
  Braid.Word strands) :
    (realizeWord word).vertices =
      wordVertices word := rfl

/-- Its coefficient list is the polynomial reading of the original computed lattice vertices. -/
@[simp] theorem realizeWord_coefficients {strands : Nat}
    (word : Braid.Word strands) :
    (realizeWord word).coefficientVertices =
      (wordVertices word).map Vertex.polynomial := rfl

/-- The canonical loop extracts the exact original supplied word. -/
@[simp] theorem realizeWord_extractedWord {strands : Nat}
    (word : Braid.Word strands) : (realizeWord word).extractedWord =
      word := rfl

/-- The canonical loop's owner transport is the original executable word permutation. -/
@[simp] theorem realizeWord_ownerTransport {strands : Nat}
    (word : Braid.Word strands) :
    (realizeWord word).ownerTransport = word.permutation := rfl

/-- Each canonical owner track ends at its original retained transported base root. -/
@[simp] theorem realizeWord_ownerTrack_finish {strands : Nat}
    (word : Braid.Word strands) (startPosition : Fin strands) :
    ((realizeWord word).ownerTracks startPosition).getLast? =
      some (Vertices.baseRoot
        ((realizeWord word).ownerTransport.forward startPosition)) :=
  wordOwnerTrack_finish word startPosition

/-- One original generator contributes exactly four noninitial lattice vertices. -/
@[simp] theorem excursionVertices_length {strands : Nat}
    (generator : Braid.Generator strands) :
    (excursionVertices generator).length = 4 := rfl

/-- The original vertex list has four vertices per generator plus its common base point. -/
@[simp] theorem wordVertices_length {strands : Nat} (word :
  Braid.Word strands) :
    (wordVertices word).length = 4 * word.length + 1 := by
  induction word with
  | nil => rfl
  | cons generator remaining inductionHypothesis =>
      change
        (Vertices.baseVertex strands ::
          (excursionVertices generator ++
            remaining.flatMap excursionVertices)).length =
          4 * (generator :: remaining).length + 1
      change
        (Vertices.baseVertex strands ::
          remaining.flatMap excursionVertices).length =
          4 * remaining.length + 1 at inductionHypothesis
      simp only [List.length_cons, -eq_self, -iff_self] at inductionHypothesis
      simp only [List.length_cons, List.Append.length_append,
        excursionVertices_length, -eq_self, -iff_self]
      omega

/-- The canonical original coefficient loop has four vertices per generator plus one. -/
@[simp] theorem realizeWord_coefficientCount {strands : Nat}
    (word : Braid.Word strands) :
    (realizeWord word).coefficientVertices.length = 4 * word.length +
      1 := by
  change ((wordVertices word).map Vertex.polynomial).length = 4 * word.length + 1
  exact (List.Map.length_map Vertex.polynomial (wordVertices word)).trans (wordVertices_length word)

/-- Every original realized coefficient vertex is monic of the retained strand degree.

Each displayed coefficient comes from an original lattice vertex and its retained finite root table. The exact
split-product certificates give degree equal to the strand count and leading coefficient one. -/
theorem realizeWord_vertices_monic {strands : Nat} (word :
  Braid.Word strands) :
    ∀ polynomial ∈ (realizeWord word).coefficientVertices,
      polynomial.natDegree = strands ∧ polynomial.leadingCoeff = 1 := by
  intro polynomial membership
  rw [realizeWord_coefficients] at membership
  have membership := Map.mem_map.mp membership
  obtain ⟨vertex, vertexMembership, rfl⟩ := membership
  exact ⟨Vertex.polynomial_natDegree vertex,
    Vertex.polynomial_leadingCoeff vertex⟩

/-- The original word vertex list begins at the canonical base vertex. -/
@[simp] theorem wordVertices_head {strands : Nat} (word :
  Braid.Word strands) :
    (wordVertices word).head? = some (Vertices.baseVertex strands) :=
      rfl

/-- Each original generator excursion returns to the canonical base vertex. -/
theorem excursionVertices_getLast {strands : Nat}
    (generator : Braid.Generator strands) :
    (excursionVertices generator).getLast? = some (Vertices.baseVertex
      strands) := rfl

/-- A nonempty original excursion list ends at the canonical base vertex. -/
theorem flatMap_excursions_getLast {strands : Nat}
    (word : Braid.Word strands) (nonempty : word ≠ []) :
    (word.flatMap excursionVertices).getLast? = some
      (Vertices.baseVertex strands) := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons generator remaining inductionHypothesis =>
      by_cases remainingEmpty : remaining = []
      · subst remaining
        rfl
      · rw [List.Flatten.flatMap_cons,
          List.Append.getLast_append_nonempty (excursionVertices generator)]
        · exact inductionHypothesis remainingEmpty
        · cases remaining with
          | nil => contradiction
          | cons head tail =>
              intro empty
              change (_ :: _) = [] at empty
              cases empty

/-- The complete original word vertex list ends at the canonical base vertex. -/
@[simp] theorem wordVertices_getLast {strands : Nat} (word :
  Braid.Word strands) :
    (wordVertices word).getLast? = some (Vertices.baseVertex strands)
      := by
  by_cases empty : word = []
  · subst word
    rfl
  · unfold wordVertices
    change ([Vertices.baseVertex strands] ++ word.flatMap excursionVertices).getLast? =
      some (Vertices.baseVertex strands)
    rw [List.Append.getLast_append_nonempty [Vertices.baseVertex strands]]
    · exact flatMap_excursions_getLast word empty
    · intro flattenedEmpty
      have last := flatMap_excursions_getLast word empty
      rw [flattenedEmpty] at last
      contradiction

/-- The canonical original coefficient loop begins and ends at the same polynomial.

The first coefficient is the original base polynomial. Every finite generator excursion ends at that same polynomial,
including the empty word whose coefficient list contains only the base. -/
theorem realizeWord_closed {strands : Nat} (word : Braid.Word
  strands) :
    (realizeWord word).coefficientVertices.head? =
      (realizeWord word).coefficientVertices.getLast? := by
  have lastCoefficient : ∀ (retained : Braid.Word strands), retained ≠ [] →
      ((retained.flatMap excursionVertices).map Vertex.polynomial).getLast? =
        some (Vertices.baseVertex strands).polynomial := by
    intro retained nonempty
    induction retained with
    | nil => exact False.elim (nonempty rfl)
    | cons generator remaining ih =>
        change ((excursionVertices generator ++ remaining.flatMap excursionVertices).map
          Vertex.polynomial).getLast? = _
        rw [List.Map.map_append]
        cases remaining with
        | nil => rfl
        | cons next tail =>
            rw [List.Append.getLast_append_nonempty _ (by
              change (_ :: _) ≠ []
              intro impossible
              cases impossible)]
            exact ih (by intro impossible; cases impossible)
  cases word with
  | nil => rfl
  | cons generator remaining =>
      change some (Vertices.baseVertex strands).polynomial =
        ([(Vertices.baseVertex strands).polynomial] ++
          (((generator :: remaining).flatMap excursionVertices).map Vertex.polynomial)).getLast?
      rw [List.Append.getLast_append_nonempty _ (by
        change (_ :: _) ≠ []
        intro impossible
        cases impossible)]
      exact (lastCoefficient _ (by intro impossible; cases impossible)).symm

/-- Strong finite polynomial-space realization theorem: every displayed Artin word has an exact monic split rational
coefficient loop whose extracted word and persistent owner transport are the requested ones. -/
theorem everyWord_realized {strands : Nat} (word : Braid.Word
  strands) :
    ∃ loop : RealizedLoop word,
      loop.extractedWord = word ∧
      loop.ownerTransport = word.permutation ∧
      loop.coefficientVertices.length = 4 * word.length + 1 ∧
      ∀ startPosition : Fin strands,
        (loop.ownerTracks startPosition).getLast? =
          some (Vertices.baseRoot (loop.ownerTransport.forward startPosition)) :=
  ⟨realizeWord word, rfl, rfl, realizeWord_coefficientCount word,
    realizeWord_ownerTrack_finish word⟩

end Purelib.Topology.Knot.Braid.Polynomial.Exact.Word

end
