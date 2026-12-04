module

public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam.Transport

/-! # Original occurrence face words

The face-word view retains the original paired cells and orientations of an
occurrence path. Its transport reads the same supplied transition bank and
cached inverses as the original corner-path transport.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Turning.Seam (FaceWord)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}
  {matching : Matching incidence inputs}
  {maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter}
  {positive : ∀ face, 0 < (maps face).factor}

/-- Words of the original paired cells, indexed by their original occurrence faces. -/
abbrev Word (incidence : OccurrenceIncidence gluing) :=
  FaceWord incidence (fun cell reversed => (incidence.corner (.interior cell reversed)).face)

namespace Word

/-- The actual original successor crossing viewed at its original face endpoints. -/
@[expose] def ofCrossing {first next : Corner owner} (crossing : Incidence.Crossing incidence first next) :
    Word incidence first.face next.face :=
  (FaceWord.cons crossing.cell crossing.reversed (FaceWord.nil _)).cast
    (congrArg Corner.face crossing.source_eq) (congrArg Corner.face crossing.target_eq)

/-- The face-word view keeps the original cell and orientation. -/
theorem ofCrossing_crossings {first next : Corner owner} (crossing : Incidence.Crossing incidence first next) :
    (ofCrossing crossing).crossings = [(crossing.cell, crossing.reversed)] := by
  dsimp only [ofCrossing]
  rewrite (config := {transparency := .default}) [FaceWord.cast_crossings]
  rfl

/-- Convert the same original corner path into a word at its original face endpoints. -/
@[expose] def ofPath : {first last : Corner owner} → Incidence.Path incidence first last →
    Word incidence first.face last.face
  | _, _, .nil corner => .nil corner.face
  | _, _, .cons crossing tail => (ofCrossing crossing).append (ofPath tail)

/-- Conversion retains every original signed cell in crossing order. -/
theorem ofPath_crossings {first last : Corner owner} (path : Incidence.Path incidence first last) :
    (ofPath path).crossings = path.crossings := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained =>
      change ((ofCrossing crossing).append (ofPath tail)).crossings = _
      rewrite [FaceWord.crossings_append, retained, ofCrossing_crossings]
      rfl

/-- Concatenating corner paths gives the concatenation of their same original face words. -/
theorem ofPath_append {first middle last : Corner owner} (left : Incidence.Path incidence first middle)
    (right : Incidence.Path incidence middle last) :
    ofPath (left.append right) = (ofPath left).append (ofPath right) := by
  apply FaceWord.ext_crossings
  exact (ofPath_crossings (left.append right)).trans ((Incidence.Path.crossings_append left right).trans
    ((congrArg₂ (fun left right : List (Fin owner.internalEdges.length × Bool) => left ++ right)
      (ofPath_crossings left).symm (ofPath_crossings right).symm).trans
      (FaceWord.crossings_append (ofPath left) (ofPath right)).symm))

/-- Multiply the actual signed occurrences using the supplied bank and its inverse caches. -/
@[expose] def matrix (bank : SeamBank matching maps positive) {first last : Fin faceCount}
    (word : Word incidence first last) := SeamPath.crossingsMatrix bank word.crossings

/-- Concatenation composes the same retained crossing products in application order. -/
theorem matrix_append (bank : SeamBank matching maps positive) {first middle last : Fin faceCount}
    (left : Word incidence first middle) (right : Word incidence middle last) :
    matrix bank (left.append right) = Matrix2.Invertible.mul (matrix bank right) (matrix bank left) := by
  induction left with
  | nil face => exact (Matrix2.Invertible.mul_identity (by decide) (matrix bank right)).symm
  | cons cell reversed tail retained =>
      change Matrix2.Invertible.mul (matrix bank (tail.append right)) (bank.map cell reversed) = _
      rewrite [retained]
      exact Matrix2.Invertible.mul_assoc _ _ _

/-- Reversal reads the inverse of the exact retained forward or reverse bank map. -/
theorem matrix_reverse (bank : SeamBank matching maps positive) {first last : Fin faceCount}
    (word : Word incidence first last) : matrix bank word.reverse = (matrix bank word).inverse := by
  induction word with
  | nil face => exact (Matrix2.Invertible.inverse_identity (by decide)).symm
  | cons cell reversed tail retained =>
      cases reversed with
      | false =>
          change matrix bank (tail.reverse.append (.cons cell true (.nil _))) = _
          rewrite [matrix_append, retained]
          change Matrix2.Invertible.mul
            (Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide)) (bank.map cell true))
            (matrix bank tail).inverse = _
          rewrite [Matrix2.Invertible.identity_mul, bank.map_reverse]
          exact (Matrix2.Invertible.inverse_product (by decide) _ _).symm
      | true =>
          change matrix bank (tail.reverse.append (.cons cell false (.nil _))) = _
          rewrite [matrix_append, retained]
          change Matrix2.Invertible.mul
            (Matrix2.Invertible.mul (Matrix2.Invertible.identity (by decide)) (bank.map cell false))
            (matrix bank tail).inverse = _
          have inverse : bank.map cell false = (bank.map cell true).inverse := by
            rewrite [bank.map_reverse]
            exact (Matrix2.Invertible.inverse_inverse _).symm
          rewrite [Matrix2.Invertible.identity_mul, inverse]
          exact (Matrix2.Invertible.inverse_product (by decide) _ _).symm

/-- The exact original route followed by its reversal has the identity cached-map product. -/
theorem matrix_retrace (bank : SeamBank matching maps positive) {first last : Fin faceCount}
    (word : Word incidence first last) :
    matrix bank (word.append word.reverse) = Matrix2.Invertible.identity (by decide) := by
  rewrite [matrix_append, matrix_reverse]
  exact Matrix2.Invertible.inverse_mul (by decide) _

end Word

namespace SeamPath.Transport

/-- The original path transport reads the converted word through the same supplied bank. -/
theorem ofPath_word_map (bank : SeamBank matching maps positive) {first last : Corner owner}
    (path : Incidence.Path incidence first last) :
    (ofPath bank path).map = Word.matrix bank (Word.ofPath path) :=
  (ofPath bank path).map_eq.trans ((matrix_crossings bank path).trans
    (congrArg (crossingsMatrix bank) (Word.ofPath_crossings path).symm))

end SeamPath.Transport

end Purelib.Geometry.Surfaces.Triangulation.Occurrence

end
