module

public import Purelib.Geometry.Plane.Metric.Isometry
public import Purelib.Geometry.Surfaces.Triangulation.Occurrence.Seam
public import Purelib.Topology.Surface.Triangulation.Link.Path
public import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Transport along original occurrence paths

The original matching and positive face-parameter maps determine a bank of
paired-cell transitions. A path keeps its original corner endpoints, cell
positions and orientations; its matrix product uses that same bank.
-/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Occurrence

open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing OccurrenceIncidence Corner Incidence)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2

variable {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {gluing : Gluing owner} {incidence : OccurrenceIncidence gluing}
  {inputs : VectorData FaceData faceCount} {parameter : Rational}
  {matching : Matching incidence inputs}
  {maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter}
  {positive : ∀ face, 0 < (maps face).factor}

set_option genInjectivity false in
/-- Materialized original matching transitions and their inverse matrices.

Each transition is indexed by the same original cell and retains the frames
constructed from the supplied matching and positive face-parameter maps.
Each inverse is computed once from that stored transition.
-/
structure SeamBank (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) where
  /-- The retained forward transition for each original paired cell. -/
  transitions : DependentVector (fun cell : Fin owner.internalEdges.length =>
    Gram.Frame.Transition (matching.frame maps positive (incidence.corner (.interior cell false)))
      (matching.oppositeFrame maps positive (incidence.corner (.interior cell true))))
  /-- The cached inverse matrices indexed by the same original paired cells. -/
  inverses : DependentVector (fun _ : Fin owner.internalEdges.length => Matrix2.Invertible Rational)
  /-- Each retained inverse belongs to the same stored transition. -/
  inverses_eq : ∀ cell, inverses.get cell = (transitions.get cell).map.inverse

constructive_injectivity SeamBank

namespace SeamBank

/-- Construct every original transition once and retain each corresponding inverse. -/
@[expose] def ofMatching (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) : SeamBank matching maps positive :=
  let transitions := DependentVector.ofFn (matching.transition maps positive)
  let inverses := DependentVector.ofFn (fun cell => (transitions.get cell).map.inverse)
  ⟨transitions, inverses, fun cell => DependentVector.ofFn_get _ cell⟩

/-- Read the cached forward or inverse map for the actual cell and orientation. -/
@[expose] def map (bank : SeamBank matching maps positive) (cell : Fin owner.internalEdges.length) :
    Bool → Matrix2.Invertible Rational
  | false => (bank.transitions.get cell).map
  | true => bank.inverses.get cell

/-- The constructed bank stores the transition made by the shared matching factory. -/
theorem ofMatching_transition (matching : Matching incidence inputs)
    (maps : ∀ face, Pair.ParameterMap Rational (inputs face).form.determinant parameter)
    (positive : ∀ face, 0 < (maps face).factor) (cell : Fin owner.internalEdges.length) :
    (ofMatching matching maps positive).transitions.get cell = matching.transition maps positive cell :=
  DependentVector.ofFn_get _ cell

/-- A reverse lookup uses the inverse cached for the same original transition. -/
theorem map_reverse (bank : SeamBank matching maps positive) (cell : Fin owner.internalEdges.length) :
    bank.map cell true = (bank.map cell false).inverse := bank.inverses_eq cell

/-- The selected cached map is an isometry between the same original occurrence metrics. -/
@[expose] def isometry (bank : SeamBank matching maps positive) (cell : Fin owner.internalEdges.length) :
    (reversed : Bool) → Gram.Isometry (inputs (incidence.corner (.interior cell reversed)).face).form
      (inputs (incidence.corner (.interior cell (!reversed))).face).form (bank.map cell reversed)
  | false => (bank.transitions.get cell).isometry
  | true => (bank.transitions.get cell).isometry.inverse (bank.inverses.get cell) (bank.inverses_eq cell)

/-- The forward isometry uses the original source and target face-parameter maps. -/
theorem parameterMap_forward (bank : SeamBank matching maps positive) (cell : Fin owner.internalEdges.length) :
    (bank.isometry cell false).parameterMap =
      (maps (incidence.corner (.interior cell false)).face).compose
        (maps (incidence.corner (.interior cell true)).face).inverse := by
  apply Pair.ParameterMap.ext
  change (bank.transitions.get cell).isometry.factor =
    (maps (incidence.corner (.interior cell true)).face).factor⁻¹ *
      (maps (incidence.corner (.interior cell false)).face).factor
  exact (bank.transitions.get cell).factor_readback.trans (Fraction.mul_comm _ _)

/-- The reverse isometry uses the inverse of the same original face-parameter transport. -/
theorem parameterMap_reverse (bank : SeamBank matching maps positive) (cell : Fin owner.internalEdges.length) :
    (bank.isometry cell true).parameterMap =
      ((maps (incidence.corner (.interior cell false)).face).compose
        (maps (incidence.corner (.interior cell true)).face).inverse).inverse :=
  (Gram.Isometry.parameterMap_inverse (bank.transitions.get cell).isometry (bank.inverses.get cell)
    (bank.inverses_eq cell)).trans (congrArg Pair.ParameterMap.inverse (bank.parameterMap_forward cell))

/-- Either oriented crossing uses the two original face maps in source-to-target order. -/
theorem parameterMap_eq (bank : SeamBank matching maps positive) (cell : Fin owner.internalEdges.length)
    (reversed : Bool) : (bank.isometry cell reversed).parameterMap =
      (maps (incidence.corner (.interior cell reversed)).face).compose
        (maps (incidence.corner (.interior cell (!reversed))).face).inverse := by
  cases reversed with
  | false => exact bank.parameterMap_forward cell
  | true =>
      rewrite [bank.parameterMap_reverse]
      apply Pair.ParameterMap.ext
      change ((maps (incidence.corner (.interior cell true)).face).factor⁻¹ *
        (maps (incidence.corner (.interior cell false)).face).factor)⁻¹ =
          (maps (incidence.corner (.interior cell false)).face).factor⁻¹ *
            (maps (incidence.corner (.interior cell true)).face).factor
      rewrite [Fraction.Field.inv_mul_direct,
        Purelib.Algebra.Field.ExplicitField.inverse_inverse_nonzero
          (maps (incidence.corner (.interior cell true)).face).nonzero]
      exact Fraction.mul_comm _ _

/-- Change only the displayed original face indices of an isometry. -/
@[expose] def castIsometry {first last otherFirst otherLast : Fin faceCount}
    (source : first = otherFirst) (target : last = otherLast) {map : Matrix2.Invertible Rational}
    (isometry : Gram.Isometry (inputs first).form (inputs last).form map) :
    Gram.Isometry (inputs otherFirst).form (inputs otherLast).form map := by
  cases source
  cases target
  exact isometry

/-- Changing displayed face indices preserves the original parameter-map equality. -/
theorem castIsometry_parameterMap {first last otherFirst otherLast : Fin faceCount}
    (source : first = otherFirst) (target : last = otherLast) {map : Matrix2.Invertible Rational}
    (isometry : Gram.Isometry (inputs first).form (inputs last).form map)
    (original : isometry.parameterMap = (maps first).compose (maps last).inverse) :
    (castIsometry source target isometry).parameterMap =
      (maps otherFirst).compose (maps otherLast).inverse := by
  cases source
  cases target
  exact original

end SeamBank

namespace SeamPath

/-- Multiply the retained crossing matrices in the application order of the original corner path. -/
@[expose] def matrix (bank : SeamBank matching maps positive) : {first last : Corner owner} →
    Incidence.Path incidence first last → Matrix2.Invertible Rational
  | _, _, .nil _ => Matrix2.Invertible.identity (by decide)
  | _, _, .cons crossing tail => Matrix2.Invertible.mul (matrix bank tail) (bank.map crossing.cell crossing.reversed)

/-- Multiply an ordered list of original cell occurrences using the same retained bank. -/
@[expose] def crossingsMatrix (bank : SeamBank matching maps positive) :
    List (Fin owner.internalEdges.length × Bool) → Matrix2.Invertible Rational
  | [] => Matrix2.Invertible.identity (by decide)
  | (cell, reversed) :: tail => Matrix2.Invertible.mul (crossingsMatrix bank tail) (bank.map cell reversed)

/-- The path product reads exactly the path's original ordered signed occurrences. -/
theorem matrix_crossings (bank : SeamBank matching maps positive) {first last : Corner owner}
    (path : Incidence.Path incidence first last) : matrix bank path = crossingsMatrix bank path.crossings := by
  induction path with
  | nil corner => rfl
  | cons crossing tail retained =>
      exact congrArg (fun tailMap => Matrix2.Invertible.mul tailMap (bank.map crossing.cell crossing.reversed)) retained

/-- A retained isometry along the same original corner path.

The cache is the ordered product of the supplied bank's actual crossing maps.
Its endpoint metrics belong to the original path's endpoint faces.
-/
abbrev Transport (bank : SeamBank matching maps positive) {first last : Corner owner}
    (path : Incidence.Path incidence first last) :=
  Gram.Isometry.Cached (inputs first.face).form (inputs last.face).form (matrix bank path)
    ((maps first.face).compose (maps last.face).inverse)

namespace Transport

/-- Construct the original path isometry using each retained crossing and tail product once. -/
@[expose] def ofPath (bank : SeamBank matching maps positive) : {first last : Corner owner} →
    (path : Incidence.Path incidence first last) → Transport bank path
  | _, _, .nil corner =>
      let map : Matrix2.Invertible Rational := Matrix2.Invertible.identity (by decide)
      let isometry := Gram.Isometry.identity (inputs corner.face).form map rfl
      ⟨map, rfl, isometry, by
        apply Pair.ParameterMap.ext
        change 1 = (maps corner.face).factor⁻¹ * (maps corner.face).factor
        exact (Fraction.Field.inv_mul_cancel _ (maps corner.face).nonzero).symm⟩
  | _, last, .cons (first := first) (next := next) crossing tail =>
      let retained := ofPath bank tail
      let step := bank.map crossing.cell crossing.reversed
      let source := congrArg Corner.face crossing.source_eq
      let target : (incidence.corner (.interior crossing.cell (!crossing.reversed))).face = next.face := by
        have reached := congrArg Corner.face crossing.target_eq
        change (incidence.corner (.interior crossing.cell (!crossing.reversed))).face = next.face at reached
        exact reached
      let isometry := SeamBank.castIsometry source target (bank.isometry crossing.cell crossing.reversed)
      let map := Matrix2.Invertible.mul retained.map step
      ⟨map, congrArg (fun tailMap => Matrix2.Invertible.mul tailMap step) retained.map_eq,
        isometry.compose retained.isometry map rfl, by
          have stepParameter : isometry.parameterMap = (maps first.face).compose (maps next.face).inverse :=
            SeamBank.castIsometry_parameterMap source target _ (bank.parameterMap_eq crossing.cell crossing.reversed)
          rewrite [Gram.Isometry.parameterMap_compose, stepParameter, retained.parameterMap_eq]
          apply Pair.ParameterMap.ext
          change ((maps last.face).factor⁻¹ * (maps next.face).factor) *
              ((maps next.face).factor⁻¹ * (maps first.face).factor) =
            (maps last.face).factor⁻¹ * (maps first.face).factor
          calc
            _ = ((maps next.face).factor * (maps next.face).factor⁻¹) *
                ((maps last.face).factor⁻¹ * (maps first.face).factor) := by ring1
            _ = _ := by
              rewrite [Fraction.Field.mul_inv_cancel _ (maps next.face).nonzero]
              exact Fraction.one_mul _⟩

end Transport

end SeamPath

end Purelib.Geometry.Surfaces.Triangulation.Occurrence

end
