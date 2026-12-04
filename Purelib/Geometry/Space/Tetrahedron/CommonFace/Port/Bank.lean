module

public import Purelib.Geometry.Space.Tetrahedron.CommonFace.Port
public import Purelib.Data.Fin.Check.Unique
public import Purelib.Data.Vector.Dependent

/-! # Finite incidence of directed original strip ports across one checked common face -/

namespace Purelib.Geometry.Space.Tetrahedron.CommonFace

open Purelib.Data.Fin.Check (Unique Reciprocal)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {first last : Fin 4 → Vector3 Rational}

set_option genInjectivity false in
/-- One original directed port occurrence supplied by a local overlap cell. -/
public structure DirectedPort where
  /-- The original affine port weights in the tetrahedron's actual vertex order. -/
  point : Barycentric
  /-- True for an outgoing port in the original directed arc. -/
  exit : Bool

set_option genInjectivity false in
/-- An exact candidate preserves original direction and a checked geometric attempt. -/
public inductive PortAttempt (face : CommonFace first last) (left right : DirectedPort)
    (leftLabels rightLabels : Fin 4 → Bool) where
  /-- Both original arcs enter or both leave. -/
  | sameDirection (same : left.exit = right.exit)
  /-- Opposite directions admit the actual common-face port check. -/
  | opposite (different : left.exit ≠ right.exit)
      (attempt : PortCheck face left.point right.point leftLabels rightLabels)

namespace PortAttempt

variable {face : CommonFace first last} {left right : DirectedPort} {leftLabels rightLabels : Fin 4 → Bool}

/-- Only an opposite pair with a checked original face match is eligible. -/
@[expose] public def Accepted : PortAttempt face left right leftLabels rightLabels → Prop
  | .opposite _ (.paired _) => True
  | _ => False

/-- Decide an actual pair's retained acceptance without rechecking its geometry. -/
public instance (attempt : PortAttempt face left right leftLabels rightLabels) : Decidable attempt.Accepted := by
  cases attempt with
  | sameDirection _ => exact isFalse id
  | opposite _ attempted =>
    cases attempted
    · exact isTrue True.intro
    · exact isFalse id
    · exact isFalse id
    · exact isFalse id
    · exact isFalse id

/-- A retained admissible pair has opposite directions and exact original geometric incidence. -/
public theorem evidence (attempt : PortAttempt face left right leftLabels rightLabels)
    (accepted : attempt.Accepted) :
    left.exit ≠ right.exit ∧ PortMatch face left.point right.point leftLabels rightLabels := by
  cases attempt with
  | sameDirection _ => exact False.elim accepted
  | opposite direction attempted =>
    cases attempted
    · exact ⟨direction, ‹PortMatch face left.point right.point leftLabels rightLabels›⟩
    · exact False.elim accepted
    · exact False.elim accepted
    · exact False.elim accepted
    · exact False.elim accepted

/-- Test the two original directed occurrences on their prescribed face. -/
public def inspect (face : CommonFace first last) (left right : DirectedPort)
    (leftLabels rightLabels : Fin 4 → Bool) : PortAttempt face left right leftLabels rightLabels :=
  if same : left.exit = right.exit then .sameDirection same
  else .opposite same (face.checkPorts left.point right.point leftLabels rightLabels)

end PortAttempt

set_option genInjectivity false in
/-- The finite candidate bank retains every original ordered pair of opposite-cell occurrences.

Even equal port coordinates keep their individual original occurrence
indices. Orientation and exact common-face geometry are checked once.
-/
public structure PortBank (face : CommonFace first last) (left right : List DirectedPort)
    (leftLabels rightLabels : Fin 4 → Bool) where
  /-- One stored attempt per pair of original occurrence indices. -/
  checks : DependentVector (fun a : Fin left.length => DependentVector (fun b : Fin right.length =>
    PortAttempt face (left.get a) (right.get b) leftLabels rightLabels))
  /-- The pair lookup uses the exact two original attempts and their original orientation flags. -/
  checks_eq : ∀ a b, (checks.get a).get b =
    PortAttempt.inspect face (left.get a) (right.get b) leftLabels rightLabels

namespace PortBank

variable {face : CommonFace first last} {left right : List DirectedPort} {leftLabels rightLabels : Fin 4 → Bool}

/-- Materialize the exact per-pair checks in their original row and column order. -/
public def build (face : CommonFace first last) (left right : List DirectedPort)
    (leftLabels rightLabels : Fin 4 → Bool) : PortBank face left right leftLabels rightLabels := by
  let row (a : Fin left.length) := DependentVector.ofFn fun b : Fin right.length =>
    PortAttempt.inspect face (left.get a) (right.get b) leftLabels rightLabels
  refine ⟨DependentVector.ofFn row, fun a b => ?_⟩
  rw [DependentVector.ofFn_get row a]
  exact DependentVector.ofFn_get _ b

/-- The retained attempt still names the exact two original occurrences. -/
@[expose] public def atPair (bank : PortBank face left right leftLabels rightLabels)
    (a : Fin left.length) (b : Fin right.length) :
    PortAttempt face (left.get a) (right.get b) leftLabels rightLabels :=
  (bank.checks.get a).get b

/-- The feasibility relation reads only the retained exact pairing attempt. -/
public abbrev Accepts (bank : PortBank face left right leftLabels rightLabels)
    (a : Fin left.length) (b : Fin right.length) : Prop :=
  (bank.atPair a b).Accepted

set_option genInjectivity false in
/-- Both original directions retain their exact searches on one unchanged feasible-pair bank. -/
public structure Assembly (bank : PortBank face left right leftLabels rightLabels) where
  /-- The exact finite match inspection for each original first occurrence. -/
  fromFirst : DependentVector (fun a : Fin left.length => Unique (bank.Accepts a))
  /-- The same candidate bank read in reverse at each original second occurrence. -/
  fromLast : DependentVector (fun b : Fin right.length => Unique (fun a => bank.Accepts a b))

/-- Scan each original incidence in both directions using the same cached pair outcomes. -/
public def assemble (bank : PortBank face left right leftLabels rightLabels) : Assembly bank :=
  ⟨DependentVector.ofFn (fun a => Unique.inspect (bank.Accepts a)),
    DependentVector.ofFn (fun b => Unique.inspect (fun a => bank.Accepts a b))⟩

namespace Assembly

variable {bank : PortBank face left right leftLabels rightLabels}

/-- A first-cell incidence pairs only when its same retained second occurrence uniquely returns to it. -/
public def atFirst (assembly : Assembly bank) (a : Fin left.length) : Reciprocal bank.Accepts a :=
  Reciprocal.resolve a (assembly.fromFirst.get a) assembly.fromLast.get

/-- A second-cell incidence pairs only when its same retained first occurrence uniquely returns to it. -/
public def atLast (assembly : Assembly bank) (b : Fin right.length) :
    Reciprocal (fun target source => bank.Accepts source target) b :=
  Reciprocal.resolve b (assembly.fromLast.get b) assembly.fromFirst.get

/-- Both directed lookups return the exact inverse original occurrence whenever either is paired. -/
public theorem mate_iff (assembly : Assembly bank) (a : Fin left.length) (b : Fin right.length) :
    (assembly.atFirst a).mate = some b ↔ (assembly.atLast b).mate = some a := by
  constructor
  · intro forward
    have evidence := (assembly.atFirst a).mate_evidence b forward
    exact (assembly.atLast b).mate_eq_of_mutual a evidence.1 evidence.2.2 evidence.2.1
  · intro backward
    have evidence := (assembly.atLast b).mate_evidence a backward
    exact (assembly.atFirst a).mate_eq_of_mutual b evidence.1 evidence.2.2 evidence.2.1

end Assembly

end PortBank

end Purelib.Geometry.Space.Tetrahedron.CommonFace
