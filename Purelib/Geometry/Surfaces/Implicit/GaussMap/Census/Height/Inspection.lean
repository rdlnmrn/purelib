module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Data.Vector.Basic

/-! # Exact finite discovery of the physical height census -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Fin renaming Check → FiniteCheck
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Sign.Basic (sign)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner Gluing LinkOrder Manifold VertexLink)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box cell : Box}
  {system : NormalEquations equation ray} {partition : box.Partition}
  {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

/-- An original physical vertex can serve this cell if it is an exact interior zero of the normal system. -/
@[expose] public def ExactCenter (system : NormalEquations equation ray) (cell : Box)
    (points : Fin vertexCount → Vector3 Rational) (vertex : Fin vertexCount) : Prop :=
  cell.StrictContains (spatialCoordinate (points vertex)) ∧
    PolynomialSystem.evaluate system.rows (points vertex) = Vector3.zero

/-- An original vertex lies in the name's strict leaf and its physical index pays the named contribution. -/
@[expose] public def IndexCenter (name : NamedPreimage system cell)
    (owner : Stokes.Triangulation vertexCount faceCount) (points : Fin vertexCount → Vector3 Rational)
    (vertex : Fin vertexCount) : Prop :=
  cell.StrictContains (spatialCoordinate (points vertex)) ∧
    owner.heightIndex (fun v => system.height (points v)) vertex =
      name.contribution true + name.contribution false

set_option genInjectivity false in
/-- The original per-leaf height inspection retains the exact name and any located rational representative. -/
public inductive LeafHeight (owner : Stokes.Triangulation vertexCount faceCount)
    (points : Fin vertexCount → Vector3 Rational) (leaf : NamedLeaf system cell) where
  /-- The existing original exclusion requires no mesh center. -/
  | excluded (value : Exclusion system cell) (read : leaf = .inl value)
  /-- The original named preimage has a retained exact root and a paid physical star. -/
  | star (name : NamedPreimage system cell) (read : leaf = .inr name)
      (paid : HeightStar name owner points) (root : SignedPreimage system cell)
      (same : points paid.vertex = root.point)
  /-- Exhaustive search found no original vertex representing the exact root in this leaf. -/
  | noExactCenter (name : NamedPreimage system cell) (read : leaf = .inr name)
      (missing : ∀ vertex, ¬ ExactCenter system cell points vertex)
  /-- An exact center was found but its actual mesh height index disagrees with its cofactor. -/
  | wrongIndex (name : NamedPreimage system cell) (read : leaf = .inr name)
      (vertex : Fin vertexCount) (root : SignedPreimage system cell) (same : points vertex = root.point)
      (different : owner.heightIndex (fun v => system.height (points v)) vertex ≠
        sign (NormalEquations.cofactor root.jet root.point))
  /-- An original vertex in this leaf has the exact named contribution as its physical index. -/
  | indexMatch (name : NamedPreimage system cell) (read : leaf = .inr name) (paid : HeightStar name owner points)
  /-- Exhaustive search could find no original vertex in this leaf paying the name's physical index. -/
  | noIndexMatch (name : NamedPreimage system cell) (read : leaf = .inr name)
      (missing : ∀ vertex, ¬ IndexCenter name owner points vertex)

namespace LeafHeight

variable {points : Fin vertexCount → Vector3 Rational} {leaf : NamedLeaf system cell}

/-- A retained leaf inspection either supplies an original exclusion or has paid a physical star. -/
@[expose] public def Accepted : LeafHeight owner points leaf → Prop
  | .excluded _ _ => True
  | .star _ _ _ _ _ => True
  | .noExactCenter _ _ _ => False
  | .wrongIndex _ _ _ _ _ _ => False
  | .indexMatch _ _ _ => True
  | .noIndexMatch _ _ _ => False

/-- Decide whether the retained inspection completed this original leaf. -/
public instance (entry : LeafHeight owner points leaf) : Decidable entry.Accepted := by
  cases entry
  · exact isTrue True.intro
  · exact isTrue True.intro
  · exact isFalse id
  · exact isFalse id
  · exact isTrue True.intro
  · exact isFalse id

/-- The accepted original named leaf returns its retained physical star. -/
public def readStar (entry : LeafHeight owner points leaf) (accepted : entry.Accepted)
    (name : NamedPreimage system cell) (read : leaf = .inr name) : HeightStar name owner points :=
  match entry, accepted with
  | .excluded _ absence, _ => by
    rw [absence] at read
    cases read
  | .star _ same paid _ _, _ => Sum.inr.inj (read.symm.trans same) ▸ paid
  | .noExactCenter _ _ _, impossible => False.elim impossible
  | .wrongIndex _ _ _ _ _ _, impossible => False.elim impossible
  | .indexMatch _ same paid, _ => Sum.inr.inj (read.symm.trans same) ▸ paid
  | .noIndexMatch _ _ _, impossible => False.elim impossible

/-- Read the original center from an accepted physical star. -/
public def center? : LeafHeight owner points leaf → Option (Fin vertexCount)
  | .star _ _ paid _ _ => some paid.vertex
  | .indexMatch _ _ paid => some paid.vertex
  | _ => none

/-- A selected center reads back the same retained original named star. -/
public theorem center_read (entry : LeafHeight owner points leaf) (accepted : entry.Accepted)
    {vertex : Fin vertexCount} (selected : entry.center? = some vertex) :
    ∃ name, ∃ read : leaf = .inr name, (entry.readStar accepted name read).vertex = vertex := by
  cases entry with
  | excluded _ _ => cases selected
  | noExactCenter _ _ _ => exact False.elim accepted
  | wrongIndex _ _ _ _ _ _ => exact False.elim accepted
  | star name read paid _ _ =>
    refine ⟨name, read, ?_⟩
    change paid.vertex = vertex
    exact Option.some.inj selected
  | indexMatch name read paid =>
    refine ⟨name, read, ?_⟩
    change paid.vertex = vertex
    exact Option.some.inj selected
  | noIndexMatch _ _ _ => exact False.elim accepted

/-- Materialize the original clearing-system observations once on all original mesh vertices. -/
private def samples (system : NormalEquations equation ray) (points : Fin vertexCount → Vector3 Rational) :
    VectorData (Vector3 Rational) vertexCount :=
  vectorOfFn fun vertex => PolynomialSystem.evaluate system.rows (points vertex)

/-- Read containment and zeros from the same original finite sample bank for this leaf. -/
private def inspect (leaf : NamedLeaf system cell) (points : Fin vertexCount → Vector3 Rational)
    (residuals : VectorData (Vector3 Rational) vertexCount)
    (residual_eq : ∀ vertex, residuals vertex = PolynomialSystem.evaluate system.rows (points vertex))
    (vertices : List (Fin vertexCount)) (whole : ∀ vertex, vertex ∈ vertices) :
    LeafHeight owner points leaf := by
  cases leaf with
  | inl exclusion => exact .excluded exclusion rfl
  | inr name =>
    letI (vertex : Fin vertexCount) : Decidable (cell.StrictContains (spatialCoordinate (points vertex))) := by
      unfold Box.StrictContains
      infer_instance
    let keep (vertex : Fin vertexCount) : Bool :=
      decide (cell.StrictContains (spatialCoordinate (points vertex)) ∧ residuals vertex = Vector3.zero)
    cases found : vertices.find? keep with
    | none =>
      refine .noExactCenter name rfl (fun vertex valid => ?_)
      have rejected := Search.find?_eq_none.mp found vertex (whole vertex)
      have zero : residuals vertex = Vector3.zero := (residual_eq vertex).trans valid.2
      have accepted : keep vertex = true := decide_eq_true ⟨valid.1, zero⟩
      rw [accepted] at rejected
      cases rejected
    | some vertex =>
      have accepted : keep vertex = true := Search.find?_eq_some_accepts_certificate found
      have checked : cell.StrictContains (spatialCoordinate (points vertex)) ∧ residuals vertex = Vector3.zero :=
        of_decide_eq_true accepted
      let point := points vertex
      have inside := checked.1.contains
      have zero := (residual_eq vertex).symm.trans checked.2
      let root := name.exactRoot point inside zero
      have same : points vertex = root.point := (name.exactRoot_point point inside zero).symm
      if agrees : owner.heightIndex (fun v => system.height (points v)) vertex =
          sign (NormalEquations.cofactor root.jet root.point) then
        let star := HeightStar.ofExact name root points vertex same agrees
        have original := HeightStar.ofExact_vertex name root points vertex same agrees
        exact .star name rfl star root ((congrArg points original).trans same)
      else
        exact .wrongIndex name rfl vertex root same agrees

/-- Search the original vertices for a strictly contained center with the same exact physical index. -/
private def inspectIndex (leaf : NamedLeaf system cell) (points : Fin vertexCount → Vector3 Rational)
    (indices : VectorData Int vertexCount)
    (index_eq : ∀ vertex, indices vertex = owner.heightIndex (fun v => system.height (points v)) vertex)
    (vertices : List (Fin vertexCount)) (whole : ∀ vertex, vertex ∈ vertices) :
    LeafHeight owner points leaf := by
  cases leaf with
  | inl exclusion => exact .excluded exclusion rfl
  | inr name =>
    letI (vertex : Fin vertexCount) : Decidable (cell.StrictContains (spatialCoordinate (points vertex))) := by
      unfold Box.StrictContains
      infer_instance
    let expected := name.contribution true + name.contribution false
    let keep (vertex : Fin vertexCount) : Bool :=
      decide (cell.StrictContains (spatialCoordinate (points vertex)) ∧ indices vertex = expected)
    cases found : vertices.find? keep with
    | none =>
      refine .noIndexMatch name rfl (fun vertex valid => ?_)
      have rejected := Search.find?_eq_none.mp found vertex (whole vertex)
      have agrees : indices vertex = expected := (index_eq vertex).trans valid.2
      have accepted : keep vertex = true := decide_eq_true ⟨valid.1, agrees⟩
      rw [accepted] at rejected
      cases rejected
    | some vertex =>
      have accepted : keep vertex = true := Search.find?_eq_some_accepts_certificate found
      have matched : cell.StrictContains (spatialCoordinate (points vertex)) ∧ indices vertex = expected :=
        of_decide_eq_true accepted
      exact .indexMatch name rfl ⟨vertex, matched.1, (index_eq vertex).symm.trans matched.2⟩

end LeafHeight

/-- An original scan keeps each leaf's own retained height inspection. -/
public abbrev LeafHeights (census : Named system partition) (owner : Stokes.Triangulation vertexCount faceCount)
    (points : Fin vertexCount → Vector3 Rational) :=
  DependentVector fun index => LeafHeight owner points (census.leaf index)

set_option genInjectivity false in
/-- The height inspection of an original checked mesh vertex retains its owner or its actual link transitions. -/
public inductive VertexHeight {census : Named system partition} {points : Fin vertexCount → Vector3 Rational}
    (leaves : LeafHeights census owner points) (order : LinkOrder owner) (vertex : Fin vertexCount) where
  /-- The original leaf bank identifies this vertex as its retained critical center. -/
  | star (index : Fin partition.leaves.length) (same : (leaves.get index).center? = some vertex)
  /-- The original order contains exactly one descending run start. -/
  | regular (entrance : Corner owner)
      (sole : VertexLink.lowerRunStarts order (fun v => system.height (points v)) vertex = [entrance])
  /-- An uncovered vertex has zero or multiple descending run starts. -/
  | irregular (starts : List (Corner owner))
      (read : VertexLink.lowerRunStarts order (fun v => system.height (points v)) vertex = starts)
      (count : starts.length ≠ 1)
      (unclaimed : ∀ index, (leaves.get index).center? ≠ some vertex)

namespace VertexHeight

variable {census : Named system partition} {points : Fin vertexCount → Vector3 Rational}
  {leaves : LeafHeights census owner points} {order : LinkOrder owner} {vertex : Fin vertexCount}

/-- A retained vertex inspection has either its original critical owner or a sole descending transition. -/
@[expose] public def Accepted : VertexHeight leaves order vertex → Prop
  | .star _ _ => True
  | .regular _ _ => True
  | .irregular _ _ _ _ => False

/-- Decide completeness without rebuilding the original link or its sign test. -/
public instance (entry : VertexHeight leaves order vertex) : Decidable entry.Accepted := by
  cases entry
  · exact isTrue True.intro
  · exact isTrue True.intro
  · exact isFalse id

/-- Inspect the original center bank, then read the unclaimed vertex's actual transitions. -/
private def inspect (leaves : LeafHeights census owner points) (order : LinkOrder owner) (vertex : Fin vertexCount)
    (indices : List (Fin partition.leaves.length)) (whole : ∀ index, index ∈ indices) :
    VertexHeight leaves order vertex := by
  let claims (index : Fin partition.leaves.length) : Bool := decide ((leaves.get index).center? = some vertex)
  cases located : indices.find? claims with
  | some index =>
    have accepted : claims index = true := Search.find?_eq_some_accepts_certificate located
    exact .star index (of_decide_eq_true accepted)
  | none =>
    have unclaimed (index : Fin partition.leaves.length) : (leaves.get index).center? ≠ some vertex := by
      intro same
      have rejected := Search.find?_eq_none.mp located index (whole index)
      have accepts : claims index = true := decide_eq_true same
      rw [accepts] at rejected
      cases rejected
    cases read : VertexLink.lowerRunStarts order (fun v => system.height (points v)) vertex with
    | nil => exact .irregular [] read (fun impossible => Nat.noConfusion impossible) unclaimed
    | cons first rest =>
      cases rest with
      | nil => exact .regular first read
      | cons second rest =>
        exact .irregular (first :: second :: rest) read
          (fun impossible => Nat.noConfusion (Nat.succ.inj impossible)) unclaimed

end VertexHeight

/-- Each original vertex retains its own inspection against the same already stored leaf bank. -/
public abbrev VertexHeights {census : Named system partition} {points : Fin vertexCount → Vector3 Rational}
    (leaves : LeafHeights census owner points) (orders : VectorData (LinkOrder owner) vertexCount) :=
  DependentVector fun vertex => VertexHeight leaves (orders vertex) vertex

set_option genInjectivity false in
/-- The complete physical height census keeps both original tables and their acceptance evidence. -/
public structure HeightReceipt (census : Named system partition) (orders : VectorData (LinkOrder owner) vertexCount)
    (points : Fin vertexCount → Vector3 Rational) where
  /-- Every original link is closed. -/
  closed : ∀ vertex, (orders vertex).closed = true
  /-- The actual mesh heights are all distinct. -/
  strict : Function.Injective (fun v => system.height (points v))
  /-- The retained original per-leaf scan. -/
  leaves : LeafHeights census owner points
  /-- Every original leaf completed. -/
  leafAccepted : ∀ index, (leaves.get index).Accepted
  /-- The retained original per-vertex scan uses the same accepted leaf entries. -/
  vertices : VertexHeights leaves orders
  /-- Every original vertex received a critical assignment or a regular transition. -/
  vertexAccepted : ∀ vertex, (vertices.get vertex).Accepted

/-- The executable receipt identifies the same original two oriented counts with the independent mesh Euler count. -/
public theorem HeightReceipt.euler {census : Named system partition} {points : Fin vertexCount → Vector3 Rational}
    {gluing : Gluing owner} {orders : VectorData (LinkOrder owner) vertexCount}
    (receipt : HeightReceipt census orders points) (surface : Manifold gluing orders) :
    census.signedCount true + census.signedCount false = owner.eulerCharacteristic := by
  let stars index := (receipt.leaves.get index).readStar (receipt.leafAccepted index)
  apply census.signedCount_both_eq_euler surface receipt.closed points receipt.strict stars
  intro vertex
  have retained := receipt.vertexAccepted vertex
  cases read : receipt.vertices.get vertex with
  | star index same =>
    obtain ⟨name, atLeaf, located⟩ := (receipt.leaves.get index).center_read (receipt.leafAccepted index) same
    exact Or.inl ⟨index, name, atLeaf, located⟩
  | regular entrance sole =>
    exact Or.inr ((surface.links vertex).regular_of_lowerRunStarts_singleton (receipt.closed vertex)
      _ receipt.strict entrance sole)
  | irregular _ _ _ _ =>
    rw [read] at retained
    exact False.elim retained

set_option genInjectivity false in
/-- A height-census inspection certifies the original tables or identifies the first failed obligation. -/
public inductive HeightInspection (census : Named system partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational) where
  /-- An actual vertex link was open. -/
  | openLink (vertex : Fin vertexCount) (openLink : (orders vertex).closed ≠ true)
  /-- Two different original vertices have equal physical heights. -/
  | tied (first last : Fin vertexCount) (different : first ≠ last)
      (equal : system.height (points first) = system.height (points last))
  /-- An original named leaf lacked an exact vertex or the sampled local index disagreed. -/
  | leaf (leaves : LeafHeights census owner points) (index : Fin partition.leaves.length)
      (failed : ¬ (leaves.get index).Accepted)
  /-- An uncovered original vertex failed its regular-link inspection. -/
  | vertex (leaves : LeafHeights census owner points) (checked : ∀ index, (leaves.get index).Accepted)
      (vertices : VertexHeights leaves orders) (vertex : Fin vertexCount)
      (failed : ¬ (vertices.get vertex).Accepted)
  /-- All original leaves and vertices were certified. -/
  | checked (receipt : HeightReceipt census orders points)

/-- Check equal heights against each original vertex, retaining any actual other occurrence. -/
private def heightTie (height : Fin vertexCount → Rational) (vertex : Fin vertexCount)
    (vertices : List (Fin vertexCount)) (whole : ∀ other, other ∈ vertices) :
    PLift (∀ other, height vertex = height other → vertex = other) ⊕
      {other : Fin vertexCount // vertex ≠ other ∧ height vertex = height other} := by
  let tied (other : Fin vertexCount) : Bool := decide (vertex ≠ other ∧ height vertex = height other)
  cases read : vertices.find? tied with
  | some other =>
    have accepted : tied other = true := Search.find?_eq_some_accepts_certificate read
    exact .inr ⟨other, of_decide_eq_true accepted⟩
  | none =>
    refine .inl ⟨fun other equal => ?_⟩
    by_cases same : vertex = other
    · exact same
    · have rejected := Search.find?_eq_none.mp read other (whole other)
      have accepted : tied other = true := decide_eq_true ⟨same, equal⟩
      rw [accepted] at rejected
      cases rejected

/-- Check the original height bank using the designated finite center search. -/
private def inspectHeightWith (census : Named system partition) (orders : VectorData (LinkOrder owner) vertexCount)
    (points : Fin vertexCount → Vector3 Rational) (matchIndex : Bool) : HeightInspection census orders points := by
  let vertices := List.ofFn (fun vertex : Fin vertexCount => vertex)
  have allVertices (vertex : Fin vertexCount) : vertex ∈ vertices := OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩
  let height (vertex : Fin vertexCount) := system.height (points vertex)
  let ties := DependentVector.ofFn fun vertex => heightTie height vertex vertices allVertices
  let untied (vertex : Fin vertexCount) : Prop := (ties.get vertex).isLeft
  letI (vertex : Fin vertexCount) : Decidable (untied vertex) := inferInstanceAs (Decidable ((ties.get vertex).isLeft))
  cases FiniteCheck.check (fun vertex => (orders vertex).closed = true) with
  | invalid vertex failure => exact .openLink vertex failure
  | valid closed =>
    cases FiniteCheck.check untied with
    | invalid first failure =>
      cases read : ties.get first with
      | inl _ =>
        apply False.elim (failure ?_)
        change (ties.get first).isLeft
        rw [read]
        rfl
      | inr conflict => exact .tied first conflict.val conflict.property.1 conflict.property.2
    | valid distinct =>
      have strict : Function.Injective height := by
        intro first last equal
        have retained := distinct first
        change (ties.get first).isLeft at retained
        cases read : ties.get first with
        | inl agrees => exact agrees.down last equal
        | inr _ =>
          rw [read] at retained
          cases retained
      let leaves : LeafHeights census owner points :=
        if matchIndex then
          let indices := vectorOfFn fun vertex => owner.heightIndex height vertex
          DependentVector.ofFn fun index =>
            LeafHeight.inspectIndex (census.leaf index) points indices (vectorOfFn_apply _) vertices allVertices
        else
          let residuals := LeafHeight.samples system points
          DependentVector.ofFn fun index =>
            LeafHeight.inspect (census.leaf index) points residuals (vectorOfFn_apply _) vertices allVertices
      cases FiniteCheck.check (fun index => (leaves.get index).Accepted) with
      | invalid index failure => exact .leaf leaves index failure
      | valid accepted =>
        let indices := List.ofFn (fun index : Fin partition.leaves.length => index)
        have whole (index : Fin partition.leaves.length) : index ∈ indices :=
          OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
        let inspected : VertexHeights leaves orders := DependentVector.ofFn fun vertex =>
          VertexHeight.inspect leaves (orders vertex) vertex indices whole
        cases FiniteCheck.check (fun vertex => (inspected.get vertex).Accepted) with
        | invalid vertex failure => exact .vertex leaves accepted inspected vertex failure
        | valid covered => exact .checked ⟨closed, strict, leaves, accepted, inspected, covered⟩

/-- Discover the original exact critical centers and check each remaining actual cyclic link.

A failed exact search exhausts the supplied rational mesh vertices for
an original interior zero. The exclusion concerns that finite bank.
-/
public def inspectHeight (census : Named system partition) (orders : VectorData (LinkOrder owner) vertexCount)
    (points : Fin vertexCount → Vector3 Rational) : HeightInspection census orders points :=
  inspectHeightWith census orders points false

/-- Match each original named leaf to a strictly interior original vertex of the same physical index.

The exact original mesh index pays each assignment, and all unassigned
vertices must still pass their actual cyclic link checks.
-/
public def inspectHeightByIndex (census : Named system partition)
    (orders : VectorData (LinkOrder owner) vertexCount)
    (points : Fin vertexCount → Vector3 Rational) : HeightInspection census orders points :=
  inspectHeightWith census orders points true

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.NamedScan

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (LinkOrder)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
  {system : NormalEquations equation ray} {partition : box.Partition}
  {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}

set_option genInjectivity false in
/-- Attempt to prepare a height census from the same retained normal-preimage leaf scan. -/
public inductive HeightInspection (scan : NamedScan system partition)
    (orders : VectorData (LinkOrder owner) vertexCount) (points : Fin vertexCount → Vector3 Rational) where
  /-- An actual original spatial leaf remains unresolved in the original scan. -/
  | unresolved (index : Fin partition.leaves.length) (failed : ¬ (scan.get index).Resolved)
  /-- The original complete scan is handed unchanged to the physical checker. -/
  | inspected (resolved : ∀ index, (scan.get index).Resolved)
      (result : Named.HeightInspection ⟨scan, resolved⟩ orders points)

/-- Check original spatial-leaf completeness before searching the actual mesh for representatives. -/
public def inspectHeight (scan : NamedScan system partition) (orders : VectorData (LinkOrder owner) vertexCount)
    (points : Fin vertexCount → Vector3 Rational) (matchIndex : Bool := false) : HeightInspection scan orders points :=
  match scan.verify with
  | .invalid index failed => .unresolved index failed
  | .valid resolved =>
    let census := (⟨scan, resolved⟩ : Named system partition)
    .inspected resolved (if matchIndex then census.inspectHeightByIndex orders points
      else census.inspectHeight orders points)

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.NamedScan
