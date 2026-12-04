module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path.Face
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path.Join
public import Purelib.Topology.Surface.Triangulation.Components
import Purelib.Topology.Surface.Triangulation.DualConnection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs

/-! # Original level-set paths over finite checked mesh face walks -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path

open Purelib.Data.Rat
open Bounds.Abs (abs_of_nonnegative)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition MateWalk)
open SectionInput.Prepared
open FaceLift (ConvexWeights)
open FaceLift.Transition (ReturnBudget midpointWeights linearPosition_mate_midpoint)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : SectionInput.Prepared input equation} {proposal : MeshProposal prepared.flat.source}

set_option genInjectivity false in
/-- An original level-set path with the two actual endpoint point names.

Each endpoint reads the same synchronized original sample at every
depth. This permits different retained geometric charts or enclosures
for that same representative at a shared seam.
-/
public structure Between (first last : PointApproximation box equation) where
  /-- The actual path in the original polynomial level set. -/
  path : Path box equation
  /-- Its first clock reads the supplied first point. -/
  first_eq : ∀ depth axis, (path.point Clock.first).sample depth axis = first.sample depth axis
  /-- Its final clock reads the supplied last point. -/
  last_eq : ∀ depth axis, (path.point Clock.last).sample depth axis = last.sample depth axis

/-- An exact convex tuple gives its original fully indexed face lift. -/
private abbrev liftAt (prepared : SectionInput.Prepared input equation)
    (face : Fin prepared.flat.faceCount) (weights : ConvexWeights) : FaceLift prepared face weights.val :=
  prepared.liftFace face weights.val weights.property.1 weights.property.2

/-- Lift the actual finite face walk to a productive path in the original level set.

Each step passes through the two exact retained mate midpoints in their
own oriented charts. The original shared fibers identify their readings,
and joining uses the moduli of the actual lifted segments.
-/
public def ofWalk (prepared : SectionInput.Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal) :
    {first last : Fin prepared.flat.faceCount} →
      MateWalk mesh.manifold.incidence first last → (source target : ConvexWeights) →
      Between (ofFaceLift (prepared.liftFace first source.val source.property.1 source.property.2))
        (ofFaceLift (prepared.liftFace last target.val target.property.1 target.property.2))
  | _, _, .nil face, source, target => by
    let initial := liftAt prepared face source
    let finish := liftAt prepared face target
    let path := ofFace initial source target
    refine ⟨path, ?_, ?_⟩
    · intro depth axis
      exact (ofFace_first initial source target depth axis).trans
        (ofFaceLift_sample_congr (initial.withWeights source) initial rfl depth axis)
    · intro depth axis
      exact (ofFace_last initial source target depth axis).trans
        (ofFaceLift_sample_congr (initial.withWeights target) finish rfl depth axis)
  | _, _, .cons original paired matched tail, source, target => by
    let initial := liftAt prepared original.face source
    let firstMid := midpointWeights original.position
    let lastMid := midpointWeights paired.position
    let front := ofFace initial source firstMid
    let back := ofWalk prepared mesh tail lastMid target
    have seam (depth : Nat) (axis : Fin 3) :
        (front.point Clock.last).sample depth axis = (back.path.point Clock.first).sample depth axis := by
      exact (ofFace_last initial source firstMid depth axis).trans
        ((ofFaceLift_sample_congr (initial.withWeights firstMid) (liftAt prepared paired.face lastMid)
          (linearPosition_mate_midpoint prepared mesh original paired matched) depth axis).trans
          (back.first_eq depth axis).symm)
    refine ⟨front.join back.path seam, ?_, ?_⟩
    · intro depth axis
      rw [join_first]
      exact (ofFace_first initial source firstMid depth axis).trans
        (ofFaceLift_sample_congr (initial.withWeights source) initial rfl depth axis)
    · intro depth axis
      rw [join_last]
      exact back.last_eq depth axis

/-- Identical synchronized original samples give the same checked component. -/
private theorem component_eq_of_sameSamples
    {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
    (saved : SecantRanges equation box) {first last : PointApproximation box equation}
    (source : PointLocation mesh partition first) (target : PointLocation mesh partition last)
    (same : ∀ depth axis, first.sample depth axis = last.sample depth axis) :
    partition.root source.location.index = partition.root target.location.index := by
  let budget := ReturnBudget.prepare prepared prepared saved 1 (by decide +kernel)
  let floor := first.residualDepth budget.residual
  let depth := max (max source.depth target.depth) floor
  have before : source.depth ≤ depth := (Purelib.Data.Nat.Order.le_max_left _ _).trans
    (Purelib.Data.Nat.Order.le_max_left _ _)
  have after : target.depth ≤ depth := (Purelib.Data.Nat.Order.le_max_right _ _).trans
    (Purelib.Data.Nat.Order.le_max_left _ _)
  apply source.component_eq_of_closeSamples target budget before after
  · exact (first.residual_lt budget.residual_pos (Purelib.Data.Nat.Order.le_max_right _ _)).le
  · intro axis
    rw [same depth axis, sub_self, abs_of_nonnegative (Basic.le_refl _)]
    exact budget.gap_pos.le

/-- Any joined original path keeps both supplied endpoint names in the same certified component. -/
public theorem Between.component_eq (prepared : SectionInput.Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (saved : SecantRanges equation box)
    {first last : PointApproximation box equation} (path : Between first last) :
    partition.root (prepared.locatePointApproximation mesh partition saved first).location.index =
      partition.root (prepared.locatePointApproximation mesh partition saved last).location.index := by
  let locate := prepared.locatePointApproximation mesh partition saved
  have initial := component_eq_of_sameSamples saved (locate (path.path.point Clock.first)) (locate first) path.first_eq
  have terminal := component_eq_of_sameSamples saved (locate (path.path.point Clock.last)) (locate last) path.last_eq
  have through := path.path.component_eq prepared mesh partition saved Clock.first Clock.last
  exact initial.symm.trans (through.trans terminal)

/-- Two displayed lifted original face points are path joined precisely when their original mesh roots agree.

Root equality computes an actual finite mate walk and a productive
original path through its shared fibers. The converse follows from the
original path's clock modulus and the exact original point locations.
-/
public theorem root_eq_iff_between (prepared : SectionInput.Prepared input equation)
    {proposal : MeshProposal prepared.flat.source} (mesh : SectionMesh proposal)
    (partition : ComponentPartition mesh.manifold.incidence) (saved : SecantRanges equation box)
    (first last : Fin prepared.flat.faceCount) (source target : ConvexWeights) :
    partition.root first = partition.root last ↔
      Nonempty (Between (ofFaceLift (prepared.liftFace first source.val source.property.1 source.property.2))
        (ofFaceLift (prepared.liftFace last target.val target.property.1 target.property.2))) := by
  constructor
  · intro same
    exact ⟨ofWalk prepared mesh (partition.connect first last same) source target⟩
  · rintro ⟨path⟩
    let locate := prepared.locatePointApproximation mesh partition saved
    let a := liftAt prepared first source
    let b := liftAt prepared last target
    have start := (locate (ofFaceLift a)).component_ofFaceLift a
    have finish := (locate (ofFaceLift b)).component_ofFaceLift b
    exact start.symm.trans ((path.component_eq prepared mesh partition saved).trans finish)

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path
