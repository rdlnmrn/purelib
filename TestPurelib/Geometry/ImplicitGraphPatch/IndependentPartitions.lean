module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualPartitions
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualSourceComplement
import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
import Purelib.Data.Fin.Cases
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Algebra.FiniteSum.Fin
meta import Purelib.Topology.Mesh.CoordinateTriangulation
meta import Purelib.Algebra.FiniteSum.Fin
meta import Purelib.Data.Rat.Bounds.Abs
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualPartitions
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualSourceComplement
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Uniform
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Uniform
meta import Purelib.Geometry.Space.Sphere.Implicit
meta import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Variation
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Polynomial.Multivariate.Sparse

/-! # Signed curvature for two independently lifted sphere partitions -/

namespace TestPurelib.Geometry.ImplicitGraphPatch.IndependentPartitions

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → PlaneBox
open Purelib.Geometry.Space.Sphere (equation)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Geometry.Surfaces.Implicit.Graph
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The first whole box admits the positive horizontal graph of the unit sphere. -/
private def beforeBox : Box :=
  let horizontal : Bounds := ⟨57 / 100, 63 / 100, by decide +kernel⟩
  let vertical : Bounds := ⟨-81 / 100, -79 / 100, by decide +kernel⟩
  let height : Bounds := ⟨-1 / 100, 1 / 100, by decide +kernel⟩
  ⟨fun coordinate => if coordinate = 0 then horizontal else if coordinate = 1 then vertical else height⟩

/-- The separate whole box admits the negative vertical graph of the same sphere. -/
private def afterBox : Box :=
  let horizontal : Bounds := ⟨59 / 100, 61 / 100, by decide +kernel⟩
  let vertical : Bounds := ⟨-83 / 100, -77 / 100, by decide +kernel⟩
  let height : Bounds := ⟨-1 / 100, 1 / 100, by decide +kernel⟩
  ⟨fun coordinate => if coordinate = 0 then horizontal else if coordinate = 1 then vertical else height⟩

open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat
open Patch.Boundary (Subedge)
open Patch.Boundary.Subedge
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Integration.Partition renaming Interval → ClockCell

/-- One displayed rational source triangle on the original sphere patch. -/
private def triangles : List CoordinateTriangle :=
  [⟨⟨-801 / 1000, -1 / 1000⟩, ⟨-799 / 1000, -1 / 1000⟩, ⟨-799 / 1000, 1 / 1000⟩⟩]

/-- Divide the target projection into two independent original face slots. -/
private def splitFace (face : CoordinateTriangle) : List CoordinateTriangle :=
  let middle := ⟨(face.second.re + face.third.re) / 2, (face.second.im + face.third.im) / 2⟩
  [⟨face.first, face.second, middle⟩, ⟨middle, face.third, face.first⟩]

/-- Decide an actual displayed interval membership. -/
local instance (bounds : Bounds) (point : Rational) : Decidable (bounds.Contains point) :=
  inferInstanceAs (Decidable (bounds.lower ≤ point ∧ point ≤ bounds.upper))

/-- The explicit source parameter box is independent of the admission proof. -/
private def sourcePlane : PlaneBox :=
  ⟨-81 / 100, -79 / 100, -1 / 100, 1 / 100, by decide +kernel, by decide +kernel⟩

/-- The separate target graph retains the original transverse box. -/
private def targetPlane : PlaneBox :=
  ⟨-1 / 100, 1 / 100, 59 / 100, 61 / 100, by decide +kernel, by decide +kernel⟩

/-- An original sphere subedge with descending common coordinate determines the directed strip. -/
private def directedSide : Triangle :=
  ⟨⟨-4 / 5, 1 / 200⟩, ⟨-4 / 5, -1 / 200⟩, ⟨-799 / 1000, -1 / 200⟩, by decide +kernel⟩

/-- Independently lift two actual target faces and transport their signed reading to the original single source face. -/
private def signedSphereComparison : Bool :=
  match Patch.inspect equation beforeBox 0, Patch.inspect equation afterBox 1 with
  | .certified before _, .certified after _ =>
    let mesh := CoordinateTriangulation.build triangles
    have parameters : ∀ index, before.parameterBox.Contains (mesh.coordinate index) := by
      change ∀ index, sourcePlane.Contains (mesh.coordinate index)
      dsimp only [mesh]
      decide +kernel
    let source := Patch.VertexLifts.prepare before mesh 8 parameters
    let sourceFace : Fin triangles.length := ⟨0, by decide +kernel⟩
    let rows := splitFace (source.projectedFace after sourceFace)
    let targetMesh := CoordinateTriangulation.build rows
    let stripTriangles : Fin 0 → Triangle := Fin.elim0
    let stripSides : Fin 0 → Fin 3 := Fin.elim0
    let stripEdges : ∀ i, Subedge before (stripTriangles i) (stripSides i) := fun i => i.elim0
    let firstRanges := DerivativeRanges.ofEquation equation beforeBox
    let stripBounds : ∀ i, Bound (stripEdges i) firstRanges (0 : Rational) := fun i => i.elim0
    let cover := source.inspectCoverage after stripBounds rows
    match cover.2, source.inspectTargetAnchors afterBox with
    | .accepted complete sources matched strips paid, .valid inside =>
      if targetParameters : ∀ i, targetPlane.Contains (targetMesh.coordinate i) then
        let target := Patch.VertexLifts.prepare after targetMesh 9 targetParameters
        let firstJet := PolynomialJet.ofRanges firstRanges
        let lastJet := PolynomialJet.ofRanges (DerivativeRanges.ofEquation equation afterBox)
        let variation := after.periodVariation lastJet
        let grid := QuarterPeriod.Quadrature.build 2
        let gap := source.curvatureGap target firstJet lastJet variation grid inside cover.1 complete
          sources matched strips paid
        let sourceFees := sourceRetagCost (scans := cover.1.get) complete variation grid
          (fun i => source.targetTag after i 9 (inside i))
          (fun i => target.points (targetMesh.triangulation.faces i).first)
        let incomplete := source.inspectCoverage after stripBounds (rows.take 1)
        let incompleteReported := match incomplete.2 with
          | .sourceBoundary placements checks index _ =>
            let complements := incomplete.1.inspectSourceComplements placements
            match complements.verify with
            | .invalid .. => false
            | .valid reconstructed =>
              let targetStrips := incomplete.1.inspectAssignedStrips placements
              let sourceTags := fun face => source.targetTag after face 9 (inside face)
              let targetAnchor := targetMesh.triangulation.faces (0 : Fin 2)
              let targetTags := fun _ => target.points targetAnchor.first
              have _corrected := incomplete.1.abs_independentReading_add_sourceResidue_le placements
                complements reconstructed targetStrips (fun strip => strip.elim0) variation grid sourceTags targetTags
                (fun face => after.liftAt_inside _ _ _) (fun _ => target.inside targetAnchor.first)
              let residue := Arrangement.sourceResidueReading complements
                (fun face => after.orientedFullTurnAt lastJet grid (sourceTags face))
              let unplaced := match (Arrangement.inspectSourceResidue complements).verify with
                | .unplaced .. => true
                | _ => false
              unplaced && decide (0 < (checks.get index).val.residual.length ∧
                0 < (complements.get index).remainder.length ∧ 0 < Fraction.abs residue)
          | _ => false
        let coveredStrip :=
          have insideStrip : ∀ slot, before.Contains (directedSide.vertex slot) := by
            intro slot
            change (beforeBox.axis 1).Contains (directedSide.vertex slot).x ∧
              (beforeBox.axis 2).Contains (directedSide.vertex slot).y
            rcases Purelib.Data.Fin.Cases.three slot with rfl | rfl | rfl <;> decide +kernel
          let clocks : ClockCell := ⟨0, 1⟩
          let edge := Subedge.prepare before directedSide 0 insideStrip clocks
            (by decide +kernel) (by decide +kernel) 12 5
          let supportedEdges : Fin 1 → Subedge before directedSide 0 := fun _ => edge
          let supportedBounds : ∀ i, Bound (supportedEdges i) firstRanges (1 / 100 : Rational) :=
            fun i => (supportedEdges i).prepareBound firstRanges (1 / 100) (by decide +kernel)
          let incomplete := source.inspectCoverage after supportedBounds (rows.take 1)
          match incomplete.2 with
          | .sourceBoundary placements _ index _ =>
              let complements := incomplete.1.inspectSourceComplements placements
              match complements.verify with
              | .invalid .. => false
              | .valid reconstructed =>
                let residue := Arrangement.inspectSourceResidue complements
                match residue.verify with
                | .accepted residueComplete _ _ sourceStrips sourcePaid =>
                  let targetStrips := incomplete.1.inspectAssignedStrips placements
                  match targetStrips.verify with
                  | .invalid .. => false
                  | .valid targetPaid =>
                    let sourceTags := fun face => source.targetTag after face 9 (inside face)
                    let targetAnchor := targetMesh.triangulation.faces (0 : Fin 2)
                    let targetTags := fun _ => target.points targetAnchor.first
                    have _checked := incomplete.1.abs_independentReading_sub_le_of_complements placements
                      complements reconstructed targetStrips targetPaid residueComplete sourceStrips sourcePaid
                      variation grid
                      sourceTags targetTags (fun _ => after.liftAt_inside _ _ _)
                      (fun _ => target.inside targetAnchor.first)
                    let reading := Arrangement.sourceResidueReading complements
                      (fun face => after.orientedFullTurnAt lastJet grid (sourceTags face))
                    let ceiling := (after.curvatureRange lastJet grid).val.magnitude
                    decide (0 < (complements.get index).remainder.length ∧ 0 < Fraction.abs reading ∧
                      Fraction.abs reading ≤ (supportedBounds 0).area after * ceiling)
                | _ => false
          | _ => false
        incompleteReported && coveredStrip && decide (0 < gap.val ∧ 0 < sourceFees sourceFace ∧
          0 < sumFin (source.sourceTerm firstJet grid) ∧ 0 < sumFin (target.sourceTerm lastJet grid) ∧
          1 < (sourceOccurrences cover.1.get complete sourceFace).length)
      else false
    | _, _ => false
  | _, _ => false

#guard signedSphereComparison

end TestPurelib.Geometry.ImplicitGraphPatch.IndependentPartitions
