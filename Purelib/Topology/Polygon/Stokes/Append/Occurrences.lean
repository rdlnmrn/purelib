module

public import Purelib.Topology.Polygon.Stokes.Append
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Data.Fin

/-! Directed occurrence separation for the same two retained face blocks. -/

namespace Purelib.Topology.Polygon.Stokes.Triangulation

open Purelib.Data

/-- Two directed-occurrence-injective face banks with disjoint directions remain duplicate-free when appended. -/
public theorem append_edgeOccurrences_nodup {vertexCount firstCount lastCount : Nat}
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount)
    (firstUnique : ∀ a aSide b bSide, (first.faces a).edge aSide = (first.faces b).edge bSide →
      a = b ∧ aSide = bSide)
    (lastUnique : ∀ a aSide b bSide, (last.faces a).edge aSide = (last.faces b).edge bSide →
      a = b ∧ aSide = bSide)
    (disjoint : ∀ a aSide b bSide, (first.faces a).edge aSide ≠ (last.faces b).edge bSide) :
    (triangleEdgeOccurrences (append firstCount lastCount first last).faces).Nodup := by
  apply triangleEdgeOccurrences_nodup
  intro a aSide b bSide same
  rcases Fin.addCases_split a with ⟨left, leftRead⟩ | ⟨left, leftRead⟩
  · cases leftRead
    rcases Fin.addCases_split b with ⟨right, rightRead⟩ | ⟨right, rightRead⟩
    · cases rightRead
      have original := (congrArg (fun triangle => triangle.edge aSide)
          (append_left firstCount lastCount first last left)).symm.trans
        (same.trans (congrArg (fun triangle => triangle.edge bSide)
          (append_left firstCount lastCount first last right)))
      have identified := firstUnique left aSide right bSide original
      exact ⟨congrArg (Fin.castAdd lastCount) identified.1, identified.2⟩
    · cases rightRead
      exact (disjoint left aSide right bSide
        ((congrArg (fun triangle => triangle.edge aSide)
          (append_left firstCount lastCount first last left)).symm.trans
            (same.trans (congrArg (fun triangle => triangle.edge bSide)
              (append_right firstCount lastCount first last right))))).elim
  · cases leftRead
    rcases Fin.addCases_split b with ⟨right, rightRead⟩ | ⟨right, rightRead⟩
    · cases rightRead
      exact (disjoint right bSide left aSide
        ((congrArg (fun triangle => triangle.edge bSide)
          (append_left firstCount lastCount first last right)).symm.trans
            (same.symm.trans (congrArg (fun triangle => triangle.edge aSide)
              (append_right firstCount lastCount first last left))))).elim
    · cases rightRead
      have original := (congrArg (fun triangle => triangle.edge aSide)
          (append_right firstCount lastCount first last left)).symm.trans
        (same.trans (congrArg (fun triangle => triangle.edge bSide)
          (append_right firstCount lastCount first last right)))
      have identified := lastUnique left aSide right bSide original
      exact ⟨congrArg (Fin.natAdd firstCount) identified.1, identified.2⟩

/-- Appending two saved banks preserves the absence of loops in their actual directed occurrences. -/
public theorem append_edgeOccurrences_nonloop {vertexCount firstCount lastCount : Nat}
    (first : Triangulation vertexCount firstCount) (last : Triangulation vertexCount lastCount)
    (firstNonloop : ∀ edge ∈ triangleEdgeOccurrences first.faces, edge.start ≠ edge.finish)
    (lastNonloop : ∀ edge ∈ triangleEdgeOccurrences last.faces, edge.start ≠ edge.finish)
    (edge : OrientedEdge vertexCount)
    (member : edge ∈ triangleEdgeOccurrences (append firstCount lastCount first last).faces) :
    edge.start ≠ edge.finish := by
  rcases (triangleEdgeOccurrences_mem_iff _ _).mp member with ⟨face, side, same⟩
  rcases Fin.addCases_split face with ⟨left, leftRead⟩ | ⟨right, rightRead⟩
  · cases leftRead
    exact firstNonloop edge ((triangleEdgeOccurrences_mem_iff _ _).mpr ⟨left, side,
      (congrArg (fun triangle => triangle.edge side)
        (append_left firstCount lastCount first last left)).symm.trans same⟩)
  · cases rightRead
    exact lastNonloop edge ((triangleEdgeOccurrences_mem_iff _ _).mpr ⟨right, side,
      (congrArg (fun triangle => triangle.edge side)
        (append_right firstCount lastCount first last right)).symm.trans same⟩)

end Purelib.Topology.Polygon.Stokes.Triangulation
