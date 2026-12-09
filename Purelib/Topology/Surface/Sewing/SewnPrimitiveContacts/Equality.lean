module

public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Exact matching of directed source occurrences by the three native indices -/

namespace Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge

/-- Equal face indices and both equal ordered corners recover the same occurrence. -/
private theorem of_indices {faceCount : Nat} (left right : SourceEdge faceCount) :
    left.source = right.source → left.first = right.first → left.last = right.last → left = right := by
  cases left
  cases right
  intro face first last
  cases face
  cases first
  cases last
  rfl

/-- Decide whether the two original stored occurrences have the same directed face and corner indices. -/
public def decideSame {faceCount : Nat} (left right : SourceEdge faceCount) : Decidable (left = right) :=
  if same : left.source = right.source ∧ left.first = right.first ∧ left.last = right.last then
    .isTrue (of_indices left right same.1 same.2.1 same.2.2)
  else
    .isFalse (fun equal => same ⟨congrArg SourceEdge.source equal, congrArg SourceEdge.first equal,
      congrArg SourceEdge.last equal⟩)

end Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts.SourceEdge
