import CardinalityNinePackedRow2_0
import CardinalityNinePackedRow2_1
import CardinalityNinePackedRow2_2
import CardinalityNinePackedRow2_3
import CardinalityNinePackedRow2_4
import CardinalityNinePackedRow2_5
import CardinalityNinePackedRow2_6
import CardinalityNinePackedRow2_7
import CardinalityNinePackedRow3_0
import CardinalityNinePackedRow3_1
import CardinalityNinePackedRow3_2
import CardinalityNinePackedRow3_3
import CardinalityNinePackedRow3_4
import CardinalityNinePackedRow3_5
import CardinalityNinePackedRow3_6
import CardinalityNinePackedRow3_7
import CardinalityNinePackedRow4_0
import CardinalityNinePackedRow4_1
import CardinalityNinePackedRow4_2
import CardinalityNinePackedRow4_3
import CardinalityNinePackedRow4_4
import CardinalityNinePackedRow4_5
import CardinalityNinePackedRow4_6
import CardinalityNinePackedRow4_7

namespace UnionClosedBoundary.NineMask

theorem resolve_packed_key (o : ℕ) (P : PackedKey)
    (ho : o ∈ ([2,3,4] : List ℕ)) (hp : P ∈ packedKeys o)
    (hfirst : packedDegree P.ds 0 ≤ 7) :
    ∃ w : PackedResolved, ∃ p : MaskRewire, rewireFits (P.high o) w.H p := by
  have base (o first : ℕ) (rs : List (PackedRow o))
      (checks : ∀ P ∈ packedKeysAt o first, P ∈ rs.map PackedRow.key)
      (pos : P ∈ packedKeys o) (atFirst : packedDegree P.ds 0 = first) :
      ∃ w : PackedResolved, ∃ p : MaskRewire, rewireFits (P.high o) w.H p := by
    have h : P ∈ packedKeysAt o first := List.mem_filter.mpr ⟨pos,decide_eq_true atFirst⟩
    obtain ⟨T,_,he⟩ := List.mem_map.mp (checks P h)
    exact ⟨T.target,T.perm,he ▸ T.fit⟩
  have first : packedDegree P.ds 0 = 0 ∨ packedDegree P.ds 0 = 1 ∨ packedDegree P.ds 0 = 2 ∨
      packedDegree P.ds 0 = 3 ∨ packedDegree P.ds 0 = 4 ∨ packedDegree P.ds 0 = 5 ∨
      packedDegree P.ds 0 = 6 ∨ packedDegree P.ds 0 = 7 := by omega
  simp at ho
  rcases ho with rfl|rfl|rfl <;> rcases first with f|f|f|f|f|f|f|f
  · exact base 2 0 _ packedRowsCover2_0 hp f
  · exact base 2 1 _ packedRowsCover2_1 hp f
  · exact base 2 2 _ packedRowsCover2_2 hp f
  · exact base 2 3 _ packedRowsCover2_3 hp f
  · exact base 2 4 _ packedRowsCover2_4 hp f
  · exact base 2 5 _ packedRowsCover2_5 hp f
  · exact base 2 6 _ packedRowsCover2_6 hp f
  · exact base 2 7 _ packedRowsCover2_7 hp f
  · exact base 3 0 _ packedRowsCover3_0 hp f
  · exact base 3 1 _ packedRowsCover3_1 hp f
  · exact base 3 2 _ packedRowsCover3_2 hp f
  · exact base 3 3 _ packedRowsCover3_3 hp f
  · exact base 3 4 _ packedRowsCover3_4 hp f
  · exact base 3 5 _ packedRowsCover3_5 hp f
  · exact base 3 6 _ packedRowsCover3_6 hp f
  · exact base 3 7 _ packedRowsCover3_7 hp f
  · exact base 4 0 _ packedRowsCover4_0 hp f
  · exact base 4 1 _ packedRowsCover4_1 hp f
  · exact base 4 2 _ packedRowsCover4_2 hp f
  · exact base 4 3 _ packedRowsCover4_3 hp f
  · exact base 4 4 _ packedRowsCover4_4 hp f
  · exact base 4 5 _ packedRowsCover4_5 hp f
  · exact base 4 6 _ packedRowsCover4_6 hp f
  · exact base 4 7 _ packedRowsCover4_7 hp f

#print axioms resolve_packed_key
end UnionClosedBoundary.NineMask
