import CardinalitySevenSymmetry

namespace UnionClosedBoundary.Search.Seven

open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 8192

abbrev PermRow := List Nat × List Nat

def inverseLookup (q : List Nat) (k : Fin 7) : Fin 7 :=
  Fin.ofNat 7 (q[k.val]?.getD 0)

def actionCheck (r : PermRow) : Bool :=
  decide (∀ i j : Fin 7, inverseLookup r.2 i = inverseLookup r.2 j → i = j) &&
  decide (∀ i : Fin 7, i.val < 3 ↔ (inverseLookup r.2 i).val < 3) &&
  (Array.finRange 128).all (fun m => act r.1 m == pullMask (inverseLookup r.2) m)

theorem original_act_of_check (r : PermRow) (hr : actionCheck r = true) :
    ∃ e : Equiv.Perm (Fin 7), anchor.map e.toEmbedding = anchor ∧
        ∀ m, (original (act r.1 m)).map e.toEmbedding = original m := by
  simp only [actionCheck, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨hi,hfix⟩,heval⟩ := hr
  let e : Equiv.Perm (Fin 7) := Equiv.ofBijective (inverseLookup r.2)
    ⟨hi, Finite.surjective_of_injective hi⟩
  refine ⟨e, ?_, ?_⟩
  · ext k
    obtain ⟨j,rfl⟩ := e.surjective k
    have range (k : Fin 7) : k ∈ anchor ↔ k.val < 3 := by
      revert k
      decide +kernel
    change e j ∈ anchor.map e.toEmbedding ↔ e j ∈ anchor
    simp only [Finset.mem_map_equiv]
    rw [e.symm_apply_apply, range, range]
    exact hfix j
  · intro m
    have hm : m ∈ Array.finRange 128 := by
      exact Array.mem_of_getElem? (show (Array.finRange 128)[m.val]? = some m by
        
        simp)
    have h := beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp heval m hm)
    rw [h]
    exact original_pullMask e m


def prChunk0 : Array PermRow := #[([0, 1, 2, 3, 4, 6, 5],[0, 1, 2, 3, 4, 6, 5]),([0, 1, 2, 3, 5, 4, 6],[0, 1, 2, 3, 5, 4, 6]),([0, 1, 2, 3, 5, 6, 4],[0, 1, 2, 3, 6, 4, 5])]
private theorem prChunk0_ok : prChunk0.all actionCheck = true := by decide +kernel
def prChunk1 : Array PermRow := #[([0, 1, 2, 3, 6, 4, 5],[0, 1, 2, 3, 5, 6, 4]),([0, 1, 2, 3, 6, 5, 4],[0, 1, 2, 3, 6, 5, 4]),([0, 1, 2, 4, 3, 5, 6],[0, 1, 2, 4, 3, 5, 6])]
private theorem prChunk1_ok : prChunk1.all actionCheck = true := by decide +kernel
def prChunk2 : Array PermRow := #[([0, 1, 2, 4, 3, 6, 5],[0, 1, 2, 4, 3, 6, 5]),([0, 1, 2, 4, 5, 3, 6],[0, 1, 2, 5, 3, 4, 6]),([0, 1, 2, 4, 5, 6, 3],[0, 1, 2, 6, 3, 4, 5])]
private theorem prChunk2_ok : prChunk2.all actionCheck = true := by decide +kernel
def prChunk3 : Array PermRow := #[([0, 1, 2, 4, 6, 3, 5],[0, 1, 2, 5, 3, 6, 4]),([0, 1, 2, 4, 6, 5, 3],[0, 1, 2, 6, 3, 5, 4]),([0, 1, 2, 5, 3, 4, 6],[0, 1, 2, 4, 5, 3, 6])]
private theorem prChunk3_ok : prChunk3.all actionCheck = true := by decide +kernel
def prChunk4 : Array PermRow := #[([0, 1, 2, 5, 3, 6, 4],[0, 1, 2, 4, 6, 3, 5]),([0, 1, 2, 5, 4, 3, 6],[0, 1, 2, 5, 4, 3, 6]),([0, 1, 2, 5, 4, 6, 3],[0, 1, 2, 6, 4, 3, 5])]
private theorem prChunk4_ok : prChunk4.all actionCheck = true := by decide +kernel
def prChunk5 : Array PermRow := #[([0, 1, 2, 5, 6, 3, 4],[0, 1, 2, 5, 6, 3, 4]),([0, 1, 2, 5, 6, 4, 3],[0, 1, 2, 6, 5, 3, 4]),([0, 1, 2, 6, 3, 4, 5],[0, 1, 2, 4, 5, 6, 3])]
private theorem prChunk5_ok : prChunk5.all actionCheck = true := by decide +kernel
def prChunk6 : Array PermRow := #[([0, 1, 2, 6, 3, 5, 4],[0, 1, 2, 4, 6, 5, 3]),([0, 1, 2, 6, 4, 3, 5],[0, 1, 2, 5, 4, 6, 3]),([0, 1, 2, 6, 4, 5, 3],[0, 1, 2, 6, 4, 5, 3])]
private theorem prChunk6_ok : prChunk6.all actionCheck = true := by decide +kernel
def prChunk7 : Array PermRow := #[([0, 1, 2, 6, 5, 3, 4],[0, 1, 2, 5, 6, 4, 3]),([0, 1, 2, 6, 5, 4, 3],[0, 1, 2, 6, 5, 4, 3]),([0, 2, 1, 3, 4, 5, 6],[0, 2, 1, 3, 4, 5, 6])]
private theorem prChunk7_ok : prChunk7.all actionCheck = true := by decide +kernel
def prChunk8 : Array PermRow := #[([0, 2, 1, 3, 4, 6, 5],[0, 2, 1, 3, 4, 6, 5]),([0, 2, 1, 3, 5, 4, 6],[0, 2, 1, 3, 5, 4, 6]),([0, 2, 1, 3, 5, 6, 4],[0, 2, 1, 3, 6, 4, 5])]
private theorem prChunk8_ok : prChunk8.all actionCheck = true := by decide +kernel
def prChunk9 : Array PermRow := #[([0, 2, 1, 3, 6, 4, 5],[0, 2, 1, 3, 5, 6, 4]),([0, 2, 1, 3, 6, 5, 4],[0, 2, 1, 3, 6, 5, 4]),([0, 2, 1, 4, 3, 5, 6],[0, 2, 1, 4, 3, 5, 6])]
private theorem prChunk9_ok : prChunk9.all actionCheck = true := by decide +kernel
def prChunk10 : Array PermRow := #[([0, 2, 1, 4, 3, 6, 5],[0, 2, 1, 4, 3, 6, 5]),([0, 2, 1, 4, 5, 3, 6],[0, 2, 1, 5, 3, 4, 6]),([0, 2, 1, 4, 5, 6, 3],[0, 2, 1, 6, 3, 4, 5])]
private theorem prChunk10_ok : prChunk10.all actionCheck = true := by decide +kernel
def prChunk11 : Array PermRow := #[([0, 2, 1, 4, 6, 3, 5],[0, 2, 1, 5, 3, 6, 4]),([0, 2, 1, 4, 6, 5, 3],[0, 2, 1, 6, 3, 5, 4]),([0, 2, 1, 5, 3, 4, 6],[0, 2, 1, 4, 5, 3, 6])]
private theorem prChunk11_ok : prChunk11.all actionCheck = true := by decide +kernel
def prChunk12 : Array PermRow := #[([0, 2, 1, 5, 3, 6, 4],[0, 2, 1, 4, 6, 3, 5]),([0, 2, 1, 5, 4, 3, 6],[0, 2, 1, 5, 4, 3, 6]),([0, 2, 1, 5, 4, 6, 3],[0, 2, 1, 6, 4, 3, 5])]
private theorem prChunk12_ok : prChunk12.all actionCheck = true := by decide +kernel
def prChunk13 : Array PermRow := #[([0, 2, 1, 5, 6, 3, 4],[0, 2, 1, 5, 6, 3, 4]),([0, 2, 1, 5, 6, 4, 3],[0, 2, 1, 6, 5, 3, 4]),([0, 2, 1, 6, 3, 4, 5],[0, 2, 1, 4, 5, 6, 3])]
private theorem prChunk13_ok : prChunk13.all actionCheck = true := by decide +kernel
def prChunk14 : Array PermRow := #[([0, 2, 1, 6, 3, 5, 4],[0, 2, 1, 4, 6, 5, 3]),([0, 2, 1, 6, 4, 3, 5],[0, 2, 1, 5, 4, 6, 3]),([0, 2, 1, 6, 4, 5, 3],[0, 2, 1, 6, 4, 5, 3])]
private theorem prChunk14_ok : prChunk14.all actionCheck = true := by decide +kernel
def prChunk15 : Array PermRow := #[([0, 2, 1, 6, 5, 3, 4],[0, 2, 1, 5, 6, 4, 3]),([0, 2, 1, 6, 5, 4, 3],[0, 2, 1, 6, 5, 4, 3]),([1, 0, 2, 3, 4, 5, 6],[1, 0, 2, 3, 4, 5, 6])]
private theorem prChunk15_ok : prChunk15.all actionCheck = true := by decide +kernel
def prChunk16 : Array PermRow := #[([1, 0, 2, 3, 4, 6, 5],[1, 0, 2, 3, 4, 6, 5]),([1, 0, 2, 3, 5, 4, 6],[1, 0, 2, 3, 5, 4, 6]),([1, 0, 2, 3, 5, 6, 4],[1, 0, 2, 3, 6, 4, 5])]
private theorem prChunk16_ok : prChunk16.all actionCheck = true := by decide +kernel
def prChunk17 : Array PermRow := #[([1, 0, 2, 3, 6, 4, 5],[1, 0, 2, 3, 5, 6, 4]),([1, 0, 2, 3, 6, 5, 4],[1, 0, 2, 3, 6, 5, 4]),([1, 0, 2, 4, 3, 5, 6],[1, 0, 2, 4, 3, 5, 6])]
private theorem prChunk17_ok : prChunk17.all actionCheck = true := by decide +kernel
def prChunk18 : Array PermRow := #[([1, 0, 2, 4, 3, 6, 5],[1, 0, 2, 4, 3, 6, 5]),([1, 0, 2, 4, 5, 3, 6],[1, 0, 2, 5, 3, 4, 6]),([1, 0, 2, 4, 5, 6, 3],[1, 0, 2, 6, 3, 4, 5])]
private theorem prChunk18_ok : prChunk18.all actionCheck = true := by decide +kernel
def prChunk19 : Array PermRow := #[([1, 0, 2, 4, 6, 3, 5],[1, 0, 2, 5, 3, 6, 4]),([1, 0, 2, 4, 6, 5, 3],[1, 0, 2, 6, 3, 5, 4]),([1, 0, 2, 5, 3, 4, 6],[1, 0, 2, 4, 5, 3, 6])]
private theorem prChunk19_ok : prChunk19.all actionCheck = true := by decide +kernel
def prChunk20 : Array PermRow := #[([1, 0, 2, 5, 3, 6, 4],[1, 0, 2, 4, 6, 3, 5]),([1, 0, 2, 5, 4, 3, 6],[1, 0, 2, 5, 4, 3, 6]),([1, 0, 2, 5, 4, 6, 3],[1, 0, 2, 6, 4, 3, 5])]
private theorem prChunk20_ok : prChunk20.all actionCheck = true := by decide +kernel
def prChunk21 : Array PermRow := #[([1, 0, 2, 5, 6, 3, 4],[1, 0, 2, 5, 6, 3, 4]),([1, 0, 2, 5, 6, 4, 3],[1, 0, 2, 6, 5, 3, 4]),([1, 0, 2, 6, 3, 4, 5],[1, 0, 2, 4, 5, 6, 3])]
private theorem prChunk21_ok : prChunk21.all actionCheck = true := by decide +kernel
def prChunk22 : Array PermRow := #[([1, 0, 2, 6, 3, 5, 4],[1, 0, 2, 4, 6, 5, 3]),([1, 0, 2, 6, 4, 3, 5],[1, 0, 2, 5, 4, 6, 3]),([1, 0, 2, 6, 4, 5, 3],[1, 0, 2, 6, 4, 5, 3])]
private theorem prChunk22_ok : prChunk22.all actionCheck = true := by decide +kernel
def prChunk23 : Array PermRow := #[([1, 0, 2, 6, 5, 3, 4],[1, 0, 2, 5, 6, 4, 3]),([1, 0, 2, 6, 5, 4, 3],[1, 0, 2, 6, 5, 4, 3]),([1, 2, 0, 3, 4, 5, 6],[2, 0, 1, 3, 4, 5, 6])]
private theorem prChunk23_ok : prChunk23.all actionCheck = true := by decide +kernel
def prChunk24 : Array PermRow := #[([1, 2, 0, 3, 4, 6, 5],[2, 0, 1, 3, 4, 6, 5]),([1, 2, 0, 3, 5, 4, 6],[2, 0, 1, 3, 5, 4, 6]),([1, 2, 0, 3, 5, 6, 4],[2, 0, 1, 3, 6, 4, 5])]
private theorem prChunk24_ok : prChunk24.all actionCheck = true := by decide +kernel
def prChunk25 : Array PermRow := #[([1, 2, 0, 3, 6, 4, 5],[2, 0, 1, 3, 5, 6, 4]),([1, 2, 0, 3, 6, 5, 4],[2, 0, 1, 3, 6, 5, 4]),([1, 2, 0, 4, 3, 5, 6],[2, 0, 1, 4, 3, 5, 6])]
private theorem prChunk25_ok : prChunk25.all actionCheck = true := by decide +kernel
def prChunk26 : Array PermRow := #[([1, 2, 0, 4, 3, 6, 5],[2, 0, 1, 4, 3, 6, 5]),([1, 2, 0, 4, 5, 3, 6],[2, 0, 1, 5, 3, 4, 6]),([1, 2, 0, 4, 5, 6, 3],[2, 0, 1, 6, 3, 4, 5])]
private theorem prChunk26_ok : prChunk26.all actionCheck = true := by decide +kernel
def prChunk27 : Array PermRow := #[([1, 2, 0, 4, 6, 3, 5],[2, 0, 1, 5, 3, 6, 4]),([1, 2, 0, 4, 6, 5, 3],[2, 0, 1, 6, 3, 5, 4]),([1, 2, 0, 5, 3, 4, 6],[2, 0, 1, 4, 5, 3, 6])]
private theorem prChunk27_ok : prChunk27.all actionCheck = true := by decide +kernel
def prChunk28 : Array PermRow := #[([1, 2, 0, 5, 3, 6, 4],[2, 0, 1, 4, 6, 3, 5]),([1, 2, 0, 5, 4, 3, 6],[2, 0, 1, 5, 4, 3, 6]),([1, 2, 0, 5, 4, 6, 3],[2, 0, 1, 6, 4, 3, 5])]
private theorem prChunk28_ok : prChunk28.all actionCheck = true := by decide +kernel
def prChunk29 : Array PermRow := #[([1, 2, 0, 5, 6, 3, 4],[2, 0, 1, 5, 6, 3, 4]),([1, 2, 0, 5, 6, 4, 3],[2, 0, 1, 6, 5, 3, 4]),([1, 2, 0, 6, 3, 4, 5],[2, 0, 1, 4, 5, 6, 3])]
private theorem prChunk29_ok : prChunk29.all actionCheck = true := by decide +kernel
def prChunk30 : Array PermRow := #[([1, 2, 0, 6, 3, 5, 4],[2, 0, 1, 4, 6, 5, 3]),([1, 2, 0, 6, 4, 3, 5],[2, 0, 1, 5, 4, 6, 3]),([1, 2, 0, 6, 4, 5, 3],[2, 0, 1, 6, 4, 5, 3])]
private theorem prChunk30_ok : prChunk30.all actionCheck = true := by decide +kernel
def prChunk31 : Array PermRow := #[([1, 2, 0, 6, 5, 3, 4],[2, 0, 1, 5, 6, 4, 3]),([1, 2, 0, 6, 5, 4, 3],[2, 0, 1, 6, 5, 4, 3]),([2, 0, 1, 3, 4, 5, 6],[1, 2, 0, 3, 4, 5, 6])]
private theorem prChunk31_ok : prChunk31.all actionCheck = true := by decide +kernel
def prChunk32 : Array PermRow := #[([2, 0, 1, 3, 4, 6, 5],[1, 2, 0, 3, 4, 6, 5]),([2, 0, 1, 3, 5, 4, 6],[1, 2, 0, 3, 5, 4, 6]),([2, 0, 1, 3, 5, 6, 4],[1, 2, 0, 3, 6, 4, 5])]
private theorem prChunk32_ok : prChunk32.all actionCheck = true := by decide +kernel
def prChunk33 : Array PermRow := #[([2, 0, 1, 3, 6, 4, 5],[1, 2, 0, 3, 5, 6, 4]),([2, 0, 1, 3, 6, 5, 4],[1, 2, 0, 3, 6, 5, 4]),([2, 0, 1, 4, 3, 5, 6],[1, 2, 0, 4, 3, 5, 6])]
private theorem prChunk33_ok : prChunk33.all actionCheck = true := by decide +kernel
def prChunk34 : Array PermRow := #[([2, 0, 1, 4, 3, 6, 5],[1, 2, 0, 4, 3, 6, 5]),([2, 0, 1, 4, 5, 3, 6],[1, 2, 0, 5, 3, 4, 6]),([2, 0, 1, 4, 5, 6, 3],[1, 2, 0, 6, 3, 4, 5])]
private theorem prChunk34_ok : prChunk34.all actionCheck = true := by decide +kernel
def prChunk35 : Array PermRow := #[([2, 0, 1, 4, 6, 3, 5],[1, 2, 0, 5, 3, 6, 4]),([2, 0, 1, 4, 6, 5, 3],[1, 2, 0, 6, 3, 5, 4]),([2, 0, 1, 5, 3, 4, 6],[1, 2, 0, 4, 5, 3, 6])]
private theorem prChunk35_ok : prChunk35.all actionCheck = true := by decide +kernel
def prChunk36 : Array PermRow := #[([2, 0, 1, 5, 3, 6, 4],[1, 2, 0, 4, 6, 3, 5]),([2, 0, 1, 5, 4, 3, 6],[1, 2, 0, 5, 4, 3, 6]),([2, 0, 1, 5, 4, 6, 3],[1, 2, 0, 6, 4, 3, 5])]
private theorem prChunk36_ok : prChunk36.all actionCheck = true := by decide +kernel
def prChunk37 : Array PermRow := #[([2, 0, 1, 5, 6, 3, 4],[1, 2, 0, 5, 6, 3, 4]),([2, 0, 1, 5, 6, 4, 3],[1, 2, 0, 6, 5, 3, 4]),([2, 0, 1, 6, 3, 4, 5],[1, 2, 0, 4, 5, 6, 3])]
private theorem prChunk37_ok : prChunk37.all actionCheck = true := by decide +kernel
def prChunk38 : Array PermRow := #[([2, 0, 1, 6, 3, 5, 4],[1, 2, 0, 4, 6, 5, 3]),([2, 0, 1, 6, 4, 3, 5],[1, 2, 0, 5, 4, 6, 3]),([2, 0, 1, 6, 4, 5, 3],[1, 2, 0, 6, 4, 5, 3])]
private theorem prChunk38_ok : prChunk38.all actionCheck = true := by decide +kernel
def prChunk39 : Array PermRow := #[([2, 0, 1, 6, 5, 3, 4],[1, 2, 0, 5, 6, 4, 3]),([2, 0, 1, 6, 5, 4, 3],[1, 2, 0, 6, 5, 4, 3]),([2, 1, 0, 3, 4, 5, 6],[2, 1, 0, 3, 4, 5, 6])]
private theorem prChunk39_ok : prChunk39.all actionCheck = true := by decide +kernel
def prChunk40 : Array PermRow := #[([2, 1, 0, 3, 4, 6, 5],[2, 1, 0, 3, 4, 6, 5]),([2, 1, 0, 3, 5, 4, 6],[2, 1, 0, 3, 5, 4, 6]),([2, 1, 0, 3, 5, 6, 4],[2, 1, 0, 3, 6, 4, 5])]
private theorem prChunk40_ok : prChunk40.all actionCheck = true := by decide +kernel
def prChunk41 : Array PermRow := #[([2, 1, 0, 3, 6, 4, 5],[2, 1, 0, 3, 5, 6, 4]),([2, 1, 0, 3, 6, 5, 4],[2, 1, 0, 3, 6, 5, 4]),([2, 1, 0, 4, 3, 5, 6],[2, 1, 0, 4, 3, 5, 6])]
private theorem prChunk41_ok : prChunk41.all actionCheck = true := by decide +kernel
def prChunk42 : Array PermRow := #[([2, 1, 0, 4, 3, 6, 5],[2, 1, 0, 4, 3, 6, 5]),([2, 1, 0, 4, 5, 3, 6],[2, 1, 0, 5, 3, 4, 6]),([2, 1, 0, 4, 5, 6, 3],[2, 1, 0, 6, 3, 4, 5])]
private theorem prChunk42_ok : prChunk42.all actionCheck = true := by decide +kernel
def prChunk43 : Array PermRow := #[([2, 1, 0, 4, 6, 3, 5],[2, 1, 0, 5, 3, 6, 4]),([2, 1, 0, 4, 6, 5, 3],[2, 1, 0, 6, 3, 5, 4]),([2, 1, 0, 5, 3, 4, 6],[2, 1, 0, 4, 5, 3, 6])]
private theorem prChunk43_ok : prChunk43.all actionCheck = true := by decide +kernel
def prChunk44 : Array PermRow := #[([2, 1, 0, 5, 3, 6, 4],[2, 1, 0, 4, 6, 3, 5]),([2, 1, 0, 5, 4, 3, 6],[2, 1, 0, 5, 4, 3, 6]),([2, 1, 0, 5, 4, 6, 3],[2, 1, 0, 6, 4, 3, 5])]
private theorem prChunk44_ok : prChunk44.all actionCheck = true := by decide +kernel
def prChunk45 : Array PermRow := #[([2, 1, 0, 5, 6, 3, 4],[2, 1, 0, 5, 6, 3, 4]),([2, 1, 0, 5, 6, 4, 3],[2, 1, 0, 6, 5, 3, 4]),([2, 1, 0, 6, 3, 4, 5],[2, 1, 0, 4, 5, 6, 3])]
private theorem prChunk45_ok : prChunk45.all actionCheck = true := by decide +kernel
def prChunk46 : Array PermRow := #[([2, 1, 0, 6, 3, 5, 4],[2, 1, 0, 4, 6, 5, 3]),([2, 1, 0, 6, 4, 3, 5],[2, 1, 0, 5, 4, 6, 3]),([2, 1, 0, 6, 4, 5, 3],[2, 1, 0, 6, 4, 5, 3])]
private theorem prChunk46_ok : prChunk46.all actionCheck = true := by decide +kernel
def prChunk47 : Array PermRow := #[([2, 1, 0, 6, 5, 3, 4],[2, 1, 0, 5, 6, 4, 3]),([2, 1, 0, 6, 5, 4, 3],[2, 1, 0, 6, 5, 4, 3])]
private theorem prChunk47_ok : prChunk47.all actionCheck = true := by decide +kernel

def permRows : Array PermRow :=
  (#[prChunk0,prChunk1,prChunk2,prChunk3,prChunk4,prChunk5,prChunk6,prChunk7,prChunk8,prChunk9,prChunk10,prChunk11,prChunk12,prChunk13,prChunk14,prChunk15,prChunk16,prChunk17,prChunk18,prChunk19,prChunk20,prChunk21,prChunk22,prChunk23,prChunk24,prChunk25,prChunk26,prChunk27,prChunk28,prChunk29,prChunk30,prChunk31,prChunk32,prChunk33,prChunk34,prChunk35,prChunk36,prChunk37,prChunk38,prChunk39,prChunk40,prChunk41,prChunk42,prChunk43,prChunk44,prChunk45,prChunk46,prChunk47]).foldl (· ++ ·) #[]

private theorem append_actions (L : List (Array PermRow)) (A : Array PermRow)
    (hA : A.all actionCheck = true)
    (hL : ∀ B ∈ L, B.all actionCheck = true) :
    (L.foldl (· ++ ·) A).all actionCheck = true := by
  induction L generalizing A with
  | nil => exact hA
  | cons B L ih =>
    rw [List.foldl_cons]
    apply ih
    · rw [Array.all_append, hA, hL B (List.Mem.head _)]
      rfl
    · intro X hx
      exact hL X (List.Mem.tail _ hx)

theorem permRows_all : permRows.all actionCheck = true := by
  unfold permRows
  rw [← Array.foldl_toList]
  apply append_actions
  · decide +kernel
  · intro B hB
    change B ∈ [prChunk0,prChunk1,prChunk2,prChunk3,prChunk4,prChunk5,prChunk6,prChunk7,prChunk8,prChunk9,prChunk10,prChunk11,prChunk12,prChunk13,prChunk14,prChunk15,prChunk16,prChunk17,prChunk18,prChunk19,prChunk20,prChunk21,prChunk22,prChunk23,prChunk24,prChunk25,prChunk26,prChunk27,prChunk28,prChunk29,prChunk30,prChunk31,prChunk32,prChunk33,prChunk34,prChunk35,prChunk36,prChunk37,prChunk38,prChunk39,prChunk40,prChunk41,prChunk42,prChunk43,prChunk44,prChunk45,prChunk46,prChunk47] at hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prChunk0_ok
    · exact prChunk1_ok
    · exact prChunk2_ok
    · exact prChunk3_ok
    · exact prChunk4_ok
    · exact prChunk5_ok
    · exact prChunk6_ok
    · exact prChunk7_ok
    · exact prChunk8_ok
    · exact prChunk9_ok
    · exact prChunk10_ok
    · exact prChunk11_ok
    · exact prChunk12_ok
    · exact prChunk13_ok
    · exact prChunk14_ok
    · exact prChunk15_ok
    · exact prChunk16_ok
    · exact prChunk17_ok
    · exact prChunk18_ok
    · exact prChunk19_ok
    · exact prChunk20_ok
    · exact prChunk21_ok
    · exact prChunk22_ok
    · exact prChunk23_ok
    · exact prChunk24_ok
    · exact prChunk25_ok
    · exact prChunk26_ok
    · exact prChunk27_ok
    · exact prChunk28_ok
    · exact prChunk29_ok
    · exact prChunk30_ok
    · exact prChunk31_ok
    · exact prChunk32_ok
    · exact prChunk33_ok
    · exact prChunk34_ok
    · exact prChunk35_ok
    · exact prChunk36_ok
    · exact prChunk37_ok
    · exact prChunk38_ok
    · exact prChunk39_ok
    · exact prChunk40_ok
    · exact prChunk41_ok
    · exact prChunk42_ok
    · exact prChunk43_ok
    · exact prChunk44_ok
    · exact prChunk45_ok
    · exact prChunk46_ok
    · exact prChunk47_ok

theorem permRows_project :
    permRows.map Prod.fst = (#[[0, 1, 2, 3, 4, 6, 5],[0, 1, 2, 3, 5, 4, 6],[0, 1, 2, 3, 5, 6, 4],[0, 1, 2, 3, 6, 4, 5],[0, 1, 2, 3, 6, 5, 4],[0, 1, 2, 4, 3, 5, 6],[0, 1, 2, 4, 3, 6, 5],[0, 1, 2, 4, 5, 3, 6],[0, 1, 2, 4, 5, 6, 3],[0, 1, 2, 4, 6, 3, 5],[0, 1, 2, 4, 6, 5, 3],[0, 1, 2, 5, 3, 4, 6],[0, 1, 2, 5, 3, 6, 4],[0, 1, 2, 5, 4, 3, 6],[0, 1, 2, 5, 4, 6, 3],[0, 1, 2, 5, 6, 3, 4],[0, 1, 2, 5, 6, 4, 3],[0, 1, 2, 6, 3, 4, 5],[0, 1, 2, 6, 3, 5, 4],[0, 1, 2, 6, 4, 3, 5],[0, 1, 2, 6, 4, 5, 3],[0, 1, 2, 6, 5, 3, 4],[0, 1, 2, 6, 5, 4, 3],[0, 2, 1, 3, 4, 5, 6],[0, 2, 1, 3, 4, 6, 5],[0, 2, 1, 3, 5, 4, 6],[0, 2, 1, 3, 5, 6, 4],[0, 2, 1, 3, 6, 4, 5],[0, 2, 1, 3, 6, 5, 4],[0, 2, 1, 4, 3, 5, 6],[0, 2, 1, 4, 3, 6, 5],[0, 2, 1, 4, 5, 3, 6],[0, 2, 1, 4, 5, 6, 3],[0, 2, 1, 4, 6, 3, 5],[0, 2, 1, 4, 6, 5, 3],[0, 2, 1, 5, 3, 4, 6],[0, 2, 1, 5, 3, 6, 4],[0, 2, 1, 5, 4, 3, 6],[0, 2, 1, 5, 4, 6, 3],[0, 2, 1, 5, 6, 3, 4],[0, 2, 1, 5, 6, 4, 3],[0, 2, 1, 6, 3, 4, 5],[0, 2, 1, 6, 3, 5, 4],[0, 2, 1, 6, 4, 3, 5],[0, 2, 1, 6, 4, 5, 3],[0, 2, 1, 6, 5, 3, 4],[0, 2, 1, 6, 5, 4, 3],[1, 0, 2, 3, 4, 5, 6],[1, 0, 2, 3, 4, 6, 5],[1, 0, 2, 3, 5, 4, 6],[1, 0, 2, 3, 5, 6, 4],[1, 0, 2, 3, 6, 4, 5],[1, 0, 2, 3, 6, 5, 4],[1, 0, 2, 4, 3, 5, 6],[1, 0, 2, 4, 3, 6, 5],[1, 0, 2, 4, 5, 3, 6],[1, 0, 2, 4, 5, 6, 3],[1, 0, 2, 4, 6, 3, 5],[1, 0, 2, 4, 6, 5, 3],[1, 0, 2, 5, 3, 4, 6],[1, 0, 2, 5, 3, 6, 4],[1, 0, 2, 5, 4, 3, 6],[1, 0, 2, 5, 4, 6, 3],[1, 0, 2, 5, 6, 3, 4],[1, 0, 2, 5, 6, 4, 3],[1, 0, 2, 6, 3, 4, 5],[1, 0, 2, 6, 3, 5, 4],[1, 0, 2, 6, 4, 3, 5],[1, 0, 2, 6, 4, 5, 3],[1, 0, 2, 6, 5, 3, 4],[1, 0, 2, 6, 5, 4, 3],[1, 2, 0, 3, 4, 5, 6],[1, 2, 0, 3, 4, 6, 5],[1, 2, 0, 3, 5, 4, 6],[1, 2, 0, 3, 5, 6, 4],[1, 2, 0, 3, 6, 4, 5],[1, 2, 0, 3, 6, 5, 4],[1, 2, 0, 4, 3, 5, 6],[1, 2, 0, 4, 3, 6, 5],[1, 2, 0, 4, 5, 3, 6],[1, 2, 0, 4, 5, 6, 3],[1, 2, 0, 4, 6, 3, 5],[1, 2, 0, 4, 6, 5, 3],[1, 2, 0, 5, 3, 4, 6],[1, 2, 0, 5, 3, 6, 4],[1, 2, 0, 5, 4, 3, 6],[1, 2, 0, 5, 4, 6, 3],[1, 2, 0, 5, 6, 3, 4],[1, 2, 0, 5, 6, 4, 3],[1, 2, 0, 6, 3, 4, 5],[1, 2, 0, 6, 3, 5, 4],[1, 2, 0, 6, 4, 3, 5],[1, 2, 0, 6, 4, 5, 3],[1, 2, 0, 6, 5, 3, 4],[1, 2, 0, 6, 5, 4, 3],[2, 0, 1, 3, 4, 5, 6],[2, 0, 1, 3, 4, 6, 5],[2, 0, 1, 3, 5, 4, 6],[2, 0, 1, 3, 5, 6, 4],[2, 0, 1, 3, 6, 4, 5],[2, 0, 1, 3, 6, 5, 4],[2, 0, 1, 4, 3, 5, 6],[2, 0, 1, 4, 3, 6, 5],[2, 0, 1, 4, 5, 3, 6],[2, 0, 1, 4, 5, 6, 3],[2, 0, 1, 4, 6, 3, 5],[2, 0, 1, 4, 6, 5, 3],[2, 0, 1, 5, 3, 4, 6],[2, 0, 1, 5, 3, 6, 4],[2, 0, 1, 5, 4, 3, 6],[2, 0, 1, 5, 4, 6, 3],[2, 0, 1, 5, 6, 3, 4],[2, 0, 1, 5, 6, 4, 3],[2, 0, 1, 6, 3, 4, 5],[2, 0, 1, 6, 3, 5, 4],[2, 0, 1, 6, 4, 3, 5],[2, 0, 1, 6, 4, 5, 3],[2, 0, 1, 6, 5, 3, 4],[2, 0, 1, 6, 5, 4, 3],[2, 1, 0, 3, 4, 5, 6],[2, 1, 0, 3, 4, 6, 5],[2, 1, 0, 3, 5, 4, 6],[2, 1, 0, 3, 5, 6, 4],[2, 1, 0, 3, 6, 4, 5],[2, 1, 0, 3, 6, 5, 4],[2, 1, 0, 4, 3, 5, 6],[2, 1, 0, 4, 3, 6, 5],[2, 1, 0, 4, 5, 3, 6],[2, 1, 0, 4, 5, 6, 3],[2, 1, 0, 4, 6, 3, 5],[2, 1, 0, 4, 6, 5, 3],[2, 1, 0, 5, 3, 4, 6],[2, 1, 0, 5, 3, 6, 4],[2, 1, 0, 5, 4, 3, 6],[2, 1, 0, 5, 4, 6, 3],[2, 1, 0, 5, 6, 3, 4],[2, 1, 0, 5, 6, 4, 3],[2, 1, 0, 6, 3, 4, 5],[2, 1, 0, 6, 3, 5, 4],[2, 1, 0, 6, 4, 3, 5],[2, 1, 0, 6, 4, 5, 3],[2, 1, 0, 6, 5, 3, 4],[2, 1, 0, 6, 5, 4, 3]] : Array (List Nat)) := by
  decide +kernel

theorem action_semantics (i : Nat) (π : Mask → Mask) (hi : sys.actions[i]? = some π) :
    ∃ e : Equiv.Perm (Fin 7), anchor.map e.toEmbedding = anchor ∧
        ∀ m, (original (π m)).map e.toEmbedding = original m := by
  unfold sys at hi
  change ((_ : Array (List Nat)).map act)[i]? = some π at hi
  rw [← permRows_project, Array.map_map, Array.getElem?_map] at hi
  cases h : permRows[i]? with
  | none => simp [h] at hi
  | some r =>
    rw [h, Option.map_some] at hi
    injection hi with he
    subst π
    exact original_act_of_check r
      (Array.all_eq_true_iff_forall_mem.mp permRows_all r (Array.mem_of_getElem? h))

theorem bad_has_model (h : ∃ F, Bad F) : ∃ b, Agrees initialMask b ∧ Valid sys b :=
  exists_model_of_bad action_semantics h

#print axioms bad_has_model

end UnionClosedBoundary.Search.Seven

