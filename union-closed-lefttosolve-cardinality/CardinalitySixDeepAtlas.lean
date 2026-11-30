import CardinalitySixDeepAtlasChunk0
import CardinalitySixDeepAtlasChunk1
import CardinalitySixDeepAtlasChunk2
import CardinalitySixDeepAtlasChunk3
import CardinalitySixDeepAtlasChunk4
import CardinalitySixDeepAtlasChunk5
import CardinalitySixDeepAtlasChunk6
import CardinalitySixDeepAtlasChunk7
import CardinalitySixDeepAtlasChunk8
import CardinalitySixDeepAtlasChunk9
import CardinalitySixDeepAtlasChunk10

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option synthInstance.maxSize 256

theorem sixDeepHasRoute_all (a b : Fin 33) : sixDeepHasRoute a b := by
  let u : Fin 3 := ⟨a.val%3,Nat.mod_lt _ (by decide)⟩
  let g : Fin 11 := ⟨a.val/3,by omega⟩
  have decomp : 3*g.val+u.val=a.val := by
    dsimp [g,u]
    omega
  rcases (show g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨g=7∨g=8∨g=9∨g=10 by omega) with eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg
  · have ar : (⟨0+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 0+u.val=a.val
      have h : g.val=0 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute0 u b
  · have ar : (⟨3+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 3+u.val=a.val
      have h : g.val=1 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute1 u b
  · have ar : (⟨6+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 6+u.val=a.val
      have h : g.val=2 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute2 u b
  · have ar : (⟨9+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 9+u.val=a.val
      have h : g.val=3 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute3 u b
  · have ar : (⟨12+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 12+u.val=a.val
      have h : g.val=4 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute4 u b
  · have ar : (⟨15+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 15+u.val=a.val
      have h : g.val=5 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute5 u b
  · have ar : (⟨18+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 18+u.val=a.val
      have h : g.val=6 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute6 u b
  · have ar : (⟨21+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 21+u.val=a.val
      have h : g.val=7 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute7 u b
  · have ar : (⟨24+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 24+u.val=a.val
      have h : g.val=8 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute8 u b
  · have ar : (⟨27+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 27+u.val=a.val
      have h : g.val=9 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute9 u b
  · have ar : (⟨30+u.val,by omega⟩ : Fin 33)=a := Fin.ext (by
      change 30+u.val=a.val
      have h : g.val=10 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sixDeepHasRoute10 u b

#print axioms sixDeepHasRoute_all

end UnionClosedBoundary.FiniteMask
