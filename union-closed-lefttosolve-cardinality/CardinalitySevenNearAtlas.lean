import CardinalitySevenNearAtlasChunk0
import CardinalitySevenNearAtlasChunk1
import CardinalitySevenNearAtlasChunk2
import CardinalitySevenNearAtlasChunk3
import CardinalitySevenNearAtlasChunk4
import CardinalitySevenNearAtlasChunk5
import CardinalitySevenNearAtlasChunk6
import CardinalitySevenNearAtlasChunk7
import CardinalitySevenNearAtlasChunk8
import CardinalitySevenNearAtlasChunk9
import CardinalitySevenNearAtlasChunk10
import CardinalitySevenNearAtlasChunk11
import CardinalitySevenNearAtlasChunk12

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 46000
set_option maxHeartbeats 19000000
set_option synthInstance.maxSize 256

theorem sevenNearHasRoute_all (a : Fin 65) : sevenNearHasRoute a := by
  let u : Fin 5 := ⟨a.val%5,Nat.mod_lt _ (by decide)⟩
  let g : Fin 13 := ⟨a.val/5,by omega⟩
  have decomp : 5*g.val+u.val=a.val := by
    dsimp [g,u]
    omega
  rcases (show g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨g=7∨g=8∨g=9∨g=10∨g=11∨g=12 by omega) with eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg
  · have ar : (⟨0+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 0+u.val=a.val
      have h : g.val=0 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute0 u
  · have ar : (⟨5+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 5+u.val=a.val
      have h : g.val=1 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute1 u
  · have ar : (⟨10+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 10+u.val=a.val
      have h : g.val=2 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute2 u
  · have ar : (⟨15+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 15+u.val=a.val
      have h : g.val=3 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute3 u
  · have ar : (⟨20+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 20+u.val=a.val
      have h : g.val=4 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute4 u
  · have ar : (⟨25+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 25+u.val=a.val
      have h : g.val=5 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute5 u
  · have ar : (⟨30+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 30+u.val=a.val
      have h : g.val=6 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute6 u
  · have ar : (⟨35+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 35+u.val=a.val
      have h : g.val=7 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute7 u
  · have ar : (⟨40+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 40+u.val=a.val
      have h : g.val=8 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute8 u
  · have ar : (⟨45+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 45+u.val=a.val
      have h : g.val=9 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute9 u
  · have ar : (⟨50+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 50+u.val=a.val
      have h : g.val=10 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute10 u
  · have ar : (⟨55+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 55+u.val=a.val
      have h : g.val=11 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute11 u
  · have ar : (⟨60+u.val,by omega⟩ : Fin 65)=a := Fin.ext (by
      change 60+u.val=a.val
      have h : g.val=12 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←ar]
    exact sevenNearHasRoute12 u
#print axioms sevenNearHasRoute_all

end UnionClosedBoundary.FiniteMask
