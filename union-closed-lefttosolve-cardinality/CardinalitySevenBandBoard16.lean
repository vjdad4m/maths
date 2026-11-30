import CardinalitySevenBandBoard16Part0
import CardinalitySevenBandBoard16Part1
import CardinalitySevenBandBoard16Part2
import CardinalitySevenBandBoard16Part3
import CardinalitySevenBandBoard16Part4
import CardinalitySevenBandBoard16Part5
import CardinalitySevenBandBoard16Part6
import CardinalitySevenBandBoard16Part7
import CardinalitySevenBandBoard16Part8
import CardinalitySevenBandBoard16Part9
import CardinalitySevenBandBoard16Part10
import CardinalitySevenBandBoard16Part11
import CardinalitySevenBandBoard16Part12

namespace UnionClosedBoundary.FiniteMask
open Finset
set_option maxRecDepth 47000
set_option maxHeartbeats 20000000

theorem sevenBandBoard16 (b : Fin 65) : sevenBandCheck 16 b := by
  let u : Fin 5 := ⟨b.val%5,Nat.mod_lt _ (by decide)⟩
  let g : Fin 13 := ⟨b.val/5,by omega⟩
  have decomp : 5*g.val+u.val=b.val := by
    dsimp [g,u]
    omega
  rcases (show g=0∨g=1∨g=2∨g=3∨g=4∨g=5∨g=6∨g=7∨g=8∨g=9∨g=10∨g=11∨g=12 by omega) with eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg|eg
  · have eq : (⟨0+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 0+u.val=b.val
      have h : g.val=0 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part0 u
  · have eq : (⟨5+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 5+u.val=b.val
      have h : g.val=1 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part1 u
  · have eq : (⟨10+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 10+u.val=b.val
      have h : g.val=2 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part2 u
  · have eq : (⟨15+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 15+u.val=b.val
      have h : g.val=3 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part3 u
  · have eq : (⟨20+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 20+u.val=b.val
      have h : g.val=4 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part4 u
  · have eq : (⟨25+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 25+u.val=b.val
      have h : g.val=5 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part5 u
  · have eq : (⟨30+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 30+u.val=b.val
      have h : g.val=6 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part6 u
  · have eq : (⟨35+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 35+u.val=b.val
      have h : g.val=7 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part7 u
  · have eq : (⟨40+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 40+u.val=b.val
      have h : g.val=8 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part8 u
  · have eq : (⟨45+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 45+u.val=b.val
      have h : g.val=9 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part9 u
  · have eq : (⟨50+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 50+u.val=b.val
      have h : g.val=10 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part10 u
  · have eq : (⟨55+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 55+u.val=b.val
      have h : g.val=11 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part11 u
  · have eq : (⟨60+u.val,by omega⟩ : Fin 65)=b := Fin.ext (by
      change 60+u.val=b.val
      have h : g.val=12 := congrArg Fin.val eg
      simpa [h] using decomp)
    rw [←eq]
    exact sevenBandBoard16Part12 u

end UnionClosedBoundary.FiniteMask
