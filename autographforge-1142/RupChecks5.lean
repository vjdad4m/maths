import RupData

namespace PlanarObstructionData
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem checked20 : ∀ i : Fin 64,
    RupLite.checks certificate (20*64+i.val)=true := by decide +kernel

theorem checked21 : ∀ i : Fin 64,
    RupLite.checks certificate (21*64+i.val)=true := by decide +kernel

theorem checked22 : ∀ i : Fin 64,
    RupLite.checks certificate (22*64+i.val)=true := by decide +kernel

theorem checked23 : ∀ i : Fin 61,
    RupLite.checks certificate (23*64+i.val)=true := by decide +kernel

#print axioms checked20
#print axioms checked21
#print axioms checked22
#print axioms checked23
end PlanarObstructionData
