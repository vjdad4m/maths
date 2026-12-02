import RupData

namespace PlanarObstructionData
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem checked12 : ∀ i : Fin 64,
    RupLite.checks certificate (12*64+i.val)=true := by decide +kernel

theorem checked13 : ∀ i : Fin 64,
    RupLite.checks certificate (13*64+i.val)=true := by decide +kernel

theorem checked14 : ∀ i : Fin 64,
    RupLite.checks certificate (14*64+i.val)=true := by decide +kernel

theorem checked15 : ∀ i : Fin 64,
    RupLite.checks certificate (15*64+i.val)=true := by decide +kernel


#print axioms checked12
#print axioms checked13
#print axioms checked14
#print axioms checked15
end PlanarObstructionData
