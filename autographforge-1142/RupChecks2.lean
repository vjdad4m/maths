import RupData

namespace PlanarObstructionData
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem checked8 : ∀ i : Fin 64,
    RupLite.checks certificate (8*64+i.val)=true := by decide +kernel

theorem checked9 : ∀ i : Fin 64,
    RupLite.checks certificate (9*64+i.val)=true := by decide +kernel

theorem checked10 : ∀ i : Fin 64,
    RupLite.checks certificate (10*64+i.val)=true := by decide +kernel

theorem checked11 : ∀ i : Fin 64,
    RupLite.checks certificate (11*64+i.val)=true := by decide +kernel


#print axioms checked8
#print axioms checked9
#print axioms checked10
#print axioms checked11
end PlanarObstructionData
