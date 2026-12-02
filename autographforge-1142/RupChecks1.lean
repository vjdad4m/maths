import RupData

namespace PlanarObstructionData
set_option maxHeartbeats 0
set_option maxRecDepth 60000

theorem checked4 : ∀ i : Fin 64,
    RupLite.checks certificate (4*64+i.val)=true := by decide +kernel

theorem checked5 : ∀ i : Fin 64,
    RupLite.checks certificate (5*64+i.val)=true := by decide +kernel

theorem checked6 : ∀ i : Fin 64,
    RupLite.checks certificate (6*64+i.val)=true := by decide +kernel

theorem checked7 : ∀ i : Fin 64,
    RupLite.checks certificate (7*64+i.val)=true := by decide +kernel


#print axioms checked4
#print axioms checked5
#print axioms checked6
#print axioms checked7
end PlanarObstructionData
